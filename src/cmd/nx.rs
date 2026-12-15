mod source;

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs,
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
};

use anyhow::{Context, Result, ensure};
use argp::FromArgs;
use object::{
    Architecture, BinaryFormat, Endianness, SectionKind, SymbolFlags, SymbolKind, SymbolScope,
    write,
};
use serde::Deserialize;
use typed_path::Utf8NativePathBuf;

use crate::{
    analysis::aarch64,
    obj::{ObjArchitecture, ObjInfo, ObjKind, ObjSection, ObjSectionKind, ObjSymbolKind},
    util::{
        config::{SectionAddressRef, apply_splits_with, parse_symbol_line, signed_hex_serde},
        nso::Nso,
        path::native_path,
    },
    vfs::open_file,
};

#[derive(FromArgs, Debug)]
/// Process Nintendo Switch NSO0 modules.
#[argp(subcommand, name = "nx")]
pub struct Args {
    #[argp(subcommand)]
    command: Command,
}

#[derive(FromArgs, Debug)]
#[argp(subcommand)]
enum Command {
    Info(Info),
    Split(Split),
    Pack(Pack),
    Verify(Verify),
}

#[derive(FromArgs, Debug)]
/// Print the build ID, segment layout and hashes as JSON.
#[argp(subcommand, name = "info")]
struct Info {
    #[argp(positional, from_str_fn(native_path))]
    /// input NSO
    input: Utf8NativePathBuf,
}

#[derive(FromArgs, Debug)]
/// Split an NSO into AArch64 ELF objects and a fixed-layout LLD script.
#[argp(subcommand, name = "split")]
struct Split {
    #[argp(positional, from_str_fn(native_path))]
    /// input NSO
    input: Utf8NativePathBuf,
    #[argp(positional, from_str_fn(native_path))]
    /// output directory
    output: Utf8NativePathBuf,
    #[argp(option, from_str_fn(native_path))]
    /// optional JSON split boundaries and symbols
    layout: Option<Utf8NativePathBuf>,
    #[argp(option, from_str_fn(native_path))]
    /// override the object path from the project configuration
    object: Option<Utf8NativePathBuf>,
    #[argp(option)]
    /// write loose objects and a build configuration for this module instead of an archive
    module: Option<String>,
    #[argp(option, from_str_fn(native_path))]
    /// file listing source units whose compiled objects should participate in the link
    sources: Option<Utf8NativePathBuf>,
    #[argp(option, from_str_fn(native_path))]
    /// original module ELF with loader symbols and dynamic relocations
    elf: Option<Utf8NativePathBuf>,
}

#[derive(FromArgs, Debug)]
/// Verify all ELF load segments against the input NSO.
#[argp(subcommand, name = "verify")]
struct Verify {
    #[argp(positional, from_str_fn(native_path))]
    /// original NSO
    input: Utf8NativePathBuf,
    #[argp(positional, from_str_fn(native_path))]
    /// linked AArch64 ELF
    elf: Utf8NativePathBuf,
}

#[derive(FromArgs, Debug)]
/// Package a fixed-layout linked ELF using the original NSO header and compression policy.
#[argp(subcommand, name = "pack")]
struct Pack {
    #[argp(positional, from_str_fn(native_path))]
    /// template NSO
    input: Utf8NativePathBuf,
    #[argp(positional, from_str_fn(native_path))]
    /// linked AArch64 ELF
    elf: Utf8NativePathBuf,
    #[argp(positional, from_str_fn(native_path))]
    /// output NSO
    output: Utf8NativePathBuf,
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Layout {
    boundaries: BTreeSet<u64>,
    symbols: Vec<Symbol>,
    #[serde(skip)]
    blocks: Vec<(bool, u64, u64)>,
    #[serde(skip)]
    overrides: BTreeMap<u64, aarch64::Reloc>,
    #[serde(skip)]
    override_names: BTreeMap<u64, String>,
    #[serde(skip)]
    units: BTreeMap<u64, Vec<(u64, String)>>,
    #[serde(skip)]
    sections: HashMap<String, Vec<(String, u64, u64)>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Symbol {
    name: String,
    address: u64,
    size: u64,
    #[serde(default)]
    function: bool,
    #[serde(default)]
    local: bool,
    #[serde(default)]
    weak: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ModuleConfig {
    object: PathBuf,
    symbols: PathBuf,
    splits: PathBuf,
    #[serde(default)]
    block_relocations: Vec<crate::cmd::dol::BlockRelocationConfig>,
    #[serde(default)]
    add_relocations: Vec<AddRelocation>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AddRelocation {
    source: SectionAddressRef,
    target: String,
    #[serde(rename = "type")]
    kind: String,
    #[serde(default, with = "signed_hex_serde")]
    addend: i64,
}

fn project_layout(nso: &Nso, dir: &Path, config: &ModuleConfig) -> Result<Layout> {
    let mut sections = Vec::new();
    let data = &nso.segments[2];
    for (i, (name, address, size, kind)) in nso
        .segments
        .iter()
        .zip([ObjSectionKind::Code, ObjSectionKind::ReadOnlyData, ObjSectionKind::Data])
        .map(|(s, kind)| (s.name, s.address, s.size, kind))
        .chain(std::iter::once(("bss", data.address + data.size, data.bss, ObjSectionKind::Bss)))
        .enumerate()
    {
        sections.push(ObjSection {
            name: format!(".{name}"),
            kind,
            address,
            size,
            data: Vec::new(),
            align: 1,
            elf_index: i as u32,
            relocations: Default::default(),
            virtual_address: None,
            file_offset: 0,
            section_known: true,
            splits: Default::default(),
        });
    }
    let mut obj = ObjInfo::new(
        ObjKind::Executable,
        ObjArchitecture::Aarch64,
        String::new(),
        vec![],
        sections,
    );
    let mut layout = Layout::default();
    let path = dir.join(&config.splits);
    apply_splits_with(&mut BufReader::new(fs::File::open(&path)?), &mut obj,
        |unit, section, start, end, rename| {
            // Only explicitly named data ranges map to compiler input sections.
            if section == ".text" || rename.is_some() {
                layout.sections.entry(unit.to_owned()).or_default().push((
                    rename.unwrap_or(section).to_owned(), start.into(), end.into(),
                ));
            }
        })
        .with_context(|| format!("Reading {}", path.display()))?;
    for (_, _, start, split) in obj.sections.all_splits() {
        ensure!(!split.common && !split.skip, "Unsupported NX split attributes for {}", split.unit);
        layout.boundaries.extend([u64::from(start), u64::from(split.end)]);
        layout.units.entry(start.into()).or_default().push((split.end.into(), split.unit.clone()));
    }
    let path = dir.join(&config.symbols);
    for (i, line) in BufReader::new(fs::File::open(&path)?).lines().enumerate() {
        if let Some(symbol) = parse_symbol_line(&line?, &mut obj)
            .with_context(|| format!("{}:{}", path.display(), i + 1))?
        {
            let section =
                symbol.section.context("Absolute symbols are unsupported in NX module configs")?;
            let sec = &obj.sections[section];
            ensure!(
                (sec.address..sec.address + sec.size).contains(&symbol.address),
                "{} lies outside {}",
                symbol.name,
                sec.name
            );
            if symbol.flags.is_no_reloc() {
                layout.blocks.push((true, symbol.address, symbol.address + symbol.size));
            }
            layout.symbols.push(Symbol {
                name: symbol.name,
                address: symbol.address,
                size: symbol.size,
                function: symbol.kind == ObjSymbolKind::Function,
                local: symbol.flags.is_local(),
                weak: symbol.flags.is_weak(),
            });
        }
    }
    for rule in &config.block_relocations {
        let (is_source, lo) = match (&rule.source, &rule.target) {
            (Some(src), None) => (true, src),
            (None, Some(dst)) => (false, dst),
            _ => anyhow::bail!("Specify one source or target in block_relocations"),
        };
        let start = u64::from(lo.resolve(&obj)?.address);
        let end = rule.end.as_ref().map_or(start + 1, |v| u64::from(v.address));
        ensure!(
            end > start
                && rule.end.as_ref().is_none_or(|v| v.section.is_none() || v.section == lo.section),
            "Invalid blocked range at {start:#x}"
        );
        layout.blocks.push((is_source, start, end));
    }
    for rule in &config.add_relocations {
        let pc = u64::from(rule.source.resolve(&obj)?.address);
        let mut candidates = layout.symbols.iter().filter(|s| s.name == rule.target);
        let symbol = candidates
            .next()
            .with_context(|| format!("Unknown relocation target {}", rule.target))?;
        ensure!(candidates.next().is_none(), "Ambiguous relocation target {}", rule.target);
        let (kind, mask) = aarch64::relocation_type(&rule.kind)
            .with_context(|| format!("Unsupported AArch64 relocation {}", rule.kind))?;
        if !symbol.local {
            layout.override_names.insert(pc, symbol.name.clone());
        }
        ensure!(!layout.overrides.contains_key(&pc), "Duplicate relocation at {pc:#x}");
        layout.overrides.insert(pc, aarch64::Reloc {
            kind,
            target: symbol.address,
            mask,
            addend: rule.addend,
        });
    }
    Ok(layout)
}

fn object_symbol(
    name: &str,
    value: u64,
    size: u64,
    function: bool,
    local: bool,
    weak: bool,
    section: write::SymbolSection,
) -> write::Symbol {
    write::Symbol {
        name: name.as_bytes().into(),
        value,
        size,
        kind: if function { SymbolKind::Text } else { SymbolKind::Data },
        // objdiff skips hidden definitions. Only synthetic address anchors need STV_HIDDEN.
        scope: if local {
            SymbolScope::Compilation
        } else if name.starts_with("__dtk_nx_") {
            SymbolScope::Linkage
        } else {
            SymbolScope::Dynamic
        },
        weak,
        section,
        flags: SymbolFlags::None,
    }
}

fn valid_component(name: &str) -> bool {
    !name.is_empty()
        && name != "."
        && name != ".."
        && name.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.'))
}

fn object_path(module: &str, unit: &str, disambiguate: Option<u64>) -> Result<PathBuf> {
    ensure!(valid_component(module), "Invalid module name: {module}");
    ensure!(unit.split('/').all(valid_component), "Invalid split unit: {unit}");
    let mut path = PathBuf::from("obj");
    if module != "main" {
        path.push(module);
    }
    path.push(unit);
    if let Some(address) = disambiguate {
        let stem = path.file_stem().context("Missing unit name")?.to_string_lossy();
        let file = format!("{stem}_{address:08x}.o");
        path.set_file_name(file);
    } else {
        path.set_extension("o");
    }
    Ok(path)
}

// LLD can select a compiler section by name when it identifies one physical
// range. Keep address ordering for pooled literals and fragmented sections.
#[derive(Default)]
struct InputSections {
    named: BTreeMap<u64, (u64, String)>,
}

impl InputSections {
    fn new(layout: &Layout) -> Self {
        let mut ranges = BTreeMap::<&str, BTreeSet<(u64, u64)>>::new();
        for (name, lo, hi) in layout.sections.values().flatten() {
            if name.starts_with('.')
                && name != ".text"
                && !name.starts_with(".text.")
                && valid_component(name)
            {
                ranges.entry(name).or_default().insert((*lo, *hi));
            }
        }
        let mut result = Self::default();
        for (name, spans) in ranges {
            if spans.len() != 1 {
                continue;
            }
            let &(lo, hi) = spans.first().unwrap();
            if lo < hi && layout.boundaries.range(lo + 1..hi).next().is_none() {
                result.named.entry(lo).or_insert_with(|| (hi, name.to_owned()));
            }
        }
        result
    }

    fn name(&self, region: &str, lo: u64, hi: u64) -> String {
        if region == "text" {
            return format!(".text.{lo:016x}");
        }
        if let Some((end, name)) = self.named.get(&lo)
            && *end == hi
        {
            return name.clone();
        }
        let group = self.named.range(..=lo).next_back().map_or(0, |(&addr, _)| addr);
        format!(".{region}.nx{group:016x}_{lo:016x}")
    }

    fn selectors(&self, region: &str, start: u64, end: u64) -> String {
        if region == "text" {
            return "*(SORT_BY_NAME(.text.*))".to_owned();
        }
        // Sort residual fragments between named sections. A partial replacement
        // can introduce new cuts anywhere inside one of these intervals.
        let sorted = |group: u64| format!("*(SORT_BY_NAME(.{region}.nx{group:016x}_*))");
        let mut result = String::new();
        let mut group = self.named.range(..start).next_back().map_or(0, |(&addr, _)| addr);
        for (&addr, (_, name)) in self.named.range(start..end) {
            if addr > start {
                result.push_str(&sorted(group));
            }
            result.push_str(&format!("\n  *({name}) "));
            group = addr;
        }
        result.push_str(&sorted(group));
        result
    }
}

fn clang_unit(unit: &str) -> bool {
    matches!(unit.rsplit_once('.'), Some((_, "c" | "cc" | "cpp" | "cxx")))
}

// LLD concatenates the input function sections. A group of aliases with the
// same address owns a single section. Leave gaps and overlapping ranges intact.
fn function_sections(
    symbols: &[Symbol],
    lo: u64,
    hi: u64,
) -> Vec<(u64, u64, String)> {
    let mut parts = Vec::new();
    let mut cursor = lo;
    let first = symbols.partition_point(|s| s.address < lo);
    for s in symbols[first..].iter().take_while(|s| s.address < hi) {
        if !s.function || s.size == 0 || s.address < cursor || s.size > hi - s.address {
            continue;
        }
        if cursor < s.address {
            parts.push((cursor, s.address, format!(".text.{cursor:016x}")));
        }
        cursor = s.address + s.size;
        let name = s.name.rsplit_once("::").map_or(s.name.as_str(), |(_, name)| name);
        parts.push((s.address, cursor, format!(".text.{name}")));
    }
    if cursor < hi {
        parts.push((cursor, hi, format!(".text.{cursor:016x}")));
    }
    parts
}

fn split(
    nso: &Nso,
    mut layout: Layout,
    out: &Path,
    module: Option<&str>,
    mut sources: Option<source::Sources>,
    bindings: source::Bindings,
) -> Result<()> {
    if let Some(name) = module {
        ensure!(valid_component(name), "Invalid module name: {name}");
    }
    let mapped =
        |addr| nso.segments.iter().any(|s| (s.address..s.address + s.size + s.bss).contains(&addr));
    ensure!(
        layout
            .boundaries
            .iter()
            .all(|&addr| mapped(addr)
                || nso.segments.iter().any(|s| addr == s.address + s.size + s.bss)),
        "Split boundary outside NSO segments"
    );
    ensure!(
        layout
            .symbols
            .iter()
            .all(|s| mapped(s.address) && !s.name.is_empty() && !s.name.contains('\0')),
        "Invalid NSO symbol"
    );
    layout.symbols.sort_by_key(|s| s.address);
    let functions: BTreeMap<_, _> = layout
        .symbols
        .iter()
        .filter(|s| s.function && s.size > 0)
        .map(|s| (s.address, s.size))
        .collect();
    let symbols = layout.symbols.iter().map(|s| s.address).collect();
    let mut relocs = aarch64::recover(nso, &functions, &layout.boundaries, &symbols)?;
    relocs.retain(|pc, r| {
        !layout
            .blocks
            .iter()
            .any(|&(source, start, end)| (start..end).contains(if source { pc } else { &r.target }))
    });
    relocs.extend(layout.overrides.iter().map(|(&pc, &r)| (pc, r)));
    aarch64::verify(nso, &relocs)?;
    let mut named = BTreeMap::new();
    for symbol in &layout.symbols {
        if !symbol.local {
            named.entry(symbol.address).or_insert(symbol);
        }
    }
    // A cross-object reference to a local or an unnamed byte gets a stable
    // link-visible alias. Prefer a named enclosing symbol plus its ELF addend.
    let mut targets = BTreeMap::new();
    let mut anchors = BTreeMap::new();
    let mut new_anchors = BTreeSet::new();
    if let Some(src) = &mut sources {
        bindings.select_got_slots(&mut src.relocs, &relocs);
    }
    let input = sources.as_ref();
    for (compiler, r) in relocs.values().map(|r| (false, r))
        .chain(input.into_iter().flat_map(|s| s.relocs.values()).map(|r| (true, r)))
    {
        targets.entry(r.target).or_insert_with(|| {
            if let Some((&addr, s)) = named.range(..=r.target).next_back()
                && (addr == r.target || r.target - addr < s.size)
            {
                return (s.name.clone(), (r.target - addr) as i64);
            }
            let name = format!("__dtk_nx_{:08x}", r.target);
            if compiler {
                new_anchors.insert(r.target);
            }
            anchors.insert(r.target, name.clone());
            (name, 0)
        });
    }
    if let Some(src) = input {
        // Relocations for compiled code come exclusively from the compiler.
        relocs.retain(|&pc, _| !src.contains(pc));
        layout.override_names.retain(|&pc, _| !src.contains(pc));
        relocs.extend(src.relocs.iter().map(|(&pc, &r)| (pc, r)));
    }
    let sections = InputSections::new(&layout);
    let mut script = String::from(
        "OUTPUT_ARCH(aarch64)\nPHDRS { text PT_LOAD FLAGS(5); rodata PT_LOAD FLAGS(4); data PT_LOAD FLAGS(6); }\nSECTIONS {\n",
    );
    let mut archive = if module.is_none() {
        Some(ar::Builder::new(std::io::Cursor::new(Vec::new()))?)
    } else {
        None
    };
    let data = &nso.segments[2];
    let regions = nso
        .segments
        .iter()
        .map(|s| (s.name, s.address, s.size, s.data.as_ref()))
        .chain(std::iter::once(("bss", data.address + data.size, data.bss, &[][..])));
    let mut members = BTreeMap::<(String, bool), Vec<_>>::new();
    for (name, start, size, bytes) in regions {
        let end = start + size;
        let kind = match name {
            "text" => SectionKind::Text,
            "rodata" => SectionKind::ReadOnlyData,
            "bss" => SectionKind::UninitializedData,
            _ => SectionKind::Data,
        };
        let mut points = vec![start];
        if size > 0 {
            points.extend(layout.boundaries.range(start + 1..end).copied());
        }
        points.push(end);
        let mut active = Vec::new();
        for pair in points.windows(2).filter(|p| p[0] < p[1]) {
            let (lo, hi) = (pair[0], pair[1]);
            active.retain(|(stop, _)| *stop > lo);
            if let Some(units) = layout.units.get(&lo) {
                active.extend(units.iter().cloned());
            }
            // The linker can pool literals from different input units. Emit
            // one physical definition even when the ownership ranges overlap.
            let owner =
                active.first().map(|(_, unit)| unit.clone()).unwrap_or_else(|| format!("{lo:x}.o"));
            let slice = if kind == SectionKind::UninitializedData {
                &[][..]
            } else {
                &bytes[(lo - start) as usize..(hi - start) as usize]
            };
            members.entry((owner, active.is_empty())).or_default().push((name, kind, lo, hi, slice));
        }
        let phdr = if name == "bss" { "data" } else { name };
        let noload = if name == "bss" { " (NOLOAD)" } else { "" };
        let selectors = sections.selectors(name, start, end);
        script.push_str(&format!(" .{name} {start:#x}{noload} : {{ {selectors} }} :{phdr}\n ASSERT(SIZEOF(.{name}) == {size:#x}, \"{name} size changed\")\n"));
    }
    let mut units = Vec::new();
    let mut paths = BTreeSet::new();
    let mut outputs = Vec::new();
    // Validate every output before touching the destination. A partial source can
    // coexist with an unsourced .o of the same stem in the split configuration.
    if let Some(module) = module {
        for ((owner, autogenerated), parts) in &members {
            let first = parts[0].2;
            let (unit, suffix) = if *autogenerated {
                (format!("auto_{first:08x}.o"), None)
            } else {
                let conflict = owner.strip_suffix(".o").is_some_and(|stem| {
                    members.contains_key(&(format!("{stem}.cpp"), false))
                });
                (owner.clone(), conflict.then_some(first))
            };
            let path = object_path(module, &unit, suffix)?;
            ensure!(
                paths.insert(path.to_string_lossy().to_ascii_lowercase()),
                "Duplicate output: {}",
                path.display()
            );
            let mut entry = serde_json::json!({
                "name": unit, "object": path, "autogenerated": autogenerated,
            });
            let link_path = if clang_unit(&unit) {
                let fixed = Path::new("link/orig").join(path.strip_prefix("obj")?);
                entry["link_object"] = serde_json::json!(fixed);
                fixed
            } else {
                path
            };
            units.push(entry);
            outputs.push(out.join(link_path));
        }
    }
    let mut response = String::new();
    let mut emit = Vec::new();
    for (index, ((owner, _), parts)) in members.into_iter().enumerate() {
        if let Some(src) = input {
            // Preserve unclaimed ranges in partial objects. Full replacements
            // leave no reference definition for LLD to resolve a second time.
            let mut residual = Vec::new();
            let mut changed = false;
            for (name, kind, lo, hi, bytes) in parts {
                changed |= new_anchors.range(lo..hi).next().is_some();
                let mut cursor = lo;
                for (start, end) in src.intersections(lo, hi) {
                    changed = true;
                    if cursor < start {
                        let slice = if bytes.is_empty() { bytes } else {
                            &bytes[(cursor - lo) as usize..(start - lo) as usize]
                        };
                        residual.push((name, kind, cursor, start, slice));
                    }
                    cursor = end;
                }
                if cursor < hi {
                    let slice = if bytes.is_empty() { bytes } else { &bytes[(cursor-lo) as usize..] };
                    residual.push((name, kind, cursor, hi, slice));
                }
            }
            if !changed {
                source::append_input(&mut response, &outputs[index])?;
            } else if !residual.is_empty() {
                let path = if clang_unit(&owner) {
                    out.join("link").join(object_path(module.unwrap(), &owner, None)?)
                } else {
                    out.join("link").join(outputs[index].strip_prefix(out)?)
                };
                emit.push((owner, residual, Some(path), false));
            }
        } else {
            if let Some(module) = module
                && clang_unit(&owner)
            {
                let path = out.join(object_path(module, &owner, None)?);
                emit.push((owner.clone(), parts.clone(), Some(path), true));
            }
            emit.push((owner, parts, outputs.get(index).cloned(), false));
        }
    }
    if let Some(src) = input {
        let mut compiled = BTreeMap::new();
        for (&lo, (unit, bytes)) in &src.spans {
            let hi = lo + bytes.len() as u64;
            let seg = nso.segments.iter().find(|s| lo >= s.address && hi <= s.address + s.size + s.bss)
                .with_context(|| format!("Source range {lo:#x}..{hi:#x} outside NSO"))?;
            let (name, kind, slice) = match seg.name {
                "text" => ("text", SectionKind::Text, bytes.as_slice()),
                "rodata" => ("rodata", SectionKind::ReadOnlyData, bytes.as_slice()),
                _ if lo >= seg.address + seg.size => {
                    ensure!(bytes.iter().all(|&b| b == 0), "Nonzero BSS in {unit}");
                    ("bss", SectionKind::UninitializedData, &[][..])
                }
                _ => ("data", SectionKind::Data, bytes.as_slice()),
            };
            compiled.entry(unit).or_insert_with(Vec::new).push((name, kind, lo, hi, slice));
        }
        for (unit, parts) in compiled {
            let path = out.join("link/src").join(unit).with_extension("o");
            emit.push((unit.clone(), parts, Some(path), false));
        }
    }
    for (owner, parts, output, clang) in emit {
        let mut obj =
            write::Object::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
        let mut ids = HashMap::new();
        let mut pending = Vec::new();
        let mut local_sections = BTreeMap::new();
        let mut inputs = Vec::new();
        for (region, kind, lo, hi, bytes) in parts {
            if clang && kind == SectionKind::Text {
                for (start, end, name) in function_sections(&layout.symbols, lo, hi) {
                    let data = &bytes[(start - lo) as usize..(end - lo) as usize];
                    inputs.push((name, kind, start, end, data));
                }
            } else {
                let original = layout.sections.get(&owner).filter(|_| clang).and_then(|ranges| {
                    ranges.iter().find(|(_, start, end)| *start == lo && *end == hi)
                });
                let name = original.map_or_else(|| sections.name(region, lo, hi), |s| s.0.clone());
                inputs.push((name, kind, lo, hi, bytes));
            }
        }
        for (name, kind, lo, hi, bytes) in inputs {
            let id = obj.add_section(vec![], name.into_bytes(), kind);
            if clang && kind != SectionKind::Text {
                local_sections.insert(lo, (hi, id));
            }
            let mut bytes = bytes.to_vec();
            for (&pc, r) in relocs.range(lo..hi) {
                // The assembler resolves ADR to a local jump-table base.
                if clang && kind == SectionKind::Text
                    && r.kind == object::elf::R_AARCH64_ADR_PREL_LO21
                    && (lo..hi).contains(&r.target)
                    && !layout.overrides.contains_key(&pc)
                {
                    continue;
                }
                let i = (pc - lo) as usize;
                let width = r.width();
                let field = bytes
                    .get_mut(i..i + width)
                    .with_context(|| format!("Split cuts relocation at {pc:#x}"))?;
                for (byte, mask) in field.iter_mut().zip(r.mask.to_le_bytes()) {
                    *byte &= !mask;
                }
                pending.push((id, pc, pc - lo, r));
            }
            if kind == SectionKind::UninitializedData {
                obj.append_section_bss(id, hi - lo, 1);
            } else {
                let align = if clang && kind == SectionKind::Text { 4 } else { 1 };
                obj.append_section_data(id, &bytes, align);
            }
            let i = layout.symbols.partition_point(|s| s.address < lo);
            for s in layout.symbols[i..].iter().take_while(|s| s.address < hi) {
                let sym = obj.add_symbol(object_symbol(
                    &s.name,
                    s.address - lo,
                    s.size,
                    s.function,
                    s.local,
                    s.weak,
                    write::SymbolSection::Section(id),
                ));
                if !s.local {
                    ids.insert(s.name.as_str(), sym);
                }
            }
            for (&pc, n) in anchors.range(lo..hi) {
                let sym = obj.add_symbol(object_symbol(
                    n,
                    pc - lo,
                    0,
                    false,
                    false,
                    false,
                    write::SymbolSection::Section(id),
                ));
                ids.insert(n, sym);
            }
        }
        for (id, pc, offset, r) in pending {
            let (name, addend) = &targets[&r.target];
            let mut name = layout.override_names.get(&pc).unwrap_or(name).as_str();
            let mut kind = r.kind;
            let mut addend = *addend + r.addend;
            let mut section = None;
            if clang && !layout.overrides.contains_key(&pc) {
                if let Some((ty, target)) = bindings.restore(r) {
                    kind = ty;
                    name = target;
                    addend = r.addend;
                } else if let Some((&start, &(end, target))) = local_sections.range(..=r.target).next_back()
                    && r.target < end
                    && name.starts_with("__dtk_nx_")
                {
                    section = Some(obj.section_symbol(target));
                    addend = (r.target - start) as i64 + r.addend;
                }
            }
            let symbol = section.unwrap_or_else(|| *ids.entry(name).or_insert_with(|| {
                obj.add_symbol(object_symbol(
                    name,
                    0,
                    0,
                    false,
                    false,
                    false,
                    write::SymbolSection::Undefined,
                ))
            }));
            obj.add_relocation(id, write::Relocation {
                offset,
                symbol,
                addend,
                flags: object::RelocationFlags::Elf { r_type: kind },
            })?;
        }
        let object = obj.write()?;
        if let Some(archive) = &mut archive {
            let header = ar::Header::new(owner.into_bytes(), object.len() as u64);
            archive.append(&header, object.as_slice())?;
        } else {
            let path = output.as_deref().context("Missing object output")?;
            if input.is_some() {
                source::append_input(&mut response, path)?;
            }
            fs::create_dir_all(path.parent().unwrap())?;
            fs::write(path, object).with_context(|| format!("Writing {}", path.display()))?;
        }
    }
    script.push_str(" /DISCARD/ : { *(.comment) *(.note*) }\n}\n");
    fs::create_dir_all(out)?;
    if let Some(module) = module {
        if input.is_some() {
            fs::write(out.join(format!("{module}.rsp")), response)?;
            return Ok(());
        }
        let ldscript = format!("{module}.ld");
        fs::write(out.join(&ldscript), script)?;
        let config = serde_json::json!({ "name": module, "ldscript": ldscript, "units": units });
        let file = if module == "main" {
            "config.json".to_owned()
        } else {
            format!("{module}.config.json")
        };
        fs::write(out.join(file), serde_json::to_vec_pretty(&config)?)?;
    } else if let Some(archive) = archive {
        fs::write(out.join("objects.a"), archive.into_inner()?.into_inner())?;
        fs::write(out.join("layout.ld"), script)?;
    }
    Ok(())
}

pub fn run(args: Args) -> Result<()> {
    let input = match &args.command {
        Command::Info(a) => &a.input,
        Command::Split(a) => &a.input,
        Command::Verify(a) => &a.input,
        Command::Pack(a) => &a.input,
    };
    let path = Path::new(input.as_str());
    let dir = path.parent().unwrap_or_else(|| Path::new("."));
    let config = if matches!(&args.command, Command::Split(_))
        && matches!(path.extension().and_then(|v| v.to_str()), Some("yml" | "yaml"))
    {
        Some(serde_yaml::from_slice::<ModuleConfig>(&fs::read(path)?)?)
    } else {
        None
    };
    let object = match (&args.command, &config) {
        (Command::Split(s), Some(c)) => s
            .object
            .as_ref()
            .map(|p| PathBuf::from(p.as_str()))
            .unwrap_or_else(|| dir.join(&c.object)),
        (Command::Split(s), None) => {
            ensure!(s.object.is_none(), "--object requires a project config");
            path.to_owned()
        }
        _ => path.to_owned(),
    };
    let object =
        native_path(object.to_str().context("Invalid object path")?).map_err(anyhow::Error::msg)?;
    let mut file = open_file(&object, false)?;
    let template = file.map()?;
    let nso = Nso::parse(template).with_context(|| format!("Reading {input}"))?;
    match &args.command {
        Command::Info(_) => {
            let mut out = std::io::stdout().lock();
            serde_json::to_writer_pretty(&mut out, &nso)?;
            writeln!(out)?;
        }
        Command::Split(a) => {
            let layout = if let Some(c) = config {
                ensure!(a.layout.is_none(), "--layout conflicts with project config");
                project_layout(&nso, dir, &c)?
            } else if let Some(path) = &a.layout {
                serde_json::from_slice(open_file(&path, false)?.map()?)?
            } else {
                Layout::default()
            };
            let out = Path::new(a.output.as_str());
            let (sources, bindings) = match (&a.sources, &a.elf) {
                (None, None) => (None, source::Bindings::default()),
                (None, Some(elf)) if a.module.is_some() => {
                    let native = Path::new(elf.as_str());
                    nso.verify(&fs::read(native)?)?;
                    (None, source::Bindings::read(native, &layout)?)
                }
                (Some(list), Some(elf)) if a.module.is_some() => {
                    let native = Path::new(elf.as_str());
                    nso.verify(&fs::read(native)?)?;
                    let (sources, bindings) = source::read(&layout, out, Path::new(list.as_str()), native)?;
                    (Some(sources), bindings)
                }
                _ => anyhow::bail!("Use --sources with --module and --elf"),
            };
            split(&nso, layout, out, a.module.as_deref(), sources, bindings)?;
        }
        Command::Pack(a) => {
            let data = nso.pack(open_file(&a.elf, false)?.map()?)?;
            fs::write(a.output.as_str(), data)?;
        }
        Command::Verify(a) => nso.verify(open_file(&a.elf, false)?.map()?)?,
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn split_symbol_visibility() {
        use object::{Object, ObjectSymbol};

        let mut obj =
            write::Object::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
        let text = obj.add_section(vec![], b".text".to_vec(), SectionKind::Text);
        obj.append_section_data(text, &[0; 16], 4);
        for (name, offset, local, weak) in [
            ("global", 0, false, false),
            ("weak", 4, false, true),
            ("local", 8, true, false),
            ("__dtk_nx_0000000c", 12, false, false),
        ] {
            obj.add_symbol(object_symbol(
                name,
                offset,
                4,
                true,
                local,
                weak,
                write::SymbolSection::Section(text),
            ));
        }

        let bytes = obj.write().unwrap();
        let file =
            object::read::elf::ElfFile64::<object::LittleEndian>::parse(bytes.as_slice()).unwrap();
        let scope = |name: &str| file.symbol_by_name(name).unwrap().scope();
        assert_eq!(scope("global"), SymbolScope::Dynamic);
        assert_eq!(scope("weak"), SymbolScope::Dynamic);
        assert!(file.symbol_by_name("weak").unwrap().is_weak());
        assert_eq!(scope("local"), SymbolScope::Compilation);
        assert_eq!(scope("__dtk_nx_0000000c"), SymbolScope::Linkage);
    }

    #[test]
    fn split_section_names_and_order() {
        let mut layout = Layout::default();
        layout.sections.insert("A.cpp".to_owned(), vec![
            (".text".to_owned(), 0, 4),
            (".data.rel.ro._ZTV1A".to_owned(), 16, 24),
            (".rodata.str1.1".to_owned(), 32, 36),
            (".rodata.str1.1".to_owned(), 40, 44),
        ]);
        let sections = InputSections::new(&layout);
        assert_eq!(sections.name("text", 0, 4), ".text.0000000000000000");
        assert_eq!(sections.name("data", 16, 24), ".data.rel.ro._ZTV1A");
        assert_ne!(sections.name("rodata", 32, 36), sections.name("rodata", 40, 44));
        assert_eq!(
            sections.selectors("data", 8, 32),
            "*(SORT_BY_NAME(.data.nx0000000000000000_*))\n  *(.data.rel.ro._ZTV1A) \
             *(SORT_BY_NAME(.data.nx0000000000000010_*))"
        );
    }

    #[test]
    fn clang_sections_share_aliases_and_keep_padding() {
        let symbol = |name: &str, address| Symbol {
            name: name.to_owned(),
            address,
            size: 12,
            function: true,
            local: false,
            weak: false,
        };
        let symbols = [symbol("get", 0), symbol("alias", 0), symbol("call", 16)];
        let parts = function_sections(&symbols, 0, 28);
        assert_eq!(parts.len(), 3);
        assert_eq!(parts[0], (0, 12, ".text.get".to_owned()));
        assert_eq!(parts[1].0, 12);
        assert_eq!(parts[1].1, 16);
        assert_eq!(parts[2], (16, 28, ".text.call".to_owned()));
    }

    #[test]
    fn loose_object_paths() {
        for (module, unit, suffix, expected) in [
            ("main", "Engine/__allocator.o", None, "obj/Engine/__allocator.o"),
            ("main", "Game/Area.cpp", None, "obj/Game/Area.o"),
            ("main", "Game/Area.o", Some(0x410), "obj/Game/Area_00000410.o"),
            ("sdk", "Lib/IO.o", None, "obj/sdk/Lib/IO.o"),
        ] {
            assert_eq!(object_path(module, unit, suffix).unwrap(), Path::new(expected));
        }
        for unit in ["../escape.o", "/abs.o", "bad//file.o", "bad\\file.o", "C:/file.o"] {
            assert!(object_path("main", unit, None).is_err());
        }
        assert!(object_path("../sdk", "IO.o", None).is_err());
    }
}
