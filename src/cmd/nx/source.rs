//! Map compiler ET_REL sections into the same address-ordered fragments as the NX split.
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fs,
    path::Path,
};

use anyhow::{Context, Result, bail, ensure};
use object::{
    Architecture, LittleEndian, Object, ObjectKind, ObjectSection, ObjectSymbol, RelocationFlags,
    RelocationTarget, SectionFlags, SymbolKind, elf::*, read::elf::ElfFile64,
};

use super::{Layout, valid_component};
use crate::analysis::aarch64::{Reloc, Relocations};

type Elf<'a> = ElfFile64<'a, LittleEndian>;

#[derive(Default)]
struct Addresses {
    names: HashMap<String, u64>,
    got: HashMap<u64, u64>,
    dynamic: BTreeMap<u64, u64>,
    bindings: Bindings,
}

impl Addresses {
    fn loader(elf: &Elf, layout: &Layout) -> Result<Self> {
        let mut result = Self::default();
        let mut dynamic = HashMap::new();
        let mut definitions = BTreeMap::new();
        for sym in elf.dynamic_symbols() {
            let name = sym.name()?.to_owned();
            if sym.is_definition() {
                definitions.entry(sym.address()).or_insert(sym.name()?);
                result.names.insert(name.clone(), sym.address());
            }
            dynamic.insert(sym.index(), name);
        }
        for sym in &layout.symbols {
            if !sym.local {
                definitions.entry(sym.address).or_insert(sym.name.as_str());
                result.names.insert(sym.name.clone(), sym.address);
            }
        }
        let mut slots = HashMap::new();
        let mut pending = Vec::new();
        for (pc, r) in elf.dynamic_relocations().context("Missing dynamic relocations")? {
            let RelocationFlags::Elf { r_type } = r.flags() else { continue };
            match r_type {
                R_AARCH64_RELATIVE => {
                    result.dynamic.insert(pc, r.addend() as u64);
                }
                R_AARCH64_JUMP_SLOT | R_AARCH64_GLOB_DAT | R_AARCH64_ABS64 => {
                    let RelocationTarget::Symbol(id) = r.target() else { continue };
                    let name = dynamic.get(&id).context("Missing dynamic symbol")?;
                    if r_type == R_AARCH64_JUMP_SLOT {
                        slots.insert(pc, name);
                    }
                    pending.push((pc, name, r.addend()));
                }
                _ => {}
            }
        }
        // Bind imports to the existing PLT stubs, not to a new synthetic PLT.
        if let Some(plt) = elf.section_by_name(".plt") {
            for (index, data) in plt.data()?.windows(16).step_by(4).enumerate() {
                let pc = plt.address() + index as u64 * 4;
                let word = |i: usize| u32::from_le_bytes(data[i..i + 4].try_into().unwrap());
                let (a, b) = (word(0), word(4));
                if a & 0x9f00001f != 0x90000010 || b & 0xffc003ff != 0xf9400211
                    || word(12) != 0xd61f0220
                {
                    continue;
                }
                let imm = ((a >> 29) & 3) | (((a >> 5) & 0x7ffff) << 2);
                let page = (pc & !4095).wrapping_add_signed(((imm as i32 as i64) << 43) >> 31);
                let slot = page + u64::from((b >> 10) & 4095) * 8;
                if let Some(name) = slots.get(&slot) {
                    result.bindings.plt.insert(pc, (*name).clone());
                    result.names.entry((*name).clone()).or_insert(pc);
                }
            }
        }
        for (pc, name, addend) in pending {
            if let Some(addr) = result.names.get(name) {
                result.dynamic.insert(pc, addr.wrapping_add_signed(addend));
            }
        }
        let got = elf.section_by_name(".got").map(|s| s.address()..s.address() + s.size());
        let tail = elf.section_by_name(".got.plt").zip(elf.section_by_name(".init_array"))
            .map(|(a, b)| a.address() + a.size()..b.address());
        for region in [got, tail].into_iter().flatten() {
            if region.start >= region.end { continue; }
            for (&pc, &addr) in result.dynamic.range(region) {
                let first = *result.got.entry(addr).or_insert(pc);
                if first != pc {
                    result.bindings.got_aliases.insert(pc, first);
                }
                if let Some(&name) = definitions.get(&addr) {
                    result.bindings.symbols.insert(pc, name.to_owned());
                }
            }
        }
        Ok(result)
    }
}

/// Reverse the loader's indirections only in compiler-facing objects. The
/// fixed-address link continues to use the original slots and PLT stubs.
#[derive(Default)]
pub(super) struct Bindings {
    symbols: BTreeMap<u64, String>,
    plt: BTreeMap<u64, String>,
    got_aliases: BTreeMap<u64, u64>,
}

impl Bindings {
    pub(super) fn read(path: &Path, layout: &Layout) -> Result<Self> {
        let bytes = fs::read(path)?;
        let elf = Elf::parse(&*bytes)?;
        Ok(Addresses::loader(&elf, layout)?.bindings)
    }

    // Folded definitions may have separate GOT entries. Only select the original
    // slot when the loader resolves it to the compiler's target.
    pub(super) fn select_got_slots(&self, source: &mut Relocations, native: &Relocations) {
        if self.got_aliases.is_empty() {
            return;
        }
        for (&pc, r) in source {
            if !matches!(r.kind, R_AARCH64_ADR_PREL_PG_HI21 | R_AARCH64_LDST64_ABS_LO12_NC) {
                continue;
            }
            let Some(original) = native.get(&pc) else { continue };
            if original.kind == r.kind && original.addend == 0 && r.addend == 0
                && self.got_aliases.get(&original.target) == Some(&r.target)
            {
                r.target = original.target;
            }
        }
    }

    pub(super) fn restore(&self, r: &Reloc) -> Option<(u32, &str)> {
        match r.kind {
            R_AARCH64_CALL26 | R_AARCH64_JUMP26 => {
                self.plt.get(&r.target).map(|name| (r.kind, name.as_str()))
            }
            R_AARCH64_ADR_PREL_PG_HI21 | R_AARCH64_LDST64_ABS_LO12_NC => {
                let name = self.symbols.get(&r.target)?;
                let kind = if r.kind == R_AARCH64_ADR_PREL_PG_HI21 {
                    R_AARCH64_ADR_GOT_PAGE
                } else {
                    R_AARCH64_LD64_GOT_LO12_NC
                };
                Some((kind, name))
            }
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Span {
    section: usize,
    offset: u64,
    size: u64,
    address: u64,
}

#[derive(Default)]
pub(super) struct Sources {
    pub spans: BTreeMap<u64, (String, Vec<u8>)>,
    pub relocs: Relocations,
}

fn translate(kind: u32) -> Result<(u32, u64)> {
    let mask = match kind {
        R_AARCH64_CALL26 | R_AARCH64_JUMP26 => 0x03ffffff,
        R_AARCH64_ADR_PREL_PG_HI21 => 0x60ffffe0,
        R_AARCH64_ADD_ABS_LO12_NC | R_AARCH64_LDST8_ABS_LO12_NC
        | R_AARCH64_LDST16_ABS_LO12_NC | R_AARCH64_LDST32_ABS_LO12_NC
        | R_AARCH64_LDST64_ABS_LO12_NC | R_AARCH64_LDST128_ABS_LO12_NC => 0x3ffc00,
        R_AARCH64_ADR_GOT_PAGE => return Ok((R_AARCH64_ADR_PREL_PG_HI21, 0x60ffffe0)),
        R_AARCH64_LD64_GOT_LO12_NC => return Ok((R_AARCH64_LDST64_ABS_LO12_NC, 0x3ffc00)),
        _ => bail!("Unsupported source relocation {kind}"),
    };
    Ok((kind, mask))
}

fn functions(elf: &Elf, unit: &str, addrs: &mut Addresses) -> Result<BTreeSet<Span>> {
    let mut aliases = BTreeMap::new();
    let file = unit.rsplit('/').next().unwrap();
    for sym in elf.symbols() {
        if sym.kind() != SymbolKind::Text || sym.size() == 0 { continue; }
        let Some(section) = sym.section_index() else { continue };
        let key = (section.0, sym.address(), sym.size());
        let name = sym.name()?;
        let scoped = format!("{file}::{name}");
        let target = if sym.is_local() { addrs.names.get(&scoped) } else { None }
            .or_else(|| addrs.names.get(name)).copied();
        aliases.entry(key).or_insert_with(Vec::new).push((name, target, sym.is_local()));
    }
    let mut spans = BTreeSet::new();
    for ((section, offset, size), symbols) in aliases {
        let mut targets = symbols.iter().filter_map(|(_, t, _)| *t);
        let address = targets.next().with_context(|| format!("Unmapped function {}", symbols[0].0))?;
        ensure!(targets.all(|t| t == address), "Conflicting function aliases at {address:#x}");
        for (name, _, local) in symbols {
            if !local { addrs.names.insert(name.to_owned(), address); }
        }
        spans.insert(Span { section, offset, size, address });
    }
    Ok(spans)
}

fn allocated<'a>(section: &impl ObjectSection<'a>) -> bool {
    matches!(section.flags(), SectionFlags::Elf { sh_flags } if sh_flags & u64::from(SHF_ALLOC) != 0)
}

impl Sources {
    fn insert(&mut self, unit: &str, start: u64, data: &[u8]) -> Result<()> {
        let end = start + data.len() as u64;
        let mut cursor = start;
        // Coalesced literals and folded functions have one physical definition.
        while cursor < end {
            if let Some((&lo, (owner, bytes))) = self.spans.range(..=cursor).next_back() {
                let hi = (lo + bytes.len() as u64).min(end);
                if hi > cursor {
                    ensure!(bytes[(cursor-lo) as usize..(hi-lo) as usize]
                        == data[(cursor-start) as usize..(hi-start) as usize],
                        "Conflicting source bytes at {cursor:#x} in {owner} and {unit}");
                    cursor = hi;
                    continue;
                }
            }
            let stop = self.spans.range(cursor..end).next().map_or(end, |(&a, _)| a);
            self.spans.insert(cursor, (unit.to_owned(), data[(cursor-start) as usize..(stop-start) as usize].to_vec()));
            cursor = stop;
        }
        Ok(())
    }

    fn add(&mut self, unit: &str, elf: &Elf, spans: &BTreeSet<Span>, addrs: &Addresses) -> Result<()> {
        for section in elf.sections() {
            if !allocated(&section) || section.size() == 0 { continue; }
            let name = section.name()?;
            if name == ".atexit" { continue; }
            // Clang can emit an allocated BTI/PAC property note even for data-only objects.
            // The note describes ELF feature flags and has no NSO address.
            if name == ".note.gnu.property" && section.kind() == object::SectionKind::Note {
                continue;
            }
            let index = section.index().0;
            let bytes = section.data()?;
            let mut cursor = 0;
            let mut previous = None;
            for span in spans.iter().filter(|p| p.section == index) {
                let Span { offset, address, size, .. } = *span;
                ensure!(offset >= cursor && offset + size <= section.size(), "Invalid range in {name}");
                if offset > cursor {
                    let gap = offset - cursor;
                    ensure!(previous == address.checked_sub(gap) && gap < section.align()
                        && gap % 4 == 0 && bytes.get(cursor as usize..offset as usize)
                            .is_some_and(|b| b.chunks_exact(4).all(|w| w == [31, 32, 3, 213])),
                        "Unplaced bytes in {name} at {cursor:#x}");
                    self.insert(unit, address-gap, &bytes[cursor as usize..offset as usize])?;
                }
                cursor = offset + size;
                previous = Some(address + size);
                if bytes.is_empty() {
                    self.insert(unit, address, &vec![0; size as usize])?;
                } else {
                    self.insert(unit, address, &bytes[offset as usize..cursor as usize])?;
                }
            }
            ensure!(cursor == section.size(), "Unplaced section {name} at {cursor:#x}");
            for (offset, rel) in section.relocations() {
                let RelocationFlags::Elf { r_type } = rel.flags() else { bail!("Expected ELF relocation") };
                let span = spans.iter().find(|p| p.section == index && (p.offset..p.offset+p.size).contains(&offset))
                    .context("Relocation outside placement")?;
                let pc = span.address + offset - span.offset;
                let width = if r_type == R_AARCH64_ABS64 { 8 } else { 4 };
                ensure!(offset + width <= span.offset + span.size, "Split cuts relocation at {pc:#x}");
                let RelocationTarget::Symbol(id) = rel.target() else { bail!("Missing relocation symbol") };
                let sym = elf.symbol_by_index(id)?;
                let value = sym.address().wrapping_add_signed(rel.addend());
                let local = sym.section_index().and_then(|idx| {
                    let target = spans.iter().find(|p| p.section == idx.0 && (p.offset..p.offset+p.size).contains(&value))
                        .or_else(|| spans.iter().rev().find(|p| p.section == idx.0 && p.offset+p.size == value));
                    target.map(|p| p.address + value - p.offset)
                });
                let symbol = sym.name()?;
                let mut target = local.or_else(|| addrs.names.get(symbol).map(|a| a.wrapping_add_signed(rel.addend())))
                    .with_context(|| format!("Unresolved symbol {symbol} at {pc:#x}"))?;
                if r_type == R_AARCH64_ABS64 {
                    ensure!(addrs.dynamic.get(&pc) == Some(&target), "Dynamic pointer mismatch at {pc:#x} ({symbol})");
                    continue;
                }
                if matches!(r_type, R_AARCH64_ADR_GOT_PAGE | R_AARCH64_LD64_GOT_LO12_NC) {
                    target = *addrs.got.get(&target).with_context(|| format!("Missing GOT slot for {symbol}"))?;
                }
                let (kind, mask) = translate(r_type)?;
                let r = Reloc { kind, mask, target, addend: 0 };
                if let Some(old) = self.relocs.insert(pc, r) {
                    ensure!(old == r, "Conflicting source relocations at {pc:#x}");
                }
            }
        }
        Ok(())
    }
}

// A unit can list the same pooled data next to multiple disjoint text runs.
// Preserve input order and consume that range only once in the compiler section.
fn distinct_ranges(
    ranges: &[(String, u64, u64)],
) -> impl Iterator<Item = &(String, u64, u64)> {
    let mut seen = BTreeSet::new();
    ranges.iter().filter(move |&range| seen.insert(range))
}

pub(super) fn read(
    layout: &Layout,
    directory: &Path,
    list: &Path,
    native: &Path,
) -> Result<(Sources, Bindings)> {
    let native_bytes = fs::read(native)?;
    let native_elf = Elf::parse(&*native_bytes)?;
    let mut addrs = Addresses::loader(&native_elf, layout)?;
    let mut objects = BTreeMap::new();
    let mut sources = Sources::default();
    let mut required = BTreeMap::new();
    for name in fs::read_to_string(list)?.lines() {
        ensure!(name.split('/').all(valid_component), "Unsafe source unit {name}");
        let path = directory.join("src").join(name).with_extension("o");
        let data = fs::read(&path).with_context(|| format!("Reading {}", path.display()))?;
        let elf = Elf::parse(&*data)?;
        ensure!(elf.architecture() == Architecture::Aarch64 && elf.kind() == ObjectKind::Relocatable,
            "Expected AArch64 ET_REL input for {name}");
        let mut spans = functions(&elf, name, &mut addrs).with_context(|| format!("Mapping {name}"))?;
        let mut offsets = HashMap::new();
        let sections = layout.sections.get(name).with_context(|| format!("Unknown source unit {name}"))?;
        for (section, lo, hi) in distinct_ranges(sections) {
            if section == ".text" {
                required.insert(*lo, (*hi, name.to_owned()));
                continue;
            }
            let sec = elf.section_by_name(section).with_context(|| format!("Missing {section} in {name}"))?;
            let offset = offsets.entry(sec.index().0).or_insert(0);
            spans.insert(Span { section: sec.index().0, offset: *offset, size: hi-lo, address: *lo });
            *offset += hi-lo;
        }
        ensure!(objects.insert(name.to_owned(), (data, spans)).is_none(), "Duplicate source {name}");
    }
    let mut functions = BTreeSet::new();
    for (name, (data, spans)) in objects {
        let elf = Elf::parse(&*data)?;
        for span in &spans {
            if elf.section_by_index(object::SectionIndex(span.section))?.kind() == object::SectionKind::Text {
                functions.insert((span.address, span.size));
            }
        }
        sources.add(&name, &elf, &spans, &addrs).with_context(|| format!("Processing {name}"))?;
    }
    for sym in &layout.symbols {
        if !sym.function || sym.size == 0 { continue; }
        if let Some((_, (end, owner))) = required.range(..=sym.address).next_back()
            && sym.address < *end
        {
            ensure!(functions.contains(&(sym.address, sym.size)),
                "{owner} does not supply {} at {:#x}", sym.name, sym.address);
        }
    }
    Ok((sources, addrs.bindings))
}

impl Sources {
    pub fn contains(&self, address: u64) -> bool {
        self.spans.range(..=address).next_back()
            .is_some_and(|(&start, (_, data))| address - start < data.len() as u64)
    }

    pub fn intersections(&self, lo: u64, hi: u64) -> impl Iterator<Item = (u64, u64)> + '_ {
        let first = self.spans.range(..=lo).next_back().map_or(lo, |(&a, _)| a);
        self.spans.range(first..hi).filter_map(move |(&a, (_, bytes))| {
            let end = hi.min(a + bytes.len() as u64);
            (end > lo).then_some((lo.max(a), end))
        })
    }
}

pub(super) fn append_input(response: &mut String, path: &Path) -> Result<()> {
    let name = path.to_str().context("Non-UTF8 link path")?;
    ensure!(!name.contains(['\n', '\r']), "Invalid link path");
    response.push('"');
    response.push_str(&name.replace('\\', "/").replace('"', "\\\""));
    response.push_str("\"\n");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn data_only_object_with_gnu_properties() {
        use object::{BinaryFormat, Endianness, SectionKind, write};

        let mut obj =
            write::Object::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
        let note = obj.add_section(vec![], b".note.gnu.property".to_vec(), SectionKind::Note);
        obj.section_mut(note).flags = SectionFlags::Elf { sh_flags: u64::from(SHF_ALLOC) };
        obj.append_section_data(note, &[0; 32], 8);
        let data = obj.add_section(vec![], b".rodata".to_vec(), SectionKind::ReadOnlyData);
        obj.append_section_data(data, b"data", 4);

        let bytes = obj.write().unwrap();
        let elf = Elf::parse(bytes.as_slice()).unwrap();
        let section = elf.section_by_name(".rodata").unwrap().index().0;
        let spans = BTreeSet::from([Span { section, offset: 0, address: 16, size: 4 }]);
        let addrs = Addresses::default();
        let mut sources = Sources::default();
        sources.add("values.cpp", &elf, &spans, &addrs).unwrap();
        assert_eq!(sources.spans.len(), 1);
        assert_eq!(sources.spans[&16].1.as_slice(), b"data");

        let err =
            Sources::default().add("values.cpp", &elf, &BTreeSet::new(), &addrs).unwrap_err();
        assert!(err.to_string().contains("Unplaced section .rodata"));
    }

    #[test]
    fn repeated_data_does_not_advance_the_section_offset() {
        let ranges = [
            (".text".to_string(), 4, 8),
            (".rodata.str1.1".to_string(), 28, 31),
            (".text".to_string(), 16, 20),
            (".rodata.str1.1".to_string(), 28, 31),
            (".rodata.str1.1".to_string(), 24, 28),
        ];
        let selected: Vec<_> = distinct_ranges(&ranges).collect();
        assert_eq!(selected, [&ranges[0], &ranges[1], &ranges[2], &ranges[4]]);
    }

    #[test]
    fn pooled_ranges_have_one_definition() {
        let mut source = Sources::default();
        source.insert("a.cpp", 4, b"cd").unwrap();
        source.insert("b.cpp", 2, b"abcdef").unwrap();
        assert_eq!(source.intersections(3, 9).collect::<Vec<_>>(), [(3, 4), (4, 6), (6, 8)]);
        assert!(source.insert("c.cpp", 5, b"x").is_err());
        assert!(!source.contains(8));
        assert!(source.contains(7));
    }

    #[test]
    fn restore_clang_bindings() {
        let mut bindings = Bindings::default();
        bindings.symbols.insert(0x204a0, "global".to_owned());
        bindings.plt.insert(0x10390, "use".to_owned());
        let mut r = Reloc {
            kind: R_AARCH64_ADR_PREL_PG_HI21,
            target: 0x204a0,
            addend: 0,
            mask: 0x60ffffe0,
        };
        assert_eq!(bindings.restore(&r), Some((R_AARCH64_ADR_GOT_PAGE, "global")));
        r.kind = R_AARCH64_LDST64_ABS_LO12_NC;
        assert_eq!(bindings.restore(&r), Some((R_AARCH64_LD64_GOT_LO12_NC, "global")));
        r.target += 8;
        assert!(bindings.restore(&r).is_none());
        r.kind = R_AARCH64_JUMP26;
        r.target = 0x10390;
        assert_eq!(bindings.restore(&r), Some((R_AARCH64_JUMP26, "use")));
    }

    #[test]
    fn retain_only_equivalent_got_slots() {
        let mut bindings = Bindings::default();
        bindings.got_aliases.insert(0x24100, 0x20080);
        let page = Reloc {
            kind: R_AARCH64_ADR_PREL_PG_HI21,
            target: 0x20080,
            mask: 0x60ffffe0,
            addend: 0,
        };
        let load = Reloc { kind: R_AARCH64_LDST64_ABS_LO12_NC, mask: 0x3ffc00, ..page };
        let mut source = Relocations::from([(0, page), (4, load), (8, load), (12, load)]);
        let native = Relocations::from([
            (0, Reloc { target: 0x24100, ..page }),
            (4, Reloc { target: 0x24100, ..load }),
            (8, Reloc { target: 0x24108, ..load }),
            (12, Reloc { target: 0x24100, ..page }),
        ]);
        bindings.select_got_slots(&mut source, &native);
        assert_eq!(source[&0], native[&0]);
        assert_eq!(source[&4], native[&4]);
        assert_eq!(source[&8], load);
        assert_eq!(source[&12], load);
    }

    #[test]
    fn got_relocations_target_original_slots() {
        assert_eq!(translate(R_AARCH64_ADR_GOT_PAGE).unwrap(), (R_AARCH64_ADR_PREL_PG_HI21, 0x60ffffe0));
        assert_eq!(translate(R_AARCH64_LD64_GOT_LO12_NC).unwrap(), (R_AARCH64_LDST64_ABS_LO12_NC, 0x3ffc00));
        assert!(translate(R_AARCH64_NONE).is_err());
    }
}
