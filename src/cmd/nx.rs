use std::{collections::BTreeSet, fs, io::Write, path::Path};

use anyhow::{Context, Result, ensure};
use argp::FromArgs;
use object::{
    Architecture, BinaryFormat, Endianness, SectionKind, SymbolFlags, SymbolKind, SymbolScope,
    write,
};
use serde::Deserialize;
use typed_path::Utf8NativePathBuf;

use crate::{
    util::{nso::Nso, path::native_path},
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
/// Split an NSO into AArch64 ELF objects in an archive and a fixed-layout LLD script.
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

fn split(nso: &Nso, mut layout: Layout, out: &Path) -> Result<()> {
    layout.symbols.sort_by_key(|s| s.address);
    let mut syms = layout.symbols.iter().peekable();
    let mut boundaries = layout.boundaries.iter().copied().peekable();
    let mut script = String::from(
        "OUTPUT_ARCH(aarch64)\nPHDRS { text PT_LOAD FLAGS(5); rodata PT_LOAD FLAGS(4); data PT_LOAD FLAGS(6); }\nSECTIONS {\n",
    );
    let mut archive = ar::Builder::new(std::io::Cursor::new(Vec::new()))?;
    let data = &nso.segments[2];
    let regions = nso
        .segments
        .iter()
        .map(|s| (s.name, s.address, s.size, s.data.as_ref()))
        .chain(std::iter::once(("bss", data.address + data.size, data.bss, &[][..])));
    for (name, start, size, bytes) in regions {
        let end = start + size;
        let kind = match name {
            "text" => SectionKind::Text,
            "rodata" => SectionKind::ReadOnlyData,
            "bss" => SectionKind::UninitializedData,
            _ => SectionKind::Data,
        };
        let mut pos = start;
        while pos < end {
            if boundaries.peek() == Some(&pos) {
                boundaries.next();
            }
            let next = boundaries.peek().copied().unwrap_or(end).min(end);
            ensure!(next > pos, "Split boundary outside NSO segments");
            let mut obj =
                write::Object::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
            let id =
                obj.add_section(Vec::new(), format!(".nx.{name}.{pos:016x}").into_bytes(), kind);
            if kind == SectionKind::UninitializedData {
                obj.append_section_bss(id, next - pos, 1);
            } else {
                obj.append_section_data(
                    id,
                    &bytes[(pos - start) as usize..(next - start) as usize],
                    1,
                );
            }
            while let Some(s) = syms.next_if(|s| s.address < next) {
                ensure!(
                    s.address >= pos && !s.name.is_empty() && !s.name.contains('\0'),
                    "Invalid symbol {}",
                    s.name
                );
                obj.add_symbol(write::Symbol {
                    name: s.name.as_bytes().to_vec(),
                    value: s.address - pos,
                    size: s.size,
                    kind: if s.function { SymbolKind::Text } else { SymbolKind::Data },
                    scope: if s.local { SymbolScope::Compilation } else { SymbolScope::Linkage },
                    weak: s.weak,
                    section: write::SymbolSection::Section(id),
                    flags: SymbolFlags::None,
                });
            }
            let object = obj.write()?;
            let header = ar::Header::new(format!("{pos:x}.o").into_bytes(), object.len() as u64);
            archive.append(&header, object.as_slice())?;
            pos = next;
        }
        // A segment end can be an explicit boundary, including when the next segment is unaligned.
        if boundaries.peek() == Some(&end) {
            boundaries.next();
        }
        let phdr = if name == "bss" { "data" } else { name };
        let noload = if name == "bss" { " (NOLOAD)" } else { "" };
        script.push_str(&format!(" .{name} {start:#x}{noload} : {{ *(SORT_BY_NAME(.nx.{name}.*)) }} :{phdr}\n ASSERT(SIZEOF(.{name}) == {size:#x}, \"{name} size changed\")\n"));
    }
    ensure!(
        syms.next().is_none() && boundaries.next().is_none(),
        "Layout extends outside NSO segments"
    );
    script.push_str(" /DISCARD/ : { *(.comment) *(.note*) }\n}\n");
    fs::create_dir_all(out)?;
    fs::write(out.join("objects.a"), archive.into_inner()?.into_inner())?;
    fs::write(out.join("layout.ld"), script)?;
    Ok(())
}

pub fn run(args: Args) -> Result<()> {
    let input = match &args.command {
        Command::Info(a) => &a.input,
        Command::Split(a) => &a.input,
        Command::Verify(a) => &a.input,
        Command::Pack(a) => &a.input,
    };
    let mut file = open_file(input, false)?;
    let template = file.map()?;
    let nso = Nso::parse(template).with_context(|| format!("Reading {input}"))?;
    match args.command {
        Command::Info(_) => {
            let mut out = std::io::stdout().lock();
            serde_json::to_writer_pretty(&mut out, &nso)?;
            writeln!(out)?;
        }
        Command::Split(a) => {
            let layout = if let Some(path) = a.layout {
                serde_json::from_slice(open_file(&path, false)?.map()?)?
            } else {
                Layout::default()
            };
            split(&nso, layout, Path::new(a.output.as_str()))?;
        }
        Command::Pack(a) => {
            let data = nso.pack(open_file(&a.elf, false)?.map()?)?;
            fs::write(a.output.as_str(), data)?;
        }
        Command::Verify(a) => nso.verify(open_file(&a.elf, false)?.map()?)?,
    }
    Ok(())
}
