//! GNU thin archives. Only the index, long names and member headers live in the archive.
use std::{
    io::{self, Write},
    path::{Path, PathBuf},
};

fn invalid(reason: &str) -> io::Error { io::Error::new(io::ErrorKind::InvalidInput, reason) }

pub(super) fn member_name(archive: &Path, input: &Path) -> io::Result<Vec<u8>> {
    let parent = archive.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let base = std::path::absolute(parent)?.canonicalize()?;
    let path = input.canonicalize()?;
    let mut name = PathBuf::new();
    let shared = base.components().zip(path.components()).take_while(|(a, b)| a == b).count();
    if shared == 0 {
        name = path;
    } else {
        for _ in base.components().skip(shared) {
            name.push("..");
        }
        name.extend(path.components().skip(shared));
    }
    let name = name.to_str().ok_or_else(|| invalid("Invalid UTF-8 in thin member path"))?;
    if name.contains(['\n', '\r']) {
        return Err(invalid("Line break in thin member path"));
    }
    Ok(name.replace(std::path::MAIN_SEPARATOR, "/").into_bytes())
}

pub(super) struct Member {
    pub name: Vec<u8>,
    pub size: u64,
    pub symbols: Vec<Vec<u8>>,
}

fn header(out: &mut impl Write, name: &str, size: u64) -> io::Result<()> {
    if size > 9_999_999_999 || name.len() > 16 {
        return Err(invalid("GNU archive header field overflow"));
    }
    writeln!(out, "{name:<16}{:<12}{:<6}{:<6}{:<8}{size:<10}\x60", 0, 0, 0, "644")
}

pub(super) fn write(out: &mut impl Write, members: &[Member]) -> io::Result<()> {
    let mut names = Vec::new();
    let mut offsets = Vec::new();
    let mut strings = Vec::new();
    for (index, member) in members.iter().enumerate() {
        offsets.push(names.len());
        names.extend_from_slice(&member.name);
        names.extend_from_slice(b"/\n");
        for symbol in &member.symbols {
            strings.push((index, symbol));
        }
    }
    if names.len() % 2 != 0 {
        names.push(b'\n');
    }
    // Index offsets are absolute and big-endian, regardless of the input ELF.
    let index_size = 4 + strings.iter().map(|(_, s)| 4 + s.len() + 1).sum::<usize>();
    let first = 8 + 60 + index_size.next_multiple_of(2) + 60 + names.len();
    let word = |n| u32::try_from(n).map(u32::to_be_bytes).map_err(|_| invalid("Archive index exceeds 32 bits"));
    out.write_all(b"!<thin>\n")?;
    header(out, "/", index_size as u64)?;
    out.write_all(&word(strings.len())?)?;
    for (index, _) in &strings {
        out.write_all(&word(first + 60 * index)?)?;
    }
    for (_, symbol) in strings {
        out.write_all(symbol)?;
        out.write_all(&[0])?;
    }
    if index_size % 2 != 0 {
        out.write_all(b"\n")?;
    }
    header(out, "//", names.len() as u64)?;
    out.write_all(&names)?;
    for (member, offset) in members.iter().zip(offsets) {
        header(out, &format!("/{offset}"), member.size)?;
    }
    out.flush()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn index_points_at_headers_without_payloads() {
        let mut out = Vec::new();
        let members = ["a/helper.o", "b/helper.o"].map(|name| Member {
            name: name.as_bytes().to_vec(),
            size: 98765,
            symbols: vec![b"entry".to_vec()],
        });
        write(&mut out, &members).unwrap();
        assert_eq!(&out[..8], b"!<thin>\n");
        let first = u32::from_be_bytes(out[72..76].try_into().unwrap()) as usize;
        let second = u32::from_be_bytes(out[76..80].try_into().unwrap()) as usize;
        assert_eq!(&out[first..first + 2], b"/0");
        assert_eq!(&out[second..second + 3], b"/12");
        assert_eq!(second, first + 60);
        assert_eq!(out.len(), second + 60);
    }
}
