use std::borrow::Cow;

use anyhow::{Context, Result, ensure};
use byteorder::{ByteOrder, LittleEndian};
use object::{Architecture, Object, ObjectSegment, SegmentFlags};
use serde::Serialize;
use sha2::{Digest, Sha256};

#[derive(Serialize)]
pub struct Segment<'a> {
    pub name: &'static str,
    pub address: u64,
    pub size: u64,
    pub bss: u64,
    pub flags: u32,
    pub sha256: String,
    #[serde(skip)]
    pub data: Cow<'a, [u8]>,
}

#[derive(Serialize)]
pub struct Nso<'a> {
    #[serde(skip)]
    original: &'a [u8],
    pub build_id: String,
    pub segments: Vec<Segment<'a>>,
}

impl<'a> Nso<'a> {
    pub fn bytes(&self, address: u64, size: u64) -> Option<&[u8]> {
        self.segments.iter().find_map(|s| {
            let i = usize::try_from(address.checked_sub(s.address)?).ok()?;
            s.data.get(i..i.checked_add(usize::try_from(size).ok()?)?)
        })
    }

    pub fn parse(file: &'a [u8]) -> Result<Self> {
        ensure!(file.len() >= 0x100 && &file[..4] == b"NSO0", "Invalid NSO0 header");
        let word = |offset| LittleEndian::read_u32(&file[offset..]);
        ensure!(word(4) == 0, "Unsupported NSO version {}", word(4));
        let flags = word(0xc);
        let mut segments = Vec::new();
        let mut ranges = Vec::new();
        let mut memory_end = 0;
        for (i, (name, perms)) in [("text", 5), ("rodata", 4), ("data", 6)].into_iter().enumerate()
        {
            let header = 0x10 + 0x10 * i;
            let start = word(header) as usize;
            let address = u64::from(word(header + 4));
            let size = word(header + 8) as usize;
            let bss = if i == 2 { u64::from(word(header + 12)) } else { 0 };
            let compressed = flags & (1 << i) != 0;
            let stored = if compressed { word(0x60 + 4 * i) as usize } else { size };
            let end = start.checked_add(stored).context("NSO file offset overflow")?;
            ensure!(
                stored == 0
                    || (start >= 0x100 && ranges.iter().all(|&(lo, hi)| end <= lo || start >= hi)),
                "Overlapping NSO {name} payload"
            );
            ensure!(address >= memory_end, "Overlapping NSO {name} memory range");
            let payload = file.get(start..end).with_context(|| format!("Truncated NSO {name}"))?;
            memory_end = address + size as u64 + bss;
            ranges.push((start, end));
            let data = if compressed {
                ensure!(size as u64 <= stored as u64 * 255 + 16, "Impossible LZ4 size for {name}");
                let bytes = lz4_flex::block::decompress(payload, size)
                    .with_context(|| format!("Invalid LZ4 {name} block"))?;
                ensure!(bytes.len() == size, "NSO {name} size mismatch");
                Cow::Owned(bytes)
            } else {
                Cow::Borrowed(payload)
            };
            let digest = Sha256::digest(&data);
            if flags & (8 << i) != 0 {
                ensure!(
                    file[0xa0 + i * 32..0xc0 + i * 32] == digest[..],
                    "NSO {name} hash mismatch"
                );
            }
            segments.push(Segment {
                name,
                address,
                size: size as u64,
                bss,
                flags: perms,
                sha256: hex::encode(digest),
                data,
            });
        }
        Ok(Self { original: file, build_id: hex::encode(&file[0x40..0x60]), segments })
    }

    fn load_data<'b>(&self, input: &'b [u8]) -> Result<Vec<&'b [u8]>> {
        let elf = object::read::elf::ElfFile64::<object::Endianness>::parse(input)?;
        ensure!(
            elf.architecture() == Architecture::Aarch64 && elf.is_little_endian(),
            "Expected a little-endian AArch64 ELF"
        );
        let mut loads = elf.segments();
        let mut payloads = Vec::new();
        for seg in &self.segments {
            let load = loads.next().context("Missing ELF load segment")?;
            ensure!(
                load.address() == seg.address
                    && load.size() == seg.size + seg.bss
                    && load.flags() == SegmentFlags::Elf { p_flags: seg.flags }
                    && load.file_range().1 == seg.size,
                "ELF {} load segment differs from NSO",
                seg.name
            );
            payloads.push(load.data()?);
        }
        ensure!(loads.next().is_none(), "Unexpected ELF load segment");
        Ok(payloads)
    }

    pub fn verify(&self, elf: &[u8]) -> Result<()> {
        for (seg, payload) in self.segments.iter().zip(self.load_data(elf)?) {
            ensure!(payload == &seg.data[..], "ELF {} bytes differ from NSO", seg.name);
        }
        Ok(())
    }

    pub fn pack(&self, elf: &[u8]) -> Result<Vec<u8>> { self.pack_segments(self.load_data(elf)?) }

    fn pack_segments(&self, loads: Vec<&[u8]>) -> Result<Vec<u8>> {
        let template = self.original;
        // An unchanged image retains the original compressor output, offsets and padding.
        if self.segments.iter().zip(&loads).all(|(seg, bytes)| &seg.data[..] == *bytes) {
            return Ok(template.to_vec());
        }
        let word = |offset| LittleEndian::read_u32(&template[offset..]) as usize;
        let mut output = template[..0x100].to_vec();
        let name_size = word(0x2c);
        if name_size != 0 {
            let start = word(0x1c);
            let end = start.checked_add(name_size).context("Module name overflow")?;
            output.extend_from_slice(template.get(start..end).context("Invalid NSO module name")?);
            LittleEndian::write_u32(&mut output[0x1c..], 0x100);
        }
        for (i, payload) in loads.into_iter().enumerate() {
            let header = 0x10 + i * 16;
            let compressed = word(0xc) & (1 << i) != 0;
            let stored = if compressed && payload == &self.segments[i].data[..] {
                let offset = word(header);
                let len = word(0x60 + i * 4);
                Cow::Borrowed(&template[offset..offset + len])
            } else if compressed {
                Cow::Owned(lz4_flex::block::compress(payload))
            } else {
                Cow::Borrowed(payload)
            };
            let offset = u32::try_from(output.len())?;
            LittleEndian::write_u32(&mut output[header..], offset);
            LittleEndian::write_u32(&mut output[0x60 + i * 4..], u32::try_from(stored.len())?);
            output[0xa0 + i * 32..0xc0 + i * 32].copy_from_slice(&Sha256::digest(payload));
            output.extend_from_slice(&stored);
        }
        Ok(output)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn module(flags: u32) -> Vec<u8> {
        let mut file = vec![0; 0x100];
        file[..4].copy_from_slice(b"NSO0");
        LittleEndian::write_u32(&mut file[12..], flags);
        for i in 0..3 {
            let bytes = [b'a' + i as u8; 32];
            let payload = if flags & (1 << i) == 0 {
                bytes.to_vec()
            } else {
                lz4_flex::block::compress(&bytes)
            };
            let offset = file.len() as u32;
            let base = 0x10 + i * 16;
            LittleEndian::write_u32(&mut file[base..], offset);
            LittleEndian::write_u32(&mut file[base + 4..], i as u32 * 4096);
            LittleEndian::write_u32(&mut file[base + 8..], bytes.len() as u32);
            LittleEndian::write_u32(&mut file[0x60 + i * 4..], payload.len() as u32);
            file[0xa0 + i * 32..0xc0 + i * 32].copy_from_slice(&Sha256::digest(bytes));
            file.extend(payload);
        }
        LittleEndian::write_u32(&mut file[0x3c..], 4096);
        file
    }

    #[test]
    fn mixed_compression_and_hash_flags() {
        for flags in [0, 0x15, 0x2a, 0x3f] {
            let bytes = module(flags);
            let nso = Nso::parse(&bytes).unwrap();
            assert_eq!(nso.segments[1].data[..], [b'b'; 32]);
            assert_eq!(nso.segments[2].bss, 4096);
        }
    }

    #[test]
    fn pack_preserves_unmodified_payloads_and_round_trips_edits() {
        for flags in [0, 0x15, 0x2a, 0x3f] {
            let original = module(flags);
            let nso = Nso::parse(&original).unwrap();
            let loads: Vec<_> = nso.segments.iter().map(|s| &s.data[..]).collect();
            assert_eq!(nso.pack_segments(loads.clone()).unwrap(), original);
            let mut edited = loads;
            edited[1] = &[42; 32];
            let packed = nso.pack_segments(edited.clone()).unwrap();
            let result = Nso::parse(&packed).unwrap();
            for (segment, expected) in result.segments.iter().zip(edited) {
                assert_eq!(&segment.data[..], expected);
            }
            assert_eq!(result.segments[2].bss, 4096);
        }
    }

    #[test]
    fn rejects_bad_ranges_and_hashes() {
        let mut bytes = module(0x38);
        assert!(Nso::parse(&bytes[..0xff]).is_err());
        bytes[0xa0] ^= 1;
        assert!(Nso::parse(&bytes).is_err());
        bytes[0xa0] ^= 1;
        LittleEndian::write_u32(&mut bytes[0x20..], 0x100);
        assert!(Nso::parse(&bytes).is_err());
        LittleEndian::write_u32(&mut bytes[0x20..], u32::MAX);
        assert!(Nso::parse(&bytes).is_err());
    }
}
