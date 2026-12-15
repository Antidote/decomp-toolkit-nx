//! Reconstruct AArch64 ELF relocations before partitioning a linked NSO.
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use anyhow::{Context, Result, ensure};
use object::elf::*;

use crate::util::nso::Nso;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reloc {
    pub target: u64,
    pub kind: u32,
    pub mask: u64,
    pub addend: i64,
}

pub type Relocations = BTreeMap<u64, Reloc>;

fn signed(value: u32, bits: u32) -> i64 { i64::from((value << (32 - bits)) as i32 >> (32 - bits)) }

fn offset(address: u64, displacement: i64) -> u64 { address.wrapping_add_signed(displacement) }

fn direct(pc: u64, w: u32) -> Option<Reloc> {
    let (base, disp, kind, mask) = if w & 0x7c000000 == 0x14000000 {
        let kind = if w >> 31 == 0 { R_AARCH64_JUMP26 } else { R_AARCH64_CALL26 };
        (pc, signed(w & 0x3ffffff, 26) * 4, kind, 0x03ffffff)
    } else if w & 0xff000010 == 0x54000000 || w & 0x7e000000 == 0x34000000 {
        (pc, signed(w >> 5 & 0x7ffff, 19) * 4, R_AARCH64_CONDBR19, 0xffffe0)
    } else if w & 0x7e000000 == 0x36000000 {
        (pc, signed(w >> 5 & 0x3fff, 14) * 4, R_AARCH64_TSTBR14, 0x7ffe0)
    } else if w & 0x3b000000 == 0x18000000 {
        (pc, signed(w >> 5 & 0x7ffff, 19) * 4, R_AARCH64_LD_PREL_LO19, 0xffffe0)
    } else if w & 0x1f000000 == 0x10000000 {
        let imm = signed((w >> 5 & 0x7ffff) << 2 | (w >> 29 & 3), 21);
        if w >> 31 == 0 {
            (pc, imm, R_AARCH64_ADR_PREL_LO21, 0x60ffffe0)
        } else {
            (pc & !4095, imm * 4096, R_AARCH64_ADR_PREL_PG_HI21, 0x60ffffe0)
        }
    } else {
        return None;
    };
    Some(Reloc { target: offset(base, disp), kind, mask, addend: 0 })
}

fn low(w: u32) -> Option<(u32, u64)> {
    let imm = u64::from((w >> 10) & 4095);
    if w & 0x7fc00000 == 0x11000000 {
        return Some((R_AARCH64_ADD_ABS_LO12_NC, imm));
    }
    if w & 0x3b000000 != 0x39000000 {
        return None;
    }
    let scale = if w & 0x04800000 == 0x04800000 { 4 } else { w >> 30 };
    let kind = [
        R_AARCH64_LDST8_ABS_LO12_NC,
        R_AARCH64_LDST16_ABS_LO12_NC,
        R_AARCH64_LDST32_ABS_LO12_NC,
        R_AARCH64_LDST64_ABS_LO12_NC,
        R_AARCH64_LDST128_ABS_LO12_NC,
    ][scale as usize];
    let off = imm << scale;
    (off < 4096).then_some((kind, off))
}

// Each register holds its unique reaching ADRP instruction. At a CFG join a
// disagreement discards the definition. Calls follow the AAPCS64 clobber set.
type Registers = [Option<u64>; 31];

fn transfer(regs: &mut Registers, pc: u64, w: u32) {
    let rd = (w & 31) as usize;
    let rn = ((w >> 5) & 31) as usize;
    let set = |r: &mut Registers, i: usize, v| {
        if i < 31 {
            r[i] = v;
        }
    };
    if w & 0x9f000000 == 0x90000000 {
        set(regs, rd, Some(pc));
    } else if w & 0xffe0ffe0 == 0xaa0003e0 {
        // MOV Xd, Xm
        let v = regs.get(((w >> 16) & 31) as usize).copied().flatten();
        set(regs, rd, v);
    } else if w & 0xfc000000 == 0x94000000 || w & 0xfffffc1f == 0xd63f0000 {
        regs[..19].fill(None);
        regs[30] = None;
    } else if w & 0x3b000000 == 0x39000000 {
        if w & (1 << 26) == 0 && (w >> 22) & 3 != 0 {
            set(regs, rd, None);
        }
    } else if w & 0x3b000000 == 0x38000000 && w & 0x00200c00 != 0x00200000 {
        // Unscaled, pre/post-indexed and register-offset transfers.
        if w & (1 << 26) == 0 && (w >> 22) & 3 != 0 {
            set(regs, rd, None);
        }
        if w & 0x00200400 == 0x400 {
            set(regs, rn, None);
        }
    } else if matches!(w & 0xfffffc00, 0x1e260000 | 0x9e660000) {
        set(regs, rd, None); // FMOV Wd, Sn or Xd, Dn
    } else if w & 0xfff00000 == 0xd5300000 {
        set(regs, rd, None); // MRS
    } else if w & 0x3a000000 == 0x28000000 {
        // Load/store pair, including writeback
        if w & 0x04400000 == 0x00400000 {
            set(regs, rd, None);
            set(regs, ((w >> 10) & 31) as usize, None);
        }
        if w & (1 << 23) != 0 {
            set(regs, rn, None);
        }
    } else if w & 0x1c000000 == 0x10000000
        || w & 0x0e000000 == 0x0a000000
        || w & 0x1f000000 == 0x1b000000
        || w & 0x3b000000 == 0x18000000
    {
        set(regs, rd, None);
    } else if w == 0xd503201f
        || matches!(w & 0xfffffc00, 0x1e270000 | 0x9e670000) // FMOV Sd, Wn or Dd, Xn
        || w & 0x9f000400 == 0x0e000400 // Advanced SIMD three-register operations
        || w & 0x5f200c00 == 0x1e200800 // Scalar floating-point binary arithmetic
        || matches!(
            direct(pc, w).map(|r| r.kind),
            Some(R_AARCH64_JUMP26 | R_AARCH64_CONDBR19 | R_AARCH64_TSTBR14)
        )
    {
        // No GPR write.
    } else {
        regs.fill(None);
    }
}

fn analyze_code(start: u64, bytes: &[u8], relocs: &mut Relocations, boundaries: &BTreeSet<u64>) {
    let end = start + bytes.len() as u64;
    let mut blocks = BTreeSet::from([start, end]);
    for (i, chunk) in bytes.chunks_exact(4).enumerate() {
        let pc = start + i as u64 * 4;
        let w = u32::from_le_bytes(chunk.try_into().unwrap());
        if let Some(r) = direct(pc, w) {
            let branch =
                matches!(r.kind, R_AARCH64_CONDBR19 | R_AARCH64_TSTBR14 | R_AARCH64_JUMP26);
            if branch {
                if (start..end).contains(&r.target) {
                    blocks.insert(r.target);
                }
                blocks.insert(pc + 4);
            }
            // Intra-function control flow uses assembler-local labels.
            let crosses_split = branch
                && pc != r.target
                && boundaries.range((pc.min(r.target) + 1)..=pc.max(r.target)).next().is_some();
            if !branch || crosses_split || !(start..end).contains(&r.target) {
                relocs.insert(pc, r);
            }
        }
        if w & 0xfe000000 == 0xd6000000 {
            blocks.insert(pc + 4);
        }
    }
    let blocks: Vec<_> = blocks.into_iter().collect();
    let mut states = vec![None; blocks.len()];
    states[0] = Some([None; 31]);
    let mut queue = VecDeque::from([0]);
    let mut lows = BTreeMap::new();
    // Indirect branches and landing pads can introduce entries with no direct
    // predecessor. Analyze each disconnected component with unknown registers.
    let mut next_root = 0;
    loop {
        let idx = if let Some(idx) = queue.pop_front() {
            idx
        } else {
            while next_root + 1 < blocks.len() && states[next_root].is_some() {
                next_root += 1;
            }
            if next_root + 1 >= blocks.len() {
                break;
            }
            states[next_root] = Some([None; 31]);
            next_root
        };
        let mut regs = states[idx].unwrap();
        let mut edges = [None, Some(idx + 1)];
        for pc in (blocks[idx]..blocks[idx + 1]).step_by(4) {
            let i = (pc - start) as usize;
            let w = u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap());
            if let Some((kind, off)) = low(w) {
                lows.remove(&pc);
                if let Some(&Some(producer)) = regs.get(((w >> 5) & 31) as usize) {
                    let page = relocs[&producer].target;
                    lows.insert(
                        pc,
                        (producer, Reloc { target: page + off, kind, addend: 0, mask: 0x3ffc00 }),
                    );
                }
            }
            transfer(&mut regs, pc, w);
            if pc + 4 == blocks[idx + 1] {
                if let Some(r) = direct(pc, w) {
                    if matches!(r.kind, R_AARCH64_CONDBR19 | R_AARCH64_TSTBR14 | R_AARCH64_JUMP26) {
                        edges[0] = blocks.binary_search(&r.target).ok();
                    }
                    if r.kind == R_AARCH64_JUMP26 {
                        edges[1] = None;
                    }
                }
                if w & 0xfe000000 == 0xd6000000 && w & 0xfffffc1f != 0xd63f0000 {
                    edges[1] = None;
                }
            }
        }
        for next in edges.into_iter().flatten().filter(|&i| i + 1 < blocks.len()) {
            let changed = if let Some(old) = &mut states[next] {
                let mut changed = false;
                for (a, b) in old.iter_mut().zip(regs) {
                    if a.is_some() && *a != b {
                        *a = None;
                        changed = true;
                    }
                }
                changed
            } else {
                states[next] = Some(regs);
                true
            };
            if changed {
                queue.push_back(next);
            }
        }
    }
    let mut paired = BTreeSet::new();
    for (pc, (producer, rel)) in lows {
        if paired.insert(producer) {
            relocs.get_mut(&producer).unwrap().target = rel.target;
        }
        relocs.insert(pc, rel);
    }
}

// A split immediate alone is just an integer. Require a full-width high/low
// pair, a known symbol and a following address use before treating it as a pointer.
fn recover_movw(start: u64, bytes: &[u8], symbols: &BTreeSet<u64>, relocs: &mut Relocations) {
    for (i, window) in bytes.windows(12).step_by(4).enumerate() {
        let hi = u32::from_le_bytes(window[..4].try_into().unwrap());
        if hi & 0xffe00000 != 0xd2a00000 {
            continue;
        }
        let lo = u32::from_le_bytes(window[4..8].try_into().unwrap());
        let usage = u32::from_le_bytes(window[8..].try_into().unwrap());
        let reg = hi & 31;
        if reg == 31 || lo & 0xffe0001f != (0xf2800000 | reg) || (usage >> 5) & 31 != reg
            || (usage & 0x3b000000 != 0x39000000 && usage & 0xffdffc1f != 0xd61f0000)
        {
            continue;
        }
        let target = u64::from(((hi >> 5 & 65535) << 16) | (lo >> 5 & 65535));
        if target != 0 && symbols.contains(&target) {
            let pc = start + i as u64 * 4;
            for (addr, kind) in [(pc, R_AARCH64_MOVW_UABS_G1), (pc + 4, R_AARCH64_MOVW_UABS_G0_NC)] {
                relocs.insert(addr, Reloc { target, kind, mask: 0x1fffe0, addend: 0 });
            }
        }
    }
}

// LDRSW Xt,[Xtable,Windex,UXTW #2]; ADD Xt,Xtable,Xt; BR Xt.
// Entries are signed displacements from Xtable. Require the address-producing
// instruction and both register uses; a run of small integers is insufficient.
fn recover_jump_tables(nso: &Nso, start: u64, bytes: &[u8], relocs: &mut Relocations) {
    let end = start + bytes.len() as u64;
    let ro = &nso.segments[1];
    for (i, chunk) in bytes.chunks_exact(4).enumerate() {
        let br = u32::from_le_bytes(chunk.try_into().unwrap());
        if i < 3 || br & 0xfffffc1f != 0xd61f0000 {
            continue;
        }
        let pc = start + i as u64 * 4;
        let ins = |back: usize| {
            u32::from_le_bytes(bytes[(i - back) * 4..(i - back + 1) * 4].try_into().unwrap())
        };
        let add = ins(1);
        let ldr = ins(2);
        let base = (ldr >> 5) & 31;
        let dest = (br >> 5) & 31;
        if !matches!(ldr & 0xffe0dc00, 0xb8a05800 | 0xf8605800)
            || add & 0xffe0fc00 != 0x8b000000
            || add & 31 != dest
            || (add >> 5) & 31 != base
            || (add >> 16) & 31 != ldr & 31
            || ins(3) & 31 != base
        {
            continue;
        }
        let Some(r) = relocs.get(&(pc - 12)) else { continue };
        if !matches!(r.kind, R_AARCH64_ADR_PREL_LO21 | R_AARCH64_ADD_ABS_LO12_NC) {
            continue;
        }
        let table = r.target;
        let wide = ldr >> 30 == 3;
        let width = if wide { 8 } else { 4 };
        if table % width != 0 || !(ro.address..ro.address + ro.size).contains(&table) {
            continue;
        }
        for at in (table..ro.address + ro.size).step_by(width as usize) {
            let Some(data) = nso.bytes(at, width) else { break };
            let displacement = if wide {
                i64::from_le_bytes(data.try_into().unwrap())
            } else {
                i64::from(i32::from_le_bytes(data.try_into().unwrap()))
            };
            let target = offset(table, displacement);
            if !(start..end).contains(&target) || target % 4 != 0 || relocs.contains_key(&at) {
                break;
            }
            relocs.insert(at, Reloc {
                target,
                kind: if wide { R_AARCH64_PREL64 } else { R_AARCH64_PREL32 },
                addend: (at - table) as i64,
                mask: if wide { u64::MAX } else { u32::MAX.into() },
            });
        }
    }
}

pub fn recover(
    nso: &Nso,
    functions: &BTreeMap<u64, u64>,
    boundaries: &BTreeSet<u64>,
    symbols: &BTreeSet<u64>,
) -> Result<Relocations> {
    let mut relocs = Relocations::new();
    let mut functions = functions.clone();
    recover_dynamic(nso, &mut relocs, &mut functions)?;
    let text = &nso.segments[0];
    for (&start, &size) in &functions {
        if size < 4 {
            continue;
        }
        ensure!(start % 4 == 0, "Unaligned function at {start:#x}");
        let bytes = nso
            .bytes(start, size & !3)
            .with_context(|| format!("Invalid function at {start:#x}"))?;
        ensure!(
            start >= text.address && start + size <= text.address + text.size,
            "Function outside text"
        );
        analyze_code(start, bytes, &mut relocs, boundaries);
        recover_movw(start, bytes, symbols, &mut relocs);
        recover_jump_tables(nso, start, bytes, &mut relocs);
    }

    relocs.retain(|_, r| {
        nso.segments.iter().any(|s| (s.address..s.address + s.size + s.bss).contains(&r.target))
    });
    Ok(relocs)
}

fn recover_dynamic(
    nso: &Nso,
    relocs: &mut Relocations,
    functions: &mut BTreeMap<u64, u64>,
) -> Result<()> {
    let word = |pc| -> Option<i32> { Some(i32::from_le_bytes(nso.bytes(pc, 4)?.try_into().ok()?)) };
    let quad = |pc| -> Option<u64> { Some(u64::from_le_bytes(nso.bytes(pc, 8)?.try_into().ok()?)) };
    let base = nso.segments[0].address;
    let Some(header) = word(base + 4).map(|v| offset(base, i64::from(v))) else { return Ok(()) };
    if nso.bytes(header, 4) != Some(b"MOD0") {
        return Ok(());
    }
    let dynamic = offset(header, i64::from(word(header + 4).context("Truncated MOD0 header")?));
    let relative = |pc: u64, base: u64, target: u64| {
        (pc, Reloc {
            target,
            kind: R_AARCH64_PREL32,
            mask: u32::MAX.into(),
            addend: pc as i64 - base as i64,
        })
    };
    for (pc, origin) in [
        (base + 4, base),
        (header + 4, header),
        (header + 8, header),
        (header + 12, header),
        (header + 16, header),
        (header + 20, header),
        (header + 24, header),
    ] {
        if let Some(delta) = word(pc)
            && delta != 0
        {
            let (pc, r) = relative(pc, origin, offset(origin, i64::from(delta)));
            relocs.insert(pc, r);
        }
    }
    let unwind =
        offset(header, i64::from(word(header + 16).context("Missing MOD0 unwind offset")?));
    // Version 1, pcrel sdata4, udata4 count, datarel sdata4 search table.
    if nso.bytes(unwind, 4) == Some(&[1, 0x1b, 3, 0x3b]) {
        let ptr = unwind + 4;
        let frame = offset(ptr, i64::from(word(ptr).context("Missing .eh_frame pointer")?));
        let (pc, r) = relative(ptr, ptr, frame);
        relocs.insert(pc, r);
        let count = u64::from(word(unwind + 8).context("Missing FDE count")? as u32);
        ensure!(nso.bytes(unwind + 12, count * 8).is_some(), "Truncated FDE index");
        for i in 0..count {
            let row = unwind + 12 + i * 8;
            let start = offset(unwind, i64::from(word(row).unwrap()));
            let fde = offset(unwind, i64::from(word(row + 4).unwrap()));
            for (pc, addr) in [(row, start), (row + 4, fde)] {
                let (pc, r) = relative(pc, unwind, addr);
                relocs.insert(pc, r);
            }
            // Cross-check FDE encoding against its indexed start before
            // interpreting an initial_location as DW_EH_PE_pcrel | sdata4.
            ensure!(nso.bytes(fde, 16).is_some(), "Invalid FDE address");
            let init = fde + 8;
            if word(init).is_some_and(|v| offset(init, i64::from(v)) == start)
                && let Some(size) = word(init + 4)
                && size > 0
                && nso.bytes(start, size as u64).is_some()
                && (nso.segments[0].address..nso.segments[0].address + nso.segments[0].size)
                    .contains(&start)
            {
                let (pc, r) = relative(init, init, start);
                relocs.insert(pc, r);
                functions.entry(start).or_insert(size as u64);
            }
        }
    }
    let mut tags = BTreeMap::new();
    let mut abs = |pc, target| {
        relocs.insert(pc, Reloc { target, kind: R_AARCH64_ABS64, addend: 0, mask: u64::MAX });
    };
    const RELRSZ: u32 = 35;
    const RELR: u32 = 36;
    const RELRENT: u32 = 37;
    for i in 0.. {
        let pc = dynamic + 16 * i;
        let tag = quad(pc).context("Unterminated dynamic table")?;
        let v = quad(pc + 8).context("Truncated dynamic entry")?;
        if tag == 0 {
            break;
        }
        if matches!(
            tag as u32,
            RELR | DT_PREINIT_ARRAY | DT_PLTGOT
                | DT_HASH
                | DT_GNU_HASH
                | DT_STRTAB
                | DT_SYMTAB
                | DT_RELA
                | DT_JMPREL
                | DT_INIT
                | DT_FINI
                | DT_INIT_ARRAY
                | DT_FINI_ARRAY
        ) {
            abs(pc + 8, v);
        }
        tags.insert(tag as u32, v);
    }
    // Packed relative relocations contain both direct addresses and bitmaps.
    // Only the direct records and referenced in-place addends are addresses.
    if let Some(&start) = tags.get(&RELR) {
        let size = *tags.get(&RELRSZ).context("Missing DT_RELRSZ")?;
        ensure!(tags.get(&RELRENT) == Some(&8) && size % 8 == 0
            && nso.bytes(start, size).is_some(), "Invalid RELR table");
        let mut next = None;
        for i in (0..size).step_by(8) {
            let pc = start + i;
            let entry = quad(pc).unwrap();
            let (base, bits, span) = if entry & 1 == 0 {
                abs(pc, entry);
                (entry, 1, 8)
            } else {
                (next.context("RELR bitmap without base")?, entry >> 1, 504)
            };
            next = Some(base.checked_add(span).context("RELR address overflow")?);
            for bit in 0..63 {
                if bits & (1 << bit) != 0 {
                    let place = base + bit * 8;
                    if let Some(value) = quad(place) {
                        abs(place, value);
                    }
                }
            }
        }
    }
    let count = if let Some(&hash) = tags.get(&DT_HASH) {
        Some(u64::from(word(hash + 4).context("Truncated DT_HASH")? as u32))
    } else if let Some(&hash) = tags.get(&DT_GNU_HASH) {
        // Find the final nonempty bucket and follow its terminated chain.
        ensure!(nso.bytes(hash, 16).is_some(), "Truncated GNU hash");
        let n = u64::from(word(hash).unwrap() as u32);
        let first = u64::from(word(hash + 4).unwrap() as u32);
        let bloom = u64::from(word(hash + 8).unwrap() as u32);
        let buckets = hash + 16 + bloom * 8;
        ensure!(nso.bytes(buckets, n * 4).is_some(), "Truncated GNU hash buckets");
        let last = (0..n).map(|i| word(buckets + i * 4).unwrap() as u32).max().unwrap_or(0);
        let mut end = first;
        if last != 0 {
            end = last.into();
            ensure!(end >= first, "Invalid GNU hash index");
            loop {
                let chain = buckets + (n + end - first) * 4;
                end += 1;
                if word(chain).context("Unterminated GNU hash chain")? & 1 != 0 {
                    break;
                }
            }
        }
        Some(end)
    } else {
        None
    };
    if let (Some(count), Some(&symtab)) = (count, tags.get(&DT_SYMTAB)) {
        ensure!(
            tags.get(&DT_SYMENT) == Some(&24) && nso.bytes(symtab, count * 24).is_some(),
            "Invalid dynamic symbol table"
        );
        for i in 0..count {
            let pc = symtab + i * 24;
            let meta = nso.bytes(pc + 4, 4).unwrap();
            let shndx = u16::from_le_bytes([meta[2], meta[3]]);
            let ty = meta[0] & 15;
            if shndx == SHN_UNDEF || shndx >= SHN_LORESERVE || ty == STT_TLS {
                continue;
            }
            let value = quad(pc + 8).unwrap();
            abs(pc + 8, value);
            let size = quad(pc + 16).unwrap();
            if ty == STT_FUNC && size != 0 {
                functions.entry(value).or_insert(size);
            }
        }
    }
    // Additional PLT stubs have no function symbols or FDEs. Recognize the
    // complete ABI sequence and require a matching loader jump slot.
    let mut jump_slots = BTreeSet::new();
    for (table, size) in [(DT_RELA, DT_RELASZ), (DT_JMPREL, DT_PLTRELSZ)] {
        let Some(&start) = tags.get(&table) else { continue };
        let len = *tags.get(&size).context("Missing relocation table size")?;
        ensure!(len % 24 == 0 && nso.bytes(start, len).is_some(), "Invalid RELA table");
        for i in (0..len).step_by(24) {
            let pc = start + i;
            let place = quad(pc).unwrap();
            let info = quad(pc + 8).unwrap();
            let addend = quad(pc + 16).unwrap();
            abs(pc, place);
            if info as u32 == R_AARCH64_JUMP_SLOT {
                jump_slots.insert(place);
            }
            if matches!(info as u32, R_AARCH64_RELATIVE | R_AARCH64_IRELATIVE) {
                abs(pc + 16, addend);
                if quad(place) == Some(addend) && addend != 0 {
                    abs(place, addend);
                }
            }
        }
    }
    if !jump_slots.is_empty() {
        let text = &nso.segments[0];
        for (idx, window) in text.data.chunks_exact(4).enumerate() {
            let pc = text.address + idx as u64 * 4;
            let adrp = u32::from_le_bytes(window.try_into().unwrap());
            if adrp & 0x9f00001f != 0x90000010 {
                continue;
            }
            let (Some(ldr), Some(add), Some(br)) = (word(pc + 4), word(pc + 8), word(pc + 12))
            else {
                continue;
            };
            if ldr as u32 & 0xffc003ff != 0xf9400211
                || add as u32 & 0xffc003ff != 0x91000210
                || br as u32 != 0xd61f0220
            {
                continue;
            }
            let page = direct(pc, adrp).unwrap().target;
            let slot = page + u64::from((ldr as u32 >> 10) & 4095) * 8;
            if jump_slots.contains(&slot) && slot == page + u64::from((add as u32 >> 10) & 4095) {
                functions.entry(pc).or_insert(16);
            }
        }
    }
    Ok(())
}

impl Reloc {
    pub fn width(self) -> usize {
        match self.kind {
            R_AARCH64_ABS16 | R_AARCH64_PREL16 => 2,
            R_AARCH64_ABS64 | R_AARCH64_PREL64 => 8,
            _ => 4,
        }
    }

    fn matches(self, pc: u64, field: u64) -> bool {
        let value = i128::from(self.target) + i128::from(self.addend);
        let delta = value - i128::from(pc);
        let w = field as u32;
        let kind = self.kind;
        let fits = |v, bits: u32, abs| {
            let bound = 1i128 << (bits - 1);
            (-bound..if abs { 2 * bound } else { bound }).contains(&v)
                && v as u64 & self.mask == field
        };
        match kind {
            R_AARCH64_ABS16 | R_AARCH64_ABS32 | R_AARCH64_ABS64 => {
                return fits(value, self.width() as u32 * 8, true);
            }
            R_AARCH64_PREL16 | R_AARCH64_PREL32 | R_AARCH64_PREL64 => {
                return fits(delta, self.width() as u32 * 8, false);
            }
            _ if pc & 3 != 0 => return false,
            R_AARCH64_MOVW_UABS_G0..=R_AARCH64_MOVW_SABS_G2
            | R_AARCH64_MOVW_PREL_G0..=R_AARCH64_MOVW_PREL_G3 => {
                let (group, signed, checked, v) = if kind >= R_AARCH64_MOVW_PREL_G0 {
                    let k = kind - R_AARCH64_MOVW_PREL_G0;
                    // LLD writes bits 63:48 directly for G3. Only checked G0-G2
                    // select MOVN or MOVZ from the sign of the displacement.
                    let signed = k < 6 && k & 1 == 0;
                    (k / 2, signed, signed, delta)
                } else if kind >= R_AARCH64_MOVW_SABS_G0 {
                    (kind - R_AARCH64_MOVW_SABS_G0, true, true, value)
                } else {
                    let k = kind - R_AARCH64_MOVW_UABS_G0;
                    (k / 2, false, k & 1 == 0, value)
                };
                let limit = 1i128 << (group * 16 + 16);
                let opcode = (w >> 29) & 3;
                let imm = if signed && v < 0 { !v } else { v };
                return w & 0x1f800000 == 0x12800000
                    && (w >> 21) & 3 == group && (group < 2 || w >> 31 != 0)
                    && (!checked || (0..limit).contains(&imm))
                    && if signed { opcode == if v < 0 { 0 } else { 2 } } else { opcode >= 2 }
                    && (w >> 5) & 65535 == (imm >> (group * 16)) as u32 & 65535;
            }
            R_AARCH64_ADR_PREL_PG_HI21 | R_AARCH64_ADR_PREL_PG_HI21_NC => {
                let pages = (value >> 12) - i128::from(pc >> 12);
                return w & 0x9f000000 == 0x90000000
                    && (kind == R_AARCH64_ADR_PREL_PG_HI21_NC || (-1048576..1048576).contains(&pages))
                    && (w >> 29 & 3) | ((w >> 5 & 0x7ffff) << 2) == pages as u32 & 0x1fffff;
            }
            _ => {}
        }
        if let Some(r) = direct(pc, w) {
            return r.kind == kind && i128::from(r.target) == value;
        }
        low(w) == Some((kind, value as u64 & 4095))
    }
}

/// Check the actual linked field before discarding any bits, including explicit overrides.
pub fn verify(nso: &Nso, relocs: &Relocations) -> Result<()> {
    let mut end = 0;
    for (&pc, &r) in relocs {
        ensure!(pc >= end, "Overlapping relocations at {pc:#x}");
        let data = nso.bytes(pc, r.width() as u64)
            .with_context(|| format!("Relocation outside file-backed data at {pc:#x}"))?;
        let mut field = [0; 8];
        field[..data.len()].copy_from_slice(data);
        ensure!(r.matches(pc, u64::from_le_bytes(field)), "Relocation mismatch at {pc:#x}: {r:?}");
        end = pc + data.len() as u64;
    }
    Ok(())
}

pub fn relocation_type(name: &str) -> Option<(u32, u64)> {
    Some(match name.strip_prefix("R_AARCH64_").unwrap_or(name) {
        "ABS16" => (R_AARCH64_ABS16, 0xffff),
        "PREL16" => (R_AARCH64_PREL16, 0xffff),
        "ADR_PREL_PG_HI21_NC" => (R_AARCH64_ADR_PREL_PG_HI21_NC, 0x60ffffe0),
        "MOVW_UABS_G0" => (R_AARCH64_MOVW_UABS_G0, 0x1fffe0),
        "MOVW_UABS_G0_NC" => (R_AARCH64_MOVW_UABS_G0_NC, 0x1fffe0),
        "MOVW_UABS_G1" => (R_AARCH64_MOVW_UABS_G1, 0x1fffe0),
        "MOVW_UABS_G1_NC" => (R_AARCH64_MOVW_UABS_G1_NC, 0x1fffe0),
        "MOVW_UABS_G2" => (R_AARCH64_MOVW_UABS_G2, 0x1fffe0),
        "MOVW_UABS_G2_NC" => (R_AARCH64_MOVW_UABS_G2_NC, 0x1fffe0),
        "MOVW_UABS_G3" => (R_AARCH64_MOVW_UABS_G3, 0x1fffe0),
        "MOVW_SABS_G0" => (R_AARCH64_MOVW_SABS_G0, 0x1fffe0),
        "MOVW_SABS_G1" => (R_AARCH64_MOVW_SABS_G1, 0x1fffe0),
        "MOVW_SABS_G2" => (R_AARCH64_MOVW_SABS_G2, 0x1fffe0),
        "MOVW_PREL_G0" => (R_AARCH64_MOVW_PREL_G0, 0x1fffe0),
        "MOVW_PREL_G0_NC" => (R_AARCH64_MOVW_PREL_G0_NC, 0x1fffe0),
        "MOVW_PREL_G1" => (R_AARCH64_MOVW_PREL_G1, 0x1fffe0),
        "MOVW_PREL_G1_NC" => (R_AARCH64_MOVW_PREL_G1_NC, 0x1fffe0),
        "MOVW_PREL_G2" => (R_AARCH64_MOVW_PREL_G2, 0x1fffe0),
        "MOVW_PREL_G2_NC" => (R_AARCH64_MOVW_PREL_G2_NC, 0x1fffe0),
        "MOVW_PREL_G3" => (R_AARCH64_MOVW_PREL_G3, 0x1fffe0),
        // Fixed-layout objects already own the GOT. Target the existing slot.
        "ADR_GOT_PAGE" => (R_AARCH64_ADR_PREL_PG_HI21, 0x60ffffe0),
        "LD64_GOT_LO12_NC" => (R_AARCH64_LDST64_ABS_LO12_NC, 0x3ffc00),
        "GOT_LD_PREL19" => (R_AARCH64_LD_PREL_LO19, 0xffffe0),
        "ABS64" => (R_AARCH64_ABS64, u64::MAX),
        "ABS32" => (R_AARCH64_ABS32, u32::MAX.into()),
        "PREL64" => (R_AARCH64_PREL64, u64::MAX),
        "PREL32" => (R_AARCH64_PREL32, u32::MAX.into()),
        "CALL26" => (R_AARCH64_CALL26, 0x3ffffff),
        "JUMP26" => (R_AARCH64_JUMP26, 0x3ffffff),
        "TSTBR14" => (R_AARCH64_TSTBR14, 0x7ffe0),
        "CONDBR19" => (R_AARCH64_CONDBR19, 0xffffe0),
        "LD_PREL_LO19" => (R_AARCH64_LD_PREL_LO19, 0xffffe0),
        "ADR_PREL_LO21" => (R_AARCH64_ADR_PREL_LO21, 0x60ffffe0),
        "ADR_PREL_PG_HI21" => (R_AARCH64_ADR_PREL_PG_HI21, 0x60ffffe0),
        "ADD_ABS_LO12_NC" => (R_AARCH64_ADD_ABS_LO12_NC, 0x3ffc00),
        "LDST8_ABS_LO12_NC" => (R_AARCH64_LDST8_ABS_LO12_NC, 0x3ffc00),
        "LDST16_ABS_LO12_NC" => (R_AARCH64_LDST16_ABS_LO12_NC, 0x3ffc00),
        "LDST32_ABS_LO12_NC" => (R_AARCH64_LDST32_ABS_LO12_NC, 0x3ffc00),
        "LDST64_ABS_LO12_NC" => (R_AARCH64_LDST64_ABS_LO12_NC, 0x3ffc00),
        "LDST128_ABS_LO12_NC" => (R_AARCH64_LDST128_ABS_LO12_NC, 0x3ffc00),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn analyze(words: &[u32], splits: &[u64]) -> Relocations {
        let mut result = Relocations::new();
        let bytes = words.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
        analyze_code(0x1000, &bytes, &mut result, &splits.iter().copied().collect());
        result
    }

    #[test]
    fn signed_pc_relative_instructions() {
        assert_eq!(direct(0x1100, 0x97fffffc).unwrap().target, 0x10f0);
        assert_eq!(direct(0x2000, 0xf0ffffe0).unwrap().target, 0x1000);
        assert_eq!(direct(0x1000, 0x58000041).unwrap().target, 0x1008);
        assert_eq!(direct(0x1000, 0x10000021).unwrap().target, 0x1004);
    }

    #[test]
    fn page_survives_copy_and_independent_instructions() {
        let r = analyze(&[0x90000000, 0xaa0003e1, 0x91000142, 0xf9400c23], &[]);
        assert_eq!(r[&0x1000].target, 0x1018);
        assert_eq!((r[&0x100c].target, r[&0x100c].kind), (0x1018, R_AARCH64_LDST64_ABS_LO12_NC));
    }

    #[test]
    fn fmov_clobbers_only_a_general_purpose_destination() {
        // ADRP x8, page; FMOV d8, x9; FMOV s8, w9; LDR x8, [x8, #0xfb0]
        let r = analyze(&[0x90000008, 0x9e670128, 0x1e270128, 0xf947d908], &[]);
        assert_eq!(r[&0x1000].target, 0x1fb0);
        assert_eq!(r[&0x100c].target, 0x1fb0);
        for mov in [0x9e660028, 0x1e260028] {
            let r = analyze(&[0x90000008, mov, 0xf947d908], &[]);
            assert!(!r.contains_key(&0x1008));
        }
    }

    #[test]
    fn disagreeing_paths_and_caller_saved_registers() {
        let r = analyze(&[0x90000000, 0xb4000041, 0x91000140, 0xf9401002], &[]);
        assert!(!r.contains_key(&0x100c));
        let r = analyze(&[0x90000000, 0x94000008, 0xf9401002], &[]);
        assert!(!r.contains_key(&0x1008));
    }

    #[test]
    fn local_branch_only_needs_relocation_across_splits() {
        assert!(analyze(&[0x14000002, 0xd503201f, 0xd65f03c0], &[]).is_empty());
        let r = analyze(&[0x14000002, 0xd503201f, 0xd65f03c0], &[0x1008]);
        assert_eq!(r[&0x1000].kind, R_AARCH64_JUMP26);
    }

    #[test]
    fn recover_pairs_after_an_indirect_branch() {
        let r = analyze(&[0xd61f0100, 0x90000008, 0x91008108], &[]);
        assert_eq!(r[&0x1008].target, 0x1020);
    }

    #[test]
    fn low_immediates_respect_scale_and_page_size() {
        assert_eq!(low(0x3dc00400), Some((R_AARCH64_LDST128_ABS_LO12_NC, 16)));
        assert_eq!(low(0x79400400), Some((R_AARCH64_LDST16_ABS_LO12_NC, 2)));
        assert_eq!(low(0xf9480000), None);
    }

    #[test]
    fn checked_fields() {
        let check = |name, target, addend, field| {
            let (kind, mask) = relocation_type(name).unwrap();
            Reloc { kind, mask, target, addend }.matches(0x1000, field)
        };
        assert!(check("ABS16", 0x10000, -1, 65535));
        assert!(!check("ABS16", 0x10000, 0, 0));
        assert!(check("PREL16", 0xffe, 0, 65534));
        assert!(!check("PREL16", 0x9000, 0, 32768));
        assert!(check("R_AARCH64_CALL26", 0xffc, 0, 0x97ffffff));
        assert!(!check("JUMP26", 0xffc, 0, 0x97ffffff));
        assert!(check("MOVW_PREL_G0", 0xfff, 0, 0x92800000));
        assert!(!check("MOVW_PREL_G0", 0xfff, 0, 0xd2800000));
        assert!(check("MOVW_PREL_G3", 0x430, -8, 0xd2ffffe0));
        assert!(check("MOVW_PREL_G3", 0x430, -8, 0xf2ffffe0));
        assert!(!check("MOVW_PREL_G3", 0x430, -8, 0xd2e00000));
        assert!(check("LD64_GOT_LO12_NC", 0x1010, 0, 0xf9400800));
        assert!(!check("LD64_GOT_LO12_NC", 0x1011, 0, 0xf9400800));
    }

    #[test]
    fn move_wide_requires_evidence() {
        let bytes = [0xd2a00020u32, 0xf2800100, 0xf9400001]
            .into_iter().flat_map(u32::to_le_bytes).collect::<Vec<_>>();
        let mut r = Relocations::new();
        recover_movw(0, &bytes, &BTreeSet::new(), &mut r);
        assert!(r.is_empty());
        recover_movw(0, &bytes, &BTreeSet::from([0x10008]), &mut r);
        assert!(r[&0].matches(0, 0xd2a00020));
        assert!(r[&4].matches(4, 0xf2800100));
    }
}
