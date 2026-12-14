# Nintendo Switch NSO modules

DTK reads raw and LZ4-compressed NSO0 segments and verifies the hashes in the header.

```sh
dtk nx info main
dtk nx split config/main/config.yml out
ld.lld -static -e 0 --build-id=none --emit-relocs -z max-page-size=0x1000 -T out/layout.ld --whole-archive out/objects.a --no-whole-archive -o out/main.elf
dtk nx verify main out/main.elf
dtk nx pack main out/main.elf out/main.nso
```

Paths in the NX module configuration are relative to its directory. Use
`--object PATH` to select a different local copy of the input NSO.

```yaml
object: ../../orig/mpr/main
symbols: symbols.txt
splits: splits.txt
```

Use DTK's standard symbols and splits syntax with module-relative addresses.
A unit can own disjoint ranges in several segments. Archive members contain
AArch64 ELF RELA records and symbol definitions. The linker script orders the
individual ranges and checks the size of each output segment. The original
binary and optional JSON layout entry points are also supported.

The code pass uses function symbols and the MOD0 unwind index. It reconstructs
PC-relative branches, literal loads, ADR and ADRP references, and low-immediate
ADD and load/store references. The register pass follows basic-block edges and
discards conflicting definitions at joins. It recognizes signed word jump
tables dispatched through a table-relative indirect branch. Module metadata
supplies the dynamic symbol values, runtime RELA records, PLT slots and unwind
references. Imported targets retain the module's GOT, PLT and loader bindings.

Use `block_relocations` and `add_relocations` for ambiguous references.
A blocked range has an exclusive end. An explicit relocation names its ELF
type and target symbol and accepts a signed addend.

```yaml
block_relocations:
  - source: .rodata:0x2000
    end: .rodata:0x2010
add_relocations:
  - source: .data:0x4000
    type: R_AARCH64_ABS64
    target: object_name
    addend: 8
```

Verification checks PT_LOAD addresses, flags, sizes, BSS extent and every
file-backed byte. Packaging preserves the template build ID and compression
settings. An unchanged image reproduces the input NSO byte for byte.

The NX reader supports little-endian AArch64. ARM32 Thumb requires an ELF32
reader and a different instruction decoder. In addition to RELA, the reader
handles RELR bitmaps and GNU-hash-only dynamic symbol tables. Recovery accepts
32- and 64-bit table-relative jump entries. A MOVZ/MOVK address pair needs a
known target and a subsequent address use. Use explicit rules for constants
whose uses are ambiguous or for other move-wide sequences.

Overrides accept ABS and PREL fields of 16, 32 or 64 bits, MOVW_UABS,
MOVW_SABS and MOVW_PREL groups (including the ABI's unchecked forms), the
branch and literal-load types, ADR, both ADRP forms and scaled LO12 fields
through LDST128. For ADR_GOT_PAGE, LD64_GOT_LO12_NC and GOT_LD_PREL19, name
the existing GOT **slot**. These emit direct page, load and literal references
to preserve the fixed layout. The splitter rejects duplicate sources,
overlapping fields, invalid opcodes and values that cannot reproduce the
linked bytes. Explicit entries take precedence over blocked ranges.
