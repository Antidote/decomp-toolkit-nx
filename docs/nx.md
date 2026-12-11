# Nintendo Switch NSO modules

The NX commands read NSO0 modules with raw or LZ4-compressed segments. They validate the sizes and optional SHA-256 hashes before using the data.

```sh
dtk nx info main
dtk nx split main out --layout splits.json
ld.lld -static -e 0 --build-id=none -z max-page-size=0x1000 -T out/layout.ld --whole-archive out/objects.a --no-whole-archive -o out/main.elf
dtk nx verify main out/main.elf
dtk nx pack main out/main.elf out/main.nso
```

The optional layout uses module-relative addresses. Each boundary starts a new AArch64 relocatable archive member. Without a layout, the archive contains one object per nonempty segment, including BSS. Use an archive reader to extract individual objects. Symbols default to global data symbols and can be marked `function`, `weak`, or `local`.

```json
{
  "boundaries": [0, 16],
  "symbols": [{"name": "entry", "address": 0, "size": 16, "function": true}]
}
```

The link script places the objects at their original virtual addresses. Verification checks all three ELF load segments, their flags, BSS extent and every file-backed byte. It accepts additional ELF sections outside those segments, such as a static symbol table.

Packaging retains the template build ID, module name, BSS extent and per-segment compression settings. An unchanged image reproduces the input NSO byte for byte. Changed segments use fresh hashes and, when requested by the header, LZ4 compression.
