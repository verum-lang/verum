# `.vbca` format specification

The authoritative reader and writer live in
`crates/verum_vbc/src/archive.rs` and `archive/compact.rs`.
Independent members use version 1.0. Shared pages use version 1.1 or 1.2.

## Purpose

The Verum Bytecode Compiled Archive (`.vbca`) packages compiled modules
for distribution.

1. **Embedded stdlib** in the compiler binary — compiled once per
   compiler release, included via `include_bytes!`. Source:
   `target/precompiled-stdlib/runtime.vbca` (Phase 4).
2. **Registry-distributed cog artefacts** — `<name>-<version>-verum-
   <compiler-version>.vbca` next to the source tarball on the
   verum-lang/registry server. Clients fetch the archive instead of
   recompiling cog source on every install.

Script and project caches store one linked executable image in `cog.vbc`.
After decompression this image starts with `VEX1` and has no archive index.
Only the interpreter image reader accepts this encoding. The CLI requires it
for cache schema 8. See [cache admission](vbc-execution-and-startup.md).

## Top-level layout

```
┌─ Header (32 bytes, fixed) ───────────────────────────────────────┐
│ magic              [u8; 4]   "VBCA" little-endian                │
│ format_major       u16                                           │
│ format_minor       u16                                           │
│ flags              u32       see ArchiveFlags                    │
│ module_count       u32       number of modules in the archive    │
│ index_offset       u64       absolute byte offset of index       │
│ index_size         u64       size of index in bytes              │
└──────────────────────────────────────────────────────────────────┘

┌─ Module Data Region ─────────────────────────────────────────────┐
│ Module 0 bytes                                                   │
│ Module 1 bytes                                                   │
│ ...                                                              │
│ Module N-1 bytes                                                 │
│                                                                  │
│ Each index entry has a stored payload. The layout depends on    │
│ the version and flags.                                           │
└──────────────────────────────────────────────────────────────────┘

┌─ Index ──────────────────────────────────────────────────────────┐
│ For each ModuleEntry (count = module_count):                     │
│   name_length      u32                                           │
│   name             utf8 bytes                                    │
│   data_offset      u64       absolute offset into archive        │
│   data_size        u64       stored bytes including any prefix   │
│   content_hash     u64       BLAKE3 prefix of VBC bytes          │
│   dependency_count u32                                           │
│   dependencies     [u32; dependency_count]                       │
└──────────────────────────────────────────────────────────────────┘
```

The index sits at the *end* of the archive so a writer can
stream-emit module bytes without knowing total file size up-front.
Readers `seek` to `index_offset`, parse the index, then random-
access individual modules via `data_offset`.

### Magic bytes

`"VBCA"` = `0x56 0x42 0x43 0x41`. Distinguishes a `.vbca` archive
from the per-module `.vbc` format (`"VBC1"` magic, used internally
by the codegen path before archives wrap them).

### Format version

A reader requires the exact major version and accepts a minor version up
to its own. Versions 1.1 and 1.2 require both `SHARED_BASE` and `COMPRESSED`.
Readers without compression support reject both. Older readers reject
newer minor versions before interpreting any payload. A 1.2 reader
can open 1.0 and 1.1 containers. Each selected member must independently
pass the [VBC version check](#vbc-2157-source-declarations).
The stdlib metadata sidecar has its own `VRMETA2\0` magic and little-endian
`u32` schema number at offset 8 (`CORE_METADATA_VERSION`, currently 51).
Opening the container or its sidecar grants no authority to decode a member
of another VBC version.

### Flags

```rust
bitflags! {
    pub struct ArchiveFlags: u32 {
        // Channel
        const IS_STDLIB                = 0b0000_0000_0001;
        // Compression
        const COMPRESSED               = 0b0000_0000_0010;
        const SHARED_BASE              = 0b0001_0000_0000;
        // Debug payload
        const DEBUG_INFO               = 0b0000_0000_0100;
        const SOURCE_MAPS              = 0b0000_0000_1000;
        // Stripping (release builds)
        const STRIP_FIELD_NAMES        = 0b0000_0001_0000;
        const STRIP_VARIANT_NAMES      = 0b0000_0010_0000;
        const STRIP_CONSTRAINTS        = 0b0000_0100_0000;
        const STRIP_PROTOCOL_DETAILS   = 0b0000_1000_0000;
    }
}
```

The stdlib producer uses `IS_STDLIB | COMPRESSED` and keeps the source
names and declarations. It sets `SHARED_BASE` only if the resulting archive
is smaller than the independent representation. The builder also supports explicit metadata
stripping for other archives. Stripping affects reflection and diagnostics.

### Module data region

Each module uses the `VBC1` stream written by `serialize_archive_member` in
`crates/verum_vbc/src/serialize.rs`. This omits program-level tables
that belong to the linked unit. Individual sections can use bincode.
Applying bincode directly to the entire member bypasses the VBC header
and section layout.

#### VBC 2.159 reserved Text append

The current VBC1 header encodes major 2 and minor 159. Rebuild older
archives and script images from source. `TextExtended` subopcode `0x37`
takes exactly three canonical register indices in order, a Unit result,
a mutable Text destination and a shared Text source. Both borrows last
through the operation. Growth must finish before taking either byte span.

The operation validates both descriptors. Empty input leaves the
destination unchanged. Otherwise the destination must own its writable
storage and have sufficient spare capacity. The full owned allocation
including the terminator must be disjoint from the source storage.
Copy the exact source bytes including any embedded zeros, write the
trailing zero and publish the new byte length last. No source address
escapes. An invalid operation fails before the first write.

#### VBC 2.158 borrowed byte fold

`ArithExtended` subopcode `0x59` takes three canonical register indices in
destination, seed, byte slice order. It consumes the complete borrowed
`&[Byte]` in order and returns an `Int` hash state. An empty slice returns
the seed. Both the interpreter and LLVM lowering complete the operation
synchronously. Protocol implementations that override byte handling
retain their own dispatch. Rebuild archives and script images when
changing wire version.

#### VBC 2.157 source declarations

Every module reader requires the 96-byte `VBC1` header with little-endian
`u16` major at offset 4 and minor at offset 6. Reject any pair other than
the current version with `UnsupportedVersion` before reading tables. Rebuild older modules
from source. Rewriting the minor alone leaves incompatible descriptors.
The diagnostic command `verum vbc-version --raw` can report
`compatible=false` from a header alone. It does not validate the payload.

Start an empty signature table per module. Walk the function descriptors
in physical order. The `source_signature` field follows `semantic_return`
and precedes `declaration_identity`. Its first byte selects the entire
field. All integers below are fixed-width little-endian.

| Tag | Following bytes | Meaning |
| --- | --- | --- |
| `0x00` | none | Absent, no index allocated |
| `0x02` | `u32 n`, then `n` bytes | Define a free function signature |
| `0x03` | `u32 n`, then `n` bytes | Define a method signature, including static methods |
| `0x04` | `u32 index`, then 32 bytes | Reference a completed definition by index and BLAKE3 digest |

Reject all other tags, including the retired `0x01`. Definitions alone
receive consecutive zero-based indices. There is no separate directory.
The payload is the UTF-8 JSON encoding of a declaration-only `FunctionDecl`.
Hash exactly those `n` bytes, excluding the tag and length. Store the full
digest in a reference. Never hash a parsed and re-encoded declaration.

The first occurrence defines the pair of role and digest. Reject duplicate
definitions. Writers compare the actual payload bytes before reusing an
index and fail on a collision. Readers reject undefined indices, forward
references, truncation and digest mismatches. A reference allocates no
index, so it cannot form a chain or cross a module boundary. Each use must
match the descriptor's method role (`parent_type` present) and parameter
count. Share the checked immutable declaration only. The owner, declaration
identity and calling convention remain subject to their own checks.

Check each length against the remaining bytes and the 1 MiB payload limit
before parsing. Keep the JSON recursion guard and the declaration budgets
in `crates/verum_ast/src/source_signature.rs` (depth 128, 65,536 nodes,
1 MiB of text). Add the full payload length for every definition **and every
reference** using checked arithmetic. Reject a sum above 1 GiB per function
table. This bounds repeated declaration processing
even when a large declaration occupies only 37 bytes per repeated use.

Type descriptors carry a separate binary implementation record for
inherent, protocol and blanket implementations. The enclosing VBC length
is a varint and covers the entire record, up to 1 MiB. Read the following
fields in order.

| Field | Encoding |
| --- | --- |
| Owner length | Little-endian `u64` byte count |
| Owner | Exactly that many UTF-8 bytes, checked as an origin module |
| Declaration length | Little-endian `u64` byte count |
| Declaration | Exactly that many bytes of the fixed-integer binary `ImplDecl` used by the metadata codec |

Check each count against the remaining slice before consuming it. Reject
truncation, malformed owners, empty declarations, trailing data inside or
outside the declaration, nonfinite literals and mismatched implementation
roles. Decode with the AST depth and size limits above. Check the declaration
and retain its validated bytes and parsed tree for VBC consumers. The
standalone VRMETA2 reader still defers materialization until requested.
Function signatures retain their JSON representation and the outer VBCA
container version is unchanged. Rebuild 2.156 members from source even if
their content checksums match.

Strict byte readers also verify the module hashes, instruction stream
and applicable call targets. For an already assembled module,
`validate_module` can check an earlier feature level in memory. Below
minor 150 it checks source constraints on types, implementations,
context methods and functions. This check cannot admit old wire bytes.

The codec lives in `crates/verum_vbc/src/source_signature_codec/table.rs`.
Under `crates/verum_vbc/tests/`, `bytecode_format_compatibility.rs` pins
header rejection, `decoded_signature_identity.rs` exercises sharing and
corruption, `format/signature_table_budget.rs` checks the expansion boundary
and `source_callable_schema.rs` checks the separate declaration feature gate.

#### Independent members in 1.0

When `COMPRESSED` is clear, the member is the VBC stream. When set,
**every member** starts with a little-endian `u32`. The prefix is
included in `data_size`.

| Prefix | Remaining bytes |
| --- | --- |
| `0xffffffff` | Uncompressed VBC stream |
| Decoded byte count | zstd frame that must produce exactly that many bytes |

The standard writer uses zstd level 3 and stores the raw stream with
the sentinel when compression would not save space. The reader limits
stored member size to 1 GiB and rejects a declared decompressed length
above 1 GiB before decoding. It reads at most one byte past the declared
length to detect overlong output.

#### Shared pages in 1.1 and 1.2

The first byte of a payload selects its representation. The tag is part
of `data_size`. Fixed-width integers are little-endian.

| Tag | Payload after the tag |
| --- | --- |
| 0 | One independent compressed 1.0 member including its size prefix |
| 1 | Base index `u32`, row count `u32`, row table, zstd data, BLAKE3 digest |
| 2 | One `u32` index referencing an earlier tag 1 entry |

A page covers 1 to 256 consecutive members. The page owner represents
row zero. Every following member in the page has tag 2 and references
that owner directly. The base must have tag 0 and decode to 16 bytes
through 16 MiB. The reader verifies its member digest before copying.
A base cannot reference another page.

Each row contains two `u32` values giving the original member length
and the exclusive end of its patch in the decompressed page. Ends are
strictly increasing from zero. The final end is the exact decompressed
size, limited to 8 MiB for multiple rows and 128 MiB for a single row.
A member decodes to at least one byte and at most 128 MiB. The final
32 bytes of the stored page are BLAKE3 over the full page starting
with tag 1 and ending with the compressed data. This covers the table
as well as the compressed bytes.

Patch integers are minimal unsigned LEB128 values of at most 32 bits.
A run starts with a literal length and that many bytes. In 1.2, bit 31
of the length field selects byte differences at a distance of eight.
Mask off that bit before checking the length against the remaining
member budget. Reject flagged runs in 1.1 and flagged lengths of eight
bytes or fewer. Copy the first eight bytes verbatim. Reconstruct each
subsequent byte by adding the decoded byte eight positions earlier in
this run, modulo 256. No state carries over between runs. Unflagged
bytes are literal in both versions.

If patch bytes remain, two integers select a byte offset and a length of at least
16 in the base. Append that exact range and read another run. A final
literal run is required even when its length is zero. Reject a truncated
integer, an overflowing range, output beyond the declared member size
or a final size mismatch. Hash the reconstructed stream against its
index entry before decoding VBC. This preserves member-local identifiers,
section layout, source bindings and declaration identities.

The writer currently selects the median member by decoded length with
the index as a tie breaker. It verifies matches byte for byte, groups
patches in index order and compresses each page at zstd level 19.
Readers use the recorded indices and bounds. They need no knowledge of
the writer’s matching or grouping algorithm.

### Module index

The reader requires the index to end exactly at EOF. Older v1.0 files may
leave `index_size` zero. An empty 32-byte archive may also leave
`index_offset` zero. Each name is unique UTF-8. Each dependency is a
zero-based index into this archive, including possible forward references.
The limits are 65,536 entries, 16 KiB per name and 4,096 dependencies per
entry. Each payload must lie between the header and index. The sum of
stored sizes may not exceed the size of that region.

`content_hash` is the first eight bytes of the BLAKE3 digest of the
**uncompressed VBC stream**, interpreted as a little-endian `u64`.
The length prefix and outer compression are excluded. `read_archive`
checks the container layout. The selected-member readers share the
following checks.

1. `member_bytes` expands the selected member and checks the index digest.
   `inspect_module_by_index` then decodes the VBC tables and verifies the inner content
   and dependency hashes. A disassembler can locate errors in the selected
   function even when another body contains an invalid instruction.
2. `load_module_by_index` also validates the bytecode and external
   references before linking. A relocatable call must carry a single
   valid symbolic ID and a nonempty name in the member's string table.
   A missing record, duplicate ID, ambiguous local definition or poison
   sentinel fails validation. Local calls still undergo arity checks.
3. `deserialize_module_validated` requires executable call targets.
   A name alone cannot authorize an unresolved call in a standalone VBC
   program. The selected slot must match a unique definition.

`get_module_data` returns the stored bytes without these checks. The
[stdlib build receipt](precompiled-stdlib-archive.md#publication-and-verification)
binds the entire archive and both companion files to one build. The
index digest alone cannot establish that relationship.

## Reproducibility

Compare the complete bytes of independent builds for the same source,
producer and target. When they differ, compare the entry names, indices,
dependencies and uncompressed member hashes first. Matching member
hashes can coexist with different storage choices or a different index.
The release archive reader and the writer share the same member digest
algorithm.

## Security surface

The format has no signature field. The reader verifies consistency
with the stored digests. Authenticating the publisher requires a
separate trusted distribution mechanism. For a stdlib embedded in an
executable, verify the executable itself and its provenance.

## Compatibility rules

The header and index use explicit little-endian field layouts.
`ModuleEntry` records have no per-record extension length. Appending
a field would change where the next record begins. Changing this
layout requires a versioned reader and a migration plan. Serde field
defaults alone cannot provide binary compatibility.

The reader masks unknown flag bits. A flag that changes how readers
interpret the bytes also requires an appropriate format version.
Changes to the inner module encoding follow the VBC version contract.

## Reader / writer authority

The following functions in `crates/verum_vbc/src/archive.rs` own archive I/O.

- `pub fn write_archive(archive: &VbcArchive, writer: impl Write) -> io::Result<()>`
- `pub fn read_archive(reader: impl Read + Seek) -> io::Result<VbcArchive>`
- `pub fn write_archive_to_file(archive: &VbcArchive, path: impl AsRef<Path>) -> io::Result<()>`
- `pub fn read_archive_from_file(path: impl AsRef<Path>) -> io::Result<VbcArchive>`

`crates/verum_vbc/tests/archive_index_integrity.rs` covers compressed
and plain payloads, wrong hashes, invalid ranges, oversized output,
duplicate names, bad dependencies and legacy empty archives.
`crates/verum_vbc/tests/archive_shared_pages.rs` checks random access,
exact member bytes, flag mismatches, corrupt references and malformed
patches with recomputed page digests.
`crates/verum_vbc/tests/xmod_band_resolution_pins.rs` exercises valid
and malformed imports and the separate executable validation rules.
`crates/verum_integration_tests/tests/stdlib_archive_isolation.rs`
checks the embedded library against the source roster and symbol graph.

## Cross-references

- Format implementation: `crates/verum_vbc/src/archive.rs`
- Phase 3 module extensions: `crates/verum_vbc/src/module.rs` (new
  fields), `crates/verum_vbc/src/cfg_key.rs` (CfgKey type)
- Phase 4 producer: `crates/verum_compiler/src/precompile.rs`
- Phase 5 consumer: `crates/verum_compiler/src/embedded_stdlib_vbc.rs`
- Phase 6 linker (in progress): `crates/verum_vbc/src/linker.rs`
- Cog resolver (Phase 14): `crates/verum_modules/src/cog_resolver.rs`
