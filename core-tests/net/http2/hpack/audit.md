# `net/http2/hpack` audit

Module: `core/net/http2/hpack.vr` (~487 LOC) — HPACK header
compression (RFC 7541): the N-bit-prefix integer codec (§5.1),
string-literal codec (§5.2), the size-bounded dynamic table
(§4.4), and the full `HpackEncoder` / `HpackDecoder` pipeline
(§6.1-§6.3).

Tests exercise the wire-exact codec surface using the canonical
vectors from RFC 7541 Appendix C.

## 1. Cross-stdlib usage

| consumer | how |
|---|---|
| `core.net.http2.frame` | HEADERS / PUSH_PROMISE / CONTINUATION block fragments. |
| `core.net.http2.static_table` | combined index space 1..=61. |
| `core.net.http2.huffman` | optional string-literal Huffman form (§5.2). |

## 2. Crate-side hardcodes

The integer codec implements the generic §5.1 algorithm; every
prefix width n ∈ 1..=8 is exercised by `property_hpack_integer_
round_trip_all_prefixes`. The 32-byte entry-size overhead (§4.1)
is pinned by `test_hpack_header_field_size_includes_32_overhead`.

## 3. Language-implementation findings

### §3.1 HPACK-EXTSLICE — `decode_string` sub-range slice SIGSEGV (FIXED)

`decode_string` originally computed
`let raw = &buf[after_len..after_len + length];` and then
`out.extend_from_slice(raw)`. The sub-range slice expression
tripped the catalogued **EXTSLICE-1** codegen SIGSEGV
(`llvm::SmallVectorBase::grow_pod`) when the helper was
instantiated at a user-`@test` boundary — calling `decode_string`
(or `HpackEncoder.decode`, which reaches it) from a test crashed
the compiler.

`encode_string`, by contrast, passes *whole* slices
(`out.extend_from_slice(input)` / `.as_slice()`) and compiled
cleanly — confirming the trigger is the **sub-range** slice, not
`extend_from_slice` itself.

The raw branch copies the selected window by indexing. Huffman decoding
reads the original block with checked start and end offsets. Both branches
avoid sub-range slice expressions.
Pinned by `regression_hpack_decode_string_raw_no_extslice_sigsegv`.

The deeper compiler-layer fix for EXTSLICE-1 (so sub-range slices
lower cleanly everywhere) remains tracked in
`docs/architecture/defect-class-catalogue.md §1`.

### §3.2 Shared HPACK and QPACK Huffman coding

The two public codecs share the RFC 7541 Appendix B table and bit packing
in `core.net.header_huffman`. HPACK emits raw strings by default. Calling
`set_huffman(true)` sets the high bit for each literal and appends its
encoded octets. Decoding validates the wire span before narrowing the
length, then applies the output limit to decoded octets. A failed
`core.net.http2.huffman.decode` leaves the caller's buffer unchanged.

The unit suite pins the Appendix C.4 authority and cache-control values,
all 256 octets across both APIs, invalid padding, EOS, truncated codewords,
output limits and prefixed length overflow.

### §3.3 ENCODE-1 — passing `Text.as_bytes()` across a call boundary

The original crash occurred when `List.extend_from_slice` iterated
through references derived from a parameter slice. The implementation
now copies bytes using indexed access. The raw and Huffman encoder
round-trip tests both pass small text fields through this boundary.

### §3.4 DEFERRED-INIT — `let x: T;` assigned in `if`/`else` arms (FIXED)

`HpackDecoder.decode_literal` declares `let name: Text;` /
`let start: Int;` and assigns each in both the `if name_index == 0`
and `else` arms. The VBC codegen tracked definite-assignment with a
single flat `is_initialized` flag that was **not branch-scoped**: the
first arm's assignment flipped it `true`, so the sibling arm's
assignment was rejected as "cannot assign to immutable variable", and
the whole function was lenient-compiled to a panic-stub.

**Fix (fundamental, compiler-side):** added a `declared_uninit` flag to
`RegisterInfo` (`crates/verum_vbc/src/codegen/registers.rs`), set at the
deferred-init declaration in `compile_let`
(`statements.rs`). The immutable-reassignment guard in
`expressions.rs` now exempts deferred-init bindings
(`!is_mutable && is_initialized && !declared_uninit`), so a `let x: T;`
binding may be initialized once per control-flow path without a false
positive on the sibling branch, while normal `let x = v; x = w;`
reassignment of an immutable still errors. Closes the panic-stub for
all 5 stdlib deferred-init sites (2 in hpack, 3 in
`database/mysql/wkb_decoder`). Pinned by `test_hpack_decode_literal_block`.

### §3.5 ENCSTR-LOOP-1 — string literals inside a loop

A previous length-sweep property using the string codec inside a loop
aborted during code generation. The unit tests call the codec directly.
The separate length-sweep case still needs verification.

## 4. Coverage

The suite includes active header-block round trips, integer and dynamic
table properties, and regression tests for range handling and deferred
initialization. See the inventory for the last measured run.

## 5. Action items deferred

| Item | Scope | Estimated effort |
|---|---|---|
| Static-table index references in encoder (avoid always-literal) | stdlib + tests | 2h |
| Dynamic-table size-update (§6.3) decoder round-trip | this folder | 1h |
| EXTSLICE-1 compiler-layer close | compiler | multi-day (tracked in catalogue §1) |
