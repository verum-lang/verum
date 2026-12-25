# Compiler-host LLVM bindings

The workspace pins [LLVM, LLD, MLIR and TableGen 23.1.8](https://github.com/llvm/llvm-project/releases/tag/llvmorg-23.1.8)
to [the commit referenced by the release tag](https://github.com/llvm/llvm-project/tree/8bd1f7f0e77138b8a5a310dd1d74e74510aa32a3).
`llvm/llvm.toml` records both identities. Update the header and library
checks in [host_llvm.rs](host_llvm.rs) together with the binding crates
and the native SDK when changing that pin.

## Provenance

Seven workspace crates correspond to packages from five repositories.
These are comparison baselines. The Verum import history does not establish
an exact fork commit for each package.

| Verum crate | Upstream package | Scope of the comparison |
| --- | --- | --- |
| `verum_llvm` | `inkwell` | LLVM IR, types, values, modules, targets, debug records and JIT |
| `verum_llvm_derive` | `inkwell_internals` | Enum conversions for a single LLVM ABI |
| `verum_llvm_sys` | `llvm-sys` | LLVM C interface. The LLD drivers are a local addition |
| `verum_mlir` | `melior` | MLIR contexts, IR, passes, dialects and execution engine |
| `verum_mlir_macro` | `melior-macro` | Rust operation builders generated from ODS |
| `verum_mlir_sys` | `mlir-sys` | Bindings generated from the MLIR C headers |
| `verum_tblgen` | `tblgen` | TableGen input, record traversal and diagnostics |

The following source snapshots inform the bindings maintained here. The
checksums cover the bytes of the respective crates.io archives. The commit
comes from each archive's VCS metadata. A registry checksum verifies the
download against that registry. It cannot attest to the origin of a
separately supplied SDK.

| Reference | Commit | Archive SHA-256 |
| --- | --- | --- |
| [inkwell 0.11.0](https://github.com/TheDan64/inkwell/tree/4da592ef59e7a7750a80a2ca0b1d64a3deb907cf) | `4da592ef59e7a7750a80a2ca0b1d64a3deb907cf` | `a8fa0d01d313de5e4f9eea445cf5f6f3e20206491aca9cf0b1e0eb5108f07cd8` |
| [llvm-sys 231.0.6](https://gitlab.com/taricorp/llvm-sys.rs/-/tree/b699b94a61c874796fe91ac31dce547b8ca1f1c6) | `b699b94a61c874796fe91ac31dce547b8ca1f1c6` | `3e7ca9f3fd66ce943f9a2563eb03fcf246f0ac4f4260d8d48326b8009d4938f3` |
| [tblgen 0.10.0](https://github.com/mlir-rs/tblgen-rs/tree/56a9458219902e6a6a13210a637deaa292958136) | `56a9458219902e6a6a13210a637deaa292958136` | `6559c84cdfb38bbcbd74eca4dc8a064141887f049c4f6516ccc3130954730bee` |
| [mlir-sys 230.0.2](https://github.com/mlir-rs/mlir-sys/tree/0b1ec2ea8e49b2271f07a1ac8a01b910512cc178) | `0b1ec2ea8e49b2271f07a1ac8a01b910512cc178` | `af55946104703fa7658138f96ec4a258a070783e6067c0614b4ae543b0f85232` |
| [melior 0.30.6](https://github.com/mlir-rs/melior/tree/a29a81dc192ff4f4bbe98896631900156270cdd8) | `a29a81dc192ff4f4bbe98896631900156270cdd8` | `543e9804fd0437bfca6b0204b7f3859d340b8d6a27bfcd2ab54c2dc2555f5a41` |
| [melior-macro 0.30.6](https://github.com/mlir-rs/melior/tree/a29a81dc192ff4f4bbe98896631900156270cdd8) | `a29a81dc192ff4f4bbe98896631900156270cdd8` | `2d646d8ce40b31a0fd4e0fbc06883d98e0ea1b685106a9b7fd5be49160b5e94d` |
| [inkwell_internals 0.16.0](https://github.com/TheDan64/inkwell/tree/4da592ef59e7a7750a80a2ca0b1d64a3deb907cf) | `4da592ef59e7a7750a80a2ca0b1d64a3deb907cf` | `6cd70b3f0fa226688d0daeb53f4049272c65354d1f29b169ffdfa522146ded74` |

The local crates keep their own Cargo manifests, host selection and
linkage. `verum_llvm_sys` also provides the target and in-process linker
bindings. Its declarations follow the tagged [LLVM C headers](https://github.com/llvm/llvm-project/tree/8bd1f7f0e77138b8a5a310dd1d74e74510aa32a3/llvm/include/llvm-c)
when a Rust reference differs. The exceptions include the output pointer
for `LLVMGetRawDataValues`, byte constants and the array and label debug
metadata signatures. The corresponding checks are in
[abi.rs](verum_llvm_sys/tests/abi.rs) and
[debug_abi.rs](verum_llvm_sys/tests/debug_abi.rs).

`verum_tblgen` and `verum_mlir_sys` generate bindings from the selected
headers. `verum_mlir_macro` reads the corresponding TableGen definitions.
`verum_mlir` adapts the MLIR API and retains local ownership and diagnostic
interfaces. `verum_llvm_derive` retains the macros needed by the high-level
binding. Its reference snapshot is for comparison only.

The [Inkwell changes after 0.11.0](https://github.com/TheDan64/inkwell/compare/4da592ef59e7a7750a80a2ca0b1d64a3deb907cf...7ffe77424dfa218a80798effd482105153a26eb9)
are part of the review. For Melior (including its macro crate), mlir-sys
and tblgen, the changes from the published snapshots through
[`fc74497c`](https://github.com/mlir-rs/melior/commit/fc74497c055d177c8a23aeda1d8173def51a9b7c),
[`50ec7b8f`](https://github.com/mlir-rs/mlir-sys/commit/50ec7b8fc6f0d6ec7898ec25b5bcfd81e45b4ea8)
and [`875bde9a`](https://github.com/mlir-rs/tblgen-rs/commit/875bde9a53c5d1aa4a75c96bbebc4226f8e974db)
leave the library source trees unchanged. The other files include CI,
toolchain and lock changes and a diagnostic fixture. The llvm-sys release
commit also matched its main branch at review time.

Upstream license texts are retained for [Inkwell](LICENSE.inkwell),
[Melior](LICENSE.melior), [llvm-sys](verum_llvm_sys/LICENSE.llvm-sys),
[mlir-sys](verum_mlir_sys/LICENSE.mlir-sys) and TableGen
([MIT](verum_tblgen/LICENSE-MIT), [Apache](verum_tblgen/LICENSE-APACHE)).

## Review decisions

The eleven changes after Inkwell 0.11.0 touch the following areas. The
comparison covers the behavior needed by Verum. A difference in names or
method counts alone does not establish a missing capability.

| Inkwell revision | Decision in Verum |
| --- | --- |
| `61dcfaf` | The execution engine owns consumed modules. A data layout is an independent snapshot, including across module linking. |
| `29d8272` | Check bounds and zero initializers when inspecting constant struct fields. |
| `d0d849f` | Keep the distinct debug record type through the VBC consumer. |
| `0871196` | Avoid treating LLVM's common-symbol size as the size of an arbitrary symbol. Use length-aware native metadata and independent section headers. |
| `f3b8f26` | Upstream CI image selection has no library code to integrate. |
| `bd6b7ea` | Parse copied IR with the explicit ownership contract of `LLVMParseIRInContext2`. |
| `2d95c3e` | Separate indirect call operands from direct function references. |
| `1237494` | Check alignment on atomic read-modify-write and compare-exchange instructions. |
| `04bfd21` | Use Verum's validated target selection. The compiler has no separate options-based target construction path to migrate. |
| `52c6aea` | Validate compare-exchange failure ordering independently of success ordering. |
| `7ffe774` | Limit thread-local properties to global variables. |

MLIR changes affect the compiler beyond its Rust wrappers. The
[operation builder](verum_mlir/src/ir/operation/builder.rs) interns names
in the location's context. Borrowed operations, blocks and regions follow
their owners. The GPU lowering keeps SSA values local to the function
being lowered. A failed conversion to a module returns the owned operation.
TableGen accepts one main source, with multiple ODS inputs represented by
include directives. The generated dialect definitions use the same SDK
as the C bindings.

For CPU compilation the normal path is VBC to LLVM IR. The separate
[MLIR AOT path](../verum_codegen/src/mlir/aot/emit.rs) translates a lowered
module, verifies it and runs the chosen LLVM IR pipeline before emitting
IR, bitcode, assembly or an object. O0 keeps the translated IR intact.
Configuring machine instruction selection alone cannot optimize saved IR.

## Repeatable checks

Run the following from the workspace root against the selected SDK.

```sh
python3 -B scripts/ci/check_llvm_bindings.py --prefix "${VERUM_LLVM_DIR:-llvm/install}"
cargo test --locked -p verum_llvm_sys --tests
cargo test --locked -p verum_llvm --tests -- --test-threads=1
cargo test --locked -p verum_tblgen --test main_source
cargo test --locked -p verum_mlir_macro --doc
cargo test --locked -p verum_mlir --features ods-dialects --tests
cargo test --locked -p verum_codegen --test mlir_aot --test mlir_gpu_registers --test mlir_jit_abi
```

The header check compares public LLVM C declarations and discriminants
with the installed headers. The initializer set depends on the configured
targets. Struct layout, callback internals, LTO and BLAKE3 require separate
checks. The header check cannot establish that a binary links or runs.

## Selecting an SDK

Cargo uses `llvm/install` by default. Set `VERUM_LLVM_BUILD_ROOT` to an
absolute directory to build and use its `install` subdirectory instead.
An explicit `VERUM_LLVM_DIR` takes precedence and disables automatic
building. It must point to an absolute installation prefix. The prefix contains `bin/llvm-config`, `include` and
`lib`. Use the complete static libraries for LLVM and, as applicable, LLD,
MLIR and TableGen. The default linker requires the ELF, Mach-O, COFF and
WebAssembly drivers plus the common LLD library.

A workspace installation needs `verum-llvm.commit` at its root with the
pinned commit followed by one LF. An external SDK also undergoes version,
header and component checks. If present, its stamp must match. For unstamped
external SDKs, verify the provider's provenance before use. An explicit
incomplete SDK stops the build.

Build the managed SDK with `LLVM_ENABLE_Z3_SOLVER=OFF`. Verum links
its own solver for SMT. If a separately supplied LLVM depends on Z3,
put `include/z3_version.h` and the matching Z3 5.5.0.0 library inside
the same SDK prefix. Static archives are preferred. For development
SDKs on macOS or ELF hosts a library with the full version in its
filename is accepted. The binding ignores unversioned system Z3 paths
from `llvm-config` to keep relocated SDKs from loading a different version.
Use the managed configuration for release packaging.

These libraries run in the compiler. Verum operations use the VBC lowering
and interpreter paths.

## Validating target coverage

The host running the compiler, the backend emitting code and the target
runtime have separate requirements. A Linux host SDK can emit a Cortex-M
object even if no board description is available.

| Check | What it establishes |
| --- | --- |
| `bash llvm/build.sh --check` | The managed installation matches the pinned headers, libraries and set of backends. |
| `python3 -B scripts/ci/check_llvm_sdk.py llvm/install` | LLVM can link, optimize and emit an artifact in the expected format for every [profile](../../llvm/emission-profiles.json). |
| `cargo test --locked -p verum_codegen --test sdk_layouts` | The Verum target selector accepts each CPU and feature set. Its LLVM machine agrees with source conditions and VBC archive selection on byte order and the width of pointers in address space zero. |
| `cargo test --locked -p verum_vbc --features codegen --test target_platform_constants` | Platform constants in a serialized VBC module report the selected target when interpreted. |

The full matrix requires the complete SDK. An external development SDK
may contain a subset if its headers and libraries agree. The managed SDK
uses all non-experimental backends from the pinned LLVM release. Its
prebuilt artifact key includes the recipe and probe definitions. Rerun
the SDK workflow after changing either.

An AVR ELF32 object has 16-bit data pointers. An AMDGPU private address
space can have a different pointer width from the generic address space.
The NVIDIA and XCore probes emit assembly. The SPIR-V probe emits an
intermediate module. None of these checks runs a device kernel.

Qualifying a firmware target also requires a board memory map, startup
code, interrupt vectors where applicable, a linker script, a runtime and
stdlib profile for the device, and an execution test on the board or a
representative emulator. Audit imports and startup behavior on the linked
image. Keep this evidence separate from the host compiler's OS dependencies.
