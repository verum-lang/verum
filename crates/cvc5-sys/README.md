# cvc5 C API for Verum

This workspace crate binds the cvc5 **1.5.0** C API. Its package version is
independent of the upstream solver. Without an explicit linking mode the crate
has no native dependencies and the compiler uses its default solver.

Use one of these modes for host development. Both require libclang.

* For a dynamic installation use
  `CVC5_ROOT=/path/to/cvc5 cargo test --locked -p verum_smt --features cvc5-system --test native_cvc5`.
  Use a complete SDK prefix with the C headers in `include/cvc5`, the
  shared or import library in `lib` or `lib64`, and the version file
  `cmake/cvc5/cvc5ConfigVersion.cmake` beneath it. Make the same installation
  available to the OS loader. The build checks the SDK version and C
  signatures. The adapter checks the loaded version before configuring a solver.
* For a static source build run
  `git submodule update --init --depth 1 -- crates/cvc5-sys/cvc`, unset
  `CVC5_ROOT` and use
  `cargo test --locked -p verum_smt --features cvc5-vendored --test native_cvc5`.
  CMake uses the upstream Safe profile and may download GMP and CaDiCaL
  even with Cargo offline. A Windows source build requires MinGW and the
  upstream shell tools. The standard MSVC build keeps native cvc5 disabled.
  Use Cargo's `-j` to limit build jobs. `CVC5_JOBS` sets the CMake parallel
  level when the generator does not use Cargo's job count or jobserver.

The optional host solver is independent of the Verum AOT runtime. A successful
local link alone does not qualify an artifact for distribution. Verify clean OS
operation and redistribution obligations for all linked libraries, including
GMP, before enabling this mode in release builds.
