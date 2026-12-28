# Comparing native output

Use the same calibration workload for compiler changes and hosted runtime
comparisons. The generator builds 96 sensor modules. Each channel processes
16,384 samples through 24 conditional adjustments. The two source variants
differ in whether the chain calls the adjustment functions or contains their
expressions directly. Both retain all the leaf function definitions and
produce the same independently computed checksum.

Use absolute paths to the two packaged compilers. The LLVM tools directory
must contain `llvm-objdump` and `llvm-nm` able to read the host object format.

```sh
python3 -B scripts/ci/measure_native_project.py --llvm-bin "$LLVM_BIN" \
    --runs 7 "$BEFORE" "$AFTER" > calls.jsonl
python3 -B scripts/ci/measure_native_project.py --llvm-bin "$LLVM_BIN" \
    --runs 7 --inline-stages "$AFTER" "$BEFORE" > expressions.jsonl
```

Repeat in the reverse order for **each** source variant. Run serially on
the same target, record host load and keep the toolchain fixed. Compare
each variant against itself before attributing a difference to inlining.
Match the input hashes within a variant and keep the raw per-process samples.
Report the first process separately from subsequent runs when discussing
startup. The first run can include OS validation of a new executable.

To isolate IR optimization, use the **same** compiler, project and target
machine. Add `--passes 'always-inline,globaldce'` to measure the minimal
pipeline, then repeat with `--passes 'globaldce,default<O3>'`. Both the
object and linking builds must report the requested pipeline. This control
leaves source-level assertions, the linker profile and machine settings
unchanged. Omit the override to test the compiler's own profile selection.

## What the records measure

* `pipelines` comes from the pass manager trace for a fresh project build.
  It records the selected LLVM IR pipeline. The CPU emitter also configures
  a target machine. In the project pipeline levels 0 and 1 currently select
  `Less`, levels 2 and 3 select `Default`. Keep these decisions separate when
  experimenting with instruction selection or register allocation.
* `code_bytes` sums sections classified as executable text by LLVM.
  `object_bytes` also includes data, relocations, symbol tables and any
  debug information. Compare `undefined` before drawing conclusions about
  code moved into external helpers. Qualify the final program separately
  against the [target ABI](no-libc-architecture.md).
* `build_wall_ns` measures a clean invocation through object publication.
  With `--runs`, `native.build_wall_ns` measures another clean invocation
  through linking in a different directory. Subtracting them would combine
  two independent front-end and code generation measurements.
* `native.samples` measures fresh processes executing the linked application.
  The harness checks stdout against the generator, requires successful
  termination and rejects unexpected diagnostics. Omit `--runs` for object
  inspection alone. No execution claim follows from inspecting an object.

This is one integer workload on the host CPU. For a backend change, also
exercise text and collection workloads, array ownership, exceptional paths,
floating-point edge cases, embedded target objects and the relevant device
pipeline. Validate target execution on its own supported environment.
Use `compare_project_hosts.py` for the separate interpreter measurements.
