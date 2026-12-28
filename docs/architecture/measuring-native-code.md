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

## Holding the LLVM input fixed

Run the following commands on the host with the compiler's LLVM SDK. The
directory must also provide `llc`. No cross-target result can be inferred
from this experiment.

```sh
python3 -B scripts/ci/measure_native_project.py --llvm-bin "$LLVM_BIN" \
    --compare-machine "$AFTER" > emission-calls.jsonl
python3 -B scripts/ci/measure_native_project.py --llvm-bin "$LLVM_BIN" \
    --compare-machine --inline-stages "$AFTER" > emission-expressions.jsonl
```

The harness captures the project's LLVM IR dump and passes the same bytes
to four independent `llc -mcpu=native` processes in O2, O3, O3, O2 order.
The two observations at each level must reproduce the object, including
its symbol and relocation records. The host triple must match. Each
observation includes elapsed process time, including IR parsing and I/O.
The object build now includes diagnostic IR output, so compare its time
only to other runs using this flag.

Check `machine.default_matches_cli` **first**. A false value means the
standalone replay at O2 failed to reproduce the compiler's disassembly
with relocations, executable sections or imports. In this case the
comparison applies only to the two standalone emissions. Matching CPU
names alone cannot establish that two target machines have identical
features. `machine.same_machine_output` compares these observations
between O2 and O3. The object digest separately covers all bytes.
The harness never runs either replay object. Execution samples from
`--runs` always belong to the linked program built by the Verum CLI.

### When a textual replay differs

Parsing printed IR can produce a different object even when LLVM prints
the same IR again. Keep that result in the record. For a stronger control,
capture both dumps with `VERUM_DUMP_PRE_PASS=1` and `VERUM_DUMP_IR=1` in
a separate clean build. Recreate the compiler's bitcode round trip and
run the traced passes with the original target settings, including the
optimization level of the machine used for those passes.

For each emission, start fresh from the pre-pass input. Compare the full
optimized IR bytes to the CLI dump and pass the live module directly to
the emitter. Vary only the machine used for that last step. Require the
control object to match the CLI object byte for byte, including all
relocations. If it matches, link both variants identically, verify imports
and outputs, and alternate the run order. Report the linker and target
environment of that experiment separately from normal CLI builds.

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
