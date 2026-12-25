# Historical LLVM crash reports

The files here preserve reduced explanations of crashes found in earlier
toolchains. They are excluded from the SDK build. The build requires the
unmodified release commit pinned in [llvm.toml](../llvm/llvm.toml).
Applying an old patch or copying individual libraries into an installation
invalidates that identity.

Use [the SDK build](../CONTRIBUTING.md) and the Verum native regression
tests to reproduce suspected regressions against the current upstream
sources. Verify both instruction selection and optimized object emission
before changing a target-specific optimization restriction.

| Patch | Affected lib | Why |
|---|---|---|
| 0001-simplifycfg-lockstep-guard | libLLVMTransformUtils.a | sinkCommonCodeFromPredecessors null-deref: profitability scans stepped LockstepReverseIterator past exhaustion (debug-instr skip asymmetry) and dereferenced `(*LRI)[0]` blind — crashed every affected `write_to_file` (SIMPLIFYCFG-SINK-NULL-1, task #21). Guards keep the optimization on; sinking fewer instructions is always sound. |
| 0002-aarch64-tti-detached-instr | libLLVMAArch64CodeGen.a | shouldConsiderAddressTypePromotion took the LLVMContext through `I.getParent()->getParent()` — null-deref when CodeGenPrepare::optimizeExt consults TTI for a transiently detached instruction. The value type's own context is identical and always valid (CODEGENPREP-TTI-DETACHED-1, task #21 layer 3). |
| 0003-aarch64-disable-globalisel-default | libLLVMAArch64CodeGen.a | `EnableGlobalISelAtO` cl::init(0)→(-1): at OptLevel::None upstream enables GlobalISel, whose RegBankSelect null-derefs on valid Verum IR. SelectionDAG is the mature backend Verum targets; None then uses SelDAG + RegAllocFast. Combined with the emitter being pinned to None (native_codegen), this sidesteps BOTH the GISel bug and the RegAllocGreedy/SplitEditor::finish crash at O1+ (task #21). |
