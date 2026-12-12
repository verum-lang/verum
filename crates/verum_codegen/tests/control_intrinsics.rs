//! Exercise the real VBC to LLVM path. Do not execute a hardware trap.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    bytecode::encode_instruction,
    instruction::{Instruction as I, Reg},
    module::{FunctionDescriptor, VbcModule},
};

#[test]
fn control_intrinsics_use_llvm_and_constant_prefetch_arguments() {
    let mut module = VbcModule::new("control".into());
    let mut main = FunctionDescriptor::new(module.intern_string("control_probe"));
    for instruction in [
        I::Nop,
        I::LoadTrue { dst: Reg(1) },
        I::Assume { cond: Reg(1) },
        I::LoadSmallI {
            dst: Reg(2),
            value: 0,
        },
        I::LoadSmallI {
            dst: Reg(3),
            value: 2,
        },
        I::Prefetch {
            addr: Reg(2),
            is_read: true,
            locality: Reg(3),
        },
        I::Prefetch {
            addr: Reg(2),
            is_read: false,
            locality: Reg(3),
        },
        I::DebugTrap,
        I::Trap,
    ] {
        encode_instruction(&instruction, &mut module.bytecode);
    }
    main.bytecode_length = module.bytecode.len() as u32;
    main.register_count = 4;
    // Native lowering takes decoded function bodies. Reopen the archive
    // and hydrate the same wire operations a client will execute.
    module.add_function(main);
    let mut builder = verum_vbc::archive::ArchiveBuilder::new().with_compression();
    builder.add_module("control", &module, &[]).unwrap();
    let mut module = builder.finish().load_module_by_index(0).unwrap();
    for function in &mut module.functions {
        let start = function.bytecode_offset as usize;
        let end = start + function.bytecode_length as usize;
        let mut instructions =
            verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end]).unwrap();
        verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut instructions);
        function.instructions = Some(instructions);
    }
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("control").with_debug_info(false),
    );
    lowering.lower_module(&module).unwrap();
    lowering.module().verify().unwrap();
    // Runtime helpers also use llvm.trap. Inspect only the test body.
    let probe = lowering.module().get_function("control_probe").unwrap();
    let ir = probe.print_to_string().to_string();
    assert!(
        probe.count_basic_blocks() > 0,
        "missing function body: {ir}"
    );
    for target in ["llvm.trap", "llvm.debugtrap", "llvm.assume"] {
        assert!(
            ir.contains(&format!("call void @{target}(")),
            "missing {target}: {ir}"
        );
    }
    for access in 0..=1 {
        for locality in 0..=3 {
            let args = format!("i32 {access}, i32 {locality}, i32 1)");
            assert!(
                ir.lines()
                    .any(|line| line.contains("call void @llvm.prefetch") && line.contains(&args)),
                "missing {args}: {ir}"
            );
        }
    }
}
