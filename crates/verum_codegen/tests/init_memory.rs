//! Tier-1 LLVM lowering for `Instruction::InitMemory` across packed arrays,
//! slot arrays, records, tuples, scalars, and unsupported-layout refusal (T5346).
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    ArchiveBuilder, Instruction, VbcModule,
    bytecode::{decode_instructions, jump_offsets_to_instr_indices},
    codegen::VbcCodegen,
    types::{CbgrTier, Mutability, TypeId, TypeRef},
};

fn build_wire_module(source: &str) -> VbcModule {
    let ast = Parser::new(source).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let mut archive = ArchiveBuilder::new().with_compression();
    archive.add_module(&module.name, &module, &[]).unwrap();
    let mut image = archive.finish().load_module_by_index(0).unwrap();
    for f in &mut image.functions {
        let start = f.bytecode_offset as usize;
        let mut code =
            decode_instructions(&image.bytecode[start..start + f.bytecode_length as usize])
                .unwrap();
        jump_offsets_to_instr_indices(&mut code);
        f.instructions = Some(code);
    }
    image
}

#[test]
fn init_memory_lowers_packed_arrays_slot_arrays_records_and_tuples_cleanly() {
    let source = r#"
        type Pair is { a: Int, b: Float };

        fn zero_bytes() -> [Byte; 2] { unsafe { @intrinsic("zeroed") } }
        fn uninit_bytes() -> [Byte; 4] { unsafe { @intrinsic("uninit") } }
        fn zero_ints() -> [Int; 3] { unsafe { @intrinsic("zeroed") } }
        fn zero_ptrs() -> [&unsafe Byte; 4] { unsafe { @intrinsic("zeroed") } }
        fn zero_record() -> Pair { unsafe { @intrinsic("zeroed") } }
        fn zero_tuple() -> (Int, Bool) { unsafe { @intrinsic("zeroed") } }

        fn read_returned_zero_bytes() -> Int {
            let a: [Byte; 2] = zero_bytes();
            (a[0] as Int) + (a[1] as Int)
        }
    "#;
    let image = build_wire_module(source);
    for target in ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"] {
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("init_memory")
                .with_debug_info(false)
                .with_target(target),
        );
        lowering.lower_module(&image).unwrap();
        lowering.module().verify().unwrap();

        for name in ["zero_bytes", "uninit_bytes", "zero_ints"] {
            let ir = lowering
                .module()
                .get_function(name)
                .unwrap()
                .print_to_string()
                .to_string();
            assert!(
                ir.contains("@verum_cbgr_allocate") && ir.contains("@llvm.memset.p0.i64"),
                "{target}/{name} must allocate and zero packed array buffer, got:\n{ir}"
            );
        }

        let reader_ir = lowering
            .module()
            .get_function("read_returned_zero_bytes")
            .unwrap()
            .print_to_string()
            .to_string();
        assert!(
            reader_ir.contains("@zero_bytes"),
            "{target}/read_returned_zero_bytes must call zero_bytes:\n{reader_ir}"
        );
    }
}

#[test]
fn forged_unsupported_init_memory_layout_is_refused_in_tier1() {
    let source = r#"
        fn make_bytes() -> [Byte; 2] { unsafe { @intrinsic("zeroed") } }
    "#;
    for forged in [
        TypeRef::Concrete(TypeId::TEXT),
        TypeRef::Reference {
            inner: Box::new(TypeRef::Concrete(TypeId::INT)),
            mutability: Mutability::Immutable,
            tier: CbgrTier::Tier0,
        },
    ] {
        let mut image = build_wire_module(source);
        let mut patched = 0;
        for f in &mut image.functions {
            for op in f.instructions.iter_mut().flatten() {
                if let Instruction::InitMemory { type_ref, .. } = op {
                    *type_ref = forged.clone();
                    patched += 1;
                }
            }
        }
        assert_eq!(patched, 1);
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("forged_init").with_target("x86_64-unknown-linux-gnu"),
        );
        let err = lowering
            .lower_module(&image)
            .expect_err("forged unsupported InitMemory must be refused");
        assert!(
            err.to_string().contains("managed"),
            "unexpected lowering error: {err}"
        );
    }
}

#[test]
fn generic_init_memory_template_lowers_to_runtime_witness_refusal_stub() {
    let source = r#"
        fn generic_zeroed<T>() -> T { unsafe { @intrinsic("zeroed") } }
        fn generic_uninit<T>() -> T { unsafe { @intrinsic("uninit") } }
        fn concrete_bytes() -> [Byte; 2] { unsafe { @intrinsic("zeroed") } }
    "#;
    let image = build_wire_module(source);
    for target in ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"] {
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("generic_init_memory")
                .with_debug_info(false)
                .with_target(target),
        );
        lowering.lower_module(&image).unwrap();
        lowering.module().verify().unwrap();

        for name in ["generic_zeroed", "generic_uninit"] {
            let ir = lowering
                .module()
                .get_function(name)
                .unwrap()
                .print_to_string()
                .to_string();
            assert!(
                ir.contains("unreachable") && ir.contains("verum_panic"),
                "{target}/{name} must lower generic template to runtime witness-refusal abort:\n{ir}"
            );
        }
        let concrete_ir = lowering
            .module()
            .get_function("concrete_bytes")
            .unwrap()
            .print_to_string()
            .to_string();
        assert!(
            concrete_ir.contains("@verum_cbgr_allocate")
                && concrete_ir.contains("@llvm.memset.p0.i64"),
            "{target}/concrete_bytes must still lower concrete packed allocation:\n{concrete_ir}"
        );
    }
}

#[test]
fn t5656_monomorphized_slot_array_zeroed_propagates_list_fact_into_ref_slice() {
    let source = r#"
        unsafe fn zeroed<T>() -> T { @intrinsic("zeroed") }

        fn main() -> Int {
            let ptrs: [&unsafe Byte; 4] = unsafe { zeroed<[&unsafe Byte; 4]>() };
            if ptrs.len() == 4 { 73 } else { 1 }
        }
    "#;
    let wire = source_image::module(source);
    let image = source_image::specialize(wire.clone());
    let context = Context::create();
    let config = LoweringConfig::debug("t5656_slot_array_ref_slice").with_debug_info(false);
    let mut lowering = VbcToLlvmLowering::new(&context, config);
    lowering.lower_module(&image).expect("SlotArray zeroed into RefSlice must lower");
    lowering.module().verify().unwrap();
    source_image::run_module(wire, |_| {});
}
