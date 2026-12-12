//! Verify the native lowering itself without executing generated code.
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    ArchiveBuilder,
    bytecode::{decode_instructions, encode_instruction, jump_offsets_to_instr_indices},
    codegen::VbcCodegen,
    instruction::{AtomicRmwOp as Op, Instruction as I, Reg},
    module::{FunctionDescriptor, VbcModule},
};

fn reopen(module: &VbcModule) -> VbcModule {
    let mut builder = ArchiveBuilder::new().with_compression();
    builder.add_module(&module.name, module, &[]).unwrap();
    let mut m = builder.finish().load_module_by_index(0).unwrap();
    for f in &mut m.functions {
        let start = f.bytecode_offset as usize;
        let mut body =
            decode_instructions(&m.bytecode[start..start + f.bytecode_length as usize]).unwrap();
        jump_offsets_to_instr_indices(&mut body);
        f.instructions = Some(body);
    }
    m
}

#[test]
fn every_native_update_is_one_ordered_rmw_at_its_storage_width() {
    let operations = [
        ("add", Op::Add),
        ("sub", Op::Sub),
        ("and", Op::And),
        ("or", Op::Or),
        ("xor", Op::Xor),
        ("xchg", Op::Xchg),
        ("max", Op::Max),
        ("min", Op::Min),
        ("umax", Op::UMax),
        ("umin", Op::UMin),
        ("nand", Op::Nand),
    ];
    let mut m = VbcModule::new("atomic".into());
    let mut f = FunctionDescriptor::new(m.intern_string("atomic_probe"));
    for instruction in [
        I::LoadI {
            dst: Reg(128),
            value: 65536,
        },
        I::LoadI {
            dst: Reg(129),
            value: -1,
        },
    ] {
        encode_instruction(&instruction, &mut m.bytecode);
    }
    for (_, op) in operations {
        for width in [1, 2, 4, 8] {
            encode_instruction(
                &op.encode(Reg(130), Reg(128), Reg(129), width),
                &mut m.bytecode,
            );
        }
    }
    encode_instruction(&I::RetV, &mut m.bytecode);
    f.register_count = 131;
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("atomic").with_debug_info(false),
    );
    lowering.lower_module(&reopen(&m)).unwrap();
    lowering.module().verify().unwrap();
    let ir = lowering
        .module()
        .get_function("atomic_probe")
        .unwrap()
        .print_to_string()
        .to_string();
    assert!(!ir.contains("cmpxchg"), "{ir}");
    assert_eq!(
        ir.matches("atomicrmw ").count(),
        operations.len() * 4,
        "{ir}"
    );
    for (name, _) in operations {
        for bits in [8, 16, 32, 64] {
            let count = ir
                .lines()
                .filter(|line| {
                    line.contains(&format!("atomicrmw {name} "))
                        && line.contains(&format!(", i{bits} "))
                        && line.contains("seq_cst")
                })
                .count();
            assert_eq!(count, 1, "{name}/i{bits}: {ir}");
        }
    }
}

#[test]
fn comparison_sign_and_old_value_extension_are_independent() {
    let ast = Parser::new(
        r#"
        type Narrow is Int16;
        fn signed_old(p: &mut Narrow, x: Narrow, order: UInt8) -> Narrow {
            @intrinsic("atomicrmw_umax", p, x, order)
        }
        fn unsigned_old(p: &mut UInt16, x: UInt16, order: UInt8) -> UInt16 {
            @intrinsic("atomicrmw_min", p, x, order)
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let mut compiler = VbcCodegen::new();
    compiler.register_stdlib_intrinsics();
    let module = reopen(&compiler.compile_module(&ast).unwrap());
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("atomic").with_debug_info(false),
    );
    lowering.lower_module(&module).unwrap();
    lowering.module().verify().unwrap();
    for (name, op, signed) in [("signed_old", "umax", true), ("unsigned_old", "min", false)] {
        let ir = lowering
            .module()
            .get_function(name)
            .unwrap()
            .print_to_string()
            .to_string();
        let update = ir.lines().find(|line| line.contains("atomicrmw ")).unwrap();
        assert!(
            update.contains(&format!("atomicrmw {op} ")) && update.contains(", i16 "),
            "{ir}"
        );
        assert_eq!(ir.matches("atomicrmw ").count(), 1, "{ir}");
        assert_eq!(
            ir.contains("sext i16") || ir.contains("ashr i64"),
            signed,
            "{ir}"
        );
    }
}
