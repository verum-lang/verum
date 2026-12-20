//! Generic `zeroed` and `uninit` intrinsics carry declared storage layouts across
//! VBC bytecode, archives, monomorphization, and Tier-0 execution (T5346).
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    ArchiveBuilder, FunctionId, Instruction, Value, VbcModule,
    bytecode::{decode_instruction, decode_instructions, encode_instruction},
    codegen::{CodegenConfig, CodegenError, ItemFailurePolicy, VbcCodegen},
    instruction::Reg,
    interpreter::Interpreter,
    mono::BytecodeSpecializer,
    types::{CbgrTier, Mutability, TypeId, TypeRef},
};

fn compile(source: &str) -> Result<VbcModule, CodegenError> {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut options = CodegenConfig::new("probe");
    options.strict_codegen = true;
    VbcCodegen::with_config(options).compile_module(&ast)
}

fn reopen(module: &VbcModule) -> VbcModule {
    let mut builder = ArchiveBuilder::new().with_compression();
    builder.add_module(&module.name, module, &[]).unwrap();
    builder.finish().load_module_by_index(0).unwrap()
}

fn entry(module: &VbcModule, name: &str) -> FunctionId {
    module
        .functions
        .iter()
        .find(|f| module.get_string(f.name).and_then(|n| n.rsplit('.').next()) == Some(name))
        .unwrap_or_else(|| panic!("missing function {name}"))
        .id
}

fn run_fn(module: &VbcModule, name: &str) -> Value {
    let id = entry(module, name);
    let mut interp = Interpreter::new(Arc::new(module.clone()));
    interp
        .execute_function(id)
        .unwrap_or_else(|e| panic!("execute {name} failed: {e:?}"))
}

#[test]
fn mounted_core_zeroed_and_uninit_carry_array_record_and_slot_layouts() {
    let memory_src = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../core/intrinsics/memory.vr"
    ));
    let mut memory_mod = Parser::new(memory_src).parse_module().unwrap();
    memory_mod.items.retain(|item| {
        matches!(&item.kind, verum_ast::ItemKind::Module(decl) if decl.items.is_none())
            || matches!(
                &item.kind,
                verum_ast::ItemKind::Function(f)
                    if matches!(f.name.name.as_str(), "zeroed" | "uninit")
            )
    });

    let client = Parser::new(
        r#"
        module probe;
        mount core.intrinsics.memory.{zeroed, uninit};

        type BoxedUninit<T> is { value: T };

        fn mk_zero<T>() -> T { unsafe { @intrinsic("zeroed") } }
        fn mk_uninit<T>() -> T { unsafe { @intrinsic("uninit") } }

        fn test_mounted_zeroed_explicit() -> Int {
            let a = unsafe { zeroed<[Byte; 2]>() };
            (a[0] as Int) * 100 + (a[1] as Int) + 7
        }

        fn test_mounted_zeroed_contextual() -> Int {
            let mut a: [Byte; 2] = unsafe { zeroed() };
            let init_sum = (a[0] as Int) + (a[1] as Int);
            a[0] = 19_u8;
            a[1] = 23_u8;
            init_sum * 1000 + (a[0] as Int) + (a[1] as Int)
        }

        fn test_mounted_uninit_write_read() -> Int {
            let mut a: [Byte; 2] = unsafe { uninit() };
            a[0] = 11_u8;
            a[1] = 31_u8;
            (a[0] as Int) + (a[1] as Int)
        }

        fn test_user_generic_wrapper_bytes() -> Int {
            let mut a = mk_zero<[Byte; 2]>();
            let init_sum = (a[0] as Int) + (a[1] as Int);
            a[0] = 5_u8;
            a[1] = 9_u8;
            let mut b = mk_uninit<[Byte; 2]>();
            b[0] = 2_u8;
            b[1] = 4_u8;
            init_sum * 100 + (a[0] as Int) + (a[1] as Int) + (b[0] as Int) + (b[1] as Int)
        }

        fn test_typed_int_array_zeroed() -> Int {
            let mut xs = unsafe { zeroed<[Int; 3]>() };
            let init = xs[0] + xs[1] + xs[2];
            xs[0] = 10;
            xs[1] = 20;
            xs[2] = 30;
            init * 100 + xs[0] + xs[1] + xs[2]
        }

        fn test_record_maybe_uninit_zeroed() -> Int {
            let mut u = unsafe { zeroed<BoxedUninit<Int>>() };
            let before = u.value;
            u.value = 88;
            before * 100 + u.value
        }

        fn test_slot_array_raw_ptrs_zeroed() -> Int {
            let mut ptrs = unsafe { zeroed<[&unsafe Byte; 4]>() };
            let mut count = 0;
            if (ptrs[0] as Int) == 0 { count = count + 1; }
            if (ptrs[3] as Int) == 0 { count = count + 1; }
            count
        }
    "#,
    )
    .parse_module()
    .unwrap();

    let units = List::from_iter([&memory_mod, &client]);
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("probe"));
    cg.register_stdlib_intrinsics();
    cg.collect_unit_declarations(&units).unwrap();
    cg.resolve_pending_imports();
    cg.compile_unit_items(&units, ItemFailurePolicy::Strict)
        .unwrap();
    let module = cg.finalize_module_from_state().unwrap();

    for image in [module.clone(), reopen(&module)] {
        // Generic stdlib bodies must emit InitMemory carrying Generic(0), never scalar placeholders.
        for name in ["zeroed", "uninit"] {
            let f = image.get_function(entry(&image, name)).unwrap();
            let start = f.bytecode_offset as usize;
            let ops = decode_instructions(&image.bytecode[start..start + f.bytecode_length as usize])
                .unwrap();
            assert!(
                ops.iter().any(|op| matches!(
                    op,
                    Instruction::InitMemory { zeroed, type_ref, .. }
                        if *zeroed == (name == "zeroed") && type_ref.is_generic()
                )),
                "{name} must emit generic InitMemory, got: {ops:?}"
            );
        }

        assert_eq!(run_fn(&image, "test_mounted_zeroed_explicit").as_i64(), 7);
        assert_eq!(run_fn(&image, "test_mounted_zeroed_contextual").as_i64(), 42);
        assert_eq!(run_fn(&image, "test_mounted_uninit_write_read").as_i64(), 42);
        assert_eq!(run_fn(&image, "test_user_generic_wrapper_bytes").as_i64(), 20);
        assert_eq!(run_fn(&image, "test_typed_int_array_zeroed").as_i64(), 60);
        assert_eq!(run_fn(&image, "test_record_maybe_uninit_zeroed").as_i64(), 88);
        assert_eq!(run_fn(&image, "test_slot_array_raw_ptrs_zeroed").as_i64(), 2);
    }
}

#[test]
fn unsupported_layouts_are_refused_and_ordinary_names_are_not_hijacked() {
    // Direct @intrinsic("zeroed") with managed CBGR reference must fail compile-time validation.
    let err = compile(
        r#"
        fn bad_ref() -> &Int { unsafe { @intrinsic("zeroed") } }
        "#,
    )
    .expect_err("zeroed<&Int> must be rejected before execution");
    assert!(
        err.to_string().contains("managed CBGR references"),
        "unexpected error: {err}"
    );

    // Direct @intrinsic("zeroed") with Text must fail compile-time validation.
    let err_text = compile(
        r#"
        fn bad_text() -> Text { unsafe { @intrinsic("zeroed") } }
        "#,
    )
    .expect_err("zeroed<Text> must be rejected before execution");
    assert!(
        err_text.to_string().contains("managed"),
        "unexpected error: {err_text}"
    );

    // Generic call with unsupported concrete type must fail specialization and Tier-0 execution.
    let module = compile(
        r#"
        fn mk<T>() -> T { unsafe { @intrinsic("zeroed") } }
        fn call_bad_text() -> Text { mk<Text>() }
        fn zeroed() -> Int { 123 }
        fn uninit() -> Int { 456 }
        fn call_ordinary_names() -> Int { zeroed() + uninit() }
        "#,
    )
    .expect("generic wrapper and ordinary functions compile");

    // Ordinary user functions named `zeroed` / `uninit` must NOT be hijacked.
    assert_eq!(run_fn(&module, "call_ordinary_names").as_i64(), 579);

    // Tier-0 execution of `mk<Text>()` must fail cleanly rather than returning 0/Unit.
    let bad_id = entry(&module, "call_bad_text");
    let mut interp = Interpreter::new(Arc::new(module.clone()));
    let runtime_err = interp
        .execute_function(bad_id)
        .expect_err("mk<Text>() must fail at runtime");
    assert!(
        format!("{runtime_err:?}").contains("managed"),
        "unexpected runtime error: {runtime_err:?}"
    );

    // Monomorphization of `mk<T>` for `&Int` must fail before execution.
    let mk_desc = module.get_function(entry(&module, "mk")).unwrap();
    let bad_ref_ty = TypeRef::Reference {
        inner: Box::new(TypeRef::Concrete(TypeId::INT)),
        mutability: Mutability::Immutable,
        tier: CbgrTier::Tier0,
    };
    let subst = verum_vbc::mono::TypeSubstitution::new(&mk_desc.type_params, &[bad_ref_ty.clone()]);
    let graph = verum_vbc::mono::InstantiationGraph::new();
    let mut spec = BytecodeSpecializer::new(&module, &subst, &graph);
    let spec_err = spec
        .specialize(mk_desc, &[bad_ref_ty])
        .expect_err("specializing InitMemory<&Int> must fail");
    assert!(
        spec_err.to_string().contains("managed CBGR references"),
        "unexpected specialization error: {spec_err}"
    );
}

#[test]
fn init_memory_wire_roundtrip_and_invalid_flag_rejection() {
    let instr = Instruction::InitMemory {
        dst: Reg(3),
        type_ref: TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::U8)),
            length: 2,
        },
        zeroed: true,
    };
    let mut bytes = Vec::new();
    encode_instruction(&instr, &mut bytes);
    let mut offset = 0;
    let decoded = decode_instruction(&bytes, &mut offset).unwrap();
    assert_eq!(decoded, instr);
    assert_eq!(offset, bytes.len());

    // Mutate the zeroed flag byte (index 3: [0x1F, 0x6C, reg=3, zeroed=1, ...]) to invalid 2.
    bytes[3] = 2;
    let mut bad_offset = 0;
    assert!(
        decode_instruction(&bytes, &mut bad_offset).is_err(),
        "invalid zeroed flag must be rejected during decode"
    );
}
