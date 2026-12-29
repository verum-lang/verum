//! Regression tests for T1328: a static `CallM` on a nominal type whose
//! method descriptor exists with `bytecode_length == 0` must fail loudly as a
//! bodyless stub instead of silently falling through to arg-0 slice dispatch.

use std::sync::Arc;
use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::instruction::{Instruction, Reg, RegRange};
use verum_vbc::interpreter::{Interpreter, InterpreterError};
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::types::{TypeDescriptor, TypeId, TypeKind, TypeRef};

#[test]
fn static_call_on_bodyless_nominal_descriptor_refuses_silently_misdispatching_on_arg0() {
    let mut module = VbcModule::new("t1328_stub_refusal".to_string());

    let oid_id = TypeId(TypeId::FIRST_USER);
    let mut oid = TypeDescriptor::default();
    oid.id = oid_id;
    oid.name = module.intern_string("Oid");
    oid.origin_module = Some(module.intern_string("core.security.x509.oid"));
    oid.kind = TypeKind::Record;
    module.add_type(oid);

    // Bodyless stub for `Oid.from` (reproduces what an archive closure miss
    // used to leave in the function table: bytecode_length == 0).
    let mut stub = FunctionDescriptor::new(module.intern_string("Oid.from"));
    stub.id = FunctionId(0);
    stub.register_count = 2;
    stub.bytecode_offset = 0;
    stub.bytecode_length = 0;
    module.add_function(stub);

    // `main`: LoadT r0 = Oid; LoadI r1 = 7; CallM r2 = r0.from(r1); RetV
    let from_sid = module.intern_string("from");
    let mut main_fn = FunctionDescriptor::new(module.intern_string("main"));
    main_fn.id = FunctionId(1);
    main_fn.register_count = 4;
    let mut code = Vec::new();
    encode_instructions_with_fixup(
        &[
            Instruction::LoadT {
                dst: Reg(0),
                type_ref: TypeRef::Concrete(oid_id),
            },
            Instruction::LoadSmallI {
                dst: Reg(1),
                value: 7,
            },
            Instruction::CallM {
                dst: Reg(2),
                receiver: Reg(0),
                method_id: from_sid.0,
                args: RegRange {
                    start: Reg(1),
                    count: 1,
                },
            },
            Instruction::RetV,
        ],
        &mut code,
    );
    main_fn.bytecode_offset = module.append_bytecode(&code);
    main_fn.bytecode_length = code.len() as u32;
    module.add_function(main_fn);

    module.header.type_table_count = module.types.len() as u32;
    module.header.function_table_count = module.functions.len() as u32;

    let mut interp = Interpreter::new(Arc::new(module));
    let err = interp
        .execute_function(FunctionId(1))
        .expect_err("bodyless Oid.from stub must fail loudly, never fall through to arg 0");
    match err {
        InterpreterError::Panic { message } => {
            assert!(
                message.contains("Oid.from") && message.contains("bodyless stub descriptor"),
                "expected bodyless stub refusal naming Oid.from, got: {message}"
            );
        }
        other => panic!("expected Panic(bodyless stub descriptor), got: {other:?}"),
    }
}

#[test]
fn repeated_static_calls_keep_receiver_and_table_order_across_a_large_suffix_bucket() {
    let mut module = VbcModule::new("static_names".into());
    let selector = module.intern_string("pick");
    let first = TypeId(TypeId::FIRST_USER);
    let second = TypeId(TypeId::FIRST_USER + 1);
    for (id, name) in [(first, "First"), (second, "Second")] {
        let mut ty = TypeDescriptor::default();
        ty.id = id;
        ty.name = module.intern_string(name);
        ty.kind = TypeKind::Record;
        module.add_type(ty);
    }
    let mut add = |name: &str, instructions: &[Instruction]| {
        let mut function = FunctionDescriptor::new(module.intern_string(name));
        function.id = FunctionId(module.functions.len() as u32);
        function.register_count = 3;
        function.bytecode_offset = module.bytecode.len() as u32;
        function.bytecode_length =
            encode_instructions_with_fixup(instructions, &mut module.bytecode) as u32;
        module.add_function(function)
    };
    for _ in 0..12 {
        add(
            "ns.NotFirst.pick",
            &[
                Instruction::LoadSmallI {
                    dst: Reg(0),
                    value: 91,
                },
                Instruction::Ret { value: Reg(0) },
            ],
        );
    }
    add("old.First.pick", &[]);
    for (name, value) in [
        ("a.First.pick", 11),
        ("b.First.pick", 12),
        ("a.Second.pick", 21),
        ("Second.pick", 22),
    ] {
        add(
            name,
            &[
                Instruction::LoadSmallI { dst: Reg(0), value },
                Instruction::Ret { value: Reg(0) },
            ],
        );
    }
    let mut caller = |name, id| {
        add(
            name,
            &[
                Instruction::LoadT {
                    dst: Reg(0),
                    type_ref: TypeRef::Concrete(id),
                },
                Instruction::CallM {
                    dst: Reg(1),
                    receiver: Reg(0),
                    method_id: selector.0,
                    args: RegRange {
                        start: Reg(2),
                        count: 0,
                    },
                },
                Instruction::Ret { value: Reg(1) },
            ],
        )
    };
    let left = caller("left", first);
    let right = caller("right", second);
    module.header.type_table_count = module.types.len() as u32;
    module.header.function_table_count = module.functions.len() as u32;
    let mut vm = Interpreter::new(Arc::new(module));
    for _ in 0..3 {
        assert_eq!(vm.execute_function(left).unwrap().try_as_i64(), Some(11));
        assert_eq!(vm.execute_function(right).unwrap().try_as_i64(), Some(22));
    }
}
