//! A gradient guard changes recording policy while retaining the genuine numeric tape.
#![cfg(feature = "codegen")]

use verum_common::Shared;
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, Reg, VbcModule,
    bytecode::encode_instructions,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    format::GRAD_RECORDING_GUARD_VERSION,
    instruction::{MlSubOpcode, Opcode},
    interpreter::Interpreter,
    module::FunctionDescriptor,
    serialize::serialize_module,
    validate::validate_module,
};

fn compiled() -> VbcModule {
    let source = r#"
        module guards;
        fn register_pair() -> Int { @vbc(GRAD_CUSTOM, 13, 17) }
        fn curve(x: Float) -> Float {
            let quiet: Int = @vbc(GRAD_SCOPE_PUSH, false);
            let detached = x*x;
            let active: Int = @vbc(GRAD_SCOPE_PUSH, true);
            let tracked = x*x;
            @vbc(GRAD_SCOPE_POP, active);
            let inferred: Int = @vbc(GRAD_SCOPE_PUSH_INFERENCE);
            let nested: Int = @vbc(GRAD_SCOPE_PUSH, true);
            let fixed = 3.0*x;
            @vbc(GRAD_SCOPE_POP, nested);
            @vbc(GRAD_SCOPE_POP, inferred);
            @vbc(GRAD_SCOPE_POP, quiet);
            detached + tracked + fixed + 2.0*x
        }
        fn reverse() -> Float {
            let x = -3.0;
            @vbc(GRAD_BEGIN, x);
            let out: Float = curve(x);
            let tape: Int = @vbc(GRAD_END, out);
            @vbc(GRAD_BACKWARD, tape, 1.0)
        }
        fn forward() -> Float {
            let x = 4.0;
            let scope: Int = @vbc(JVP_BEGIN, x, -2.0);
            let out: Float = curve(x);
            @vbc(JVP_END, scope, out)
        }
        fn fail() -> Int { throw 7; }
        fn recovered() -> Float {
            let x = 4.0;
            let tape: Int = @vbc(JVP_BEGIN, x, -2.0);
            let outer: Int = @vbc(GRAD_SCOPE_PUSH, false);
            let value = try {
                let active: Int = @vbc(GRAD_SCOPE_PUSH, true);
                let inferred: Int = @vbc(GRAD_SCOPE_PUSH_INFERENCE);
                fail()
            } recover { _ => 17 };
            let detached = x*x;
            @vbc(GRAD_SCOPE_POP, outer);
            let out = detached + 3.0*x;
            @vbc(JVP_END, tape, out)
        }
        fn out_of_order() {
            let first: Int = @vbc(GRAD_SCOPE_PUSH, false);
            let second: Int = @vbc(GRAD_SCOPE_PUSH_INFERENCE);
            @vbc(GRAD_SCOPE_POP, first);
        }
        fn stale() {
            let first: Int = @vbc(GRAD_SCOPE_PUSH, false);
            @vbc(GRAD_SCOPE_POP, first);
            let second: Int = @vbc(GRAD_SCOPE_PUSH, true);
            @vbc(GRAD_SCOPE_POP, first);
        }
        fn overflow() {
            for i in 0..257 { @vbc(GRAD_SCOPE_PUSH_INFERENCE); }
        }
    "#;
    let unit = Parser::new(source).parse_module().unwrap();
    let units = [("guards", &unit)];
    let mut code = VbcCodegen::with_config(CodegenConfig::new("guards"));
    code.initialize();
    code.collect_owned_unit_declarations(&units).unwrap();
    code.resolve_pending_imports();
    code.compile_owned_unit_items(&units, ItemFailurePolicy::Strict)
        .unwrap();
    code.finalize_module().unwrap()
}

#[test]
fn independent_tape_and_policy_stacks_survive_failures_and_wire_roundtrips() {
    let source = compiled();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let module = Shared::new(module);
        let mut vm = Interpreter::try_new_validated(module.clone().into_arc()).unwrap();
        let id = |name| {
            module
                .find_function_by_name(&format!("guards.{name}"))
                .unwrap()
        };
        assert_eq!(
            vm.execute_function(id("recovered")).unwrap().try_as_f64(),
            Some(-6.0)
        );
        for (invalid, what) in [
            ("out_of_order", "innermost"),
            ("stale", "innermost"),
            ("overflow", "nesting"),
        ] {
            let error = vm.execute_function(id(invalid)).unwrap_err();
            assert!(error.to_string().contains(what), "{error}");
            assert_eq!(
                vm.execute_function(id("reverse")).unwrap().try_as_f64(),
                Some(-4.0)
            );
            assert_eq!(
                vm.execute_function(id("forward")).unwrap().try_as_f64(),
                Some(-20.0)
            );
        }
    }
}

fn wire_operation(op: MlSubOpcode, regs: &[u8], minor: u16) -> VbcModule {
    let mut module = VbcModule::new("guard_encoding".into());
    let name = module.intern_string("guard_encoding.run");
    let mut data = vec![op as u8];
    verum_vbc::encoding::encode_varint(regs.len() as u64, &mut data);
    data.extend_from_slice(regs);
    encode_instructions(
        &[
            Instruction::Raw {
                opcode: Opcode::MlExtended,
                data,
            },
            Instruction::Ret { value: Reg(0) },
        ],
        &mut module.bytecode,
    );
    module.add_function(FunctionDescriptor {
        name,
        register_count: 2,
        bytecode_length: module.bytecode.len() as u32,
        ..Default::default()
    });
    module.header.function_table_count = module.functions.len() as u32;
    module.header.version_minor = minor;
    module
}

#[test]
fn every_guard_checks_its_own_floor_and_exact_operand_list() {
    for (op, regs) in [
        (MlSubOpcode::GradScopePush, &[0, 1][..]),
        (MlSubOpcode::GradScopeInference, &[1][..]),
        (MlSubOpcode::GradScopePop, &[1, 0][..]),
    ] {
        let minor = GRAD_RECORDING_GUARD_VERSION;
        validate_module(&wire_operation(op, regs, minor)).unwrap();
        let mut old = serialize_module(&wire_operation(op, regs, minor)).unwrap();
        old[6..8].copy_from_slice(&(minor - 1).to_le_bytes());
        assert!(
            deserialize_module_validated(&old)
                .unwrap_err()
                .to_string()
                .contains("2.123")
        );
        let mut extra = regs.to_vec();
        extra.push(0);
        let mut outside = regs.to_vec();
        outside[0] = 2;
        for malformed in [&regs[..regs.len() - 1], &extra, &outside] {
            assert!(
                validate_module(&wire_operation(op, malformed, minor)).is_err(),
                "{op:?} {malformed:?}"
            );
        }
    }
}

#[test]
fn unregistered_ml_operations_cannot_reach_execution() {
    let mut module = wire_operation(
        MlSubOpcode::GradScopeInference,
        &[0],
        GRAD_RECORDING_GUARD_VERSION,
    );
    let unregistered = (0..=u8::MAX)
        .find(|byte| MlSubOpcode::from_byte(*byte).is_none())
        .unwrap();
    module.bytecode[1] = unregistered;
    let bytes = serialize_module(&module).unwrap();
    let rejected = deserialize_module_validated(&bytes).unwrap_err();
    assert!(rejected.to_string().contains("unknown ML sub-opcode"));
}

#[test]
fn a_custom_registration_consumes_exactly_its_two_arguments() {
    use verum_vbc::intrinsics::{lookup_intrinsic, registry::{CodegenStrategy, InlineSequenceId}};

    for name in ["GRAD_GET_VJP_RULE", "GRAD_GET_JVP_RULE"] {
        assert!(lookup_intrinsic(name).is_none());
    }
    let registration = lookup_intrinsic("GRAD_CUSTOM").unwrap().intrinsic;
    assert_eq!(registration.param_count, 2);
    assert!(matches!(
        registration.strategy,
        CodegenStrategy::InlineSequence(InlineSequenceId::GradCustom)
    ));
    let compiled = compiled();
    let wire = deserialize_module_validated(&serialize_module(&compiled).unwrap()).unwrap();
    let id = wire.find_function_by_name("guards.register_pair").unwrap();
    let mut vm = Interpreter::try_new_validated(Shared::new(wire).into_arc()).unwrap();
    assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(0));

    let module = |regs: &[u8]| wire_operation(MlSubOpcode::GradCustom, regs, GRAD_RECORDING_GUARD_VERSION);
    let valid = module(&[0, 0, 1]);
    validate_module(&valid).unwrap();
    deserialize_module_validated(&serialize_module(&valid).unwrap()).unwrap();
    // Each short envelope is immediately followed by a real Ret.
    for regs in [&[0, 1][..], &[0, 1, 0x80], &[0, 1, 0, 1], &[0, 2, 1], &[0, 0x80, 1, 0]] {
        assert!(validate_module(&module(regs)).is_err(), "{regs:?}");
    }
}
