#![cfg(feature = "codegen")]

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

use verum_common::List;
use verum_vbc::{
    Instruction, Reg, VbcModule,
    bytecode::encode_instructions,
    deserialize::deserialize_module_validated,
    instruction::CubicalSubOpcode,
    interpreter::Interpreter,
    module::{FunctionDescriptor, FunctionId},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

#[test]
fn published_interval_operations_compute_all_endpoint_pairs() {
    let source = stdlib_client::module(
        include_str!("fixtures/cubical_interval.symbols"),
        include_str!("fixtures/cubical_interval.vr"),
    );
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let interval = module.types.iter().find(|ty| {
            module.get_string(ty.name) == Some("I")
                && ty.origin_module.and_then(|id| module.get_string(id)) == Some("core.math.hott")
        }).expect("declared interval owner");
        assert!(interval.alias_target.is_none());
        assert_eq!(interval.alias_storage_target(), Some(&TypeRef::Concrete(TypeId::I64)));
        let entry = module.find_function_by_name("public_interval.main").unwrap();
        let equal = module.find_function_by_name("core.math.cubical.interval_eq").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
        use verum_vbc::Value;
        for operands in [
            [Value::from_i64(0), Value::from_i64(19)],
            [Value::from_bool(true), Value::from_i64(1)],
        ] {
            let error = vm.execute_function_with_args(equal, &operands).unwrap_err();
            assert!(error.to_string().contains("invalid cubical interval coordinate"), "{error}");
        }
    }
}

fn operation_image(operation: u8, inputs: &[Instruction], arguments: &[u16]) -> VbcModule {
    let mut module = VbcModule::new("interval_input".into());
    let mut instructions: List<_> = inputs.iter().cloned().collect();
    instructions.push(Instruction::CubicalExtended {
        sub_op: operation,
        dst: Reg(2),
        args: arguments.iter().copied().map(Reg).collect(),
    });
    instructions.push(Instruction::Ret { value: Reg(2) });
    encode_instructions(&instructions, &mut module.bytecode);
    let mut entry = FunctionDescriptor::new(module.intern_string("interval_input.main"));
    entry.id = FunctionId(0);
    entry.register_count = 3;
    entry.bytecode_length = module.bytecode.len() as u32;
    entry.return_type = TypeRef::Concrete(TypeId::I64);
    module.add_function(entry);
    module.header.function_table_count = 1;
    module
}

#[test]
fn cubical_instructions_refuse_invalid_coordinates_and_bytecode_operands() {
    use CubicalSubOpcode::{IntervalI0, IntervalJoin, IntervalMeet, IntervalRev};
    let inputs = [
        Instruction::LoadI { dst: Reg(0), value: 0 },
        Instruction::LoadI { dst: Reg(1), value: 17 },
    ];
    for (operation, args) in [(IntervalRev, &[1][..]), (IntervalMeet, &[1, 0]), (IntervalJoin, &[0, 1])] {
        let module = operation_image(operation.to_byte(), &inputs, args);
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            let error = vm.execute_function(FunctionId(0)).unwrap_err();
            assert!(error.to_string().contains("invalid cubical interval coordinate"), "{error}");
        }
    }
    for (operation, args, expected) in [
        (IntervalMeet.to_byte(), &[0][..], "operand count"),
        (IntervalI0.to_byte(), &[0], "operand count"),
        (0xff, &[], "unknown cubical operation"),
        (IntervalRev.to_byte(), &[3], "out of bounds"),
    ] {
        let module = operation_image(operation, &inputs, args);
        let error = verum_vbc::validate::validate_module(&module).unwrap_err();
        assert!(error.to_string().contains(expected), "{error}");
    }
}

#[test]
fn interval_value_cannot_supply_glue_evidence_after_validated_round_trip() {
    use verum_vbc::interpreter::InterpreterError;

    let source = stdlib_client::module(
        include_str!("fixtures/cubical_interval.symbols"),
        r#"
            module cubical_client;
            mount core.math.hott.{I, i0};
            mount core.math.cubical.rev;
            fn endpoint() -> I { rev(i0) }
            fn unproved(value: I) -> I { @builtin_unglue(value) }
        "#,
    );
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for image in [source, wire] {
        let endpoint = image.find_function_by_name("cubical_client.endpoint").unwrap();
        let unproved = image.find_function_by_name("cubical_client.unproved").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let value = vm.execute_function(endpoint).unwrap();
        assert_eq!(value.try_as_i64(), Some(1));
        let error = vm.execute_function_with_args(unproved, &[value]).unwrap_err();
        assert!(
            matches!(&error, InterpreterError::Panic { message } if message.contains("@builtin_unglue")),
            "{error:?}"
        );
    }
}

#[test]
fn real_hott_and_cubical_modules_compile_with_dependent_storage_and_reject_invalid_formals() {
    use verum_ast::{
        FileId, ItemKind,
        source_signature::{PureWriteEvidence, set_pure_write_evidence},
    };
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::{ItemFailurePolicy, VbcCodegen};

    #[path = "support/selected_stdlib.rs"]
    mod selected_stdlib;

    let symbols = concat!(
        "mod.vr prelude\n",
        "base/mod.vr mount:Heap mount:Clone mount:Copy mount:Result\n",
        "base/result.vr Result\n",
        "base/protocols.vr Clone Copy\n",
        "mem/header.vr HEADER_SIZE GEN_OFFSET EPOCH_CAPS_OFFSET\n",
        "intrinsics/atomic.vr atomic_load_u32 ORDERING_ACQUIRE\n",
        "base/memory.vr Heap Heap<T>.as_ref Heap<T>.validate_cbgr Heap<T>.header_generation Heap<T>.current_epoch\n",
        "math/logic.vr Void absurd\n",
        "math/hott.vr *\n",
        "math/cubical.vr *",
    );
    let mut units: verum_common::List<_> = symbols
        .lines()
        .enumerate()
        .map(|(index, line)| {
            let (path, names) = line.split_once(' ').unwrap();
            let mut unit = selected_stdlib::source_unit(path, names, index);
            // This direct parser fixture supplies only the pure-write markers
            // needed for structural VBC validation. It does not run inference
            // of callable result conditions for publication.
            for item in &mut unit.items {
                if let ItemKind::Function(func) = &mut item.kind {
                    let evidence = PureWriteEvidence::supplied(func);
                    set_pure_write_evidence(func, evidence);
                }
            }
            unit
        })
        .collect();
    let parser = FastParser::new();
    units.push(
        parser
            .parse_module_str("module cubical_smoke; fn main() -> Int { 0 }", FileId::new(100))
            .unwrap(),
    );
    let inputs: verum_common::List<_> = units.iter().collect();
    let mut codegen = VbcCodegen::new();
    codegen.initialize();
    codegen.collect_unit_declarations(&inputs).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(&inputs, ItemFailurePolicy::Strict)
        .unwrap();
    let mut module = codegen.finalize_module().unwrap();
    module.resolve_protocol_dispatch();
    verum_vbc::validate::validate_module(&module).unwrap();
    // Check the source site and the entry path of the actual stdlib body.
    let sites: List<_> = codegen.ctx_mut().unavailable_operations.iter()
        .filter(|site| site.operation.as_str() == "@builtin_unglue")
        .collect();
    assert_eq!(sites.len(), 1, "{sites:?}");
    assert_eq!(sites[0].module.as_str(), "core.math.cubical");
    assert_eq!(sites[0].function.as_str(), "unglue");
    let source = include_str!("../../../core/math/cubical.vr");
    assert!(source[sites[0].offset as usize..].starts_with("@builtin_unglue"));
    let id = module.find_function_by_name("core.math.cubical.unglue").unwrap();
    let entry = module.get_function(id).unwrap();
    let start = entry.bytecode_offset as usize;
    let body = verum_vbc::bytecode::decode_instructions(
        &module.bytecode[start..start + entry.bytecode_length as usize],
    ).unwrap();
    let first = body.iter().find(|op| !matches!(op, Instruction::TryBegin { .. }));
    let Some(Instruction::Panic { message_id }) = first else {
        panic!("unglue must refuse before producing any result: {body:?}");
    };
    assert_eq!(
        module.get_string(verum_vbc::types::StringId(*message_id)),
        Some("meta-function `@builtin_unglue` has no implementation"),
    );

    // A pure callback passed to equiv_from_contr_map can escape inside Equiv.
    // The parser alone cannot certify the returned callable environment.
    let id = module.find_function_by_name("core.math.hott.equiv_from_contr_map").unwrap();
    let signature = module.get_function(id).unwrap().source_signature.as_ref().unwrap();
    assert!(verum_ast::source_signature::needs_pure_callable_results(signature));
    assert!(verum_ast::source_signature::checked_callable_results(signature).is_none());
    let bytes = serialize_module(&module).unwrap();
    let error = deserialize_module_validated(&bytes).unwrap_err();
    assert!(
        matches!(&error, verum_vbc::VbcError::Deserialization(reason)
            if reason.contains("pure callable result requirements missing")),
        "{error:?}"
    );
    for expected in [
        "core.math.hott.transport",
        "core.math.hott.fiber",
        "core.math.hott.equiv_from_contr_map",
        "core.math.hott.ua_inv",
        "core.math.hott.propext",
        "core.math.hott.sigma_path",
        "core.math.hott.sigma_path_fst",
        "core.math.cubical.comp",
        "core.math.cubical.unglue",
        "core.math.cubical.connection_and",
        "core.math.cubical.connection_or",
    ] {
        assert!(
            module.find_function_by_name(expected).is_some(),
            "missing compiled stdlib function `{expected}`"
        );
    }

    // Negative controls: undeclared path carrier, undeclared dependent family,
    // wrong value-arg arity, non-indexed nominal value app, undeclared universe
    // level, and non-empty fn context must all still refuse.
    for bad in [
        "fn bad_path(a: Int, b: Int, p: Path<Undeclared>(a, b)) -> Int { 1 }",
        "fn bad_app(x: Undeclared(1)) -> Int { 1 }",
        "type Plain is { v: Int }; fn bad_non_indexed(x: Plain(1)) -> Int { 1 }",
        "public type Route<A>(a: A, b: A) is @builtin_path; fn bad_arity(p: Route<Int>(1)) -> Int { 1 }",
        "fn bad_level(t: Type(undeclared_level)) -> Int { 1 }",
        "context Gate { fn open(); } fn bad_ctx(f: fn(Int) -> Int using [Gate]) -> Int { 1 }",
    ] {
        let ast = parser.parse_module_str(bad, FileId::new(9)).unwrap();
        let err = VbcCodegen::new().compile_module(&ast).unwrap_err();
        let msg = err.to_string();
        assert!(
            msg.contains("owned parameter requires a complete declaration")
                || msg.contains("unbound or wrong-kind universe binder"),
            "{bad}: {err}"
        );
    }
}

#[test]
fn refined_local_reassignment_and_irrefutable_uppercase_let_shadow_colliding_variants() {
    use verum_ast::FileId;
    use verum_fast_parser::VerumParser;
    use verum_vbc::{codegen::VbcCodegen, validate::validate_module};
    let parser = VerumParser::new();

    // Positive 1: mutable local initialized from refined-return function can be reassigned,
    // while refined local still refuses unconstrained generic transfer (negative control below).
    let refined_reassign = r#"
        fn pow_mod(base: Int, exp: Int{>= 0}, m: Int{> 0}) -> Int{>= 0} {
            let mut res = 1;
            let mut b = base % m;
            let mut e = exp;
            while e > 0 {
                if e % 2 == 1 { res = (res * b) % m; }
                b = (b * b) % m;
                e = e / 2;
            }
            res
        }
        fn check_mr(n: Int{> 1}) -> Bool {
            let mut x = pow_mod(2, n - 1, n);
            x = pow_mod(x, 2, n);
            x == 1
        }
    "#;
    let ast = parser.parse_module_str(refined_reassign, FileId::new(10)).unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    validate_module(&module).unwrap();

    // Negative control 1: bare refined local still refuses unconstrained generic `id<T>(x)`.
    let refined_generic_bad = r#"
        fn id<T>(x: T) -> T { x }
        fn positive(n: Int) -> Int{>= 0} { if n < 0 { 0 } else { n } }
        fn leak(n: Int) -> Int {
            let x = positive(n);
            id(x)
        }
    "#;
    let ast = parser.parse_module_str(refined_generic_bad, FileId::new(11)).unwrap();
    assert!(
        VbcCodegen::new().compile_module(&ast).is_err(),
        "refined local must still refuse unconstrained generic transfer"
    );

    // Positive 2: irrefutable uppercase `let C = ...` shadows ambiguous bare enum variants `C`.
    let uppercase_let_ok = r#"
        type Abi is C | Rust;
        type Repr is C | Packed;
        type Pair is { a: Int, c: Int };
        fn make_pair() -> Pair { Pair { a: 1, c: 2 } }
        fn use_upper() -> Int {
            let C: Pair = make_pair();
            let C2 = make_pair();
            C.c + C2.a
        }
    "#;
    let ast = parser.parse_module_str(uppercase_let_ok, FileId::new(12)).unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    validate_module(&module).unwrap();

    // Negative control 2: bare `C` without a local binding still fails with E431.
    let bare_c_ambiguous = r#"
        type Abi is C | Rust;
        type Repr is C | Packed;
        fn bad() -> Int {
            let x = C;
            0
        }
    "#;
    let ast = parser.parse_module_str(bare_c_ambiguous, FileId::new(13)).unwrap();
    let err = VbcCodegen::new().compile_module(&ast).unwrap_err();
    assert!(
        err.to_string().contains("E431") && err.to_string().contains("bare constructor 'C'"),
        "expected E431 ambiguous bare constructor for unbound C, got: {err}"
    );
}
