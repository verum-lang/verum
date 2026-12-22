#![cfg(feature = "codegen")]

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

use stdlib_client::selected_stdlib;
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
        (CubicalSubOpcode::PathRefl.to_byte(), &[][..], "operand count"),
        (CubicalSubOpcode::PathRefl.to_byte(), &[0, 1], "operand count"),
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
    assert!(sites.is_empty(), "{sites:?}");
    let id = module.find_function_by_name("core.math.cubical.unglue").unwrap();
    let entry = module.get_function(id).unwrap();
    let start = entry.bytecode_offset as usize;
    let body = verum_vbc::bytecode::decode_instructions(
        &module.bytecode[start..start + entry.bytecode_length as usize],
    ).unwrap();
    assert!(matches!(&entry.params[3].type_ref, TypeRef::Instantiated { base, args }
        if args.len() == 1 && module.types.iter().any(|ty| ty.id == *base
            && module.get_string(ty.name) == Some("Glue"))), "{:?}", entry.params);
    assert!(body.iter().any(|op| matches!(op, Instruction::CubicalExtended { sub_op, args, .. }
        if *sub_op == CubicalSubOpcode::Unglue.to_byte() && args.len() == 1)), "{body:?}");
    assert!(!body.iter().any(|op| matches!(op, Instruction::Panic { .. })), "{body:?}");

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

#[test]
fn checked_empty_graph_keeps_its_base_across_calls_and_archive_reload() {
    use verum_vbc::Value;
    let source = stdlib_client::module(
        "math/hott.vr I",
        r#"
            module graph;
            mount core.math.hott.I;
            type Rel<X,Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
            type Join<A>(p:I,f:pure fn(I)->Type,r:fn(j:I)->Rel<f(j),A>) is @builtin_glue;
            fn make(t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),Int>,x:Int)
                -> Join<Int>(@builtin_i0,t,e) { @builtin_glue_empty(@builtin_i0,t,e,x) }
            fn read(t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),Int>,g:Join<Int>(@builtin_i0,t,e))
                -> Int { @builtin_unglue(g) }
            fn local(t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),Int>,x:Int) -> Int {
                let val = @builtin_glue_empty(@builtin_i0(),t,e,x);
                @builtin_unglue(val)
            }
        "#,
    );
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    let mut previous = None;
    for module in [source, wire] {
        let make = module.find_function_by_name("graph.make").unwrap();
        let read = module.find_function_by_name("graph.read").unwrap();
        let local = module.find_function_by_name("graph.local").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        // Empty graphs cannot use the callbacks. No function ever needs to
        // run to supply boundary data when the system has no walls.
        let args = |payload| [Value::unit(), Value::unit(), payload];
        for number in [37, -905, 0, 1] {
            let base = Value::from_i64(number);
            let graph = vm.call(make, &args(base)).unwrap();
            assert_ne!(graph, base);
            assert_eq!(vm.call(read, &args(graph)).unwrap(), base);
            assert_eq!(vm.call(read, &args(graph)).unwrap(), base);
            assert_eq!(vm.call(local, &args(base)).unwrap(), base);
            if let Some(stale) = previous.take() {
                assert!(vm.call(read, &args(stale)).is_err());
            }
        }
        for forged in [Value::from_bool(false), Value::from_i64(0), Value::unit()] {
            let error = vm.call(read, &args(forged)).unwrap_err();
            assert!(error.to_string().contains("checked Glue graph"), "{error}");
        }
        previous = Some(vm.call(make, &args(Value::from_i64(9))).unwrap());
    }
}

#[test]
fn empty_glue_owns_its_record_and_projects_independent_values() {
    use verum_vbc::Value;
    let source = stdlib_client::module(
        "math/hott.vr I",
        r#"
            module graph_cells;
            mount core.math.hott.I;
            type Rel<X,Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
            type Join<A>(p:I,f:pure fn(I)->Type,r:fn(j:I)->Rel<f(j),A>) is @builtin_glue;
            type Cell is { n: Int };
            fn change_source(t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),Cell>) -> Int {
                let mut x = Cell { n: 7 };
                let g = @builtin_glue_empty(@builtin_i0,t,e,x);
                x.n = 81;
                let y: Cell = @builtin_unglue(g);
                x.n * 100 + y.n
            }
            fn change_projection(t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),Cell>) -> Int {
                let x = Cell { n: 7 };
                let g = @builtin_glue_empty(@builtin_i0,t,e,x);
                let mut y: Cell = @builtin_unglue(g);
                y.n = 81;
                let z: Cell = @builtin_unglue(g);
                y.n * 10000 + x.n * 100 + z.n
            }
        "#,
    );
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let change_source = module.find_function_by_name("graph_cells.change_source").unwrap();
        let change_projection = module.find_function_by_name("graph_cells.change_projection").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        let args = [Value::unit(), Value::unit()];
        // Observe the write as well as the untouched values. A missing field
        // assignment must not masquerade as an independent copy.
        assert_eq!(vm.call(change_source, &args).unwrap().try_as_i64(), Some(81 * 100 + 7));
        assert_eq!(
            vm.call(change_projection, &args).unwrap().try_as_i64(),
            Some(81 * 10000 + 7 * 100 + 7)
        );
    }
}

#[test]
fn generic_unglue_requires_evidence_for_the_selected_carrier() {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_vbc::codegen::VbcCodegen;

    let source = r#"
        type I is @builtin_interval;
        type Rel<X,Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
        type Join<A>(p:I,f:pure fn(I)->Type,r:fn(j:I)->Rel<f(j),A>) is @builtin_glue;
        fn unglue<A>(p:I,t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),A>,g:Join<A>(p,t,e)) -> A {
            @builtin_unglue(g)
        }
        fn read(t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),Int>,other:fn(j:I)->Rel<t(j),Bool>,
                g:Join<Int>(@builtin_i0,t,e)) -> Int {
            unglue<Int>(@builtin_i0,t,e,g)
        }
    "#;
    let compile = |text: &str| {
        let ast = FastParser::new().parse_module_str(text, FileId::new(100)).unwrap();
        VbcCodegen::new().compile_module(&ast)
    };
    let valid = compile(source).unwrap();
    verum_vbc::validate::validate_module(&valid).unwrap();
    // Both evidence callbacks are well formed. Only the third operand
    // changes, keeping the graph declaration and explicit witness fixed.
    let wrong = source.replace("unglue<Int>(@builtin_i0,t,e,g)", "unglue<Int>(@builtin_i0,t,other,g)");
    assert!(compile(&wrong).is_err(), "Bool evidence supplied for explicit Int carrier");
}

#[test]
fn glue_instructions_require_their_wire_revision() {
    use verum_vbc::archive::{ArchiveBuilder, read_archive, write_archive};

    let previous = verum_vbc::format::CUBICAL_GLUE_VERSION - 1;
    let check_loaders = |image: &VbcModule, allowed: bool| {
        // The serializer always writes the current minor. Change only the
        // header, then create an archive with a valid member checksum.
        let mut wire = serialize_module(image).unwrap();
        wire[6..8].copy_from_slice(&previous.to_le_bytes());
        let standalone = deserialize_module_validated(&wire);
        let mut builder = ArchiveBuilder::new();
        builder.add_module_data("interval_input", wire, &[]).unwrap();
        let mut bytes = List::new();
        write_archive(&builder.finish(), &mut bytes).unwrap();
        let archive = read_archive(std::io::Cursor::new(bytes)).unwrap();
        for result in [standalone, archive.load_module("interval_input")] {
            if allowed {
                assert_eq!(result.unwrap().header.version_minor, previous);
            } else {
                let error = result.unwrap_err();
                assert!(error.to_string().contains("VBC 2.151"), "{error}");
            }
        }
    };
    let mut old = operation_image(CubicalSubOpcode::IntervalI0.to_byte(), &[], &[]);
    check_loaders(&old, true);
    old.header.version_minor = previous;
    verum_vbc::validate::validate_module(&old).unwrap();
    for (op, regs) in [
        (CubicalSubOpcode::GlueEmpty, &[0, 1][..]),
        (CubicalSubOpcode::Unglue, &[0][..]),
    ] {
        let mut image = operation_image(op.to_byte(), &[], regs);
        verum_vbc::validate::validate_module(&image).unwrap();
        check_loaders(&image, false);
        image.header.version_minor = previous;
        let error = verum_vbc::validate::validate_module(&image).unwrap_err();
        assert!(error.to_string().contains("VBC 2.151"), "{error}");
    }
}

#[test]
fn cubical_endpoints_check_the_entire_integer() {
    use CubicalSubOpcode::{GlueEmpty, IntervalRev, Unglue};
    use verum_vbc::{Value, module::ParamDescriptor};
    let reverse = operation_image(IntervalRev.to_byte(), &[], &[0]);
    let graph = [
        Instruction::LoadI {
            dst: Reg(1),
            value: 73,
        },
        Instruction::CubicalExtended {
            sub_op: GlueEmpty.to_byte(),
            dst: Reg(1),
            args: [Reg(0), Reg(1)].into_iter().collect(),
        },
    ];
    let glue = operation_image(Unglue.to_byte(), &graph, &[1]);
    for (mut image, zero_result, one_result, message) in [
        (reverse, 1, Some(0), "invalid cubical interval coordinate"),
        (glue, 73, None, "requires i0"),
    ] {
        let face = ParamDescriptor {
            name: image.intern_string("face"),
            type_ref: TypeRef::Concrete(TypeId::I64),
            ..Default::default()
        };
        let entry = image.get_function_mut(FunctionId(0)).unwrap();
        entry.params.push(face);
        let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
        let mut vm = Interpreter::try_new_validated(wire.into()).unwrap();
        let mut evaluate = |face| vm.execute_function_with_args(FunctionId(0), &[face]);
        for face in [Value::from_i64(0), Value::from_i128_raw(0)] {
            assert_eq!(evaluate(face).unwrap().try_as_i64(), Some(zero_result));
        }
        for face in [Value::from_i64(1), Value::from_i128_raw(1)] {
            match one_result {
                Some(value) => assert_eq!(evaluate(face).unwrap().try_as_i64(), Some(value)),
                None => assert!(evaluate(face).unwrap_err().to_string().contains(message)),
            }
        }
        let last_index = (1_u64 << 44) - 1;
        for face in [
            Value::from_bool(false),
            Value::from_i128_raw(1_u128 << 64),
            Value::from_i128_raw((1_u128 << 64) | 1),
            Value::from_bits(Value::from_i64(i64::MAX).bits() | last_index),
            Value::from_bits(Value::from_i128_raw(0).bits() | last_index),
        ] {
            let error = evaluate(face).unwrap_err();
            assert!(error.to_string().contains(message), "{error}");
        }
    }
}

#[test]
fn glue_formation_refuses_nonempty_faces_and_malformed_operands() {
    let op = CubicalSubOpcode::GlueEmpty.to_byte();
    for face in [1, 2, -1] {
        let instructions = [
            Instruction::LoadI { dst: Reg(0), value: face },
            Instruction::LoadI { dst: Reg(1), value: 17 },
        ];
        let image = operation_image(op, &instructions, &[0, 1]);
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        let error = vm.execute_function(FunctionId(0)).unwrap_err();
        assert!(error.to_string().contains("requires i0"), "{error}");
    }
    for (operation, operands) in [(op, &[0][..]), (CubicalSubOpcode::Unglue.to_byte(), &[0, 1])] {
        let image = operation_image(operation, &[], operands);
        let err = verum_vbc::validate::validate_module(&image).unwrap_err();
        assert!(err.to_string().contains("operand count"), "{err}");
    }
}

// Returning Equiv also returns pure callables. Obtain its publication
// evidence from the type checker, including the original module identities.
fn checked_graph_client(text: &str) -> List<verum_ast::Module> {
    use verum_ast::FileId;
    use verum_common::Text;
    use verum_fast_parser::FastParser;
    use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
    let mut units = List::new();
    let mut registry = ModuleRegistry::new();
    for (index, (owner, path, names)) in [
        ("core.math.hott", "math/hott.vr", "I HottPath IsEquiv Equiv refl ap equiv_id"),
        ("core.math.cubical", "math/cubical.vr", "Glue unglue"),
    ].into_iter().enumerate() {
        let mut unit = selected_stdlib::source_unit(path, names, index);
        // The identity equivalence supplies pure callable fields. Check the
        // actual supplier before publishing it to the dependent client.
        if owner == "core.math.hott" {
            // The selected declarations are self-contained. The module's
            // imports of Void, absurd, Clone and Copy serve omitted items.
            unit.items.retain(|item| !matches!(item.kind, verum_ast::ItemKind::Mount(_)));
            let mut supplier = verum_types::TypeChecker::new();
            supplier.set_current_cog("core");
            supplier.set_current_module_path(owner);
            supplier.register_primitives();
            supplier.register_builtins();
            let mut errors = List::new();
            let preparation = supplier.with_prepared_module(&unit, |checker| {
                errors.extend(checker.check_prepared_module_bodies(&unit));
            });
            errors.extend(preparation);
            errors.extend(supplier.take_deferred_errors());
            assert!(errors.is_empty(), "{errors:?}");
            assert!(supplier.diagnostic_sources().is_empty(), "{:?}", supplier.diagnostic_sources());
            supplier.commit_resolved_call_targets(&mut unit);
        }
        let path = ModulePath::from_str(owner);
        let id = registry.allocate_id();
        let mut info = ModuleInfo::new(id, path.clone(), unit.clone(), unit.file_id, Text::new());
        info.exports = extract_exports_from_module(&unit, id, &path).unwrap();
        registry.register(info);
        units.push(unit);
    }
    let mut client = FastParser::new().parse_module_str(text, FileId::new(100)).unwrap();
    let mut checker = verum_types::TypeChecker::new();
    checker.set_current_module_path("published_graph");
    checker.set_module_registry_direct(registry);
    checker.register_primitives();
    checker.register_builtins();
    let mut errors = List::new();
    let preparation = checker.with_prepared_module(&client, |checker| {
        errors.extend(checker.check_prepared_module_bodies(&client));
    });
    errors.extend(preparation);
    errors.extend(checker.take_deferred_errors());
    assert!(errors.is_empty(), "{errors:?}");
    assert!(checker.diagnostic_sources().is_empty(), "{:?}", checker.diagnostic_sources());
    checker.commit_resolved_call_targets(&mut client);
    units.push(client);
    units
}

#[test]
fn closed_glue_executes_with_source_equivalence_after_wire_round_trip() {
    check_closed_glue(include_str!("fixtures/closed_glue.vr"));
}

#[test]
fn closed_glue_with_explicit_dependent_closure_result() {
    check_closed_glue(&include_str!("fixtures/closed_glue.vr")
        .replace("|j:I| {", "|j:I| -> Equiv<family(j),Int> {"));
}

fn check_closed_glue(source_text: &str) {
    use verum_vbc::codegen::{ItemFailurePolicy, VbcCodegen};
    let units = checked_graph_client(source_text);
    let inputs: List<_> = units.iter().collect();
    let mut cg = VbcCodegen::new();
    cg.initialize();
    cg.collect_unit_declarations(&inputs).unwrap();
    cg.resolve_pending_imports();
    cg.compile_unit_items(&inputs, ItemFailurePolicy::Strict).unwrap();
    let source = cg.finalize_module().unwrap();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let entry = module.find_function_by_name("published_graph.main").unwrap();
        // The empty face never invokes either closure. A successful VM result
        // alone therefore cannot establish that native copies are well typed.
        let main = module.get_function(entry).unwrap();
        let offset = main.bytecode_offset as usize;
        let body = verum_vbc::bytecode::decode_instructions(
            &module.bytecode[offset..offset + main.bytecode_length as usize],
        ).unwrap();
        let producers: List<_> = body.iter().filter_map(|instruction| {
            let Instruction::NewClosure { func_id, captures, lexical_types, .. } = instruction else {
                return None;
            };
            Some(module.resolve_callable_producer(
                FunctionId(*func_id), captures.len(), lexical_types,
            ).unwrap().signature)
        }).collect();
        assert_eq!(producers.len(), 2);
        for name in ["published_graph.pack", "published_graph.read"] {
            let callee = module.get_function(module.find_function_by_name(name).unwrap()).unwrap();
            for (index, producer) in producers.iter().enumerate() {
                let expected = &callee.params[index].type_ref;
                module.validate_callable_contract(producer, expected)
                    .unwrap_or_else(|error| panic!("{name}[{index}] {producer:?} vs {expected:?}: {error}"));
                assert!(module.validate_callable_contract(&producers[1 - index], expected).is_err());
            }
        }
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.call(entry, &[]).unwrap(), verum_vbc::Value::from_i64(73));
    }
}

#[test]
fn published_unglue_projects_a_checked_graph_after_archive_round_trip() {
    use verum_vbc::Value;
    let units = checked_graph_client(
        r#"
            module published_graph;
            mount core.math.hott.{I, Equiv};
            mount core.math.cubical.{Glue, unglue};
            // The host passes the erased ABI of t and e (Type occupies
            // Unit). Both must survive handoff without being invoked on i0.
            fn family(j:I) -> () { panic("unexpected family evaluation") }
            fn evidence(j:I) -> Equiv<(),Int> { panic("unexpected evidence evaluation") }
            fn pack(t:pure fn(I)->Type,e:fn(j:I)->Equiv<t(j),Int>,x:Int)
                -> Glue<Int>(@builtin_i0,t,e) { @builtin_glue_empty(@builtin_i0,t,e,x) }
            fn read(t:pure fn(I)->Type,e:fn(j:I)->Equiv<t(j),Int>,g:Glue<Int>(@builtin_i0,t,e)) -> Int {
                unglue<Int>(@builtin_i0,t,e,g)
            }
        "#,
    );
    use verum_vbc::codegen::{ItemFailurePolicy, VbcCodegen};
    let inputs: List<_> = units.iter().collect();
    let mut cg = VbcCodegen::new();
    cg.initialize();
    cg.collect_unit_declarations(&inputs).unwrap();
    cg.resolve_pending_imports();
    cg.compile_unit_items(&inputs, ItemFailurePolicy::Strict).unwrap();
    let source = cg.finalize_module().unwrap();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let pack = module.find_function_by_name("published_graph.pack").unwrap();
        let project = module.find_function_by_name("published_graph.read").unwrap();
        for name in ["published_graph.family", "published_graph.evidence"] {
            let entry = module.get_function(module.find_function_by_name(name).unwrap()).unwrap();
            assert!(entry.semantic_callable_signature().is_some(),
                "{name}: {:?} -> {:?}", entry.semantic_parameter_types(), entry.semantic_return);
        }
        let family = Value::from_function(module.find_function_by_name("published_graph.family").unwrap());
        let evidence = Value::from_function(module.find_function_by_name("published_graph.evidence").unwrap());
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        for n in [42, -79] {
            let base = Value::from_i64(n);
            let graph = vm.call(pack, &[family, evidence, base]).unwrap();
            assert_eq!(vm.call(project, &[family, evidence, graph]).unwrap(), base);
            let error = vm.call(project, &[family, evidence, base]).unwrap_err();
            assert!(error.to_string().contains("checked Glue graph"), "{error}");
        }
    }
}
