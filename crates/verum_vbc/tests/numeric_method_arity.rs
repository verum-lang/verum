//! T6563. A primitive method may read only its own argument range.
//! A completed scalar call immediately precedes the method so a stray read
//! could otherwise depend on whether that call used physical registers.
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::RegRange,
    interpreter::{
        CbgrTarget, CbgrViolationKind, Interpreter, InterpreterConfig, InterpreterError,
        InterpreterImage,
    },
    module::{Constant, ParamDescriptor},
    serialize::serialize_module,
};

const CALLER: FunctionId = FunctionId(0);
const SOURCE: FunctionId = FunctionId(1);
const WIDTH: u16 = 4;

fn module(method: &str, args: RegRange, ty: TypeId) -> VbcModule {
    with_operands(method, args, ty, [])
}

fn with_operands(
    method: &str,
    args: RegRange,
    ty: TypeId,
    before: impl IntoIterator<Item = I>,
) -> VbcModule {
    let call = I::Call {
        dst: Reg(3),
        func_id: SOURCE.0,
        args: RegRange::default(),
    };
    method_entry(method, args, ty, std::iter::once(call).chain(before))
}

fn method_entry(
    method: &str,
    args: RegRange,
    ty: TypeId,
    before: impl IntoIterator<Item = I>,
) -> VbcModule {
    let mut m = VbcModule::new("orders".into());
    let mut caller = FunctionDescriptor::new(m.intern_string("choose"));
    caller.id = CALLER;
    caller.register_count = WIDTH;
    caller.return_type = TypeRef::Concrete(ty);
    for name in ["input", "left", "right"] {
        caller.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(ty),
            ..Default::default()
        });
    }
    let mut body = verum_common::List::new();
    for op in before {
        body.push(op);
    }
    body.push(I::CallM {
        dst: Reg(0),
        receiver: Reg(0),
        method_id: m.intern_string(method).0,
        args,
    });
    body.push(I::Ret { value: Reg(0) });
    caller.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    m.add_function(caller);
    m.add_constant(Constant::Float(-33.0));
    let mut source = FunctionDescriptor::new(m.intern_string("ordinary"));
    source.id = SOURCE;
    source.register_count = 1;
    source.return_type = TypeRef::Concrete(TypeId::FLOAT);
    source.bytecode_offset = m.bytecode.len() as u32;
    source.bytecode_length = encode_instructions_with_fixup(
        &[
            I::LoadK {
                dst: Reg(0),
                const_id: 0,
            },
            I::Ret { value: Reg(0) },
        ],
        &mut m.bytecode,
    ) as u32;
    m.add_function(source);
    m.header.function_table_count = m.functions.len() as u32;
    m
}

fn warmed(m: &VbcModule, counted: bool) -> Interpreter {
    let mut vm = InterpreterImage::decode(&serialize_module(m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.state.config.count_instructions = false;
    for _ in 0..2 {
        assert_eq!(
            vm.execute_function(SOURCE).unwrap().try_as_f64(),
            Some(-33.0)
        );
    }
    vm.state.config.count_instructions = counted;
    vm.state.global_instruction_count = 0;
    vm
}

fn rejected(mut vm: Interpreter, input: [Value; 3], diagnostic: &str) {
    let error = vm.execute_function_with_args(CALLER, &input).unwrap_err();
    assert!(
        matches!(&error, InterpreterError::InvalidOperand { message } if message.contains(diagnostic)),
        "{error:?}"
    );
    assert_eq!(vm.state.call_stack.depth(), 1);
    assert_eq!(vm.state.global_instruction_count, 4);
    for (idx, original) in input.into_iter().enumerate() {
        assert_eq!(vm.state.get_reg(Reg(idx as u16)).bits(), original.bits());
    }
    assert_eq!(vm.state.get_reg(Reg(3)).try_as_f64(), Some(-33.0));
}

#[test]
fn numeric_order_rejects_missing_extra_and_implicit_operands_after_a_return() {
    for (ty, values) in [
        (TypeId::INT, [5, 2, 9].map(Value::from_i64)),
        (TypeId::FLOAT, [5.0, 2.0, 9.0].map(Value::from_f64)),
    ] {
        for (method, arity) in [("min", 1), ("max", 1), ("clamp", 2)] {
            let diagnostic = format!("{method} expects {arity}");
            for (start, count) in [(WIDTH, 0), (1, arity - 1), (1, arity + 1)] {
                let m = module(method, RegRange::new(Reg(start), count), ty);
                for counted in [false, true] {
                    rejected(warmed(&m, counted), values, &diagnostic);
                }
            }
            let m = module(method, RegRange::new(Reg(1), arity), ty);
            let mut invalid = values;
            invalid[usize::from(arity)] = Value::from_bool(true);
            rejected(warmed(&m, false), invalid, "invalid operand");
        }
    }
}

#[test]
fn numeric_order_checks_the_full_window_on_unverified_assembly() {
    for (method, start, count) in [
        ("min", WIDTH, 1),
        ("max", u16::MAX, 1),
        ("clamp", WIDTH - 1, 2),
    ] {
        let m = module(method, RegRange::new(Reg(start), count), TypeId::FLOAT);
        assert!(InterpreterImage::decode(&serialize_module(&m).unwrap()).is_err());
        rejected(
            Interpreter::new(m.into()),
            [5.0, 2.0, 9.0].map(Value::from_f64),
            "live frame",
        );
    }
}

#[test]
fn selected_order_primitives_follow_integer_and_float_declarations() {
    for counted in [true, false] {
        for (method, count, expected) in [("min", 1, 5), ("max", 1, 9), ("clamp", 2, 9)] {
            let m = module(method, RegRange::new(Reg(1), count), TypeId::INT);
            let input = [5, 9, 2].map(Value::from_i64);
            assert_eq!(
                warmed(&m, counted)
                    .execute_function_with_args(CALLER, &input)
                    .unwrap()
                    .try_as_i64(),
                Some(expected)
            );
        }
        for (method, count, value, expected) in [
            ("min", 1, 5.5, 5.5),
            ("max", 1, 5.5, 9.0),
            ("clamp", 2, 5.5, 2.0),
            ("clamp", 2, f64::NAN, 2.0),
        ] {
            let m = module(method, RegRange::new(Reg(1), count), TypeId::FLOAT);
            let input = [
                Value::from_f64(value),
                Value::from_i64(9),
                Value::from_f64(2.0),
            ];
            assert_eq!(
                warmed(&m, counted)
                    .execute_function_with_args(CALLER, &input)
                    .unwrap()
                    .try_as_f64(),
                Some(expected)
            );
        }
    }
}

#[test]
fn numeric_operands_validate_arity_and_kind_before_computation() {
    for (ty, input, methods) in [
        (
            TypeId::INT,
            [5, 2, 9].map(Value::from_i64),
            &[
                "pow",
                "checked_mul",
                "Byte.wrapping_add",
                "Int32.rotate_left",
                "UInt64.gt",
                "in_range",
                "from_digit",
                "to_digit",
                "eq",
                "from_le_bytes",
            ][..],
        ),
        (
            TypeId::FLOAT,
            [5.0, 2.0, 9.0].map(Value::from_f64),
            &[
                "atan2",
                "log",
                "hypot",
                "pow",
                "powi",
                "eq",
                "from_be_bytes",
            ][..],
        ),
    ] {
        for &method in methods {
            let arity = if matches!(method, "in_range" | "from_digit") {
                2
            } else {
                1
            };
            let expected = format!("expects {arity} arguments");
            for (start, count) in [(WIDTH, 0), (1, arity - 1), (1, arity + 1)] {
                let m = module(method, RegRange::new(Reg(start), count), ty);
                rejected(warmed(&m, false), input, &expected);
            }
            let m = module(method, RegRange::new(Reg(1), arity), ty);
            let mut invalid = input;
            invalid[usize::from(arity)] = Value::from_bool(true);
            rejected(warmed(&m, false), invalid, "invalid operand");
        }
    }
}

#[test]
fn checked_primitive_operands_preserve_numeric_width_and_exponent_kind() {
    let one = RegRange::new(Reg(1), 1);
    for (method, lhs, rhs, expected) in [
        ("pow", 3, 4, 81),
        ("Byte.wrapping_add", 255, 2, 1),
        ("Int32.rotate_left", 0x4000_0000, 2, 1),
    ] {
        let m = module(method, one, TypeId::INT);
        let result = warmed(&m, false)
            .execute_function_with_args(CALLER, &[lhs, rhs, 0].map(Value::from_i64))
            .unwrap();
        assert_eq!(result.try_as_i64(), Some(expected), "{method}");
    }
    for (method, rhs, expected) in [
        ("pow", Value::from_f64(0.5), 2.0),
        ("powi", Value::from_i64(-1), 0.25),
        ("hypot", Value::from_i64(3), 5.0),
    ] {
        let m = module(method, one, TypeId::FLOAT);
        let result = warmed(&m, false)
            .execute_function_with_args(CALLER, &[Value::from_f64(4.0), rhs, Value::from_f64(0.0)])
            .unwrap();
        assert_eq!(result.try_as_f64(), Some(expected), "{method}");
    }
    let m = module("in_range", RegRange::new(Reg(1), 2), TypeId::INT);
    for (n, expected) in [(1, false), (2, true), (8, true), (9, false)] {
        let result = warmed(&m, false)
            .execute_function_with_args(CALLER, &[n, 2, 9].map(Value::from_i64))
            .unwrap();
        assert_eq!(result.try_as_bool(), Some(expected));
    }
}

#[test]
fn numeric_comparisons_resolve_the_borrowed_operand_after_window_validation() {
    for (method, ty, input, expected) in [
        ("gt", TypeId::INT, [-1, 1, 0].map(Value::from_i64), false),
        (
            "UInt64.gt",
            TypeId::INT,
            [-1, 1, 0].map(Value::from_i64),
            true,
        ),
        (
            "eq",
            TypeId::FLOAT,
            [3.0, 3.0, 0.0].map(Value::from_f64),
            true,
        ),
    ] {
        let m = with_operands(
            method,
            RegRange::new(Reg(2), 1),
            ty,
            [I::Ref {
                dst: Reg(2),
                src: Reg(1),
            }],
        );
        for counted in [true, false] {
            let value = warmed(&m, counted)
                .execute_function_with_args(CALLER, &input)
                .unwrap();
            assert_eq!(value.try_as_bool(), Some(expected), "{method}");
        }
    }
}

#[test]
fn comparisons_distinguish_a_write_from_a_new_register_lifetime() {
    let one = RegRange::new(Reg(2), 1);
    for (method, ty, input) in [
        ("eq", TypeId::INT, [5, 2, 0].map(Value::from_i64)),
        ("UInt64.eq", TypeId::INT, [-1, 2, 0].map(Value::from_i64)),
        ("eq", TypeId::FLOAT, [5.5, 2.0, 0.0].map(Value::from_f64)),
        ("eq", TypeId::BOOL, [true, false, true].map(Value::from_bool)),
    ] {
        let borrow = || I::Ref {
            dst: Reg(2),
            src: Reg(1),
        };
        let write = || I::Mov {
            dst: Reg(1),
            src: Reg(0),
        };
        let direct = module(method, RegRange::new(Reg(0), 1), ty);
        let same = with_operands(method, one, ty, [borrow(), write()]);
        let reused = with_operands(
            method,
            one,
            ty,
            [
                borrow(),
                I::DropTyped {
                    src: Reg(1),
                    type_ref: TypeRef::Concrete(ty),
                },
                write(),
            ],
        );
        for counted in [false, true] {
            for image in [&direct, &same] {
                let result = warmed(image, counted)
                    .execute_function_with_args(CALLER, &input)
                    .unwrap();
                assert_eq!(result.try_as_bool(), Some(true), "{method}");
            }
            let mut vm = warmed(&reused, counted);
            let error = vm.execute_function_with_args(CALLER, &input).unwrap_err();
            let InterpreterError::CbgrPanic { failure, .. } = error else {
                panic!("{method}: {error:?}");
            };
            assert_eq!(failure.kind, CbgrViolationKind::GenerationMismatch);
            assert_eq!(failure.target, CbgrTarget::Register(1));
            assert_eq!(vm.state.get_reg(Reg(0)).bits(), input[0].bits());
            assert_eq!(vm.state.get_reg(Reg(1)).bits(), input[0].bits());
        }
    }
}

// T6566. Reuse the slot for the same integer, so stale reads cannot be
// detected by comparing the previous and current payloads.
fn borrowed_number(method: &str, retired: bool, as_argument: bool) -> VbcModule {
    let mut prefix = verum_common::List::new();
    let (reference, args) = if as_argument {
        prefix.push(I::NewList {
            dst: Reg(0),
            capacity_hint: 1,
        });
        prefix.push(I::ListPush {
            list: Reg(0),
            val: Reg(1),
        });
        (Reg(2), RegRange::new(Reg(2), 1))
    } else {
        (Reg(0), RegRange::default())
    };
    prefix.push(I::Ref {
        dst: reference,
        src: Reg(1),
    });
    if retired {
        prefix.push(I::DropTyped {
            src: Reg(1),
            type_ref: TypeRef::Concrete(TypeId::INT),
        });
    }
    prefix.push(I::LoadI {
        dst: Reg(1),
        value: -7,
    });
    with_operands(method, args, TypeId::INT, prefix)
}

#[test]
fn receiver_and_list_argument_require_a_live_register_before_dereference() {
    let input = [0, -7, 0].map(Value::from_i64);
    for (method, expected, as_argument) in [
        ("clone", Value::from_i64(-7), false),
        ("abs", Value::from_i64(7), false),
        ("contains", Value::from_bool(true), true),
    ] {
        let live = borrowed_number(method, false, as_argument);
        let stale = borrowed_number(method, true, as_argument);
        for counted in [false, true] {
            let result = warmed(&live, counted)
                .execute_function_with_args(CALLER, &input)
                .unwrap();
            assert_eq!(result.bits(), expected.bits(), "{method}");
            let mut vm = warmed(&stale, counted);
            let error = vm.execute_function_with_args(CALLER, &input).unwrap_err();
            let InterpreterError::CbgrPanic { failure, .. } = error else {
                panic!("{method}: {error:?}");
            };
            assert_eq!(failure.kind, CbgrViolationKind::GenerationMismatch);
            assert_eq!(failure.target, CbgrTarget::Register(1));
            assert!(
                vm.state
                    .get_reg(if as_argument { Reg(2) } else { Reg(0) })
                    .is_cbgr_regref()
            );
            assert_eq!(vm.state.get_reg(Reg(1)).try_as_i64(), Some(-7));
        }
    }
}

#[test]
fn is_valid_observes_a_retired_register_without_dereferencing_it() {
    let input = [0, -7, 0].map(Value::from_i64);
    for retired in [false, true] {
        let m = borrowed_number("is_valid", retired, false);
        for counted in [false, true] {
            let value = warmed(&m, counted)
                .execute_function_with_args(CALLER, &input)
                .unwrap();
            assert_eq!(value.try_as_bool(), Some(!retired));
        }
    }
}

#[test]
fn comparison_opcodes_validate_each_hop_before_reading_a_reused_slot() {
    let input = [-7, -7, 0].map(Value::from_i64);
    for eq in [true, false] {
        for (a, b) in [(Reg(0), Reg(2)), (Reg(2), Reg(0))] {
            for retired in [false, true] {
                let mut prefix = verum_common::List::from_iter([
                    I::Ref {
                        dst: Reg(3),
                        src: Reg(1),
                    },
                    I::Ref {
                        dst: Reg(2),
                        src: Reg(3),
                    },
                ]);
                if retired {
                    prefix.push(I::DropTyped {
                        src: Reg(1),
                        type_ref: TypeRef::Concrete(TypeId::INT),
                    });
                }
                prefix.push(I::LoadI {
                    dst: Reg(1),
                    value: -7,
                });
                prefix.push(I::CmpG {
                    eq,
                    dst: Reg(3),
                    a,
                    b,
                    protocol_id: 0,
                });
                let m = with_operands("abs", RegRange::default(), TypeId::INT, prefix);
                for counted in [false, true] {
                    let mut vm = warmed(&m, counted);
                    let result = vm.execute_function_with_args(CALLER, &input);
                    if retired {
                        let Err(InterpreterError::CbgrPanic { failure, .. }) = result else {
                            panic!("eq={eq}, a={a:?}: {result:?}");
                        };
                        assert_eq!(failure.kind, CbgrViolationKind::GenerationMismatch);
                        assert_eq!(failure.target, CbgrTarget::Register(1));
                    } else {
                        assert_eq!(result.unwrap().try_as_i64(), Some(7));
                    }
                }
            }
        }
    }
}

#[test]
fn out_of_scope_references_allow_metadata_but_no_slot_access() {
    // Register 4 is outside the four-slot entry frame. The host can
    // supply this handle even when no child is currently active.
    let input = [
        Value::cbgr_regref(u32::from(WIDTH), 37, false),
        Value::from_i64(-7),
        Value::unit(),
    ];
    for counted in [false, true] {
        for enabled in [true, false] {
            for (method, expected) in [
                ("is_valid", Some(Value::from_bool(false))),
                ("stored_generation", Some(Value::from_i64(37))),
                ("clone", None),
                ("abs", None),
                ("close", None),
            ] {
                // A direct call may inspect implicit arguments before this method.
                let m = method_entry(method, RegRange::default(), TypeId::INT, []);
                let mut vm = warmed(&m, counted);
                vm.state.config.cbgr_enabled = enabled;
                let result = vm.execute_function_with_args(CALLER, &input);
                if let Some(expected) = expected {
                    assert_eq!(
                        result.as_ref().ok().map(|v| v.bits()),
                        Some(expected.bits()),
                        "{method} {result:?} depth={} steps={}",
                        vm.state.call_stack.depth(),
                        vm.state.global_instruction_count
                    );
                } else {
                    assert!(
                        matches!(&result, Err(InterpreterError::InvalidOperand { message })
                            if message == "reference is outside its register scope"),
                        "{method}: {result:?}"
                    );
                }
            }
        }
        // Explicitly disabling generation checks only affects live places.
        let mut vm = warmed(&borrowed_number("clone", true, false), counted);
        vm.state.config.cbgr_enabled = false;
        let value = vm
            .execute_function_with_args(CALLER, &[0, -7, 0].map(Value::from_i64))
            .unwrap();
        assert_eq!(value.try_as_i64(), Some(-7));
    }
}

#[test]
fn socket_receiver_checks_the_inner_reference_after_a_register_call() {
    let m = with_operands(
        "close",
        RegRange::default(),
        TypeId::INT,
        [
            I::Ref {
                dst: Reg(3),
                src: Reg(1),
            },
            I::Ref {
                dst: Reg(0),
                src: Reg(3),
            },
            I::DropTyped {
                src: Reg(1),
                type_ref: TypeRef::Concrete(TypeId::INT),
            },
            I::LoadI {
                dst: Reg(1),
                value: -7,
            },
        ],
    );
    for counted in [false, true] {
        let mut vm = warmed(&m, counted);
        let result = vm.execute_function_with_args(CALLER, &[0, -7, 0].map(Value::from_i64));
        assert!(
            matches!(&result, Err(InterpreterError::CbgrPanic { failure, .. })
            if failure.kind == CbgrViolationKind::GenerationMismatch
                && failure.target == CbgrTarget::Register(1)),
            "{result:?}"
        );
    }
}

// T6704. A one-argument select can be structurally valid VBC. The word
// adjacent to the declared range is live, but does not belong to the call.
#[test]
fn bool_select_cannot_read_an_undeclared_second_argument() {
    let m = module("select", RegRange::new(Reg(1), 1), TypeId::BOOL);
    for counted in [false, true] {
        for receiver in [false, true] {
            rejected(
                warmed(&m, counted),
                [receiver, false, true].map(Value::from_bool),
                "select expects 2",
            );
        }
    }
}

#[test]
fn bool_methods_require_the_whole_declared_window() {
    let input = [false, true, false].map(Value::from_bool);
    for (arity, methods) in [
        (0, &["to_int", "not", "hash_value", "clone", "to_text"][..]),
        (
            1,
            &[
                "and_then", "or_else", "xor", "eq", "ne", "lt", "le", "gt", "ge", "cmp",
            ][..],
        ),
        (2, &["select", "Bool.select"][..]),
    ] {
        for &method in methods {
            for count in [0, 1, 2, 3] {
                if count == arity {
                    continue;
                }
                let start = if count == 0 { WIDTH } else { 1 };
                let m = module(method, RegRange::new(Reg(start), count), TypeId::BOOL);
                for receiver in [false, true] {
                    let mut values = input;
                    values[0] = Value::from_bool(receiver);
                    rejected(
                        warmed(&m, false),
                        values,
                        &format!("expects {arity} arguments"),
                    );
                }
            }
        }
    }
    for (method, start, count) in [
        ("select", WIDTH - 1, 2),
        ("select", u16::MAX, 2),
        ("xor", WIDTH, 1),
    ] {
        let m = module(method, RegRange::new(Reg(start), count), TypeId::BOOL);
        assert!(InterpreterImage::decode(&serialize_module(&m).unwrap()).is_err());
        rejected(Interpreter::new(m.into()), input, "live frame");
    }
}

#[test]
fn bool_methods_preserve_selected_words_and_eager_boolean_semantics() {
    for counted in [false, true] {
        for receiver in [false, true] {
            let mut m = module("select", RegRange::new(Reg(1), 2), TypeId::BOOL);
            let f = m.get_function_mut(CALLER).unwrap();
            f.params[1].type_ref = TypeRef::Concrete(TypeId::INT);
            f.params[2].type_ref = TypeRef::Concrete(TypeId::INT);
            f.return_type = TypeRef::Concrete(TypeId::INT);
            let values = [
                Value::from_bool(receiver),
                Value::from_i64(-23),
                Value::from_i64(81),
            ];
            let selected = warmed(&m, counted)
                .execute_function_with_args(CALLER, &values)
                .unwrap();
            assert_eq!(selected.bits(), values[if receiver { 1 } else { 2 }].bits());
            for other in [false, true] {
                let values = [receiver, other, false].map(Value::from_bool);
                for (name, expected) in [
                    ("and_then", receiver && other),
                    ("or_else", receiver || other),
                    ("xor", receiver ^ other),
                    ("eq", receiver == other),
                    ("ne", receiver != other),
                    ("lt", !receiver && other),
                    ("le", !receiver || other),
                    ("gt", receiver && !other),
                    ("ge", receiver || !other),
                ] {
                    let m = module(name, RegRange::new(Reg(1), 1), TypeId::BOOL);
                    let answer = warmed(&m, counted)
                        .execute_function_with_args(CALLER, &values)
                        .unwrap();
                    assert_eq!(answer.try_as_bool(), Some(expected), "{name}");
                }
            }
        }
    }
}

#[test]
fn bool_typed_operands_reject_non_boolean_words() {
    for name in [
        "and_then", "or_else", "xor", "eq", "ne", "lt", "le", "gt", "ge", "cmp",
    ] {
        let m = module(name, RegRange::new(Reg(1), 1), TypeId::BOOL);
        for receiver in [false, true] {
            let values = [
                Value::from_bool(receiver),
                Value::from_i64(1),
                Value::from_bool(true),
            ];
            rejected(warmed(&m, false), values, "invalid operand");
        }
    }
}

#[test]
fn bool_select_arity_does_not_constrain_an_unrelated_method() {
    use verum_vbc::types::{TypeDescriptor, TypeKind};
    let id = TypeId(TypeId::FIRST_USER);
    let mut m = method_entry(
        "Choice.select",
        RegRange::new(Reg(1), 1),
        TypeId::INT,
        [I::New {
            dst: Reg(0),
            type_id: id.0,
            field_count: 0,
        }],
    );
    let choice = TypeDescriptor {
        id,
        name: m.intern_string("Choice"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    m.types.push(choice);
    m.header.type_table_count = m.types.len() as u32;
    let mut method = FunctionDescriptor::new(m.intern_string("Choice.select"));
    method.id = FunctionId(m.functions.len() as u32);
    method.has_source_body = true;
    method.parent_type = Some(id);
    for (name, ty) in [("self", id), ("fallback", TypeId::INT)] {
        method.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(ty),
            ..Default::default()
        });
    }
    method.return_type = TypeRef::Concrete(TypeId::INT);
    method.semantic_return = Some(method.return_type.clone());
    method.semantic_params = Some(
        method
            .params
            .iter()
            .map(|p| Some(p.type_ref.clone()))
            .collect(),
    );
    method.register_count = 2;
    method.bytecode_offset = m.bytecode.len() as u32;
    method.bytecode_length =
        encode_instructions_with_fixup(&[I::Ret { value: Reg(1) }], &mut m.bytecode) as u32;
    m.add_function(method);
    m.header.function_table_count = m.functions.len() as u32;
    for counted in [false, true] {
        let answer = warmed(&m, counted)
            .execute_function_with_args(CALLER, &[0, 73, 97].map(Value::from_i64))
            .unwrap();
        assert_eq!(answer.try_as_i64(), Some(73));
    }
}
