//! A fresh sum can be retired after its final projection only when the
//! producer, consumer and executing image establish that ownership together.
use verum_common::List;
use verum_vbc::{
    FunctionDescriptor, FunctionId, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp, Instruction as I, Reg, RegRange},
    interpreter::{Interpreter, InterpreterConfig, InterpreterImage},
    module::ParamDescriptor,
    serialize::serialize_module,
    types::{
        FieldDescriptor, ProtocolId, ProtocolImpl, TypeDescriptor, TypeId, TypeKind, TypeRef,
        VariantDescriptor, VariantKind,
    },
};

const STEP: TypeId = TypeId(TypeId::FIRST_USER);
const CELL: TypeId = TypeId(TypeId::FIRST_USER + 1);
const SOURCE: TypeId = TypeId(TypeId::FIRST_USER + 2);
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);

#[path = "transient_variant/borrowed_pair.rs"]
mod borrowed_pair;
#[path = "transient_variant/choice.rs"]
mod choice;
#[path = "transient_variant/empty_arm.rs"]
mod empty_arm;
#[path = "transient_variant/numeric.rs"]
mod numeric;
#[path = "transient_variant/scalar_payload.rs"]
mod scalar_payload;
#[path = "transient_variant/witnessed.rs"]
mod witnessed;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Path {
    Present,
    Empty,
    ReadAgain,
    TwoProjections,
    CopyBeforeProjection,
    Methods(Methods),
    WideCast(CastTail),
    SingleGuard {
        arm: GuardArm,
        skip: bool,
    },
    ConditionalRead,
    Borrow {
        local: bool,
        result_slot: bool,
    },
    Formatting {
        overwrite: bool,
        operands: &'static [u8],
    },
    HandlerRead,
    LexicalDrop,
    Escape,
    Method,
    Loop,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Methods {
    Integer,
    Float,
    SkipFirst,
    BuiltinFirst,
    BuiltinLast,
    BitsFirst,
    BitsLast,
    ConvertLast,
    SkippedBeforeBits,
    BackEdge,
    ReadAfter,
    Third,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GuardArm {
    Bits,
    Fallback,
    Reenter,
    HandlerRead,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CastTail {
    Return,
    OverwriteOwner,
    SecondProjection,
    SecondOpaque,
}

fn field(module: &mut VbcModule, name: &str, ty: TypeRef) -> FieldDescriptor {
    FieldDescriptor {
        name: module.intern_string(name),
        type_ref: ty.clone(),
        declaration_type: Some(ty),
        ..Default::default()
    }
}

fn declarations(module: &mut VbcModule, path: Path) {
    declarations_for(module, path, INT);
}

fn declarations_for(module: &mut VbcModule, path: Path, payload: TypeRef) {
    let mut step = TypeDescriptor {
        id: STEP,
        name: module.intern_string("Turn"),
        kind: TypeKind::Sum,
        ..Default::default()
    };
    step.variants.push(VariantDescriptor {
        name: module.intern_string("End"),
        tag: 0,
        ..Default::default()
    });
    let mut item = VariantDescriptor {
        name: module.intern_string("Item"),
        tag: 1,
        kind: VariantKind::Tuple,
        arity: 1,
        payload: Some(payload.clone()),
        ..Default::default()
    };
    item.fields.push(field(module, "_0", payload.clone()));
    step.variants.push(item);
    module.types.push(step);
    if matches!(path, Path::Escape | Path::Method | Path::Loop) {
        let mut cell = TypeDescriptor {
            id: CELL,
            name: module.intern_string("Cell"),
            kind: TypeKind::Record,
            ..Default::default()
        };
        let ty = if path == Path::Escape {
            TypeRef::Concrete(STEP)
        } else {
            payload
        };
        cell.fields.push(field(module, "current", ty));
        if matches!(path, Path::Method | Path::Loop) {
            cell.protocols.push(ProtocolImpl {
                protocol: ProtocolId(SOURCE.0),
                methods: vec![1],
                source_implementation: None,
                application: None,
                associated_types: Default::default(),
                protocol_args_text: Default::default(),
                type_param_fn_bounds: Default::default(),
            });
        }
        module.types.push(cell);
    }
    if matches!(path, Path::Method | Path::Loop) {
        let mut source = TypeDescriptor {
            id: SOURCE,
            name: module.intern_string("Source"),
            kind: TypeKind::Protocol,
            ..Default::default()
        };
        source.variants.push(VariantDescriptor {
            name: module.intern_string("advance"),
            ..Default::default()
        });
        module.types.push(source);
    }
    module.header.type_table_count = module.types.len() as u32;
}

fn add(module: &mut VbcModule, mut function: FunctionDescriptor, ops: List<I>) {
    function.id = FunctionId(module.functions.len() as u32);
    function.has_source_body = true;
    function.semantic_return = Some(function.return_type.clone());
    function.semantic_params = Some(
        function
            .params
            .iter()
            .map(|p| Some(p.type_ref.clone()))
            .collect(),
    );
    function.register_count = 6;
    function.bytecode_offset = module.bytecode.len() as u32;
    encode_instructions_with_fixup(ops.as_slice(), &mut module.bytecode);
    function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
    module.add_function(function);
    module.header.function_table_count = module.functions.len() as u32;
}

fn producer(module: &mut VbcModule, path: Path) {
    producer_for(module, path, INT);
}

fn producer_for(module: &mut VbcModule, path: Path, payload: TypeRef) {
    let method = matches!(path, Path::Method | Path::Loop);
    let mut f = FunctionDescriptor::new(module.intern_string(if method {
        "Cell.advance"
    } else {
        "advance"
    }));
    f.return_type = TypeRef::Concrete(STEP);
    let mut ops = List::new();
    if method {
        f.parent_type = Some(CELL);
        f.params.push(ParamDescriptor {
            name: module.intern_string("self"),
            type_ref: TypeRef::Concrete(CELL),
            ..Default::default()
        });
        ops.push(I::GetF {
            dst: Reg(0),
            obj: Reg(0),
            field_idx: 0,
        });
    } else {
        f.params.push(ParamDescriptor {
            name: module.intern_string("item"),
            type_ref: payload.clone(),
            ..Default::default()
        });
    }
    if path == Path::Escape {
        f.params.push(ParamDescriptor {
            name: module.intern_string("cell"),
            type_ref: TypeRef::Concrete(CELL),
            ..Default::default()
        });
        ops.push(I::Mov {
            dst: Reg(3),
            src: Reg(1),
        });
    }
    let count = u32::from(path != Path::Empty);
    ops.push(I::MakeVariantTyped {
        dst: Reg(1),
        type_id: STEP.0,
        tag: count,
        field_count: count,
    });
    if path == Path::Empty {
        ops.push(I::Ret { value: Reg(1) });
    } else {
        ops.push(I::SetVariantData {
            variant: Reg(1),
            field: 0,
            value: Reg(0),
        });
        ops.push(I::Mov {
            dst: Reg(2),
            src: Reg(1),
        });
        if path == Path::Escape {
            // The returning register's sibling is now observable via the caller's cell.
            ops.push(I::SetF {
                obj: Reg(3),
                field_idx: 0,
                value: Reg(1),
            });
        }
        ops.push(I::DropTyped {
            src: Reg(0),
            type_ref: payload,
        });
        ops.push(I::Ret { value: Reg(2) });
    }
    add(module, f, ops);
}

fn fixture(path: Path) -> VbcModule {
    let mut m = VbcModule::new("turn".into());
    declarations(&mut m, path);
    let mut main = FunctionDescriptor::new(m.intern_string("turn.main"));
    main.return_type = INT;
    let mut ops = List::new();
    ops.push(I::LoadI {
        dst: Reg(0),
        value: 73,
    });
    if let Path::Borrow { local, result_slot } = path {
        ops.push(I::LoadI {
            dst: Reg(2),
            value: 3,
        });
        let src = Reg(if result_slot { 2 } else { 0 });
        ops.push(if local {
            I::RefLocal { dst: Reg(5), src }
        } else {
            I::Ref { dst: Reg(5), src }
        });
    }
    if matches!(path, Path::Escape | Path::Method | Path::Loop) {
        ops.push(I::New {
            dst: Reg(1),
            type_id: CELL.0,
            field_count: 1,
        });
    }
    if matches!(path, Path::Method | Path::Loop) {
        ops.push(I::SetF {
            obj: Reg(1),
            field_idx: 0,
            value: Reg(0),
        });
        if path == Path::Loop {
            ops.push(I::LoadTrue { dst: Reg(5) });
        }
        ops.push(I::BindMethodReceiver {
            type_ref: TypeRef::Concrete(CELL),
        });
        ops.push(I::CallM {
            dst: Reg(2),
            receiver: Reg(1),
            method_id: m.intern_string("dyn:turn.Source.advance").0,
            args: RegRange::default(),
        });
    } else {
        ops.push(I::Call {
            dst: Reg(2),
            func_id: 1,
            args: RegRange::new(Reg(0), if path == Path::Escape { 2 } else { 1 }),
        });
    }
    ops.push(I::IsVar {
        dst: Reg(3),
        value: Reg(2),
        tag: 0,
    });
    let mut present = List::new();
    present.push(I::GetVariantData {
        dst: Reg(4),
        variant: Reg(2),
        field: 0,
    });
    if path == Path::ReadAgain {
        present.push(I::GetTag {
            dst: Reg(4),
            variant: Reg(2),
        });
    }
    if matches!(path, Path::TwoProjections | Path::CopyBeforeProjection) {
        let alias = path == Path::CopyBeforeProjection;
        present.extend([
            I::Mov {
                dst: Reg(5),
                src: if alias { Reg(2) } else { Reg(4) },
            },
            I::GetVariantData {
                dst: Reg(4),
                variant: Reg(2),
                field: 0,
            },
        ]);
        if alias {
            present.push(I::GetVariantData {
                dst: Reg(5),
                variant: Reg(5),
                field: 0,
            });
        }
        present.push(I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(4),
            a: Reg(4),
            b: Reg(5),
        });
    }
    let mut numeric = None;
    if let Path::WideCast(tail) = path {
        // The first wide version dies at ModI. The second only dies if
        // CallM really selects the primitive and discharges the projection.
        present.extend([
            I::LoadI {
                dst: Reg(1),
                value: 1 << 43,
            },
            I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(3),
                a: Reg(4),
                b: Reg(1),
            },
            I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(5),
                a: Reg(3),
                b: Reg(4),
            },
            I::BinaryI {
                op: BinaryIntOp::Mod,
                dst: Reg(3),
                a: Reg(5),
                b: Reg(4),
            },
            I::CallM {
                dst: Reg(5),
                receiver: Reg(3),
                method_id: m.intern_string("Int.to_f64").0,
                args: RegRange::default(),
            },
        ]);
        match tail {
            CastTail::Return => {}
            // The original owner must be checked before the destination
            // of this float move can reuse its register.
            CastTail::OverwriteOwner => present.push(I::Mov {
                dst: Reg(2),
                src: Reg(5),
            }),
            CastTail::SecondProjection | CastTail::SecondOpaque => present.push(I::CallM {
                dst: Reg(1),
                receiver: Reg(4),
                method_id: m
                    .intern_string(if tail == CastTail::SecondProjection {
                        "count_ones"
                    } else {
                        "abs"
                    })
                    .0,
                args: RegRange::default(),
            }),
        }
    }
    if let Path::Methods(case) = path {
        let float = case == Methods::Float;
        let selector = m.intern_string(if float {
            "Float.project"
        } else {
            "Int.project"
        });
        let builtin = m.intern_string(match case {
            Methods::BitsFirst | Methods::BitsLast | Methods::SkippedBeforeBits => "count_ones",
            Methods::ConvertLast => "to_f64",
            _ => "abs",
        });
        let mut method = FunctionDescriptor::new(selector);
        method.return_type = INT;
        method.params.push(ParamDescriptor {
            name: m.intern_string("self"),
            type_ref: if float {
                TypeRef::Concrete(TypeId::F64)
            } else {
                INT
            },
            ..Default::default()
        });
        let mut body = List::new();
        if float {
            present.push(I::LoadF {
                dst: Reg(5),
                value: 1.25,
            });
            body.push(I::LoadI {
                dst: Reg(0),
                value: 97,
            });
        }
        body.push(I::Ret { value: Reg(0) });
        numeric = Some((method, body));
        let invoke = |fallback| I::CallM {
            dst: Reg(4),
            receiver: if float { Reg(5) } else { Reg(4) },
            method_id: if fallback { builtin.0 } else { selector.0 },
            args: RegRange::new(Reg(0), 0),
        };
        // The live arm always has a false tag test. Both edges must be
        // checked even when they lead to the same method declaration.
        present.push(
            if matches!(case, Methods::SkipFirst | Methods::SkippedBeforeBits) {
                I::JmpNot {
                    cond: Reg(3),
                    offset: 2,
                }
            } else {
                I::JmpIf {
                    cond: Reg(3),
                    offset: 2,
                }
            },
        );
        present.push(invoke(matches!(
            case,
            Methods::BuiltinFirst | Methods::BitsFirst
        )));
        present.push(invoke(matches!(
            case,
            Methods::BuiltinLast
                | Methods::BitsLast
                | Methods::ConvertLast
                | Methods::SkippedBeforeBits
        )));
        match case {
            Methods::ConvertLast => present.push(I::LoadI {
                dst: Reg(4),
                value: 123,
            }),
            Methods::BackEdge => present.push(I::JmpIf {
                cond: Reg(3),
                offset: -1,
            }),
            Methods::ReadAfter => present.push(I::GetVariantData {
                dst: Reg(4),
                variant: Reg(2),
                field: 0,
            }),
            Methods::Third => present.push(invoke(false)),
            _ => {}
        }
    }
    if let Path::SingleGuard { arm, skip } = path {
        // Load, compare and branch can run together or in the counting
        // dispatcher. Only the edge actually taken may bypass the guard.
        let fallback = arm == GuardArm::Fallback;
        // Exercise both a join at the return PC and a disjoint tail that
        // the ordinary method continuation cannot reach.
        let separate_tail = arm != GuardArm::Bits;
        let offset = if separate_tail { 3 } else { 2 };
        present.extend([
            I::LoadI {
                dst: Reg(5),
                value: if skip == fallback { 74 } else { 73 },
            },
            I::CmpI {
                op: CompareOp::Lt,
                dst: Reg(5),
                a: Reg(4),
                b: Reg(5),
            },
            if fallback {
                I::JmpIf {
                    cond: Reg(5),
                    offset,
                }
            } else {
                I::JmpNot {
                    cond: Reg(5),
                    offset,
                }
            },
            I::CallM {
                dst: Reg(4),
                receiver: Reg(4),
                method_id: m
                    .intern_string(if fallback { "abs" } else { "count_ones" })
                    .0,
                args: RegRange::default(),
            },
        ]);
        if separate_tail {
            present.push(I::Ret { value: Reg(4) });
        }
        if arm == GuardArm::Reenter {
            // The actual tag test is false, but a back edge can revisit
            // the guarded call before a definite overwrite of the owner.
            present.push(I::JmpIf {
                cond: Reg(3),
                offset: -2,
            });
        }
    }
    if path == Path::LexicalDrop {
        present.push(I::DropTyped {
            src: Reg(2),
            type_ref: TypeRef::Concrete(STEP),
        });
    }
    if let Path::Formatting {
        overwrite,
        operands,
    } = path
    {
        // The untaken arm still participates in the proof. Its variable
        // operand envelope is a barrier until an unconditional overwrite.
        if overwrite {
            present.push(I::LoadI {
                dst: Reg(2),
                value: 0,
            });
        }
        present.push(I::JmpNot {
            cond: Reg(3),
            offset: 2,
        });
        present.push(I::TextExtended {
            sub_op: verum_vbc::instruction::TextSubOpcode::IntToText as u8,
            operands: operands.to_vec(),
        });
    }
    let handler_read = matches!(
        path,
        Path::HandlerRead
            | Path::SingleGuard {
                arm: GuardArm::HandlerRead,
                ..
            }
    );
    if path == Path::ConditionalRead || handler_read {
        // The normal path does not take the alternate edge. Both destinations
        // contain only operations admitted by the liveness analysis.
        let mut normal = List::new();
        if handler_read {
            normal.push(I::TryEnd);
        }
        normal.push(I::Ret { value: Reg(4) });
        let offset = 1 + normal.len() as i32;
        present.push(if path == Path::ConditionalRead {
            I::JmpIf {
                cond: Reg(3),
                offset,
            }
        } else {
            I::TryBegin {
                handler_offset: offset,
            }
        });
        present.extend(normal);
        present.push(I::GetVariantData {
            dst: Reg(4),
            variant: Reg(2),
            field: 0,
        });
    }
    if path == Path::Loop {
        present.push(I::JmpNot {
            cond: Reg(5),
            offset: 3,
        });
        present.push(I::LoadFalse { dst: Reg(5) });
        let head = ops
            .iter()
            .position(|op| matches!(op, I::BindMethodReceiver { .. }))
            .unwrap();
        let jump = ops.len() + 1 + present.len();
        present.push(I::Jmp {
            offset: head as i32 - jump as i32,
        });
    }
    present.push(I::Ret { value: Reg(4) });
    ops.push(I::JmpIf {
        cond: Reg(3),
        offset: 1 + present.len() as i32,
    });
    ops.extend(present);
    ops.push(I::LoadI {
        dst: Reg(4),
        value: -17,
    });
    ops.push(I::Ret { value: Reg(4) });
    add(&mut m, main, ops);
    producer(&mut m, path);
    if let Some((method, body)) = numeric {
        add(&mut m, method, body);
    }
    m
}

fn check(path: Path, strict: bool, result: i64, steps: u64, allocations: u64, frees: u64) {
    let module = fixture(path);
    let mut vm = if strict {
        let image = InterpreterImage::decode(&serialize_module(&module).unwrap()).unwrap();
        image.instantiate(InterpreterConfig::default()).unwrap()
    } else {
        Interpreter::try_new(module.into()).unwrap()
    };
    vm.run_global_ctors().unwrap();
    for _ in 0..2 {
        let initial = vm.state.heap.stats().clone();
        let live = vm.state.heap.object_count();
        let before = vm.state.global_instruction_count;
        let value = vm.execute_function(FunctionId(0)).unwrap();
        assert_eq!(value.try_as_i64(), Some(result), "{path:?}");
        assert_eq!(
            vm.state.global_instruction_count - before,
            steps,
            "{path:?}"
        );
        let heap = &vm.state.heap;
        assert_eq!(
            heap.stats().total_allocs - initial.total_allocs,
            allocations,
            "{path:?}"
        );
        assert_eq!(
            heap.stats().total_frees - initial.total_frees,
            frees,
            "{path:?}"
        );
        assert_eq!(
            heap.object_count(),
            live + (allocations - frees) as usize,
            "{path:?}"
        );
    }
}

#[test]
fn final_projection_retires_only_the_fresh_sum() {
    check(Path::Present, true, 73, 11, 1, 1);
}

#[test]
fn rejected_callers_cannot_hide_a_private_projection_before_the_image_limit() {
    let present = fixture(Path::Present);
    let observed = fixture(Path::ReadAgain);
    let mut module = present.clone();
    // Keep the same producer (1), tag, registers and encoded consumer
    // bodies. The first nine callers share the previous eight probes:
    // (caller * 31) XOR resume has the same low byte in all nine cases.
    for id in 2..=258u32 {
        let source = if id < 10 { &observed } else { &present };
        let mut caller = source.get_function(FunctionId(0)).unwrap().clone();
        let body = &source.bytecode[..caller.bytecode_length as usize];
        let mut resume = 0;
        loop {
            let op = verum_vbc::bytecode::decode_instruction(body, &mut resume).unwrap();
            if matches!(op, I::Call { .. }) {
                break;
            }
        }
        let gap = if id <= 10 {
            ((id as usize * 31) & 255).wrapping_sub(resume) & 255
        } else {
            0
        };
        caller.id = FunctionId(id);
        caller.name = module.intern_string(&format!("turn.call_{id}"));
        caller.bytecode_offset = module.bytecode.len() as u32;
        module.bytecode.extend(std::iter::repeat_n(
            verum_vbc::instruction::Opcode::Nop.to_byte(),
            gap,
        ));
        module.bytecode.extend_from_slice(body);
        caller.bytecode_length += gap as u32;
        assert_eq!(module.add_function(caller), FunctionId(id));
    }
    module.header.function_table_count = module.functions.len() as u32;
    let wire = serialize_module(&module).unwrap();
    for reverse in [false, true] {
        for image in [
            InterpreterImage::from_linked(module.clone().into()).unwrap(),
            InterpreterImage::decode(&wire).unwrap(),
        ] {
            let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
            // Count negative sites too. Slot 255 must remain usable and
            // the next distinct site must take ordinary ownership.
            for id in (2..=258).chain([2, 10, 257, 258]) {
                let id = if reverse && id <= 10 { 12 - id } else { id };
                let before = vm.state.heap.stats().clone();
                let value = vm.execute_function(FunctionId(id)).unwrap();
                assert_eq!(value.try_as_i64(), Some(if id < 10 { 1 } else { 73 }));
                let after = vm.state.heap.stats();
                assert_eq!(after.total_allocs - before.total_allocs, 1);
                assert_eq!(
                    after.total_frees - before.total_frees,
                    u64::from((10..=257).contains(&id)),
                    "id={id} reverse={reverse}"
                );
            }
        }
    }
}

fn check_cast(tail: CastTail, expected_frees: u64, warm_boxes: u64) {
    use verum_vbc::Value;
    let path = Path::WideCast(tail);
    let steps = if tail == CastTail::Return { 16 } else { 17 };
    let m = fixture(path);
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.state.config.count_instructions = false;
    vm.run_global_ctors().unwrap();
    for expected_boxes in [1, warm_boxes, warm_boxes] {
        let before = Value::from_i64(i64::MAX).bits();
        let frees = vm.state.heap.stats().total_frees;
        let count = vm.state.global_instruction_count;
        let value = vm.execute_function(FunctionId(0)).unwrap();
        assert_eq!(value.try_as_i64(), Some(73));
        assert_eq!(vm.state.global_instruction_count - count, steps, "{tail:?}");
        assert_eq!(
            vm.state.heap.stats().total_frees - frees,
            expected_frees,
            "{tail:?}"
        );
        assert_eq!(
            Value::from_i64(i64::MAX).bits() - before,
            expected_boxes + 1
        );
    }
    check(path, false, 73, steps, 1, 0);
}

#[test]
fn a_warm_cast_preserves_the_method_guard_and_retires_the_original_shell() {
    check_cast(CastTail::Return, 1, 0);
}

#[test]
fn a_float_suffix_overwriting_the_observed_owner_requires_separate_dispatch() {
    check_cast(CastTail::OverwriteOwner, 1, 1);
}

#[test]
fn a_warm_cast_cannot_discharge_a_second_pending_method_obligation() {
    check_cast(CastTail::SecondProjection, 1, 0);
    check_cast(CastTail::SecondOpaque, 0, 0);
}

#[test]
fn prior_borrows_are_tracked_by_physical_slot_across_reuse() {
    for local in [false, true] {
        for result_slot in [false, true] {
            let path = Path::Borrow { local, result_slot };
            check(path, true, 73, 13, 1, u64::from(!result_slot));
            check(path, false, 73, 13, 1, 0);
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Observe {
    Bypass,
    ShortPath,
    Borrowed,
    Fallthrough,
    Alias,
    Incoming,
}

// A temporary numeric receiver and a later sum share r2. The hot edge
// bypasses an observer. Forward branches may shorten the route to that
// edge, but a jump back into the guarded prefix invalidates the proof.
fn observer_edge(case: Observe) -> VbcModule {
    use verum_vbc::types::{CbgrTier, Mutability};
    let mut module = VbcModule::new("turn".into());
    declarations(&mut module, Path::Present);
    let mut main = FunctionDescriptor::new(module.intern_string("turn.main"));
    main.return_type = INT;
    let selector = module.intern_string("Int.inspect");
    let mut ops = List::from_iter([
        I::LoadI {
            dst: Reg(0),
            value: 73,
        },
        I::LoadI {
            dst: Reg(2),
            value: 11,
        },
        I::CallM {
            dst: Reg(5),
            receiver: Reg(2),
            method_id: selector.0,
            args: RegRange::default(),
        },
        I::Call {
            dst: Reg(2),
            func_id: 1,
            args: RegRange::new(Reg(0), 1),
        },
        I::IsVar {
            dst: Reg(3),
            value: Reg(2),
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(3),
            offset: 6,
        },
        I::GetVariantData {
            dst: Reg(4),
            variant: Reg(2),
            field: 0,
        },
        I::JmpIf {
            cond: if case == Observe::ShortPath {
                Reg(5)
            } else {
                Reg(3)
            },
            offset: 2,
        },
        I::LoadUnit { dst: Reg(5) },
        if case == Observe::Fallthrough {
            I::JmpIf {
                cond: Reg(3),
                offset: 2,
            }
        } else {
            I::JmpNot {
                cond: Reg(3),
                offset: 2,
            }
        },
        I::Not {
            dst: Reg(5),
            src: Reg(3),
        },
    ]);
    match case {
        Observe::Alias => ops.push(I::Mov {
            dst: Reg(5),
            src: Reg(2),
        }),
        Observe::Incoming => ops.push(I::JmpIf {
            cond: Reg(3),
            offset: -2,
        }),
        _ => {}
    }
    ops.push(I::Ret { value: Reg(4) });
    add(&mut module, main, ops);
    producer(&mut module, Path::Present);
    let mut method = FunctionDescriptor::new(selector);
    method.return_type = TypeRef::Concrete(TypeId::BOOL);
    method.params.push(ParamDescriptor {
        name: module.intern_string("self"),
        type_ref: if case == Observe::Borrowed {
            TypeRef::Reference {
                inner: Box::new(INT),
                tier: CbgrTier::Tier0,
                mutability: Mutability::Immutable,
            }
        } else {
            INT
        },
        ..Default::default()
    });
    add(
        &mut module,
        method,
        List::from_iter([I::LoadTrue { dst: Reg(1) }, I::Ret { value: Reg(1) }]),
    );
    module
}

#[test]
fn a_reused_receiver_needs_actual_borrow_history_and_the_observer_bypass() {
    for case in [
        Observe::Bypass,
        Observe::ShortPath,
        Observe::Borrowed,
        Observe::Fallthrough,
        Observe::Alias,
        Observe::Incoming,
    ] {
        let module = observer_edge(case);
        let bytes = serialize_module(&module).unwrap();
        let mut reference = Interpreter::try_new(module.into()).unwrap();
        reference.run_global_ctors().unwrap();
        let start = reference.state.global_instruction_count;
        let value = reference.execute_function(FunctionId(0)).unwrap();
        let steps = reference.state.global_instruction_count - start;
        assert_eq!(value.try_as_i64(), Some(73));
        for count in [true, false] {
            let image = InterpreterImage::decode(&bytes).unwrap();
            let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
            vm.run_global_ctors().unwrap();
            vm.state.config.count_instructions = count;
            for _ in 0..3 {
                let start = vm.state.global_instruction_count;
                let before = vm.state.heap.stats().clone();
                let actual = vm.execute_function(FunctionId(0)).unwrap();
                assert_eq!(actual.to_bits(), value.to_bits(), "{case:?}");
                assert_eq!(vm.state.global_instruction_count - start, steps, "{case:?}");
                let after = vm.state.heap.stats();
                assert_eq!(after.total_allocs - before.total_allocs, 1);
                assert_eq!(after.elided_allocs, before.elided_allocs);
                let retired = matches!(case, Observe::Bypass | Observe::ShortPath);
                assert_eq!(
                    after.total_frees - before.total_frees,
                    u64::from(retired),
                    "{case:?} count={count}"
                );
            }
        }
    }
}

#[test]
fn an_empty_iteration_needs_the_bypass_after_cleanup_without_another_handler_entry() {
    for (rejoin, skip, retired) in [(false, true, 1), (false, false, 0), (true, true, 0)] {
        let mut module = VbcModule::new("turn".into());
        declarations(&mut module, Path::Empty);
        let mut main = FunctionDescriptor::new(module.intern_string("turn.main"));
        main.return_type = INT;
        let ops = List::from_iter([
            I::LoadI {
                dst: Reg(0),
                value: 73,
            },
            I::TryBegin { handler_offset: 8 },
            I::Call {
                dst: Reg(2),
                func_id: 1,
                args: RegRange::new(Reg(0), 1),
            },
            I::IsVar {
                dst: Reg(3),
                value: Reg(2),
                tag: 0,
            },
            I::JmpIf {
                cond: Reg(3),
                offset: 3,
            },
            I::TryEnd,
            I::Ret { value: Reg(0) },
            I::TryEnd,
            I::Jmp { offset: 3 },
            I::GetException { dst: Reg(1) },
            if rejoin {
                I::Nop
            } else {
                I::Throw { error: Reg(1) }
            },
            if skip {
                I::LoadFalse { dst: Reg(5) }
            } else {
                I::LoadTrue { dst: Reg(5) }
            },
            I::JmpNot {
                cond: Reg(5),
                offset: 2,
            },
            I::Not {
                dst: Reg(5),
                src: Reg(3),
            },
            I::Ret { value: Reg(0) },
        ]);
        add(&mut module, main, ops);
        producer(&mut module, Path::Empty);
        let bytes = serialize_module(&module).unwrap();
        for count in [true, false] {
            let image = InterpreterImage::decode(&bytes).unwrap();
            let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
            vm.run_global_ctors().unwrap();
            vm.state.config.count_instructions = count;
            let before = vm.state.heap.stats().clone();
            let value = vm.execute_function(FunctionId(0)).unwrap();
            assert_eq!(value.try_as_i64(), Some(73));
            let after = vm.state.heap.stats();
            assert_eq!(after.total_allocs - before.total_allocs, 1);
            assert_eq!(after.elided_allocs, before.elided_allocs);
            assert_eq!(
                after.total_frees - before.total_frees,
                retired,
                "rejoin={rejoin} skip={skip} count={count}"
            );
        }
    }
}

#[test]
fn unrelated_formatting_can_only_follow_a_proven_overwrite() {
    let valid = |overwrite| Path::Formatting {
        overwrite,
        operands: &[5, 2],
    };
    check(valid(false), true, 73, 12, 1, 0);
    check(valid(true), true, 73, 13, 1, 1);
    // Neither an out-of-frame source nor extra bytes in a variable
    // operand envelope constitute evidence, even on the untaken arm.
    for operands in [&[5, 6][..], &[6, 2], &[5, 2, 1]] {
        check(
            Path::Formatting {
                overwrite: true,
                operands,
            },
            true,
            73,
            13,
            1,
            0,
        );
    }
}

#[test]
fn repeated_projections_keep_the_materialized_owner_until_the_final_read() {
    check(Path::TwoProjections, true, 146, 14, 1, 1);
    check(Path::TwoProjections, false, 146, 14, 1, 0);
    check(Path::CopyBeforeProjection, true, 146, 15, 1, 0);
    for fuel in 9..=14 {
        let row = compare_suffix(Path::TwoProjections, fuel, 0, false, false);
        assert_eq!(row.outcome.is_ok(), fuel == 14);
        // The first projection is step 10. The second is step 12.
        assert_eq!(row.frees, u64::from(fuel >= 12), "fuel={fuel}");
    }
}

#[test]
fn unresolved_methods_wait_for_the_actual_last_numeric_selection() {
    for (case, result, steps) in [(Methods::Integer, 73, 16), (Methods::Float, 97, 19)] {
        check(Path::Methods(case), true, result, steps, 1, 1);
        check(Path::Methods(case), false, result, steps, 1, 0);
    }
    // Selection is at 12 and 14. A stop between them must leave the
    // materialized owner alive, with the same frames and generations.
    for fuel in 10..=16 {
        let row = compare_suffix(Path::Methods(Methods::Integer), fuel, 0, false, false);
        assert_eq!(row.outcome.is_ok(), fuel == 16);
        assert_eq!(row.frees, u64::from(fuel >= 14), "fuel={fuel}");
    }
}

#[test]
fn actual_receiver_only_scalar_projections_discharge_a_guard_in_order() {
    for (case, result, steps) in [
        (Methods::BitsFirst, 3, 15),
        (Methods::BitsLast, 3, 15),
        (Methods::ConvertLast, 123, 16),
    ] {
        check(Path::Methods(case), true, result, steps, 1, 1);
        check(Path::Methods(case), false, result, steps, 1, 0);
    }
    check(Path::Methods(Methods::SkippedBeforeBits), true, 3, 13, 1, 0);
    for fuel in 10..=15 {
        let row = compare_suffix(Path::Methods(Methods::BitsLast), fuel, 0, false, false);
        assert_eq!(row.outcome.is_ok(), fuel == 15);
        assert_eq!(row.frees, u64::from(fuel >= 14), "fuel={fuel}");
    }
}

#[test]
fn only_a_proven_taken_edge_can_bypass_the_single_method_guard() {
    for (arm, skip, result, steps, frees) in [
        (GuardArm::Bits, true, 73, 14, 1),
        (GuardArm::Bits, false, 3, 15, 1),
        (GuardArm::Fallback, true, 73, 14, 1),
        (GuardArm::Fallback, false, 73, 15, 0),
        (GuardArm::Reenter, true, 73, 15, 0),
        (GuardArm::HandlerRead, true, 73, 16, 0),
    ] {
        let path = Path::SingleGuard { arm, skip };
        check(path, true, result, steps, 1, frees);
        check(path, false, result, steps, 1, 0);
        let row = compare_suffix(path, 0, 0, false, false);
        assert_eq!(row.outcome, Ok(result), "{path:?}");
        assert_eq!(row.frees, frees, "{path:?}");
    }
}

#[test]
fn a_branch_budget_cannot_retire_a_guard_before_the_edge_executes() {
    for arm in [GuardArm::Bits, GuardArm::Fallback] {
        for skip in [false, true] {
            let path = Path::SingleGuard { arm, skip };
            // The projection is step 10, the branch 13, the optional call 14.
            for limit in 10..=15 {
                let row = compare_suffix(path, limit, 0, false, false);
                let retired = if skip {
                    limit >= 13
                } else {
                    arm == GuardArm::Bits && limit >= 14
                };
                assert_eq!(row.frees, u64::from(retired), "{path:?} limit={limit}");
                assert_eq!(row.outcome.is_ok(), limit >= if skip { 14 } else { 15 });
            }
        }
    }
}

#[test]
fn skipped_or_unresolved_method_obligations_never_retire_the_shell() {
    for (case, steps) in [
        (Methods::SkipFirst, 14),
        (Methods::BuiltinFirst, 15),
        (Methods::BuiltinLast, 15),
        (Methods::BackEdge, 17),
        (Methods::ReadAfter, 17),
        (Methods::Third, 18),
    ] {
        check(Path::Methods(case), true, 73, steps, 1, 0);
    }
}

#[test]
fn empty_edge_retires_the_exact_zero_field_variant() {
    check(Path::Empty, true, -17, 8, 1, 1);
}

#[test]
fn a_later_read_keeps_the_owner() {
    check(Path::ReadAgain, true, 1, 12, 1, 0);
}

#[test]
fn an_alias_published_by_the_producer_keeps_the_owner() {
    check(Path::Escape, true, 73, 14, 2, 0);
}

#[test]
fn an_unvalidated_interpreter_never_assumes_ownership() {
    check(Path::Present, false, 73, 11, 1, 0);
}

#[test]
fn bound_method_dispatch_preserves_the_receiver_and_retires_the_fresh_sum() {
    // BindMethodReceiver and its adjacent CallM run in one dispatch.
    check(Path::Method, true, 73, 14, 2, 1);
}

#[test]
fn all_successors_must_agree_on_last_use() {
    check(Path::ConditionalRead, true, 73, 12, 1, 0);
    check(Path::HandlerRead, true, 73, 13, 1, 0);
}

#[test]
fn explicit_cleanup_remains_the_unique_owner() {
    check(Path::LexicalDrop, true, 73, 12, 1, 1);
}

#[test]
fn interruption_before_the_last_read_does_not_retire_the_owner() {
    use verum_vbc::interpreter::InterpreterError;
    let bytes = serialize_module(&fixture(Path::Present)).unwrap();
    let mut vm = InterpreterImage::decode(&bytes)
        .unwrap()
        .instantiate(InterpreterConfig {
            max_instructions: 9,
            ..InterpreterConfig::default()
        })
        .unwrap();
    vm.run_global_ctors().unwrap();
    let live = vm.state.heap.object_count();
    let result = vm.execute_function(FunctionId(0));
    assert!(
        matches!(
            result,
            Err(InterpreterError::InstructionLimitExceeded { limit: 9, .. })
        ),
        "{result:?}"
    );
    assert_eq!(vm.state.heap.object_count(), live + 1);
}

#[test]
fn the_next_bound_method_overwrites_the_slot_on_the_back_edge() {
    // Keep the cell, release exactly two distinct allocation generations.
    check(Path::Loop, true, 73, 29, 3, 2);
}

#[test]
fn a_wire_conversion_after_the_iterator_projection_needs_no_method_warmup() {
    use std::sync::{Arc, atomic::AtomicBool};
    for (reread, counted, start, expected) in [
        (false, false, 0, 2),
        (true, false, 0, 0),
        (false, true, 0, 0),
        // The first return crosses the live cancellation poll at 256.
        (false, false, 244, 1),
    ] {
        let mut m = VbcModule::new("turn".into());
        declarations(&mut m, Path::Loop);
        let mut main = FunctionDescriptor::new(m.intern_string("turn.main"));
        main.return_type = TypeRef::Concrete(TypeId::FLOAT);
        let method_id = m.intern_string("dyn:turn.Source.advance").0;
        let project = || I::GetVariantData {
            dst: Reg(4),
            variant: Reg(2),
            field: 0,
        };
        let ops = List::from_iter([
            I::LoadI {
                dst: Reg(0),
                value: -73,
            },
            I::New {
                dst: Reg(1),
                type_id: CELL.0,
                field_count: 1,
            },
            I::SetF {
                obj: Reg(1),
                field_idx: 0,
                value: Reg(0),
            },
            I::LoadTrue { dst: Reg(5) },
            I::BindMethodReceiver {
                type_ref: TypeRef::Concrete(CELL),
            },
            I::CallM {
                dst: Reg(2),
                receiver: Reg(1),
                method_id,
                args: RegRange::default(),
            },
            I::IsVar {
                dst: Reg(3),
                value: Reg(2),
                tag: 0,
            },
            I::JmpIf {
                cond: Reg(3),
                offset: 8,
            },
            project(),
            I::CvtIF {
                dst: Reg(0),
                src: Reg(4),
            },
            if reread { project() } else { I::Nop },
            I::JmpNot {
                cond: Reg(5),
                offset: 3,
            },
            I::LoadFalse { dst: Reg(5) },
            I::Jmp { offset: -9 },
            I::Ret { value: Reg(0) },
            I::LoadF {
                dst: Reg(0),
                value: 0.0,
            },
            I::Ret { value: Reg(0) },
        ]);
        add(&mut m, main, ops);
        producer(&mut m, Path::Loop);
        let image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
        let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
        vm.run_global_ctors().unwrap();
        // Prime the page for a one-field variant, not the dispatch plan.
        vm.state.heap.alloc(TypeId::U64, 16).unwrap();
        vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(false)));
        vm.state.config.count_instructions = counted;
        vm.state.global_instruction_count = start;
        let before = vm.state.heap.stats().clone();
        let value = vm.execute_function(FunctionId(0)).unwrap();
        assert_eq!(value.try_as_f64(), Some(-73.0));
        assert_eq!(vm.state.global_instruction_count - start, 33);
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, 3);
        assert_eq!(after.elided_allocs - before.elided_allocs, expected);
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Nested {
    Plain,
    Alias,
    ChangeReceiver,
    Replace,
    Scope { replace: bool, alias: bool },
}

// A second sum is constructed before the unary operation. The outer shell
// must survive the inner construction, and the next outer value must survive
// retirement of the preceding generation in the same result slot.
fn nested_loop(method: &str, case: Nested) -> VbcModule {
    let mut module = VbcModule::new("turn".into());
    declarations(&mut module, Path::Method);
    let mut main = FunctionDescriptor::new(module.intern_string("turn.main"));
    main.return_type = INT;
    let advance = module.intern_string("dyn:turn.Source.advance").0;
    let binding = || I::BindMethodReceiver {
        type_ref: TypeRef::Concrete(CELL),
    };
    let call = |dst| I::CallM {
        dst,
        receiver: Reg(1),
        method_id: advance,
        args: RegRange::default(),
    };
    let mut ops = List::from_iter([
        I::LoadI {
            dst: Reg(0),
            value: 73,
        },
        I::New {
            dst: Reg(1),
            type_id: CELL.0,
            field_count: 1,
        },
        I::SetF {
            obj: Reg(1),
            field_idx: 0,
            value: Reg(0),
        },
        I::LoadTrue { dst: Reg(5) },
    ]);
    let head = ops.len();
    ops.extend([
        binding(),
        call(Reg(2)),
        I::IsVar {
            dst: Reg(3),
            value: Reg(2),
            tag: 0,
        },
    ]);
    let empty = ops.len();
    ops.extend([
        I::JmpIf {
            cond: Reg(3),
            offset: 0,
        },
        I::GetVariantData {
            dst: Reg(4),
            variant: Reg(2),
            field: 0,
        },
        binding(),
        call(Reg(0)),
    ]);
    if case == Nested::ChangeReceiver {
        // The second visit to exactly the same CallM converts false.
        ops.push(I::JmpIf {
            cond: Reg(5),
            offset: 2,
        });
        ops.push(I::LoadFalse { dst: Reg(4) });
    }
    ops.push(I::CallM {
        dst: Reg(4),
        receiver: Reg(4),
        method_id: module.intern_string(method).0,
        args: RegRange::default(),
    });
    if let Nested::Scope { replace, alias } = case {
        // Exiting a scope after an ordinary replacement should retire the
        // earlier result even if the next call revokes deferred grants.
        // A copy to an unrelated register still pins the first shell.
        ops.extend([
            I::TryBegin { handler_offset: 5 },
            if alias {
                I::Mov {
                    dst: Reg(3),
                    src: Reg(2),
                }
            } else {
                I::Nop
            },
            if replace {
                I::Mov {
                    dst: Reg(2),
                    src: Reg(0),
                }
            } else {
                I::Nop
            },
            I::TryEnd,
            I::Jmp { offset: 2 },
            I::RethrowException,
            I::CallM {
                dst: Reg(4),
                receiver: Reg(5),
                method_id: module.intern_string("to_int").0,
                args: RegRange::default(),
            },
            I::GetVariantData {
                dst: Reg(4),
                variant: if alias { Reg(3) } else { Reg(2) },
                field: 0,
            },
        ]);
    } else if case == Nested::Replace {
        // Plain assignment, no new IsVar/projection ticket for this slot.
        ops.push(I::Mov {
            dst: Reg(2),
            src: Reg(0),
        });
        ops.push(I::GetVariantData {
            dst: Reg(4),
            variant: Reg(2),
            field: 0,
        });
    } else {
        ops.push(I::Mov {
            dst: Reg(3),
            src: if case == Nested::Alias {
                Reg(2)
            } else {
                Reg(4)
            },
        });
        ops.push(I::JmpNot {
            cond: Reg(5),
            offset: 3,
        });
        ops.push(I::LoadFalse { dst: Reg(5) });
        let offset = head as i32 - ops.len() as i32;
        ops.push(I::Jmp { offset });
    }
    ops.push(I::Ret { value: Reg(4) });
    let offset = (ops.len() - empty) as i32;
    ops[empty] = I::JmpIf {
        cond: Reg(3),
        offset,
    };
    ops.push(I::LoadI {
        dst: Reg(4),
        value: -17,
    });
    ops.push(I::Ret { value: Reg(4) });
    add(&mut module, main, ops);
    producer(&mut module, Path::Method);
    module
}

fn check_nested(
    method: &str,
    case: Nested,
    expected: i64,
    steps: u64,
    allocations: u64,
    frees: u64,
) {
    let module = nested_loop(method, case);
    for (strict, mut vm) in [
        (
            true,
            InterpreterImage::decode(&serialize_module(&module).unwrap())
                .unwrap()
                .instantiate(InterpreterConfig::default())
                .unwrap(),
        ),
        (false, Interpreter::try_new(module.clone().into()).unwrap()),
    ] {
        vm.run_global_ctors().unwrap();
        for _ in 0..3 {
            let before = vm.state.heap.stats().clone();
            let count = vm.state.global_instruction_count;
            let value = vm.execute_function(FunctionId(0)).unwrap();
            assert_eq!(value.try_as_i64(), Some(expected));
            assert_eq!(vm.state.global_instruction_count - count, steps, "{case:?}");
            let stats = vm.state.heap.stats();
            assert_eq!(stats.total_allocs - before.total_allocs, allocations);
            assert_eq!(
                stats.total_frees - before.total_frees,
                if strict { frees } else { 0 },
                "{method} {case:?} strict={strict}"
            );
        }
    }
}

#[test]
fn nested_dispatch_requires_a_private_slot_and_each_numeric_selection() {
    check_nested("count_ones", Nested::Plain, 3, 47, 5, 2);
    check_nested("count_ones", Nested::Alias, 3, 47, 5, 0);
    check_nested("signum", Nested::Plain, 1, 47, 5, 0);
}

#[test]
fn a_cached_numeric_selection_cannot_authorize_a_later_bool_receiver() {
    // The first Int.to_int discharges its guard. Bool.to_int also returns
    // normally, but revokes the second receipt before the frame departs.
    check_nested("to_int", Nested::ChangeReceiver, 0, 50, 5, 1);
}

#[test]
fn scope_exit_witnesses_replacement_before_an_unrelated_opaque_dispatch() {
    for (replace, alias, frees) in [(true, false, 1), (true, true, 0), (false, false, 0)] {
        check_nested(
            "count_ones",
            Nested::Scope { replace, alias },
            73,
            30,
            3,
            frees,
        );
    }
}

#[test]
fn ordinary_overwrite_keeps_the_replacement_and_defers_retirement_until_return() {
    check_nested("count_ones", Nested::Replace, 73, 25, 3, 1);
    let module = nested_loop("count_ones", Nested::Replace);
    let bytes = serialize_module(&module).unwrap();
    // Stop after the assignment and after reading the new owner. Neither
    // operation establishes the same evidence as a fresh producer ticket.
    for fuel in [23, 24] {
        let image = InterpreterImage::decode(&bytes).unwrap();
        let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
        vm.run_global_ctors().unwrap();
        vm.state.config.max_instructions = fuel;
        let before = vm.state.heap.stats().total_frees;
        assert!(matches!(
            vm.execute_function(FunctionId(0)),
            Err(verum_vbc::interpreter::InterpreterError::InstructionLimitExceeded { .. })
        ));
        assert_eq!(vm.state.heap.stats().total_frees, before, "fuel={fuel}");
    }
}

#[test]
fn stopping_after_an_inner_dispatch_keeps_the_outer_shell() {
    let module = nested_loop("count_ones", Nested::Plain);
    let bytes = serialize_module(&module).unwrap();
    // The first outer projection completes at 14. The inner call returns
    // at 21. No second outer result has been published at either boundary.
    for fuel in 14..=23 {
        let image = InterpreterImage::decode(&bytes).unwrap();
        let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
        vm.run_global_ctors().unwrap();
        vm.state.config.max_instructions = fuel;
        let before = vm.state.heap.stats().total_frees;
        assert!(vm.execute_function(FunctionId(0)).is_err());
        assert_eq!(vm.state.heap.stats().total_frees, before, "fuel={fuel}");
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Follow {
    Plain,
    Empty,
    Overwrite,
    Overlap,
    Second,
    Four,
    Five,
    Observed,
    ObservedIntercept,
    ColdBranch,
    SecondIntercept,
    Intercept,
    Handler,
}

fn across_call(follow: Follow, strict: bool) -> Interpreter {
    let mut module = VbcModule::new("liveness".into());
    let path = if follow == Follow::Empty {
        Path::Empty
    } else {
        Path::Present
    };
    declarations(&mut module, path);
    let mut main = FunctionDescriptor::new(module.intern_string("liveness.start"));
    main.return_type = INT;
    let mut ops = List::from_iter([
        I::LoadI {
            dst: Reg(0),
            value: 73,
        },
        I::Call {
            dst: Reg(2),
            func_id: 1,
            args: RegRange::new(Reg(0), 1),
        },
        I::IsVar {
            dst: Reg(3),
            value: Reg(2),
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(3),
            offset: 3,
        },
        I::GetVariantData {
            dst: Reg(4),
            variant: Reg(2),
            field: 0,
        },
        I::Jmp { offset: 2 },
        I::LoadI {
            dst: Reg(4),
            value: -17,
        },
    ]);
    if follow == Follow::Handler {
        ops.push(I::TryBegin { handler_offset: 4 });
    }
    let overlap = follow == Follow::Overlap;
    let result = if overlap || follow == Follow::Overwrite {
        Reg(2)
    } else {
        Reg(5)
    };
    let invoke = || I::Call {
        dst: result,
        func_id: 2,
        args: RegRange::new(if overlap { Reg(2) } else { Reg(4) }, 1),
    };
    ops.push(invoke());
    match follow {
        Follow::Second => ops.push(invoke()),
        Follow::Observed | Follow::ObservedIntercept => {
            // Interleaving unrelated operations used to defeat the static
            // short proof. No release is legal before the last actual call.
            ops.push(I::Not {
                dst: Reg(3),
                src: Reg(3),
            });
            for _ in 0..4 {
                ops.push(invoke());
            }
            if follow == Follow::ObservedIntercept {
                ops.push(I::Call {
                    dst: result,
                    func_id: 3,
                    args: RegRange::new(Reg(4), 1),
                });
            }
        }
        Follow::Four | Follow::Five => {
            for _ in 1..if follow == Follow::Four { 4 } else { 5 } {
                ops.push(invoke());
            }
        }
        Follow::ColdBranch => {
            // Same declaration, different PC. The earlier call is warm,
            // but the call on the untaken edge has no live evidence.
            ops.push(I::JmpNot {
                cond: Reg(3),
                offset: 2,
            });
            ops.push(invoke());
        }
        Follow::SecondIntercept => ops.push(I::Call {
            dst: result,
            func_id: 3,
            args: RegRange::new(Reg(4), 1),
        }),
        _ => {}
    }
    if follow == Follow::Handler {
        ops.push(I::TryEnd);
    }
    ops.push(I::Ret { value: result });
    if follow == Follow::Handler {
        // A throw from the ordinary call could bypass its destination.
        ops.push(I::GetVariantData {
            dst: Reg(4),
            variant: Reg(2),
            field: 0,
        });
        ops.push(I::Ret { value: Reg(4) });
    }
    add(&mut module, main, ops);
    producer(&mut module, path);

    let mut callee =
        FunctionDescriptor::new(module.intern_string(if follow == Follow::Intercept {
            // The wrapper can depend on the carrier even when this invocation
            // falls through to the source body.
            "Heap.into_raw"
        } else {
            "liveness.forward"
        }));
    callee.return_type = INT;
    callee.params.push(ParamDescriptor {
        name: module.intern_string("argument"),
        type_ref: if overlap {
            TypeRef::Concrete(STEP)
        } else {
            INT
        },
        ..Default::default()
    });
    let mut body = List::new();
    if overlap {
        // The argument read occurs before the same slot receives the result.
        body.push(I::GetVariantData {
            dst: Reg(0),
            variant: Reg(0),
            field: 0,
        });
    }
    body.push(I::Ret { value: Reg(0) });
    if matches!(follow, Follow::SecondIntercept | Follow::ObservedIntercept) {
        add(&mut module, callee.clone(), body.clone());
        callee.name = module.intern_string("Heap.into_raw");
    }
    add(&mut module, callee, body);
    let mut vm = if strict {
        InterpreterImage::decode(&serialize_module(&module).unwrap())
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap()
    } else {
        Interpreter::try_new(module.into()).unwrap()
    };
    vm.run_global_ctors().unwrap();
    vm
}

fn consume_then_call(vm: &mut Interpreter, freed: u64) -> (i64, u64) {
    let initial = vm.state.heap.stats().clone();
    let live = vm.state.heap.object_count();
    let before = vm.state.global_instruction_count;
    let value = vm.execute_function(FunctionId(0)).unwrap();
    let heap = &vm.state.heap;
    assert_eq!(heap.stats().total_allocs - initial.total_allocs, 1);
    assert_eq!(heap.stats().total_frees - initial.total_frees, freed);
    assert_eq!(heap.object_count(), live + 1 - freed as usize);
    (
        value.try_as_i64().unwrap(),
        vm.state.global_instruction_count - before,
    )
}

#[test]
fn a_direct_call_needs_live_site_evidence_on_every_entry() {
    for follow in [
        Follow::Plain,
        Follow::Empty,
        Follow::Overwrite,
        Follow::Second,
        Follow::Four,
        Follow::Five,
        Follow::Observed,
    ] {
        let mut strict = across_call(follow, true);
        let mut ordinary = across_call(follow, false);
        let expected = match follow {
            Follow::Empty => (-17, 10),
            Follow::Second => (73, 16),
            Follow::Four => (73, 20),
            Follow::Five => (73, 22),
            Follow::Observed => (73, 23),
            _ => (73, 14),
        };
        for freed in [0, 1, 1] {
            assert_eq!(consume_then_call(&mut ordinary, 0), expected, "{follow:?}");
            assert_eq!(
                consume_then_call(&mut strict, freed),
                expected,
                "{follow:?}"
            );
        }
        // A surviving control-flow plan must not retain call authority.
        strict.reset();
        assert_eq!(consume_then_call(&mut strict, 0), expected);
        assert_eq!(consume_then_call(&mut strict, 1), expected);
        strict.state.module = std::sync::Arc::new((*strict.state.module).clone());
        assert_eq!(consume_then_call(&mut strict, 0), expected);
    }
}

#[test]
fn implicit_observers_and_escaping_arguments_keep_the_owner_even_when_warm() {
    for (follow, steps) in [
        (Follow::Overlap, 15),
        (Follow::ColdBranch, 15),
        (Follow::SecondIntercept, 16),
        (Follow::ObservedIntercept, 25),
        (Follow::Intercept, 14),
        (Follow::Handler, 16),
    ] {
        let mut strict = across_call(follow, true);
        let mut ordinary = across_call(follow, false);
        for _ in 0..3 {
            assert_eq!(
                consume_then_call(&mut ordinary, 0),
                (73, steps),
                "{follow:?}"
            );
            assert_eq!(consume_then_call(&mut strict, 0), (73, steps), "{follow:?}");
        }
    }
}

// T6397. Counting forces the ordinary handlers on the very same checked image.
#[derive(Debug, PartialEq)]
struct ObservedSuffix {
    outcome: Result<i64, verum_common::Text>,
    pc: List<(FunctionId, u32)>,
    charged: u64,
    top: usize,
    slots: List<(u32, u16)>,
    allocations: u64,
    frees: u64,
    live: usize,
    bytes: usize,
    peak: usize,
    total_bytes: u64,
    next_generation: u32,
}

fn compare_suffix(
    path: Path,
    limit: u64,
    start: u64,
    cancel: bool,
    zero_work: bool,
) -> ObservedSuffix {
    use std::sync::{Arc, atomic::AtomicBool};
    let mut module = fixture(path);
    let bytes = verum_vbc::serialize::serialize_interpreter_cache(&mut module).unwrap();
    let run = |mut image: InterpreterImage, count| {
        image.prepare_dispatch();
        let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
        vm.run_global_ctors().unwrap();
        // Supply the same existing vacancy for both arities. Cold classes
        // must take the allocating path even on a fully admitted image.
        vm.state.heap.alloc(TypeId::U64, 8).unwrap();
        vm.state.heap.alloc(TypeId::U64, 16).unwrap();
        vm.state.config.count_instructions = count;
        vm.state.config.max_instructions = limit;
        vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(cancel)));
        if zero_work {
            vm.state.config.typed_copy_limits.max_work = 0;
        }
        vm.state.global_instruction_count = start;
        let outcome = vm
            .execute_function(FunctionId(0))
            .map(|v| v.try_as_i64().unwrap())
            .map_err(|e| verum_common::Text::from(format!("{e:?}")));
        let top = vm.state.registers.top();
        // Both test frames have six slots. Compare retired generations only
        // after making them live again, including the payload's typed drop.
        if top < 12 {
            vm.state
                .registers
                .try_push_frame((12 - top) as u16)
                .unwrap();
        }
        let heap = &mut vm.state.heap;
        ObservedSuffix {
            outcome,
            pc: vm
                .state
                .call_stack
                .iter()
                .map(|f| (f.function, f.pc))
                .collect(),
            charged: vm.state.global_instruction_count,
            top,
            slots: (0..12)
                .map(|s| vm.state.registers.get_generation_epoch(s))
                .collect(),
            allocations: heap.stats().total_allocs,
            frees: heap.stats().total_frees,
            live: heap.object_count(),
            bytes: heap.allocated(),
            peak: heap.stats().peak_bytes,
            total_bytes: heap.stats().total_bytes,
            next_generation: heap.next_generation(),
        }
    };
    let cached = || InterpreterImage::decode_cache(&bytes).unwrap();
    let expected = run(cached(), true);
    let linked = InterpreterImage::from_linked(fixture(path).into()).unwrap();
    for image in [cached(), linked] {
        assert_eq!(
            run(image, false),
            expected,
            "{path:?} limit={limit} start={start}"
        );
    }
    expected
}

#[test]
fn suffix_fuel_edges_agree_with_the_counting_dispatcher() {
    for (path, total) in [
        (Path::Present, 11),
        (Path::Empty, 8),
        (Path::Method, 14),
        (Path::Loop, 29),
    ] {
        for fuel in 1..=total {
            let row = compare_suffix(path, fuel, 0, false, false);
            assert_eq!(row.outcome.is_ok(), fuel == total);
        }
    }
}

#[test]
fn suffix_never_consumes_across_cancellation_or_a_failed_drop() {
    for (path, total) in [(Path::Present, 11), (Path::Empty, 8), (Path::Method, 14)] {
        for remaining in 1..=total {
            let row = compare_suffix(path, 0, 256 - remaining, true, false);
            assert!(row.outcome.is_err());
            assert_eq!(row.charged, 256);
        }
        let row = compare_suffix(path, 0, 255 - total, true, false);
        assert!(row.outcome.is_ok());
        assert_eq!(row.charged, 255);
    }
    let row = compare_suffix(Path::Present, 0, 0, false, true);
    assert!(row.outcome.is_err());
    assert_eq!(row.frees, 0);
}

#[test]
fn alias_and_exception_observers_still_block_early_retirement() {
    for path in [
        Path::Escape,
        Path::ReadAgain,
        Path::HandlerRead,
        Path::ConditionalRead,
    ] {
        let row = compare_suffix(path, 0, 0, false, false);
        assert!(row.outcome.is_ok());
        assert_eq!(row.frees, 0);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reuse {
    NoReceiver,
    NoReceiverReinstalled,
    Retired,
    ActiveOnSecondVisit,
    Reinstalled,
    AliasingArm,
    OtherBody,
    UnboundArm,
    ReadAgain,
}

// r2 was a borrowed receiver in a previous scope. Its old cleanup reads r2
// on unwind. The following call overwrites r2 with a sum and projects once.
fn reused_slot(case: Reuse) -> VbcModule {
    use verum_vbc::types::{CbgrTier, Mutability};
    let mut m = VbcModule::new("turn".into());
    declarations(&mut m, Path::Loop);
    let mut main = FunctionDescriptor::new(m.intern_string("turn.main"));
    main.return_type = INT;
    let method_id = m.intern_string("dyn:turn.Source.advance").0;
    let first_id = if case == Reuse::OtherBody {
        // Same owner, member spelling, arity and slot, distinct protocol
        // implementations. Only the second body is isolated.
        let mut other = m.get_type(SOURCE).unwrap().clone();
        other.id = TypeId(SOURCE.0 + 1);
        other.name = m.intern_string("Alternate");
        let cell = m.types.iter_mut().find(|ty| ty.id == CELL).unwrap();
        let mut row = cell.protocols[0].clone();
        row.protocol = ProtocolId(other.id.0);
        row.methods[0] = 2;
        cell.protocols.push(row);
        m.types.push(other);
        m.header.type_table_count = m.types.len() as u32;
        m.intern_string("dyn:turn.Alternate.advance").0
    } else {
        method_id
    };
    let bind = || I::BindMethodReceiver {
        type_ref: TypeRef::Concrete(CELL),
    };
    let advance = |receiver, dst, method_id| I::CallM {
        dst,
        receiver,
        method_id,
        args: RegRange::default(),
    };
    let cleanup = || I::DropTyped {
        src: Reg(2),
        type_ref: TypeRef::Concrete(CELL),
    };
    let new = |dst| I::New {
        dst,
        type_id: CELL.0,
        field_count: 1,
    };
    let set = |obj| I::SetF {
        obj,
        field_idx: 0,
        value: Reg(0),
    };
    let mut ops = List::new();
    ops.extend([
        I::LoadI {
            dst: Reg(0),
            value: 73,
        },
        I::LoadFalse { dst: Reg(5) },
    ]);
    let head = ops.len() as i32;
    ops.extend([
        new(Reg(2)),
        set(Reg(2)),
        I::TryBegin { handler_offset: 7 },
        bind(),
        advance(Reg(2), Reg(4), first_id),
        cleanup(),
        I::JmpIf {
            cond: Reg(5),
            offset: 2,
        },
        I::TryEnd,
        I::Jmp { offset: 3 },
        cleanup(),
        I::RethrowException,
    ]);
    // The first scope can also own an ordinary local that was never a
    // receiver. The exact same exceptional edge must still be checked.
    if matches!(case, Reuse::NoReceiver | Reuse::NoReceiverReinstalled) {
        ops[head as usize + 3] = I::Nop;
        ops[head as usize + 4] = I::Nop;
    }
    let handler = ops.len() as i32 - 2;
    if case == Reuse::UnboundArm {
        // Identical spelling but no binding. The call must block the proof
        // even though it is never taken on this particular run.
        ops.extend([I::Jmp { offset: 2 }, advance(Reg(2), Reg(4), method_id)]);
    }
    ops.extend([
        new(Reg(1)),
        set(Reg(1)),
        I::Mov {
            dst: Reg(4),
            src: Reg(0),
        },
        bind(),
        advance(Reg(1), Reg(2), method_id),
        I::IsVar {
            dst: Reg(3),
            value: Reg(2),
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(3),
            offset: 2,
        },
        I::GetVariantData {
            dst: Reg(4),
            variant: Reg(2),
            field: 0,
        },
    ]);
    match case {
        Reuse::ActiveOnSecondVisit => {
            // Same instructions, same cached site. The second visit leaves
            // the handler above installed until after the projection.
            let back = head - ops.len() as i32 - 2;
            ops.extend([
                I::JmpIf {
                    cond: Reg(5),
                    offset: 3,
                },
                I::LoadTrue { dst: Reg(5) },
                I::Jmp { offset: back },
                I::TryEnd,
            ]);
        }
        Reuse::Reinstalled | Reuse::NoReceiverReinstalled => {
            // The normal path overwrites r2. A failed field access would
            // dispatch to the newly installed cleanup before the write.
            let handler_offset = handler - ops.len() as i32;
            ops.extend([
                I::TryBegin { handler_offset },
                I::GetF {
                    dst: Reg(2),
                    obj: Reg(1),
                    field_idx: 0,
                },
                I::TryEnd,
            ]);
        }
        Reuse::ReadAgain => ops.push(I::GetVariantData {
            dst: Reg(4),
            variant: Reg(2),
            field: 0,
        }),
        _ => {}
    }
    ops.push(I::Ret { value: Reg(4) });
    add(&mut m, main, ops);
    let mut method = FunctionDescriptor::new(m.intern_string("Cell.advance"));
    method.return_type = TypeRef::Concrete(STEP);
    method.parent_type = Some(CELL);
    method.params.push(ParamDescriptor {
        name: m.intern_string("self"),
        type_ref: TypeRef::Reference {
            inner: Box::new(TypeRef::Concrete(CELL)),
            tier: CbgrTier::Tier1,
            mutability: Mutability::Mutable,
        },
        ..Default::default()
    });
    let mut body = List::new();
    if case == Reuse::AliasingArm {
        body.extend([
            I::Jmp { offset: 2 },
            I::Mov {
                dst: Reg(5),
                src: Reg(0),
            },
        ]);
    }
    body.extend([
        I::GetF {
            dst: Reg(3),
            obj: Reg(0),
            field_idx: 0,
        },
        I::MakeVariantTyped {
            dst: Reg(1),
            type_id: STEP.0,
            tag: 1,
            field_count: 1,
        },
        I::SetVariantData {
            variant: Reg(1),
            field: 0,
            value: Reg(3),
        },
        I::Ret { value: Reg(1) },
    ]);
    if case == Reuse::OtherBody {
        add(&mut m, method.clone(), body.clone());
        method.name = m.intern_string("Alternate.advance");
        body.insert(
            0,
            I::Mov {
                dst: Reg(5),
                src: Reg(0),
            },
        );
        add(&mut m, method, body);
        for (selector, expected) in [(first_id, 2), (method_id, 1)] {
            let (id, _) = m
                .try_bound_method(
                    &TypeRef::Concrete(CELL),
                    verum_vbc::types::StringId(selector),
                    0,
                )
                .unwrap()
                .unwrap();
            assert_eq!(id, FunctionId(expected));
        }
    } else {
        add(&mut m, method, body);
    }
    m
}

#[test]
fn prior_receiver_requires_isolation_and_a_discharged_cleanup_on_every_visit() {
    for case in [
        Reuse::NoReceiver,
        Reuse::NoReceiverReinstalled,
        Reuse::Retired,
        Reuse::ActiveOnSecondVisit,
        Reuse::Reinstalled,
        Reuse::AliasingArm,
        Reuse::OtherBody,
        Reuse::UnboundArm,
        Reuse::ReadAgain,
    ] {
        let module = reused_slot(case);
        let bytes = serialize_module(&module).unwrap();
        let run = |mut vm: Interpreter, count, verified| {
            vm.run_global_ctors().unwrap();
            vm.state.config.count_instructions = count;
            vm.state.heap.alloc(TypeId::U64, 16).unwrap();
            let before = vm.state.heap.stats().clone();
            let result = vm.execute_function(FunctionId(0)).unwrap();
            assert_eq!(result.try_as_i64(), Some(73), "{case:?}");
            assert!(vm.state.exception_handlers.is_empty());
            let after = vm.state.heap.stats();
            let loops = if case == Reuse::ActiveOnSecondVisit {
                2
            } else {
                1
            };
            let retired = verified
                && matches!(
                    case,
                    Reuse::Retired | Reuse::ActiveOnSecondVisit | Reuse::NoReceiver
                );
            let per_loop = if matches!(case, Reuse::NoReceiver | Reuse::NoReceiverReinstalled) {
                3
            } else {
                4
            };
            assert_eq!(
                after.total_allocs - before.total_allocs,
                per_loop * loops,
                "{case:?}"
            );
            assert_eq!(
                after.total_frees - before.total_frees,
                loops + u64::from(retired || (verified && case == Reuse::ReadAgain)),
                "{case:?}"
            );
            assert_eq!(
                after.elided_allocs - before.elided_allocs,
                u64::from(retired && !count),
                "{case:?}"
            );
            vm.state.global_instruction_count
        };
        let base = run(Interpreter::try_new(module.into()).unwrap(), false, false);
        for count in [false, true] {
            let image = InterpreterImage::decode(&bytes).unwrap();
            let vm = image.instantiate(InterpreterConfig::default()).unwrap();
            assert_eq!(run(vm, count, true), base, "{case:?}");
        }
    }
}

#[test]
fn projected_sums_in_distinct_registers_share_the_frame_without_sharing_permission() {
    for intercept in [false, true] {
        let mut m = VbcModule::new("multiple".into());
        declarations(&mut m, Path::Present);
        let mut main = FunctionDescriptor::new(m.intern_string("multiple.main"));
        main.return_type = INT;
        let mut ops = List::from_iter([I::LoadI {
            dst: Reg(0),
            value: 73,
        }]);
        for dst in [Reg(1), Reg(2)] {
            ops.extend([
                I::Call {
                    dst,
                    func_id: 1,
                    args: RegRange::new(Reg(0), 1),
                },
                I::IsVar {
                    dst: Reg(3),
                    value: dst,
                    tag: 0,
                },
                I::JmpIf {
                    cond: Reg(3),
                    offset: 2,
                },
                I::GetVariantData {
                    dst: Reg(4),
                    variant: dst,
                    field: 0,
                },
            ]);
        }
        ops.extend([
            I::Not {
                dst: Reg(3),
                src: Reg(3),
            },
            I::Call {
                dst: Reg(5),
                func_id: 2,
                args: RegRange::new(Reg(4), 1),
            },
            I::Ret { value: Reg(5) },
        ]);
        add(&mut m, main, ops);
        producer(&mut m, Path::Present);
        let name = if intercept {
            "Heap.into_raw"
        } else {
            "multiple.forward"
        };
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.return_type = INT;
        f.params.push(ParamDescriptor {
            name: m.intern_string("x"),
            type_ref: INT,
            ..Default::default()
        });
        add(&mut m, f, List::from_iter([I::Ret { value: Reg(0) }]));
        let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        vm.run_global_ctors().unwrap();
        // The last call is cold on entry 0. An intercept on the final
        // edge must revoke both observations, including the older one.
        for turn in 0..3 {
            let before = vm.state.heap.stats().clone();
            let value = vm.execute_function(FunctionId(0)).unwrap();
            assert_eq!(value.try_as_i64(), Some(73));
            let stats = vm.state.heap.stats();
            assert_eq!(stats.total_allocs - before.total_allocs, 2);
            assert_eq!(
                stats.total_frees - before.total_frees,
                if turn == 0 || intercept { 0 } else { 2 },
                "intercept={intercept} turn={turn}"
            );
        }
    }
}

#[cfg(feature = "heap_census")]
mod decline_census {
    use super::*;
    use serde_json::{Value as Json, json};
    use verum_vbc::{bytecode::decode_instruction, interpreter::InterpreterError};

    fn machine(path: Path) -> Interpreter {
        let bytes = serialize_module(&fixture(path)).unwrap();
        let mut vm = InterpreterImage::decode(&bytes)
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        vm.run_global_ctors().unwrap();
        vm
    }

    fn snapshot(vm: &Interpreter) -> Json {
        let report = vm.state.heap.census();
        assert!(report.complete, "{report:?}");
        let json = serde_json::to_value(report).unwrap();
        assert_eq!(json["variant_losses"], 0);
        assert!(json["variant_declines"].is_array());
        json
    }

    // Derive byte PCs from the linked image, independently of the decision.
    fn check_site(vm: &Interpreter, event: &Json) {
        let module = vm.module();
        let body = |id| {
            let f = module.get_function(FunctionId(id)).unwrap();
            let start = f.bytecode_offset as usize;
            &module.bytecode[start..start + f.bytecode_length as usize]
        };
        let caller = body(0);
        let mut resume = 0;
        while !matches!(
            decode_instruction(caller, &mut resume).unwrap(),
            I::Call { func_id: 1, .. }
        ) {}
        let producer = body(1);
        let mut end = 0;
        let make = loop {
            let pc = end;
            if let I::MakeVariantTyped {
                type_id,
                tag,
                field_count,
                ..
            } = decode_instruction(producer, &mut end).unwrap()
            {
                assert_eq!((type_id, tag, field_count), (STEP.0, 1, 1));
                break pc;
            }
        };
        assert_eq!(
            event["origin"],
            json!({"function_id":1,"pc":make,"caller":0,"return_pc":resume})
        );
        assert_eq!(event["after_make"], end);
        assert_eq!(event["type_id"], STEP.0);
        assert_eq!(event["tag"], 1);
        assert_eq!(event["arity"], 1);
        let decision = &event["decision"];
        if decision["reason"] == "unsupported_consumer"
            || decision["reason"] == "unsupported_producer"
        {
            assert_eq!(decision["methods"], json!([0, 0]));
            assert!(decision["skip"].is_null());
            return;
        }
        let mut methods = [0usize; 2];
        let mut index = 0;
        let mut skip = None;
        while resume < caller.len() {
            match decode_instruction(caller, &mut resume).unwrap() {
                I::GetVariantData { .. } => assert_eq!(decision["after_use"], resume),
                I::JmpNot { offset, .. } => {
                    skip = Some((resume, resume.checked_add_signed(offset as isize).unwrap()))
                }
                I::CallM { .. } => {
                    methods[index] = resume;
                    index += 1;
                }
                _ => {}
            }
        }
        assert_eq!(decision["methods"], json!(methods));
        assert_eq!(decision["skip"], json!(skip));
        assert_eq!(decision["deferred"], false);
        assert_eq!(decision["numeric"], false);
    }

    #[test]
    fn counts_physical_publications_even_after_retirement_and_on_cached_refusals() {
        for (path, reason, result, steps, freed) in [
            (
                Path::Methods(Methods::Float),
                "consumer_two_methods",
                97,
                19,
                true,
            ),
            (
                Path::SingleGuard {
                    arm: GuardArm::Bits,
                    skip: true,
                },
                "consumer_skip_edge",
                73,
                14,
                true,
            ),
            (
                Path::SingleGuard {
                    arm: GuardArm::Bits,
                    skip: false,
                },
                "consumer_skip_edge",
                3,
                15,
                true,
            ),
            (Path::ReadAgain, "unsupported_consumer", 1, 12, false),
            (Path::Escape, "unsupported_producer", 73, 14, false),
        ] {
            let mut vm = machine(path);
            for count in 1..=2u64 {
                let before = vm.state.global_instruction_count;
                let actual = vm.execute_function(FunctionId(0)).unwrap();
                assert_eq!(actual.try_as_i64(), Some(result), "{path:?}");
                assert_eq!(
                    vm.state.global_instruction_count - before,
                    steps,
                    "{path:?}"
                );
                let report = snapshot(&vm);
                let rows = report["variant_declines"].as_array().unwrap();
                assert_eq!(rows.len(), 1, "{path:?}: {rows:?}");
                let event = &rows[0][0];
                assert_eq!(rows[0][1], count);
                assert_eq!(event["decision"]["reason"], reason, "{path:?}");
                check_site(&vm, event);
                let traffic = report["traffic"].as_array().unwrap();
                let mut source = traffic.iter().filter(|row| row["type_id"] == STEP.0);
                let published = source.next().unwrap();
                assert!(source.next().is_none());
                assert_eq!(published["origin"], event["origin"]);
                assert_eq!(published["objects"], count);
                assert_eq!(published["retired_objects"], if freed { count } else { 0 });
            }
            vm.reset();
            assert_eq!(snapshot(&vm)["variant_declines"], json!([]));
        }
    }

    #[test]
    fn pre_constructor_stops_and_elided_values_never_enter_the_decline_ledger() {
        // Steps 1–2 enter the producer. The third constructs its result.
        // Step 10 reads the payload. A stop at nine requires a real owner.
        for limit in [2, 9, 11] {
            let mut vm = machine(Path::Present);
            // Supply a page with a free slot so the complete run can fold.
            vm.state.heap.alloc(TypeId::U64, 16).unwrap();
            vm.state.config.max_instructions = limit;
            let result = vm.execute_function(FunctionId(0));
            if limit == 11 {
                assert_eq!(result.unwrap().try_as_i64(), Some(73));
            } else {
                assert!(
                    matches!(result, Err(InterpreterError::InstructionLimitExceeded {limit:n,..}) if n == limit)
                );
            }
            let report = snapshot(&vm);
            let rows = report["variant_declines"].as_array().unwrap();
            assert_eq!(vm.state.heap.stats().elided_allocs, u64::from(limit == 11));
            if limit == 9 {
                assert_eq!(rows.len(), 1);
                assert_eq!(rows[0][1], 1);
                assert_eq!(rows[0][0]["decision"]["reason"], "fuel");
                check_site(&vm, &rows[0][0]);
            } else {
                assert!(rows.is_empty(), "{report:?}");
            }
        }
    }
}
