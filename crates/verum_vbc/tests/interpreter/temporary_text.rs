//! Proof boundaries for temporary inline Text. Use the actual VBC codec,
//! including fixed-up control-flow targets and a common declaration name.
use super::*;
use crate::{
    bytecode::{encode_instruction, encode_instructions_with_fixup},
    module::{FunctionDescriptor, ParamDescriptor},
};

fn image(code: &[I], arity: usize) -> VbcModule {
    let mut m = VbcModule::new("temporary".into());
    let mut f = FunctionDescriptor::new(m.intern_string("temporary.inspect"));
    f.id = FunctionId(0);
    f.register_count = 16;
    f.params.resize_with(arity, ParamDescriptor::default);
    f.has_source_body = true;
    f.bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
    m.add_function(f);
    m
}

fn method(receiver: u16, dst: u16, start: u16, count: u8) -> I {
    I::CallM {
        dst: Reg(dst),
        receiver: Reg(receiver),
        method_id: 0,
        args: RegRange::new(Reg(start), count),
    }
}

#[test]
fn temporary_text_loan_requires_a_kill_and_no_argument_alias() {
    let mut code = [
        I::Call {
            dst: Reg(1),
            func_id: 0,
            args: RegRange::new(Reg(0), 1),
        },
        method(1, 5, 0, 0),
        I::LoadUnit { dst: Reg(1) },
        I::Ref {
            dst: Reg(6),
            src: Reg(1),
        },
        method(5, 4, 6, 1),
        I::Mov {
            dst: Reg(7),
            src: Reg(4),
        },
        I::NewList {
            dst: Reg(5),
            capacity_hint: 0,
        },
        I::Ret { value: Reg(7) },
    ];
    let mut prefix = vec![];
    encode_instruction(&code[0], &mut prefix);
    let check = |body: &[I]| caller(&image(body, 0), FunctionId(0), prefix.len() as u32);
    let receipt = check(&code).unwrap();
    assert_eq!(
        (receipt.variant, receipt.owner, receipt.output),
        (Reg(1), Reg(5), Reg(4))
    );
    for (i, op) in [
        (1, method(1, 1, 0, 0)),
        (
            3,
            I::Ref {
                dst: Reg(6),
                src: Reg(5),
            },
        ),
        (4, method(5, 4, 5, 1)),
        (4, method(5, 5, 6, 1)),
        (
            5,
            I::Mov {
                dst: Reg(7),
                src: Reg(5),
            },
        ),
        (6, I::Ret { value: Reg(5) }),
        (
            6,
            I::CallG {
                dst: Reg(5),
                func_id: 0,
                type_args: vec![],
                args: RegRange::new(Reg(5), 1),
            },
        ),
    ] {
        let old = std::mem::replace(&mut code[i], op);
        assert!(check(&code).is_none(), "{:?}", code[i]);
        code[i] = old;
    }
}

#[test]
fn temporary_text_projection_must_clear_the_read_field_before_drop() {
    let mut code = [
        I::IsVar {
            dst: Reg(1),
            value: Reg(0),
            tag: 0,
        },
        I::JmpNot {
            cond: Reg(1),
            offset: 7,
        },
        I::GetVariantData {
            dst: Reg(1),
            variant: Reg(0),
            field: 0,
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::LoadUnit { dst: Reg(3) },
        I::SetVariantData {
            variant: Reg(0),
            field: 0,
            value: Reg(3),
        },
        I::DropTyped {
            src: Reg(0),
            type_ref: TypeRef::Instantiated {
                base: TypeId::RESULT,
                args: vec![
                    TypeRef::Concrete(TypeId::TEXT),
                    TypeRef::Concrete(TypeId::INT),
                ],
            },
        },
        I::Ret { value: Reg(2) },
        I::Ret { value: Reg(0) },
    ];
    let check = |body: &[I]| projection(&image(body, 1), FunctionId(0));
    assert!(check(&code).is_some());
    for (i, op) in [
        (
            0,
            I::IsVar {
                dst: Reg(1),
                value: Reg(0),
                tag: 1,
            },
        ),
        (
            3,
            I::SetF {
                obj: Reg(3),
                field_idx: 0,
                value: Reg(1),
            },
        ),
        (
            4,
            I::Mov {
                dst: Reg(3),
                src: Reg(2),
            },
        ),
        (
            5,
            I::SetVariantData {
                variant: Reg(0),
                field: 1,
                value: Reg(3),
            },
        ),
        (
            5,
            I::SetVariantData {
                variant: Reg(1),
                field: 0,
                value: Reg(3),
            },
        ),
        (5, I::Nop),
        (6, I::Nop),
        (7, I::Ret { value: Reg(3) }),
    ] {
        let old = std::mem::replace(&mut code[i], op);
        assert!(check(&code).is_none(), "{:?}", code[i]);
        code[i] = old;
    }
}

#[test]
fn temporary_text_raw_address_remains_a_loan_after_an_integer_conversion() {
    let mut code = [
        method(2, 5, 0, 0),
        I::CvtToI {
            dst: Reg(6),
            src: Reg(5),
        },
        I::Mov {
            dst: Reg(7),
            src: Reg(6),
        },
        I::LoadI {
            dst: Reg(6),
            value: 0,
        },
        I::Mov {
            dst: Reg(8),
            src: Reg(4),
        },
        I::Call {
            dst: Reg(6),
            func_id: 0,
            args: RegRange::new(Reg(6), 3),
        },
        I::Ret { value: Reg(6) },
    ];
    let check = |ops: &[I]| raw(&image(ops, 5), FunctionId(0), Role::Copy);
    assert!(check(&code).is_some());
    for op in [
        I::SetF {
            obj: Reg(1),
            field_idx: 0,
            value: Reg(7),
        },
        I::Ret { value: Reg(7) },
        I::Call {
            dst: Reg(6),
            func_id: 0,
            args: RegRange::new(Reg(7), 3),
        },
        I::Ref {
            dst: Reg(9),
            src: Reg(7),
        },
        I::Throw { error: Reg(7) },
    ] {
        code[6] = op;
        assert!(check(&code).is_none(), "{:?}", code[6]);
    }
}

#[test]
fn temporary_text_selected_leaf_must_confine_the_pointer() {
    let mut getter = [
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::Ret { value: Reg(1) },
    ];
    let prove = |code: &[I], n, role| raw(&image(code, n), FunctionId(0), role);
    assert!(prove(&getter, 1, Role::Getter).is_some());
    getter[0] = I::SetF {
        obj: Reg(1),
        field_idx: 0,
        value: Reg(0),
    };
    assert!(prove(&getter, 1, Role::Getter).is_none());
    let mut leaf = [
        I::FfiExtended {
            sub_op: SystemSubOpcode::CMemcpy as u8,
            operands: vec![0, 1, 2],
        },
        I::Ret { value: Reg(0) },
    ];
    assert!(prove(&leaf, 3, Role::Span).is_some());
    // A Text append establishes neither the original byte address nor a
    // fresh slice destination, even if all three encoded registers match.
    let append = I::TextExtended {
        sub_op: crate::instruction::TextSubOpcode::AppendReserved as u8,
        operands: vec![0, 1, 2],
    };
    assert!(prove(&[append.clone(), leaf[1].clone()], 3, Role::Span).is_none());
    assert!(prove(&[leaf[0].clone(), append, leaf[1].clone()], 3, Role::Span).is_none());
    leaf[1] = I::Ret { value: Reg(1) };
    assert!(prove(&leaf, 3, Role::Span).is_none());
    leaf[1] = I::Ret { value: Reg(0) };
    leaf[0] = I::FfiExtended {
        sub_op: SystemSubOpcode::CMemcpy as u8,
        operands: vec![1, 0, 2],
    };
    assert!(prove(&leaf, 3, Role::Span).is_none());
    let mut m = image(&leaf, 3);
    m.functions[0].is_generator = true;
    assert!(raw(&m, FunctionId(0), Role::Span).is_none());
}

#[test]
fn temporary_text_rejects_prior_slot_address_and_reconstructed_pointer() {
    let mut body = [
        I::Ref {
            dst: Reg(6),
            src: Reg(5),
        },
        I::LoadUnit { dst: Reg(6) },
        I::Call {
            dst: Reg(1),
            func_id: 0,
            args: RegRange::new(Reg(0), 0),
        },
        method(1, 5, 0, 0),
        I::LoadUnit { dst: Reg(1) },
        method(5, 4, 1, 1),
        I::NewList {
            dst: Reg(5),
            capacity_hint: 0,
        },
        I::Ret { value: Reg(4) },
    ];
    let check = |code: &[I]| {
        let mut prefix = vec![];
        encode_instructions_with_fixup(&code[..3], &mut prefix);
        caller(&image(code, 0), FunctionId(0), prefix.len() as u32)
    };
    assert!(check(&body).is_none());
    body[0] = I::Ref {
        dst: Reg(6),
        src: Reg(7),
    };
    assert!(check(&body).is_some());
    let fake = image(&[I::Ret { value: Reg(0) }], 1);
    assert!(raw(&fake, FunctionId(0), Role::Getter).is_none());
}

#[test]
fn temporary_text_issue_does_not_survive_an_interruption_or_nested_dispatch() {
    use super::super::Locals;
    use crate::{
        interpreter::{
            InterpreterConfig, InterpreterImage,
            dispatch_table::{
                handlers::heap_helpers::wrap_in_variant, validate_frame_parameter_convention,
            },
        },
        serialize::serialize_module,
        value::Value,
    };
    let producer = I::Call {
        dst: Reg(1),
        func_id: 0,
        args: RegRange::new(Reg(0), 0),
    };
    let mut prefix = vec![];
    encode_instruction(&producer, &mut prefix);
    let mut module = image(
        &[
            producer,
            method(1, 5, 0, 0),
            I::LoadUnit { dst: Reg(1) },
            method(5, 4, 1, 1),
            I::NewList {
                dst: Reg(5),
                capacity_hint: 0,
            },
            I::Ret { value: Reg(4) },
        ],
        0,
    );
    module.header.function_table_count = 1;
    for action in [
        "interrupt",
        "callback",
        "slot",
        "readmit",
        "diagnostics",
        "alias",
        "stale_alias",
        "resume",
        "module",
    ] {
        let mut vm = InterpreterImage::decode(&serialize_module(&module).unwrap())
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        let s = &mut vm.state;
        assert!(!s.transient.enter(0, &s.module));
        s.call_stack
            .push_frame(FunctionId(0), 16, 0, Reg(0))
            .unwrap();
        s.registers.push_frame(16);
        // Real static initializers establish flat register access through
        // an ordinary write. A never-used RegisterFile starts unclassified.
        s.set_reg(Reg(0), Value::unit());
        Locals::begin_dispatch(s);
        assert!(crate::interpreter::transient::verified_entry(
            s,
            FunctionId(0)
        ));
        assert!(s.ambient_roots_disjoint(|_| true));
        assert_eq!(s.transient.local_lists.text_origin(), Some(FunctionId(0)));
        validate_frame_parameter_convention(s).unwrap();
        assert!(super::super::eligible(s, FunctionId(0)));
        assert!(matches!(
            crate::drop_plan::build(&s.module, &TypeRef::Concrete(TypeId::TEXT)),
            Ok(crate::drop_plan::DropPlan::Text)
        ));
        s.set_pc(prefix.len() as u32);
        let text = Value::from_ptr(s.heap.alloc_text(b"fresh inline body").unwrap().as_ptr());
        let result = wrap_in_variant(s, "Result", 0, &[text]).unwrap();
        let live = s.heap.object_count();
        assert!(caller(&s.module, FunctionId(0), s.pc()).is_some());
        // Warm the static proof but discard the actual grant. Even the same
        // publication in this frame must acquire a fresh permission.
        Locals::fresh_text_variant(s, result, text);
        assert!(s.transient.local_lists.text.active.take().is_some());
        assert!(s.transient.local_lists.text.publication.0.is_some());
        match action {
            "diagnostics" => s.config.trace_enabled = true,
            "alias" | "stale_alias" => {
                let generation = s.registers.get_generation(5);
                s.set_reg(Reg(7), Value::cbgr_regref(5, generation, false));
                if action == "stale_alias" {
                    s.registers.bump_generation(5);
                }
            }
            "resume" => s.set_pc(s.pc() + 1),
            "module" => {
                // Alias the ids but change the bytecode in a distinct Arc.
                s.module = std::sync::Arc::new(image(&[I::RetV], 0));
                assert!(!super::super::eligible(s, FunctionId(0)));
            }
            _ => {}
        }
        Locals::fresh_text_variant(s, result, text);
        assert_eq!(
            s.transient.local_lists.text.active.is_some(),
            matches!(action, "interrupt" | "callback" | "readmit" | "slot"),
            "{action}"
        );
        match action {
            "interrupt" => s.transient.local_lists.interrupt(),
            "callback" => {
                let saved = s.transient.enter(1, &s.module);
                s.transient.leave(saved);
            }
            "readmit" => {
                s.transient.admit(&s.module, s.module.functions.len());
                assert!(s.transient.local_lists.text.publication.0.is_none());
            }
            "module" => {
                s.bind_image();
                assert!(s.transient.local_lists.text.publication.0.is_none());
            }
            "slot" => {
                s.registers.bump_generation(5);
                let p = s.transient.local_lists.text.active.take().unwrap();
                assert!(p.intact(s).is_none());
            }
            _ => {}
        }
        assert!(s.transient.local_lists.text.active.is_none());
        assert_eq!(s.heap.object_count(), live);
        assert!(s.heap.contains(text.as_ptr()));
    }
}

#[test]
fn temporary_text_waits_for_the_store_and_scrubs_the_widest_returned_frame() {
    use super::super::{Locals, Phase, Slice};
    use crate::{
        interpreter::{
            InterpreterConfig, InterpreterImage, InterpreterState,
            dispatch_table::{
                do_return,
                handlers::{exceptions, heap_helpers::wrap_in_variant},
                validate_frame_parameter_convention,
            },
        },
        serialize::serialize_module,
        value::Value,
    };
    fn push(s: &mut InterpreterState, width: u16, dst: Reg) {
        let pc = s.pc();
        s.call_stack
            .push_frame(FunctionId(0), width, pc, dst)
            .unwrap();
        s.registers.push_frame(width);
        validate_frame_parameter_convention(s).unwrap();
        assert!(super::super::eligible(s, FunctionId(0)));
        assert!(matches!(
            crate::drop_plan::build(&s.module, &TypeRef::Concrete(TypeId::TEXT)),
            Ok(crate::drop_plan::DropPlan::Text)
        ));
    }
    fn pop(s: &mut InterpreterState) {
        let f = s.call_stack.pop_frame().unwrap();
        s.registers.pop_frame(f.reg_base);
    }
    let mut getter = image(
        &[
            I::GetF {
                dst: Reg(63),
                obj: Reg(0),
                field_idx: 0,
            },
            I::Ret { value: Reg(63) },
        ],
        1,
    );
    getter.functions[0].register_count = 64;
    assert!(raw(&getter, FunctionId(0), Role::Getter).is_some());

    for mode in ["throw", "alias", "return", "list", "wrong_dst"] {
        let store = if matches!(mode, "list" | "wrong_dst") {
            I::NewList {
                dst: Reg(5),
                capacity_hint: 0,
            }
        } else {
            I::CallG {
                dst: Reg(5),
                func_id: 0,
                type_args: vec![],
                args: RegRange::new(Reg(0), 0),
            }
        };
        let mut m = image(
            &[
                I::TryBegin { handler_offset: 8 },
                I::Call {
                    dst: Reg(1),
                    func_id: 0,
                    args: RegRange::new(Reg(0), 0),
                },
                method(1, 5, 0, 0),
                I::LoadUnit { dst: Reg(1) },
                method(5, 4, 1, 1),
                store,
                I::TryEnd,
                I::Ret { value: Reg(4) },
                I::Ret { value: Reg(5) },
            ],
            0,
        );
        m.header.function_table_count = 1;
        let mut pc = 0;
        for _ in 0..2 {
            decode_instruction(&m.bytecode, &mut pc).unwrap();
        }
        let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        let s = &mut vm.state;
        assert!(!s.transient.enter(0, &s.module));
        s.call_stack
            .push_frame(FunctionId(0), 16, 0, Reg(0))
            .unwrap();
        s.registers.push_frame(16);
        // Real static initializers establish flat register access through
        // an ordinary write. A never-used RegisterFile starts unclassified.
        s.set_reg(Reg(0), Value::unit());
        Locals::begin_dispatch(s);
        assert!(crate::interpreter::transient::verified_entry(
            s,
            FunctionId(0)
        ));
        assert!(s.ambient_roots_disjoint(|_| true));
        assert_eq!(s.transient.local_lists.text_origin(), Some(FunctionId(0)));
        validate_frame_parameter_convention(s).unwrap();
        assert!(super::super::eligible(s, FunctionId(0)));
        assert!(matches!(
            crate::drop_plan::build(&s.module, &TypeRef::Concrete(TypeId::TEXT)),
            Ok(crate::drop_plan::DropPlan::Text)
        ));
        s.set_pc(1);
        exceptions::handle_try_begin(s).unwrap();
        s.set_pc(pc as u32);
        let text = Value::from_ptr(
            s.heap
                .alloc_text(b"fresh body under observation")
                .unwrap()
                .as_ptr(),
        );
        // Model the post-projection ledger. No live variant field retains
        // this Text. The producer, slot generation and storage are real.
        let wrapper = wrap_in_variant(s, "Result", 0, &[Value::unit()]).unwrap();
        assert!(caller(&s.module, FunctionId(0), s.pc()).is_some());
        Locals::fresh_text_variant(s, wrapper, text);
        let p = s.transient.local_lists.text.active.as_mut().unwrap();
        let (observe, overwrite, data) = (p.site.observe, p.site.overwrite, p.data);
        p.phase = Phase::Building(FunctionId(0));
        p.child = Some(Slice {
            id: FunctionId(0),
            start: 0,
            len: 1,
            copy: Some(FunctionId(0)),
            getter: Some(FunctionId(0)),
            destination: None,
        });
        s.set_reg(Reg(5), text);
        s.set_pc(observe);
        push(s, 16, Reg(4));
        let generation = s.registers.get_generation(5);
        s.set_reg(Reg(0), Value::cbgr_regref(5, generation, false));
        for depth in [3, 4] {
            push(s, 16, Reg(1));
            let locals = &s.transient.local_lists;
            assert_eq!(s.call_stack.depth(), depth);
            assert!(locals.check_text_call(depth));
            assert!(!locals.check_direct_frame(depth));
            assert!(!locals.permits_direct_return(depth, None));
            assert!(!locals.permits_direct_return(depth, Some((RegRange::new(Reg(0), 1), Reg(0)))));
        }
        push(s, 64, Reg(1));
        let tail = Reg((s.registers.top() - 1) as u16);
        s.set_reg(Reg(63), Value::from_i64(data as i64));
        s.set_reg(Reg(62), Value::from_i64(111));
        assert!(s.transient.local_lists.departing(5));
        let raw_address = s.get_reg(Reg(63));
        Locals::finish(s, raw_address);
        for _ in 0..3 {
            pop(s);
        }
        assert_eq!(s.registers.get(0, tail).try_as_i64(), Some(data as i64));
        // Isolate the final successful observer exit. Body validation
        // and the descriptor release decision have their own tests.
        s.transient.local_lists.text.active.as_mut().unwrap().child = None;
        Locals::finish_text(s, Value::from_i64(11), true);
        pop(s);
        assert!(s.registers.get(0, tail).is_unit());
        assert_eq!(s.registers.get(0, Reg(tail.0 - 1)).try_as_i64(), Some(111));
        assert_eq!(s.get_reg(Reg(5)).to_bits(), text.to_bits());
        assert!(s.heap.contains(text.as_ptr()));
        s.set_pc(overwrite);
        match mode {
            "list" | "wrong_dst" => {
                let dst = if mode == "list" { Reg(5) } else { Reg(6) };
                let retired = Locals::overwriting(s, dst);
                assert_eq!(retired.is_some(), mode == "list");
                if let Some(loan) = retired {
                    assert_eq!(loan.slot, Reg(5));
                    assert_eq!(loan.generation, s.registers.get_generation_epoch(5));
                }
                assert!(Locals::overwriting(s, dst).is_none());
            }
            _ => {
                if mode == "alias" {
                    s.set_reg(Reg(10), text);
                }
                push(s, 16, Reg(5));
                if mode == "throw" {
                    exceptions::dispatch_thrown_value(s, Value::from_i64(77)).unwrap();
                    assert_eq!(s.get_reg(Reg(5)).to_bits(), text.to_bits());
                } else {
                    do_return(s, Value::from_i64(77)).unwrap();
                    assert_eq!(s.get_reg(Reg(5)).try_as_i64(), Some(77));
                }
            }
        }
        let released = matches!(mode, "return" | "list");
        assert_eq!(s.heap.contains(text.as_ptr()), !released, "{mode}");
        assert_eq!(
            s.registers.get_generation(5) != generation,
            released,
            "{mode}"
        );
        assert!(s.transient.local_lists.text.active.is_none(), "{mode}");
    }
}
