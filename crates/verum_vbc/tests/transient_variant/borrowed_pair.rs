//! Each unbound call must validate every live receipt, including on a
//! second visit to the same selector and wire PC.
use super::*;
use verum_vbc::{
    Value,
    types::{CbgrTier, Mutability},
};

fn program(body: impl FnOnce(u32) -> List<I>) -> VbcModule {
    with_sync_depth(body, 0)
}

fn with_sync_depth(body: impl FnOnce(u32) -> List<I>, depth: usize) -> VbcModule {
    let mut m = VbcModule::new("pairs".into());
    declarations(&mut m, Path::Present);
    let text = TypeRef::Concrete(TypeId::TEXT);
    let selector = m.intern_string("Ink.combine");
    let mut caller = FunctionDescriptor::new(m.intern_string("pairs.walk"));
    caller.return_type = INT;
    for (name, ty) in [
        ("left", text.clone()),
        ("right", text.clone()),
        ("item", INT),
    ] {
        caller.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: ty,
            ..Default::default()
        });
    }
    add(&mut m, caller, body(selector.0));
    m.get_function_mut(FunctionId(0)).unwrap().register_count = 10;
    producer(&mut m, Path::Present);
    let mut method = FunctionDescriptor::new(selector);
    method.parent_type = Some(TypeId::TEXT);
    method.return_type = TypeRef::Concrete(TypeId::UNIT);
    for (name, mutability) in [
        ("self", Mutability::Mutable),
        ("other", Mutability::Immutable),
    ] {
        method.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Reference {
                inner: verum_common::Heap::new(text.clone()),
                mutability,
                tier: CbgrTier::Tier0,
            },
            ..Default::default()
        });
    }
    let ops = |m: &mut VbcModule, level: usize| {
        let mut code = List::new();
        if level < depth {
            let target = ["Ink.clone", "Pigment.clone"][level];
            code.push(I::CallM {
                dst: Reg(2),
                receiver: Reg(0),
                method_id: m.intern_string(target).0,
                args: RegRange::default(),
            });
        }
        code.push(I::RetV);
        code
    };
    let body = ops(&mut m, 0);
    add(&mut m, method, body);
    for (level, name) in ["Ink.clone", "Pigment.clone"]
        .into_iter()
        .take(depth)
        .enumerate()
    {
        let mut clone = FunctionDescriptor::new(m.intern_string(name));
        clone.parent_type = Some(TypeId::TEXT);
        clone.return_type = TypeRef::Concrete(TypeId::UNIT);
        clone.params.push(ParamDescriptor {
            name: m.intern_string("self"),
            type_ref: text.clone(),
            ..Default::default()
        });
        let body = ops(&mut m, level + 1);
        add(&mut m, clone, body);
    }
    m
}

fn repeated_call(method_id: u32, alias_second: bool) -> List<I> {
    vec![
        I::LoadTrue { dst: Reg(9) },
        I::CallG {
            dst: Reg(3),
            func_id: 1,
            args: RegRange::new(Reg(2), 1),
            type_args: vec![],
        },
        I::IsVar {
            dst: Reg(4),
            value: Reg(3),
            tag: 0,
        },
        I::JmpIf {
            cond: Reg(4),
            offset: 11,
        },
        I::GetVariantData {
            dst: Reg(5),
            variant: Reg(3),
            field: 0,
        },
        I::RefLocal {
            dst: Reg(6),
            src: Reg(0),
        },
        I::Ref {
            dst: Reg(7),
            src: Reg(1),
        },
        I::JmpIf {
            cond: Reg(9),
            offset: 2,
        },
        I::Ref {
            dst: Reg(7),
            src: Reg(if alias_second { 0 } else { 1 }),
        },
        I::CallM {
            dst: Reg(8),
            receiver: Reg(6),
            method_id,
            args: RegRange::new(Reg(7), 1),
        },
        I::JmpNot {
            cond: Reg(9),
            offset: 3,
        },
        I::LoadFalse { dst: Reg(9) },
        I::Jmp { offset: -11 },
        I::Ret { value: Reg(5) },
        I::Ret { value: Reg(2) },
    ]
    .into()
}

fn two_pending(method_id: u32, replaced: Reg) -> List<I> {
    let mut body = List::new();
    // Project two independent owners in one caller. Both empty edges
    // target the final return of the original item.
    for (dst, input, offset) in [(Reg(3), Reg(2), 14), (Reg(9), Reg(5), 10)] {
        body.extend([
            I::CallG {
                dst,
                func_id: 1,
                args: RegRange::new(input, 1),
                type_args: vec![],
            },
            I::IsVar {
                dst: Reg(4),
                value: dst,
                tag: 0,
            },
            I::JmpIf {
                cond: Reg(4),
                offset,
            },
            I::GetVariantData {
                dst: Reg(5),
                variant: dst,
                field: 0,
            },
        ]);
    }
    body.extend([
        I::RefLocal {
            dst: Reg(6),
            src: Reg(0),
        },
        I::Ref {
            dst: Reg(7),
            src: Reg(1),
        },
        I::LoadI {
            dst: Reg(4),
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Eq,
            dst: Reg(4),
            a: Reg(5),
            b: Reg(4),
        },
        I::JmpIf {
            cond: Reg(4),
            offset: 2,
        },
        // Change exactly one receipt's slot without issuing another sum.
        // The source references and selected call are identical on both edges.
        I::LoadUnit { dst: replaced },
        I::CallM {
            dst: Reg(8),
            receiver: Reg(6),
            method_id,
            args: RegRange::new(Reg(7), 1),
        },
        I::Ret { value: Reg(5) },
        I::Ret { value: Reg(2) },
    ]);
    body
}

fn check_retired(vm: &mut Interpreter, item: i64, retired: u64) {
    let before = vm.state.heap.stats().clone();
    let result = vm
        .execute_function_with_args(
            FunctionId(0),
            &[
                Value::from_small_string("x").unwrap(),
                Value::from_small_string("y").unwrap(),
                Value::from_i64(item),
            ],
        )
        .unwrap();
    assert_eq!(result.try_as_i64(), Some(item));
    let after = vm.state.heap.stats();
    assert_eq!(after.total_allocs - before.total_allocs, 2);
    assert_eq!(after.elided_allocs, before.elided_allocs);
    assert_eq!(
        after.total_frees - before.total_frees,
        retired,
        "item={item}"
    );
}

#[test]
fn indexed_step_sync_preserves_only_a_resolved_strict_ancestor_once() {
    // Qualified clone enters the VM synchronously. A second boundary
    // must revoke the suspended ancestor, and the next loop visit still
    // has to establish both borrows independently.
    for (depth, alias, retired) in [(1, false, 2), (1, true, 1), (2, false, 0)] {
        let m = with_sync_depth(|id| repeated_call(id, alias), depth);
        let image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
        let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
        for item in [17, 29] {
            check_retired(&mut vm, item, retired);
        }
    }
}

#[test]
fn indexed_step_rechecks_borrowed_arguments_at_every_loop_visit() {
    for (alias, enabled, retired) in [(false, true, 2), (true, true, 1), (false, false, 0)] {
        let m = program(|id| repeated_call(id, alias));
        let image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
        let mut config = InterpreterConfig::default();
        config.cbgr_enabled = enabled;
        let mut vm = image.instantiate(config).unwrap();
        for item in [23, 42] {
            check_retired(&mut vm, item, retired);
        }
    }
}

#[test]
fn indexed_step_revokes_both_same_depth_receipts_on_one_mismatch() {
    for replaced in [Reg(3), Reg(9)] {
        let m = program(|id| two_pending(id, replaced));
        let image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
        let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
        // Exercise both visit orders on the same image. A partial grant
        // would free one owner instead of revoking the entire depth.
        for (item, retired) in [(0, 2), (23, 0), (0, 2), (42, 0)] {
            check_retired(&mut vm, item, retired);
        }
    }
}

#[test]
fn indexed_step_erased_text_requires_two_declared_and_live_borrows() {
    // The executable ABI erases the second borrow in compiled source.
    // Keep that ABI fixed while varying only the declaration or the live
    // places. All cases run through decode, dispatch and frame return.
    enum Shape {
        Borrowed,
        Aliased,
        NoRoster,
        NoReceiver,
        NoArgument,
        ByValue,
        WrongAbi,
    }
    use Shape::*;
    for (shape, retired) in [
        (Borrowed, 2),
        (Aliased, 1),
        (NoRoster, 0),
        (NoReceiver, 0),
        (NoArgument, 0),
        (ByValue, 0),
        (WrongAbi, 0),
    ] {
        let mut m = program(|id| repeated_call(id, matches!(shape, Aliased)));
        let method = m.get_function_mut(FunctionId(2)).unwrap();
        method.params[1].type_ref = TypeRef::Concrete(TypeId::TEXT);
        match shape {
            Borrowed | Aliased => {}
            NoRoster => method.semantic_params = None,
            NoReceiver => method.semantic_params.as_mut().unwrap()[0] = None,
            NoArgument => method.semantic_params.as_mut().unwrap()[1] = None,
            ByValue => {
                method.semantic_params.as_mut().unwrap()[1] = Some(TypeRef::Concrete(TypeId::TEXT));
            }
            WrongAbi => method.params[1].type_ref = INT,
        }
        let image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
        let mut vm = image.instantiate(InterpreterConfig::default()).unwrap();
        for item in [7, 19] {
            check_retired(&mut vm, item, retired);
        }
    }
}

#[test]
fn indexed_step_text_borrows_cross_the_reserved_generation_once() {
    // Tier 1 and 2 use this encoded generation for unchecked references.
    // Ordinary RefLocal and Ref must never issue it while stepping over it.
    const RESERVED: u32 = 0x7ffe;
    let variant_bytes = verum_common::layout::OBJECT_HEADER_SIZE as usize + 8 + size_of::<Value>();
    for (slot, entry, alias, checked) in [
        (0, RESERVED - 1, false, true),
        (0, RESERVED, false, true),
        (1, RESERVED, false, true),
        (0, RESERVED, true, true),
        (1, RESERVED, false, false),
    ] {
        let m = program(|id| {
            let mut body = repeated_call(id, alias);
            // Take only the second path. Exactly one real sum is projected,
            // then the Text pair is checked and the outer frame returns.
            body[0] = I::LoadFalse { dst: Reg(9) };
            body
        });
        let image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
        let mut config = InterpreterConfig::default();
        config.cbgr_enabled = checked;
        let mut vm = image.instantiate(config).unwrap();
        let registers = &mut vm.state.registers;
        assert_eq!(registers.push_frame(2), 0);
        // pop_frame and the next host entry advance the slot once each.
        // Start below the boundary so the test allows skipping the marker.
        for _ in registers.get_generation(slot)..entry - 2 {
            registers.bump_generation(slot);
        }
        assert_eq!(registers.get_generation(slot), entry - 2);
        registers.pop_frame(0);

        for item in [23, 42] {
            let before = vm.state.heap.stats().clone();
            let objects = vm.state.heap.object_count();
            let bytes = vm.state.heap.allocated();
            let result = vm
                .execute_function_with_args(
                    FunctionId(0),
                    &[
                        Value::from_small_string("x").unwrap(),
                        Value::from_small_string("y").unwrap(),
                        Value::from_i64(item),
                    ],
                )
                .unwrap();
            assert_eq!(result.try_as_i64(), Some(item));
            let after = vm.state.heap.stats();
            assert_eq!(after.total_allocs - before.total_allocs, 1);
            assert_eq!(after.elided_allocs, before.elided_allocs);
            let retained = usize::from(alias || !checked);
            assert_eq!(
                vm.state.heap.allocated(),
                bytes + retained * variant_bytes,
                "slot={slot} entry={entry} alias={alias} checked={checked} item={item}"
            );
            assert_eq!(vm.state.heap.object_count(), objects + retained);
            assert_eq!(after.total_frees - before.total_frees, 1 - retained as u64);
        }
    }
}
