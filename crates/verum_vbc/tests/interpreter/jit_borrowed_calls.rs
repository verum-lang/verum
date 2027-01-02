//! The plan can describe a pre-operation exit, never authorize skipping it.
use super::*;
use crate::{
    bytecode::encode_instructions_with_fixup,
    instruction::{Instruction as I, RegRange},
    module::{FunctionDescriptor, ParamDescriptor},
    types::{CbgrTier, FieldDescriptor, Mutability, TypeDescriptor, TypeId, TypeKind, TypeRef},
};

pub(super) const ROW: TypeId = TypeId(TypeId::FIRST_USER);
const OWNER: Reg = Reg(0);
pub(super) const TEMP: Reg = Reg(128);
pub(super) const ARG: Reg = Reg(255);
pub(super) const ROOT: FunctionId = FunctionId(0);
pub(super) const LEAF: FunctionId = FunctionId(1);
pub(super) const WRAPPER: FunctionId = FunctionId(2);

pub(super) fn group(id: FunctionId, output: Reg) -> [I; 4] {
    [
        I::Ref {
            dst: TEMP,
            src: OWNER,
        },
        I::Mov {
            dst: ARG,
            src: TEMP,
        },
        I::Call {
            dst: TEMP,
            func_id: id.0,
            args: RegRange::new(ARG, 1),
        },
        I::Mov {
            dst: output,
            src: TEMP,
        },
    ]
}

fn image(ops: &[I], mode: Mutability) -> Arc<VbcModule> {
    let wrapper = [
        I::Call {
            dst: Reg(1),
            func_id: LEAF.0,
            args: RegRange::new(OWNER, 1),
        },
        I::Ret { value: Reg(1) },
    ];
    Arc::new(module(ops, mode, &wrapper, 2))
}

pub(super) fn module(ops: &[I], mode: Mutability, wrapper: &[I], width: u16) -> VbcModule {
    let mut m = VbcModule::new("shared_reads".into());
    let mut td = TypeDescriptor {
        id: ROW,
        name: m.intern_string("Row"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    td.fields.push(FieldDescriptor {
        name: m.intern_string("item"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        declaration_type: Some(TypeRef::Concrete(TypeId::INT)),
        ..Default::default()
    });
    m.types.push(td);
    let leaf = [
        I::GetF {
            dst: Reg(1),
            obj: OWNER,
            field_idx: 0,
        },
        I::Ret { value: Reg(1) },
    ];
    for (id, name, code) in [
        (ROOT, "caller", ops),
        (LEAF, "leaf", leaf.as_slice()),
        (WRAPPER, "wrapper", wrapper),
    ] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = id;
        f.register_count = if id == ROOT { MAX_JIT_REGISTERS } else { width };
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.params.push(ParamDescriptor {
            name: m.intern_string("row"),
            type_ref: TypeRef::Concrete(ROW),
            ..Default::default()
        });
        if id != ROOT {
            f.semantic_params = Some(List::from_iter([Some(TypeRef::reference(
                TypeRef::Concrete(ROW),
                mode,
                CbgrTier::Tier0,
            ))]));
        }
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(code, &mut m.bytecode) as u32;
        m.add_function(f);
    }
    m.finalize_header();
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    m
}

pub(super) fn wire() -> List<I> {
    let mut code = List::from_iter([I::Nop]);
    code.extend(group(LEAF, Reg(4)));
    code.extend(group(WRAPPER, Reg(5)));
    code.push(I::Ret { value: Reg(5) });
    code
}

// Encode each instruction independently of the scan to include multi-byte
// register and operand encodings in the expected guest exit PCs.
fn boundaries(ops: &[I]) -> List<u32> {
    let mut pc_next = 0;
    ops.iter()
        .map(|op| {
            let pc = pc_next;
            pc_next += crate::bytecode::encode_instruction(op, &mut Default::default()) as u32;
            pc
        })
        .collect()
}

#[test]
fn warm_calls_preserve_every_wire_boundary_and_roll_back_an_unlinked_suffix() {
    if !crate::jit::host_supports_native_jit() {
        return;
    }
    let ops = wire();
    let pcs = boundaries(&ops);
    let m = image(&ops, Mutability::Immutable);
    let mut cache = JitCache::new(&m, 3);
    assert!(cache.borrowed_calls(&m, ROOT, pcs[1]).is_none());
    cache.get_or_compile(&m, LEAF).unwrap();
    let first = cache.borrowed_calls(&m, ROOT, pcs[1]).unwrap();
    assert_eq!(first.len(), 4);
    assert_eq!(first.resume_pc(4), Some(pcs[5]));
    // The probe did not compile the next target or expose a partial Ref.
    assert!(matches!(cache.slots[WRAPPER.0 as usize], JitSlot::Unseen));
    assert!(!cache.borrowed_group_can_link(ROOT, pcs[1], |_| unreachable!()));
    cache.get_or_compile(&m, WRAPPER).unwrap();
    assert!(cache.prepare_borrowed_calls(&m, ROOT, pcs[1]));
    let run = cache.borrowed_sequence(&m, ROOT, pcs[1]).unwrap();
    assert_eq!(run.caller, ROOT);
    assert_eq!(run.receiver, OWNER);
    assert_eq!(
        run.required,
        ViewKind::Record {
            type_id: ROW,
            field_count: 1
        }
    );
    assert_eq!(run.len(), 8);
    for index in 0..run.len() {
        let step = run.step(index).unwrap();
        assert_eq!(run.resume_pc(index), Some(pcs[index + 1]));
        assert_eq!((step.pc, step.next_pc), (pcs[index + 1], pcs[index + 2]));
    }
    for (index, target) in [(2, LEAF), (6, WRAPPER)] {
        let Operation::Call {
            callee,
            entry,
            dst,
            argument,
        } = run.step(index).unwrap().operation
        else {
            panic!()
        };
        assert_eq!((callee, dst, argument), (target, TEMP, ARG));
        let JitSlot::Compiled(child) = &cache.slots[target.0 as usize] else {
            panic!()
        };
        assert!(std::ptr::eq(entry, child.as_ref()));
    }
    assert_eq!(run.resume_pc(8), Some(pcs[9]));
    assert_eq!(run.resume_pc(9), None);
    assert!(run.step(8).is_none());
    assert!(cache.borrowed_group_can_link(ROOT, pcs[1], |_| unreachable!()));
    assert!(cache.borrowed_calls(&m, ROOT, pcs[1] + 1).is_none());
    assert!(cache.borrowed_calls(&m, ROOT, pcs[2]).is_none());
    assert!(
        cache
            .borrowed_calls(&Arc::new((*m).clone()), ROOT, pcs[1])
            .is_none()
    );
    cache.select_metering(true);
    assert!(cache.borrowed_plans.is_empty());
    assert!(cache.borrowed_calls(&m, ROOT, pcs[1]).is_none());
}

#[test]
fn invalid_second_borrow_cannot_drop_or_extend_the_first_call() {
    if !crate::jit::host_supports_native_jit() {
        return;
    }
    for (idx, replacement) in [
        (
            5,
            I::RefMut {
                dst: TEMP,
                src: OWNER,
            },
        ),
        (
            5,
            I::Ref {
                dst: TEMP,
                src: Reg(4),
            },
        ),
        (
            6,
            I::Mov {
                dst: OWNER,
                src: TEMP,
            },
        ),
        (
            6,
            I::Mov {
                dst: Reg(256),
                src: TEMP,
            },
        ),
        (
            7,
            I::Call {
                dst: OWNER,
                func_id: WRAPPER.0,
                args: RegRange::new(ARG, 1),
            },
        ),
        (
            7,
            I::Call {
                dst: TEMP,
                func_id: WRAPPER.0,
                args: RegRange::new(Reg(3), 1),
            },
        ),
    ] {
        let mut ops = wire();
        ops[idx] = replacement;
        let m = image(&ops, Mutability::Immutable);
        let pcs = boundaries(&ops);
        let mut cache = JitCache::new(&m, 3);
        cache.get_or_compile(&m, WRAPPER).unwrap();
        let run = cache.borrowed_calls(&m, ROOT, pcs[1]).unwrap();
        assert_eq!(run.len(), 4);
        assert_eq!(run.resume_pc(4), Some(pcs[5]));
    }
    let ops = wire();
    let m = image(&ops, Mutability::Mutable);
    let mut cache = JitCache::new(&m, 3);
    cache.get_or_compile(&m, LEAF).unwrap();
    assert!(
        cache
            .borrowed_calls(&m, ROOT, boundaries(&ops)[1])
            .is_none()
    );
}

#[test]
fn cold_and_missing_sites_are_remembered_per_image_without_issuing_calls() {
    let ops = wire();
    let pcs = boundaries(&ops);
    let m = image(&ops, Mutability::Immutable);
    let mut cache = JitCache::new(&m, 3);
    let probe = |cache: &JitCache, id, pc| cache.borrowed_route(&m, id, pc, |_| unreachable!());
    assert_eq!(probe(&cache, ROOT, pcs[1]), None);
    cache.select_metering(false);
    assert_eq!(probe(&cache, ROOT, pcs[1]), Some(BorrowedRoute::Prepare));
    assert_eq!(probe(&cache, FunctionId(3), 0), None);
    let other = Arc::new((*m).clone());
    assert_eq!(
        cache.borrowed_route(&other, ROOT, pcs[1], |_| unreachable!()),
        None
    );
    assert!(cache.borrowed_plans.is_empty());
    assert!(!cache.prepare_borrowed_calls(&m, ROOT, pcs[1]));
    assert!(!cache.prepare_borrowed_calls(&m, LEAF, 0));
    for _ in 0..3 {
        assert_eq!(probe(&cache, ROOT, pcs[1]), None);
        assert_eq!(probe(&cache, ROOT, pcs[1] + 1), None);
        assert_eq!(probe(&cache, ROOT, pcs[5]), None);
        assert_eq!(probe(&cache, LEAF, 0), None);
        assert_eq!(cache.borrowed_plans.len(), 2);
        assert!(cache.borrowed_plans[&LEAF].is_none());
        let plan = cache.borrowed_plans[&ROOT].as_deref().unwrap();
        assert_eq!(plan.groups.len(), 2);
        assert_eq!(plan.steps.len(), 8);
        assert_eq!(plan.groups[0].linked, 0);
        assert!(plan.groups.iter().all(|group| group.ready.is_none()));
        assert!(
            cache
                .slots
                .iter()
                .all(|slot| matches!(slot, JitSlot::Unseen))
        );
    }
    cache.select_metering(true);
    assert!(cache.borrowed_plans.is_empty());
    assert_eq!(probe(&cache, ROOT, pcs[1]), None);
    cache.select_metering(false);
    assert_eq!(probe(&cache, ROOT, pcs[1]), Some(BorrowedRoute::Prepare));
}

#[test]
fn a_partly_warm_run_waits_for_the_missing_child_before_installation() {
    if !crate::jit::host_supports_native_jit() {
        return;
    }
    let mut ops = List::new();
    for id in [LEAF, LEAF, WRAPPER, LEAF, LEAF, WRAPPER] {
        ops.extend(group(id, Reg(7)));
    }
    ops.push(I::Ret { value: Reg(7) });
    let pcs = boundaries(&ops);
    let m = image(&ops, Mutability::Immutable);
    let mut cache = JitCache::new(&m, 3);
    cache.get_or_compile(&m, LEAF).unwrap();
    let first = cache.borrowed_calls(&m, ROOT, 0).unwrap();
    assert_eq!(first.len(), 8);
    assert_eq!(first.resume_pc(8), Some(pcs[8]));
    let base = first.steps.as_ptr();
    assert!(!cache.borrowed_group_can_link(ROOT, 0, |_| unreachable!()));
    assert!(cache.borrowed_group(ROOT, 0).is_none());
    assert!(cache.prepare_borrowed_calls(&m, ROOT, 0));
    assert!(!cache.borrowed_group_can_link(ROOT, 0, |_| unreachable!()));
    assert!(matches!(cache.slots[WRAPPER.0 as usize], JitSlot::Unseen));
    let probe = |cache: &JitCache| cache.borrowed_route(&m, ROOT, 0, |_| unreachable!());
    assert_eq!(probe(&cache), None);
    cache.get_or_compile(&m, WRAPPER).unwrap();
    assert_eq!(probe(&cache), Some(BorrowedRoute::Prepare));
    assert!(cache.prepare_borrowed_calls(&m, ROOT, 0));
    assert_eq!(probe(&cache), Some(BorrowedRoute::Link));
    // A real ordinal and PC still cannot authorize an uninstalled entry.
    assert!(cache.borrowed_group_at(ROOT, 0, 0).is_none());
    let full = cache.borrowed_sequence(&m, ROOT, 0).unwrap();
    assert_eq!(full.steps.as_ptr(), base);
    assert_eq!(full.len(), 24);
    assert_eq!(full.resume_pc(24), Some(pcs[24]));
    assert!(cache.borrowed_group_can_link(ROOT, 0, |_| unreachable!()));
    // Entering on the last Ref has a valid sequence but no multi-call group.
    assert!(cache.prepare_borrowed_calls(&m, ROOT, pcs[20]));
    assert!(!cache.borrowed_group_can_link(ROOT, pcs[20], |_| unreachable!()));
}

#[test]
fn a_terminal_child_rejection_can_close_an_already_warm_pair() {
    if !crate::jit::host_supports_native_jit() {
        return;
    }
    let mut ops = List::new();
    for id in [LEAF, LEAF, WRAPPER] {
        ops.extend(group(id, Reg(7)));
    }
    ops.push(I::Ret { value: Reg(7) });
    let pcs = boundaries(&ops);
    let m = image(&ops, Mutability::Immutable);
    let mut cache = JitCache::new(&m, 3);
    cache.get_or_compile(&m, LEAF).unwrap();
    assert!(cache.prepare_borrowed_calls(&m, ROOT, 0));
    let probe = |cache: &JitCache| cache.borrowed_route(&m, ROOT, 0, |_| unreachable!());
    assert_eq!(probe(&cache), None);
    cache.slots[WRAPPER.0 as usize] = JitSlot::Compiling;
    assert_eq!(probe(&cache), None);
    cache.slots[WRAPPER.0 as usize] = JitSlot::Interpreted;
    assert_eq!(probe(&cache), Some(BorrowedRoute::Prepare));
    assert!(cache.prepare_borrowed_calls(&m, ROOT, 0));
    assert_eq!(probe(&cache), Some(BorrowedRoute::Link));
    let run = cache.borrowed_sequence(&m, ROOT, 0).unwrap();
    assert_eq!(run.len(), 8);
    assert_eq!(run.resume_pc(8), Some(pcs[8]));
}

#[test]
fn a_warm_suffix_cannot_carry_an_earlier_entry_past_the_group_limit() {
    if !crate::jit::host_supports_native_jit() {
        return;
    }
    let mut ops = List::new();
    for _ in 0..=MAX_READERS {
        ops.extend(group(LEAF, Reg(3)));
    }
    ops.push(I::Ret { value: Reg(3) });
    let pcs = boundaries(&ops);
    let m = image(&ops, Mutability::Immutable);
    let mut cache = JitCache::new(&m, 3);
    cache.get_or_compile(&m, LEAF).unwrap();
    let cap = 4 * MAX_READERS;
    for start in [4, 0] {
        let run = cache.borrowed_calls(&m, ROOT, pcs[start]).unwrap();
        assert_eq!(run.len(), cap);
        assert_eq!(run.resume_pc(cap), Some(pcs[start + cap]));
        assert!(cache.borrowed_group_can_link(ROOT, pcs[start], |_| unreachable!()));
    }
    let plan = cache.borrowed_plans[&ROOT].as_deref().unwrap();
    assert_eq!(plan.steps.len(), cap + 4);
}

#[test]
fn a_missing_direct_site_defers_only_its_group_until_the_exact_operand_is_published() {
    if !crate::jit::host_supports_native_jit() {
        return;
    }
    let mut ops = List::new();
    for _ in 0..3 {
        ops.extend(group(LEAF, Reg(4)));
    }
    ops.push(I::Ret { value: Reg(4) });
    let pcs = boundaries(&ops);
    let m = image(&ops, Mutability::Immutable);
    let mut cache = JitCache::new(&m, 3);
    cache.get_or_compile(&m, LEAF).unwrap();
    assert!(cache.prepare_borrowed_calls(&m, ROOT, pcs[0]));
    assert!(cache.prepare_borrowed_calls(&m, ROOT, pcs[4]));
    let steps = cache
        .borrowed_sequence(&m, ROOT, pcs[0])
        .unwrap()
        .steps
        .as_ptr();
    // A compiled target at three different PCs does not publish any site.
    for failed in [6, 10] {
        cache.defer_borrowed_group(ROOT, pcs[0], pcs[failed]);
        let mut probes = 0;
        for _ in 0..3 {
            let route = cache.borrowed_route(&m, ROOT, pcs[0], |operand| {
                probes += 1;
                assert_eq!(u32::from(operand), pcs[failed] + 1);
                u32::from(operand) == pcs[2] + 1
            });
            assert_eq!(route, None);
        }
        assert_eq!(probes, 3);
        assert!(cache.borrowed_group_can_link(ROOT, pcs[4], |_| unreachable!()));
        let route = cache.borrowed_route(&m, ROOT, pcs[0], |operand| {
            u32::from(operand) == pcs[failed] + 1
        });
        assert_eq!(route, Some(BorrowedRoute::Link));
        // Arrival permits another full link attempt. It does not publish code.
        assert!(cache.borrowed_group(ROOT, pcs[0]).is_none());
        let run = cache.borrowed_sequence(&m, ROOT, pcs[0]).unwrap();
        assert_eq!(run.steps.as_ptr(), steps);
        assert_eq!(run.resume_pc(failed), Some(pcs[failed]));
    }
    cache.select_metering(true);
    assert!(cache.borrowed_plans.is_empty());
    cache.select_metering(false);
    cache.get_or_compile(&m, LEAF).unwrap();
    assert!(cache.prepare_borrowed_calls(&m, ROOT, pcs[0]));
    assert!(cache.borrowed_group_can_link(ROOT, pcs[0], |_| unreachable!()));
}

#[test]
fn a_direct_operand_past_u16_cannot_requeue_the_link_or_alias_a_low_pc() {
    if !crate::jit::host_supports_native_jit() {
        return;
    }
    let ops = wire();
    let pcs = boundaries(&ops);
    let m = image(&ops, Mutability::Immutable);
    let mut cache = JitCache::new(&m, 3);
    cache.get_or_compile(&m, LEAF).unwrap();
    cache.get_or_compile(&m, WRAPPER).unwrap();
    assert!(cache.prepare_borrowed_calls(&m, ROOT, pcs[1]));
    let last = u32::from(u16::MAX);
    cache.defer_borrowed_group(ROOT, pcs[1], last - 1);
    assert!(cache.borrowed_group_can_link(ROOT, pcs[1], |operand| operand == u16::MAX));
    cache.defer_borrowed_group(ROOT, pcs[1], last);
    for _ in 0..3 {
        assert!(cache.prepare_borrowed_calls(&m, ROOT, pcs[1]));
        assert_eq!(
            cache.borrowed_route(&m, ROOT, pcs[1], |_| unreachable!()),
            None
        );
        assert!(cache.borrowed_group(ROOT, pcs[1]).is_none());
    }
}

// Model a resolved child without mapping or executing machine code. The
// terminal slot permits one cold rescan of an existing caller plan.
#[test]
fn borrowed_route_cannot_follow_a_dissociated_image_or_metering_reset() {
    let ops = wire();
    let pc = boundaries(&ops)[1];
    let mut m = image(&ops, Mutability::Immutable);
    let mut cache = JitCache::new(&m, 3);
    cache.select_metering(false);
    assert!(!cache.prepare_borrowed_calls(&m, ROOT, pc));
    cache.slots[LEAF.0 as usize] = JitSlot::Interpreted;
    let probe = |cache: &JitCache, image: &Arc<VbcModule>| {
        cache.borrowed_route(image, ROOT, pc, |_| unreachable!())
    };
    assert_eq!(probe(&cache, &Arc::clone(&m)), Some(BorrowedRoute::Prepare));
    cache.select_metering(false);
    assert!(cache.borrowed_plans.contains_key(&ROOT));
    // The cache's Weak forces make_mut to dissociate the allocation even
    // when this is the only strong handle and the bytecode is identical.
    let _ = Arc::make_mut(&mut m);
    assert!(!cache.is_bound_to(&m));
    assert_eq!(probe(&cache, &m), None);
    cache.select_metering(true);
    assert!(cache.borrowed_plans.is_empty());
    assert!(matches!(cache.slots[LEAF.0 as usize], JitSlot::Unseen));
    cache.select_metering(false);
    assert_eq!(probe(&cache, &m), None);
    let mut fresh = JitCache::new(&m, 3);
    fresh.select_metering(false);
    assert_eq!(probe(&fresh, &m), Some(BorrowedRoute::Prepare));
}

#[test]
fn separate_routes_require_the_actual_frame_and_a_restartable_native_window() {
    if !crate::jit::host_supports_native_jit() {
        return;
    }
    let mut ops = List::from_iter(group(LEAF, Reg(4)));
    ops.push(I::Nop);
    ops.extend(group(LEAF, Reg(5)));
    ops.push(I::Ret { value: Reg(5) });
    let m = image(&ops, Mutability::Immutable);
    let accepts = |edit: fn(&mut CompiledEntry)| {
        let mut cache = JitCache::new(&m, 3);
        cache.get_or_compile(&m, LEAF).unwrap();
        let JitSlot::Compiled(child) = &mut cache.slots[LEAF.0 as usize] else {
            unreachable!();
        };
        // Mutate the descriptor only. Never enter or link this child.
        edit(child);
        cache.prepare_borrowed_calls(&m, ROOT, 0)
            && cache.borrowed_group_can_link(ROOT, 0, |_| unreachable!())
    };
    assert!(accepts(|_| {}));
    assert!(!accepts(|c| c.frame_reg_count -= 1));
    assert!(!accepts(|c| c.register_count = c.frame_reg_count - 1));
    assert!(!accepts(|c| c.register_count = MAX_JIT_REGISTERS + 1));
    assert!(!accepts(|c| c.has_runtime_ops = true));
    assert!(!accepts(|c| c.has_deopt_ops = true));
    assert!(!accepts(|c| c.view_params[0].writable = true));
}

#[test]
fn isolated_reader_keeps_the_exact_wire_without_a_dispatch_index() {
    let mut ops = wire();
    ops.truncate(5);
    ops.push(I::Ret { value: Reg(4) });
    let pc = boundaries(&ops)[1];
    let m = image(&ops, Mutability::Immutable);
    let mut cache = JitCache::new(&m, 3);
    cache.select_metering(false);
    assert!(!cache.prepare_borrowed_calls(&m, ROOT, pc));
    let body = cache.borrowed_plans[&ROOT].as_deref().unwrap();
    assert_eq!(body.by_pc.capacity(), 0);
    assert_eq!(body.wire_index(pc), Some(0));
    for other in [0, pc + 1] {
        assert_eq!(body.wire_index(other), None);
    }
    assert!(cache.excludes_reader_groups(&m, ROOT));
    assert_eq!(cache.borrowed_route(&m, ROOT, pc, |_| unreachable!()), None);
    assert!(!cache.borrowed_group_can_link(ROOT, pc, |_| unreachable!()));
}

#[test]
fn same_receiver_runs_share_eligibility_but_never_cross_a_gap() {
    let has_many = |ops: &List<I>| {
        let mut body = ops.clone();
        body.push(I::Ret { value: Reg(4) });
        let m = image(&body, Mutability::Immutable);
        let mut cache = JitCache::new(&m, 3);
        cache.select_metering(false);
        assert!(!cache.excludes_reader_groups(&m, ROOT));
        assert!(!cache.prepare_borrowed_calls(&m, ROOT, 0));
        assert!(matches!(cache.slots[LEAF.0 as usize], JitSlot::Unseen));
        assert!(matches!(cache.slots[WRAPPER.0 as usize], JitSlot::Unseen));
        let plan = cache.borrowed_plans[&ROOT].as_deref().unwrap();
        let many = plan.has_many;
        for (i, site) in plan.groups.iter().enumerate() {
            if site.unary {
                assert_eq!(usize::from(site.limit), i + 1, "must stop at the gap");
            }
        }
        assert_eq!(cache.excludes_reader_groups(&m, ROOT), !many);
        assert!(!cache.excludes_reader_groups(&Arc::new((*m).clone()), ROOT));
        // A cached negative scan is different from a missing entry.
        assert!(!cache.excludes_reader_groups(&m, LEAF));
        assert!(!cache.prepare_borrowed_calls(&m, LEAF, 0));
        assert!(cache.excludes_reader_groups(&m, LEAF));
        cache.select_metering(true);
        assert!(!cache.excludes_reader_groups(&m, ROOT));
        many
    };
    let mut ops = List::from_iter(group(LEAF, Reg(4)));
    assert!(!has_many(&ops));
    ops.push(I::Mov {
        dst: Reg(8),
        src: OWNER,
    });
    let second = ops.len();
    ops.extend(group(WRAPPER, Reg(5)));
    assert!(has_many(&ops));
    ops[second] = I::Ref {
        dst: TEMP,
        src: Reg(8),
    };
    assert!(!has_many(&ops));
    ops[second] = I::Ref {
        dst: TEMP,
        src: OWNER,
    };
    let last = ops.len();
    ops.extend(group(LEAF, Reg(6)));
    assert!(has_many(&ops));
    // An initial Ref without a Call has no indexed site. Missing that
    // site cannot exclude the still cold pair later in this caller.
    let mut prefixed = List::from_iter([I::Ref {
        dst: Reg(8),
        src: OWNER,
    }]);
    prefixed.extend(ops.iter().cloned());
    assert!(has_many(&prefixed));
    // The physical slot must also match when both slots hold the same row.
    ops[last] = I::Ref {
        dst: TEMP,
        src: Reg(8),
    };
    // The two earlier separated sites still share OWNER.
    assert!(has_many(&ops));
    // Do not search past a different site to match two otherwise equal roots.
    ops[second] = I::Ref {
        dst: TEMP,
        src: Reg(8),
    };
    ops[last] = I::Ref {
        dst: TEMP,
        src: OWNER,
    };
    assert!(!has_many(&ops));
}

#[test]
fn only_checked_primary_images_carry_reader_body_evidence() {
    use crate::{
        interpreter::{InterpreterConfig, InterpreterImage},
        jit::JitPolicy,
    };

    let config = || InterpreterConfig {
        jit_policy: JitPolicy::AllowNative,
        ..Default::default()
    };
    let ops = wire();
    let pc = boundaries(&ops)[1];
    let m = image(&ops, Mutability::Immutable);
    let plain = InterpreterImage::from(Arc::clone(&m))
        .instantiate(config())
        .unwrap();
    assert!(plain.state.baseline_jit().is_none());

    let mut persisted = (*m).clone();
    let bytes = crate::serialize::serialize_interpreter_cache(&mut persisted).unwrap();
    for mut admitted in [
        InterpreterImage::decode_cache(&bytes).unwrap(),
        InterpreterImage::from_linked(Arc::clone(&m)).unwrap(),
    ] {
        // Force allocation changes before publication. The cache must bind
        // the final Arc, never the one originally presented to the validator.
        let old = Arc::clone(admitted.module());
        admitted.set_source_dir("reader_image");
        admitted.prepare_dispatch();
        let mut vm = admitted.instantiate(config()).unwrap();
        let mut cache = vm.state.baseline_jit.take().unwrap();
        cache.select_metering(false);
        assert!(cache.bind_body(&old, ROOT).is_none());
        let primary = &vm.state.module;
        assert!(cache.bind_body(primary, ROOT).unwrap().admitted());
        assert!(cache.bind_body(primary, FunctionId(3)).is_none());
        assert!(!cache.prepare_borrowed_calls(primary, ROOT, pc));
        assert!(cache.reader_body(ROOT).is_some());

        // Load and replace an unrelated module with the same function IDs.
        // Neither import inherits the primary's evidence.
        for name in ["first", "second"] {
            let mut other = (*m).clone();
            other.name = "imported".into();
            other.source_dir = Some(name.into());
            let import = Arc::new(other);
            vm.state.load_module(Arc::clone(&import));
            assert!(cache.bind_body(&import, ROOT).is_none());
            assert!(cache.bind_body(&vm.state.module, ROOT).unwrap().admitted());
        }
        let _ = Arc::make_mut(&mut vm.state.module);
        assert!(!cache.prepare_borrowed_calls(&vm.state.module, ROOT, pc));
        assert!(cache.bind_body(&vm.state.module, ROOT).is_none());
        vm.state.baseline_jit = Some(cache);
        vm.state.load_module(Arc::clone(&m));
        assert!(vm.state.baseline_jit().is_none());
    }

    // Sparse VBTF covers only present entries, even inside an admitted prefix.
    let mut sparse = (*m).clone();
    let leaf = sparse.typed_facts.get(LEAF).unwrap().clone();
    sparse.typed_facts = TypedExecutionFacts::new();
    sparse.typed_facts.insert(leaf).unwrap();
    let mut vm = InterpreterImage::from_linked(Arc::new(sparse))
        .unwrap()
        .instantiate(config())
        .unwrap();
    let mut cache = vm.state.baseline_jit.take().unwrap();
    cache.select_metering(false);
    assert!(!cache.prepare_borrowed_calls(&vm.state.module, ROOT, pc));
    assert!(matches!(cache.borrowed_plans.get(&ROOT), Some(None)));

    // A public prefix is a slot count only. Corrupt the digest for a valid
    // reader group while keeping every byte and the descriptor unchanged.
    let mut stale = (*m).clone();
    let mut fact = stale.typed_facts.get(ROOT).unwrap().clone();
    fact.bytecode_digest[0] ^= 1;
    let mut facts = TypedExecutionFacts::new();
    facts.insert(fact).unwrap();
    for id in [LEAF, WRAPPER] {
        facts
            .insert(stale.typed_facts.get(id).unwrap().clone())
            .unwrap();
    }
    stale.typed_facts = facts;
    let stale = Arc::new(stale);
    assert!(InterpreterImage::from_linked(Arc::clone(&stale)).is_err());
    let mut direct = JitCache::new(&stale, stale.functions.len());
    direct.select_metering(false);
    assert!(!direct.bind_body(&stale, ROOT).unwrap().admitted());
    assert!(!direct.prepare_borrowed_calls(&stale, ROOT, pc));
    assert!(matches!(direct.borrowed_plans.get(&ROOT), Some(None)));
}
