//! Test-only capture of 39 read-only operations and their original backedge.
//! Only the final Mov of the binding and projection span is exercised here.
use super::super::{Opcode, TypeId, TypeRef, prepare};
use super::*;
use crate::{
    FunctionDescriptor, VbcModule,
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterImage,
        dispatch_table::{DISPATCH_TABLE, DispatchResult, validate_frame_parameter_convention},
    },
    module::FunctionId,
    serialize::serialize_module,
};
use verum_common::List;

#[path = "indexed_field_exit.rs"]
mod field_exit;
#[path = "indexed_sparse.rs"]
mod sparse;

// The original target is 31 bytes before this block. Rebase the target to
// zero without changing any instruction or branch delta in the measured body.
// SHA256 237fc69b950d74bc6773635a80cb4c24a44cca01ea2dbd79a54b3b39fb20949b
const BLOCK: &[u8] = &[
    2, 30, 14, 18, 34, 24, 30, 16, 30, 34, 33, 100, 34, 6, 30, 31, 15, 30, 34, 0, 3, 0, 35, 30, 2,
    36, 14, 18, 37, 24, 36, 16, 36, 37, 33, 100, 37, 8, 36, 31, 15, 36, 37, 0, 3, 0, 38, 36, 2, 39,
    14, 18, 40, 26, 39, 16, 39, 40, 33, 100, 40, 6, 39, 31, 15, 39, 40, 0, 3, 0, 41, 39, 2, 42, 14,
    18, 43, 26, 42, 16, 42, 43, 33, 100, 43, 8, 42, 31, 15, 42, 43, 0, 3, 0, 44, 42, 34, 45, 35,
    41, 32, 46, 27, 45, 34, 45, 38, 44, 32, 47, 46, 45, 0, 27, 47, 34, 47, 38, 41, 32, 45, 28, 47,
    34, 47, 35, 44, 33, 46, 45, 47, 0, 28, 46, 31, 9, 44, 0, 3, 31, 9, 41, 0, 3, 31, 9, 38, 0, 3,
    31, 9, 35, 0, 3, 80, 247, 2,
];
const START: usize = 31;
// Both 2.161 descriptors reserve 54 slots, including six unused by BLOCK.
const WIDTH: u16 = 54;
const OWNER: Reg = Reg(31);
const INCOMING: [Reg; 4] = [Reg(29), Reg(30), Reg(32), Reg(33)];

fn words(s: &mut InterpreterState, ty: TypeId, items: &[Value]) -> Value {
    let o = s
        .heap
        .alloc_with_init(ty, size_of_val(items), |bytes| {
            for (slot, item) in bytes.chunks_exact_mut(size_of::<Value>()).zip(items) {
                slot.copy_from_slice(&item.bits().to_ne_bytes());
            }
        })
        .unwrap();
    Value::from_ptr(o.as_ptr())
}

fn vm(same: bool) -> Interpreter {
    framed(same, WIDTH)
}

fn framed(same: bool, width: u16) -> Interpreter {
    framed_with(same, width, |_| {})
}

fn framed_with(same: bool, width: u16, edit: impl FnOnce(&mut [u8])) -> Interpreter {
    let mut m = VbcModule::new("scope".into());
    let mut f = FunctionDescriptor::new(m.intern_string("read"));
    f.id = FunctionId(0);
    f.register_count = width;
    f.return_type = TypeRef::Concrete(TypeId::FLOAT);
    m.bytecode.resize(START - 3, Opcode::Nop as u8);
    crate::bytecode::encode_instruction(
        &crate::instruction::Instruction::Mov {
            dst: INCOMING[3],
            src: INCOMING[2],
        },
        &mut m.bytecode,
    );
    assert_eq!(m.bytecode.len(), START);
    if width == WIDTH {
        m.bytecode.extend_from_slice(BLOCK);
    } else {
        // Change one destination, keeping the edge, offsets and all operands.
        // Exercise a real write at the last addressable slot of a wide frame.
        use crate::{bytecode::decode_instruction, instruction::Instruction};
        let mut pc = 0;
        let mut moved = 0;
        while pc < BLOCK.len() {
            let start = pc;
            let op = decode_instruction(BLOCK, &mut pc).unwrap();
            if let Instruction::Mov { dst: Reg(28), src } = op {
                let rename = Instruction::Mov {
                    dst: Reg(width - 1),
                    src,
                };
                crate::bytecode::encode_instruction(&rename, &mut m.bytecode);
                moved += 1;
            } else {
                m.bytecode.extend_from_slice(&BLOCK[start..pc]);
            }
            assert_eq!(m.bytecode.len(), START + pc);
        }
        assert_eq!(moved, 1);
    }
    edit(&mut m.bytecode[START..]);
    m.bytecode.extend_from_slice(&[Opcode::Ret as u8, 27]);
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack
        .push_frame(FunctionId(0), width, 0, Reg(0))
        .unwrap();
    s.registers.push_frame(width);
    validate_frame_parameter_convention(s).unwrap();
    s.config.count_instructions = false;
    for (r, k) in [(6, 2.), (8, 3.)] {
        let fields = List::from_iter((0..49).map(|i| Value::from_f64(k * (i as f64 - 3.))));
        let data = words(s, TypeId::UNIT, &fields);
        let n = Value::from_i64(49);
        let list = words(s, TypeId::LIST, &[n, n, data]);
        s.set_reg(Reg(r), list);
    }
    if same {
        s.set_reg(Reg(8), s.get_reg(Reg(6)));
    }
    for (r, n) in [(24, 2), (26, 6)] {
        s.set_reg(Reg(r), Value::from_i64(n));
    }
    s.set_reg(Reg(27), Value::from_f64(0.125));
    s.set_reg(Reg(28), Value::from_f64(-0.5));
    vm
}

fn wire(s: &mut InterpreterState, index: Value, rename: bool) {
    s.set_reg(INCOMING[1], Value::from_bool(false));
    s.set_reg(INCOMING[2], index);
    if rename {
        s.set_pc((START - 3) as u32);
    } else {
        s.set_reg(INCOMING[3], index);
        s.set_pc(START as u32);
    }
    for _ in 0..(39 + usize::from(rename)) {
        let pc = s.pc();
        let op = s.module.bytecode[pc as usize];
        s.set_pc(pc + 1);
        s.global_instruction_count += 1;
        assert!(matches!(
            DISPATCH_TABLE[op as usize](s).unwrap(),
            DispatchResult::Continue
        ));
    }
    assert_eq!(s.pc(), 0);
}

fn digest(s: &InterpreterState) -> List<(u64, (u32, u16))> {
    (0..s.call_stack.current().unwrap().reg_count)
        .map(|i| {
            (
                s.get_reg(Reg(i)).to_bits(),
                s.registers.get_generation_epoch(u32::from(i)),
            )
        })
        .collect()
}

#[test]
fn repeated_scalar_retirement_preserves_epochs_and_rejects_exposed_cells() {
    use crate::{interpreter::RegisterFile, module::CType};
    let mut file = RegisterFile::with_capacity(4);
    file.seed_observer_generation(1, GEN_MAX - 8);
    file.push_frame(3);
    file.prepare_entry();
    file.set(0, Reg(1), Value::from_i64(42));
    assert_eq!(file.get_generation_epoch(1), (GEN_MAX - 7, 0));
    assert!(!file.try_retire_repeated_scalar(3, 1));
    assert!(!file.try_retire_repeated_scalar(1, 0));
    assert!(!file.try_retire_repeated_scalar(1, 8));
    assert_eq!(file.get(0, Reg(1)).try_as_i64(), Some(42));
    assert_eq!(file.get_generation_epoch(1), (GEN_MAX - 7, 0));
    assert!(file.try_retire_repeated_scalar(1, 7));
    assert!(file.get(0, Reg(1)).is_unit());
    assert_eq!(file.get_generation_epoch(1), (GEN_MAX, 0));
    assert!(!file.try_retire_repeated_scalar(1, 1));
    file.bump_generation(1);
    assert_eq!(file.get_epoch(1), 1);
    file.set(0, Reg(2), Value::from_i64(12));
    let address = file.expose_scalar(2, CType::U8, 1).unwrap();
    let clock = file.get_generation_epoch(2);
    assert!(!file.try_retire_repeated_scalar(2, 7));
    assert_eq!(file.get(0, Reg(2)).try_as_i64(), Some(12));
    assert_eq!(file.get_generation_epoch(2), clock);
    assert_eq!(file.exposed_scalar(2).unwrap().0, address);
}

#[test]
fn entry_versions_keep_their_types_and_consume_exactly_their_own_positions() {
    let mut machine = framed(false, 70);
    let s = &mut machine.state;
    let reg = Reg(69);
    s.set_reg(reg, Value::from_i64(91));
    let mut plan = Plan::default();
    plan.intern(ValueDef::Input(reg)).unwrap();
    plan.integer(reg).unwrap();
    let roots = plan.closed_roots(s, s.reg_base()).unwrap();
    let mut image = Shadow::empty(0);
    image.layout = FrameSlots::new(70).unwrap();
    image.layout.insert(Reg(5)).unwrap();
    let lane = image.layout.insert(reg).unwrap().trailing_zeros() as u8;
    assert_ne!(lane, 5);
    let mut lanes = [Value::unit(); VALUES];
    let positions = [lane, lane, 5];
    let mut row = Row::Wide(&positions);
    image.put(usize::from(lane), Value::from_i64(7));
    plan.evaluate_bound(
        s,
        Inputs::Closed(&image, &mut row),
        &mut lanes,
        0,
        None,
        &roots,
    )
    .unwrap();
    assert_eq!(lanes[0].as_i64(), 7);
    assert_eq!(lanes[1].as_i64(), 7);
    assert_eq!(row.call_operands(), &[5]);
    // Missing a second position must not read the caller or reuse the first.
    for (value, length) in [(Value::from_i64(7), 1), (Value::from_f64(7.), 2)] {
        image.put(usize::from(lane), value);
        let mut row = Row::Wide(&positions[..length]);
        assert!(
            plan.evaluate_bound(
                s,
                Inputs::Closed(&image, &mut row),
                &mut lanes,
                0,
                None,
                &roots,
            )
            .is_none()
        );
        assert_eq!(lanes[0].bits(), value.bits());
        assert_eq!(s.get_reg(reg).as_i64(), 91);
    }
}

#[test]
fn graph_joins_admit_bool_and_unit_only_as_untyped_inputs() {
    let machine = vm(false);
    let s = &machine.state;
    let mut image = Shadow::empty(0);
    let reg = Reg(24);
    for value in [Value::from_bool(false), Value::unit()] {
        image.put(24, value);
        let mut row = Row::Narrow;
        let mut graph = Inputs::Closed(&image, &mut row);
        assert_eq!(graph.read(s, reg, false).unwrap().bits(), value.bits());
        assert!(graph.read(s, reg, true).is_none());
        assert!(
            Inputs::Closed(&image, &mut Row::Linear)
                .read(s, reg, false)
                .is_none()
        );
    }
}

#[test]
fn complete_indexed_scope_agrees_at_each_real_backedge() {
    for same in [false, true] {
        let mut machine = vm(same);
        let s = &mut machine.state;
        let p = prepare(&s.module.bytecode, START, WIDTH).unwrap();
        let items = List::from_iter((0..7).map(Value::from_i64));
        let before = digest(s);
        let allocs = s.heap.stats().total_allocs;
        let mut checkpoints = List::new();
        for n in 1..=items.len() {
            let shadow =
                Shadow::preview(s, &p, 0, OWNER, INCOMING, &items.as_slice()[..n]).unwrap();
            assert_eq!(shadow.steps, n as u64 * 39);
            assert_eq!(digest(s), before);
            assert_eq!(s.pc(), 0);
            assert_eq!(s.global_instruction_count, 0);
            assert_eq!(s.heap.stats().total_allocs, allocs);
            checkpoints.push(shadow);
        }
        for (i, image) in checkpoints.iter().enumerate() {
            wire(s, items[i], false);
            assert_eq!(s.global_instruction_count, image.steps);
            for r in 0..usize::from(WIDTH) {
                let (old, (generation, epoch)) = before[r];
                let expected = if image.written & (1u64 << r) == 0 {
                    old
                } else {
                    image.slots[r].to_bits()
                };
                assert_eq!(
                    s.get_reg(Reg(r as u16)).to_bits(),
                    expected,
                    "turn {i}, r{r}"
                );
                assert_eq!(
                    s.registers.get_generation_epoch(r as u32),
                    (generation + u32::from(image.drops[r]), epoch),
                    "turn {i}, generation r{r}"
                );
            }
        }
    }
}

#[test]
fn late_index_or_guard_failure_leaves_the_entire_frame_untouched() {
    let mut machine = vm(false);
    let s = &mut machine.state;
    let p = prepare(&s.module.bytecode, START, WIDTH).unwrap();
    let mut items = List::from_iter((0..7).map(Value::from_i64));
    let before = digest(s);
    let allocs = s.heap.stats().total_allocs;
    let preview = |s: &InterpreterState, x: &[Value], header: u32, owner: Reg, arr: [Reg; 4]| {
        Shadow::preview(s, &p, header, owner, arr, x)
    };
    assert!(preview(s, &items, 0, OWNER, INCOMING).is_some());
    items[6] = Value::from_i64(7);
    assert!(preview(s, &items, 0, OWNER, INCOMING).is_none());
    items[6] = Value::from_i64(6);
    assert!(preview(s, &items, 1, OWNER, INCOMING).is_none());
    assert!(preview(s, &items, 0, Reg(28), INCOMING).is_none());
    let mut alias = INCOMING;
    alias[3] = Reg(6);
    assert!(preview(s, &items, 0, OWNER, alias).is_none());
    s.config.max_instructions = 272;
    assert!(preview(s, &items, 0, OWNER, INCOMING).is_none());
    s.config.max_instructions = 273;
    assert!(preview(s, &items, 0, OWNER, INCOMING).is_some());
    s.config.typed_copy_limits.max_work = 0;
    assert!(preview(s, &items, 0, OWNER, INCOMING).is_none());
    assert_eq!(digest(s), before);
    assert_eq!(s.heap.stats().total_allocs, allocs);
    assert_eq!((s.pc(), s.global_instruction_count), (0, 0));
}

// Publish to a detached register file only. No ticket for the real owner,
// callee frames or terminal Maybe has been consumed by this experiment.
fn replay(body: &ClosedBody<'_>, copy: &mut crate::interpreter::RegisterFile) -> Maybe<()> {
    let base = body.base;
    if !body.accepts_slots()
        || copy.top() != body.registers.top()
        || !copy.direct_access()
        || (0..copy.top() as u32).any(|slot| {
            copy.get_absolute(slot).to_bits() != body.registers.get_absolute(slot).to_bits()
                || copy.get_generation_epoch(slot) != body.registers.get_generation_epoch(slot)
        })
    {
        return None;
    }
    body.image.publish(copy, base);
    Some(())
}

fn linked(s: &mut InterpreterState) -> super::super::ProjectionEdge {
    s.transient
        .indexed_reads
        .link_projection(
            &s.module,
            FunctionId(0),
            (START - 3) as u32,
            INCOMING[2],
            [INCOMING[0], INCOMING[1]],
            None,
        )
        .unwrap()
}

fn copy_frame(s: &InterpreterState) -> crate::interpreter::RegisterFile {
    let mut copy = crate::interpreter::RegisterFile::new();
    copy.push_frame(WIDTH);
    for r in 0..WIDTH {
        copy.set(0, Reg(r), s.get_reg(Reg(r)));
    }
    copy
}

#[test]
fn retained_projection_matches_ordinary_registers_and_every_retirement() {
    let items = List::from_iter((0..7).map(Value::from_i64));
    for same in [false, true] {
        for n in 1..=items.len() {
            let mut machine = vm(same);
            let s = &mut machine.state;
            let edge = linked(s);
            let before = digest(s);
            let mut copy = copy_frame(s);
            let image = edge
                .closed_body(
                    s,
                    0,
                    OWNER,
                    [INCOMING[0], INCOMING[1], INCOMING[2]],
                    &items.as_slice()[..n],
                    0,
                )
                .unwrap();
            assert_eq!(image.steps(), n as u64 * 40);
            assert_eq!(image.written() & ((1 << OWNER.0) | (1 << INCOMING[0].0)), 0);
            replay(&image, &mut copy).unwrap();
            assert_eq!(digest(s), before);
            for &item in &items.as_slice()[..n] {
                wire(s, item, true);
            }
            assert_eq!(s.global_instruction_count, n as u64 * 40);
            for r in 0..WIDTH {
                let slot = u32::from(r);
                assert_eq!(
                    copy.get(0, Reg(r)).to_bits(),
                    s.get_reg(Reg(r)).to_bits(),
                    "n={n}, R{r}"
                );
                assert_eq!(
                    copy.get_generation_epoch(slot),
                    s.registers.get_generation_epoch(slot),
                    "n={n}, R{r}"
                );
            }
            for dropped in [35, 38, 41, 44] {
                assert!(copy.get(0, Reg(dropped)).is_unit());
                assert_eq!(
                    copy.get_generation(u32::from(dropped)),
                    before[usize::from(dropped)].1.0 + n as u32
                );
            }
        }
    }
}

#[test]
fn wrong_projection_or_changed_generation_rejects_before_first_slot() {
    let mut machine = vm(false);
    let s = &mut machine.state;
    let edge = linked(s);
    let input = [INCOMING[0], INCOMING[1], INCOMING[2]];
    let payload = [Value::from_i64(0)];
    let mut wrong = input;
    wrong[2] = Reg(34);
    assert!(edge.closed_body(s, 0, OWNER, wrong, &payload, 0).is_none());
    assert!(
        edge.closed_body(s, 0, OWNER, input, &payload, 1 << 27)
            .is_none()
    );
    s.config.max_instructions = 39;
    assert!(edge.closed_body(s, 0, OWNER, input, &payload, 0).is_none());
    s.config.max_instructions = 40;
    let mut copy = copy_frame(s);
    copy.bump_generation(44);
    let before = digest(s);
    let image = edge.closed_body(s, 0, OWNER, input, &payload, 0).unwrap();
    assert!(replay(&image, &mut copy).is_none());
    assert_eq!(digest(s), before);
    for r in 0..WIDTH {
        let slot = u32::from(r);
        assert_eq!(copy.get(0, Reg(r)).to_bits(), s.get_reg(Reg(r)).to_bits());
        assert_eq!(
            copy.get_generation(slot),
            s.registers.get_generation(slot) + u32::from(r == 44)
        );
    }
}

#[test]
fn a_shared_backing_does_not_merge_lengths_or_outlive_a_register_binding() {
    let mut machine = vm(false);
    let s = &mut machine.state;
    let p = prepare(&s.module.bytecode, START, WIDTH).unwrap();
    let items = std::array::from_fn::<_, 7, _>(|n| Value::from_i64(n as i64));
    let preview = |s: &InterpreterState, n| Shadow::preview(s, &p, 0, OWNER, INCOMING, &items[..n]);
    let full = Value::from_i64(49);
    let mut fields = [Value::from_f64(1.25); 49];
    let data = words(s, TypeId::UNIT, &fields);
    let good = words(s, TypeId::LIST, &[full, full, data]);
    let short = words(s, TypeId::LIST, &[Value::from_i64(48), full, data]);
    fields[48] = Value::unit();
    let bad_data = words(s, TypeId::UNIT, &fields);
    let bad_lane = words(s, TypeId::LIST, &[full, full, bad_data]);
    s.set_reg(Reg(6), good);
    s.set_reg(Reg(8), good);
    assert!(preview(s, 7).is_some());
    // The last index is 6*7+6. Change the descriptor without retiring
    // the slot, then change the tag of only the final accessed element.
    for root in [Reg(6), Reg(8)] {
        let generation = s.registers.get_generation_epoch(u32::from(root.0));
        for invalid in [short, bad_lane] {
            s.set_reg(root, invalid);
            assert_eq!(
                s.registers.get_generation_epoch(u32::from(root.0)),
                generation
            );
            let before = digest(s);
            assert!(preview(s, 6).is_some());
            assert!(preview(s, 7).is_none());
            assert_eq!(digest(s), before);
            assert_eq!((s.pc(), s.global_instruction_count), (0, 0));
            s.set_reg(root, good);
            assert!(preview(s, 7).is_some());
        }
    }
}

#[test]
fn a_tail_write_to_a_list_root_invalidates_the_loan_before_the_first_turn() {
    let mut machine = vm(false);
    let s = &mut machine.state;
    let items = [Value::from_i64(0), Value::from_i64(1)];
    // Rebind the first list only in the float suffix. The first turn
    // could read the original list, but the next GetE sees a scalar.
    let mut code = s.module.bytecode.clone();
    let mov = code
        .as_slice()
        .windows(3)
        .position(|p| p == [Opcode::Mov as u8, 28, 46])
        .unwrap();
    code[mov + 1] = 6;
    let p = prepare(&code, START, WIDTH).unwrap();
    assert!(!p.outputs.iter().any(|(r, _)| *r == Reg(6)));
    assert!(p.continuation.as_ref().unwrap().writes(Reg(6)));
    let before = digest(s);
    assert!(Shadow::preview(s, &p, 0, OWNER, INCOMING, &items).is_none());
    assert_eq!(digest(s), before);
    assert_eq!((s.pc(), s.global_instruction_count), (0, 0));
}

#[test]
fn ambient_float_does_not_authorize_a_retirement() {
    let mut machine = vm(false);
    let s = &mut machine.state;
    let mut p = prepare(&s.module.bytecode, START, WIDTH).unwrap();
    s.set_reg(Reg(44), Value::from_f64(1.0));
    let before = digest(s);
    let items = [Value::from_i64(0)];
    assert!(Shadow::preview(s, &p, 0, OWNER, INCOMING, &items).is_some());
    // Keep the actual suffix drop and remove the prefix's write authority.
    p.outputs.retain(|(dst, _)| *dst != Reg(44));
    assert!(Shadow::preview(s, &p, 0, OWNER, INCOMING, &items).is_none());
    assert_eq!(digest(s), before);
}

#[test]
fn wide_frames_keep_the_normal_edge_after_a_refused_closed_preview() {
    for width in [64, 65, 128] {
        let mut machine = framed(false, width);
        let mut reference = framed(false, width);
        let s = &mut machine.state;
        let expected = &mut reference.state;
        let edge = linked(s);
        assert!(edge.linked);
        let item = Value::from_i64(0);
        let before = digest(s);
        let last = Reg(width - 1);
        let image = edge.closed_body(
            s,
            0,
            OWNER,
            [INCOMING[0], INCOMING[1], INCOMING[2]],
            &[item],
            0,
        );
        if width == 64 {
            let image = image.unwrap();
            assert!(image.accepts_slots());
            assert_ne!(image.written() & (1_u64 << last.0), 0);
        } else {
            assert!(image.is_none());
        }
        assert_eq!(digest(s), before);
        assert_eq!((s.pc(), s.global_instruction_count), (0, 0));
        // The wider frame still uses its linked indexed and float plans.
        s.set_reg(INCOMING[1], Value::from_bool(false));
        s.set_reg(INCOMING[2], item);
        s.set_pc((START - 3) as u32);
        edge.resume(s, item, None);
        wire(expected, item, true);
        assert_eq!((s.pc(), s.global_instruction_count), (0, 40));
        assert!(s.get_reg(last).is_float());
        let after = digest(s);
        let control = digest(expected);
        for r in 0..usize::from(width) {
            if r == 6 || r == 8 {
                // Lists belong to different heaps. Compare the original owner.
                assert_eq!(after[r], before[r]);
            } else {
                assert_eq!(after[r], control[r], "width={width}, R{r}");
            }
        }
    }
}

// A mixed plan already contains its floating arithmetic and backedge.
// Original rename through Jmp: SHA256
// 82bc603134d514a68358674d9be9caaa0d0febfb27ebb62e36ca616cbf65216d.
const MIXED: &[u8] = &[
    0, 7, 6, 98, 4, 0, 0, 100, 8, 4, 7, 98, 4, 0, 0, 100, 9, 4, 7, 34, 4, 8, 9, 32, 9, 2, 4, 98, 4,
    0, 1, 100, 8, 4, 7, 98, 4, 0, 1, 100, 10, 4, 7, 34, 4, 8, 10, 32, 10, 9, 4, 0, 2, 10, 80, 167,
    1,
];
const MIXED_PC: u32 = 27;
const MIXED_WIDTH: u16 = 12;
const PROJECTED: [Reg; 3] = [Reg(3), Reg(4), Reg(6)];

fn projected(keep_pointer: bool) -> (Interpreter, super::super::ProjectionEdge) {
    let mut m = VbcModule::new("projected".into());
    let mut f = FunctionDescriptor::new(m.intern_string("read"));
    f.id = FunctionId(0);
    f.register_count = MIXED_WIDTH;
    f.return_type = TypeRef::Concrete(TypeId::FLOAT);
    m.bytecode.resize(MIXED_PC as usize, Opcode::Nop as u8);
    m.bytecode.extend_from_slice(MIXED);
    if keep_pointer {
        // The last GetF and GetE now use R11. R4 still holds the same
        // arithmetic result but R11 would expose a non-scalar at exit.
        for offset in [36, 41] {
            let slot = &mut m.bytecode[MIXED_PC as usize + offset];
            assert_eq!(*slot, 4);
            *slot = 11;
        }
    }
    m.bytecode.extend_from_slice(&[Opcode::Ret as u8, 2]);
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    let mut machine = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let s = &mut machine.state;
    s.config.count_instructions = false;
    assert!(!s.transient.enter(0, &s.module));
    for _ in 0..2 {
        s.call_stack
            .push_frame(FunctionId(0), MIXED_WIDTH, 0, Reg(0))
            .unwrap();
        s.registers.push_frame(MIXED_WIDTH);
        validate_frame_parameter_convention(s).unwrap();
    }
    let n = Value::from_i64(49);
    let lists = [1.0, -2.0].map(|k| {
        let data = std::array::from_fn::<_, 49, _>(|i| Value::from_f64(k * (i as f64 + 0.5)));
        let backing = words(s, TypeId::UNIT, &data);
        words(s, TypeId::LIST, &[n, n, backing])
    });
    let pair = words(s, TypeId::TUPLE, &lists);
    s.registers.set(0, Reg(0), pair);
    s.set_reg(
        Reg(0),
        Value::cbgr_regref(0, s.registers.get_generation(0), false),
    );
    s.set_reg(Reg(2), Value::from_f64(1.25));
    let edge = s
        .transient
        .indexed_reads
        .link_projection(
            &s.module,
            FunctionId(0),
            MIXED_PC,
            PROJECTED[2],
            [PROJECTED[0], PROJECTED[1]],
            None,
        )
        .unwrap();
    assert!(edge.linked);
    (machine, edge)
}

#[test]
fn mixed_field_reads_preserve_each_scalar_on_the_real_backedge() {
    for borrow in [true, false] {
        let (mut vm, edge) = projected(false);
        let s = &mut vm.state;
        if !borrow {
            s.set_reg(Reg(0), s.registers.get(0, Reg(0)));
        }
        let values = std::array::from_fn::<_, 49, _>(|i| Value::from_i64(i as i64));
        let image = edge
            .closed_body(s, 0, Reg(5), PROJECTED, &values, 0)
            .unwrap();
        assert!(image.accepts_slots());
        assert_eq!(image.steps(), 49 * 15);
        assert_eq!(image.image.drops, [0; 64]);
        let mut final_bits =
            std::array::from_fn::<_, 12, _>(|i| s.get_reg(Reg(i as u16)).to_bits());
        for (r, v, _) in image.image.slot_updates() {
            final_bits[r.0 as usize] = v.to_bits();
        }
        for payload in values {
            s.set_reg(Reg(4), Value::from_bool(false));
            s.set_reg(Reg(6), payload);
            s.set_pc(MIXED_PC);
            for _ in 0..15 {
                let pc = s.pc();
                let op = s.module.bytecode[pc as usize];
                s.set_pc(pc + 1);
                s.global_instruction_count += 1;
                assert!(matches!(
                    DISPATCH_TABLE[op as usize](s).unwrap(),
                    DispatchResult::Continue
                ));
            }
            assert_eq!(s.pc(), 0);
        }
        for (i, bits) in final_bits.into_iter().enumerate() {
            assert_eq!(s.get_reg(Reg(i as u16)).to_bits(), bits, "r{i}");
        }
    }
}

#[test]
fn mixed_field_reads_reject_stale_escaping_and_rebound_projections() {
    let (mut vm, edge) = projected(false);
    let s = &mut vm.state;
    let preview = |s: &InterpreterState, last| {
        edge.closed_body(
            s,
            0,
            Reg(5),
            PROJECTED,
            &[Value::from_i64(0), Value::from_i64(last)],
            0,
        )
        .is_some()
    };
    assert!(preview(s, 48));
    assert!(!preview(s, 49));
    let original = s.get_reg(Reg(0));
    let pair = s.registers.get(0, Reg(0));
    s.set_reg(Reg(10), pair);
    for (slot, mutable) in [(0, true), (s.reg_base() + 10, false)] {
        let r = Value::cbgr_regref(slot, s.registers.get_generation(slot), mutable);
        s.set_reg(Reg(0), r);
        assert!(!preview(s, 48));
        assert_eq!(s.get_reg(Reg(10)).to_bits(), pair.to_bits());
    }
    s.set_reg(Reg(0), original);
    assert!(preview(s, 48));
    s.registers.bump_generation(0);
    assert!(!preview(s, 48));
    assert_eq!((s.pc(), s.global_instruction_count), (0, 0));
    let (mut vm, edge) = projected(true);
    let s = &mut vm.state;
    assert!(
        edge.closed_body(s, 0, Reg(5), PROJECTED, &[Value::from_i64(0)], 0)
            .is_none()
    );
    assert_eq!((s.pc(), s.global_instruction_count), (0, 0));
}

#[test]
fn loop_carried_results_are_parallel_and_publish_every_final_destination() {
    let mut vm = vm(false);
    let s = &mut vm.state;
    let edge = linked(s);
    // Revisit a previous element after two different accumulations. The
    // two reductions must both use the pre-turn versions of their inputs.
    let items = [6, 1, 3, 2, 3, 0].map(Value::from_i64);
    let plan = s.transient.indexed_reads.sites[usize::from(edge.reads.unwrap())]
        .as_ref()
        .unwrap()
        .2
        .as_ref()
        .unwrap();
    let back = plan.backedge.as_deref().unwrap();
    let mut carried = List::from_iter(back.feedback().map(|(r, _)| r.0));
    carried.sort_unstable();
    assert_eq!(carried.as_slice(), &[27, 28]);
    assert_ne!(back.invariant, 0);
    let mut copy = copy_frame(s);
    let before = digest(s);
    let mut bad = items;
    bad[5] = Value::from_i64(7);
    let incoming = [INCOMING[0], INCOMING[1], INCOMING[2]];
    assert!(edge.closed_body(s, 0, OWNER, incoming, &bad, 0).is_none());
    assert_eq!(before, digest(s));
    let body = edge.closed_body(s, 0, OWNER, incoming, &items, 0).unwrap();
    assert_eq!(body.steps(), 240);
    replay(&body, &mut copy).unwrap();
    for item in items {
        wire(s, item, true);
    }
    for r in 0..WIDTH {
        assert_eq!(copy.get(0, Reg(r)).bits(), s.get_reg(Reg(r)).bits(), "R{r}");
        assert_eq!(
            copy.get_generation_epoch(u32::from(r)),
            s.registers.get_generation_epoch(u32::from(r))
        );
    }
}

// Substitute one operand on a decoded instruction boundary. All variants
// are serialized and linked independently before the first real turn.
fn change(code: &mut [u8], instruction: &[u8], operand: usize, replacement: u8) {
    let mut pc = 0;
    let mut replaced = 0;
    while pc < code.len() {
        let start = pc;
        crate::bytecode::decode_instruction(code, &mut pc).unwrap();
        if &code[start..pc] == instruction {
            code[start + operand] = replacement;
            replaced += 1;
        }
    }
    assert_eq!(replaced, 1);
}

#[test]
fn renewal_and_in_block_rebinding_do_not_capture_external_versions() {
    for overwrite_index in [true, false] {
        let mut vm = framed_with(false, WIDTH, |code| {
            if overwrite_index {
                // The last destination is the next projection's induction
                // slot. On a backedge the next Mov kills it before any use.
                change(code, &[Opcode::Mov as u8, 28, 46], 1, 33);
            } else {
                // The second reduction must consume the first one's new
                // value. Only R27 survives as an incoming reduction lane.
                change(code, &[Opcode::AddF as u8, 45, 28, 47], 2, 27);
            }
        });
        let s = &mut vm.state;
        let edge = linked(s);
        assert!(edge.linked);
        let plan = s.transient.indexed_reads.sites[usize::from(edge.reads.unwrap())]
            .as_ref()
            .unwrap()
            .2
            .as_ref()
            .unwrap();
        let back = plan.backedge.as_deref().unwrap();
        assert!(back.feedback().map(|(r, _)| r).eq([Reg(27)]));
        // Re-evaluate the index and every load even after a repeated value.
        for (i, node) in plan.values.iter().enumerate() {
            if matches!(node, ValueDef::IntegerInput(Reg(33)) | ValueDef::Read(..)) {
                assert_eq!(back.invariant & (1u64 << i), 0);
            }
        }
        let incoming = [INCOMING[0], INCOMING[1], INCOMING[2]];
        let items = [0, 0, 5, 2, 6].map(Value::from_i64);
        let mut copy = copy_frame(s);
        let image = edge.closed_body(s, 0, OWNER, incoming, &items, 0).unwrap();
        assert_eq!(image.steps(), 200);
        replay(&image, &mut copy).unwrap();
        for item in items {
            wire(s, item, true);
        }
        assert_eq!(s.global_instruction_count, 200);
        assert_eq!(s.get_reg(Reg(33)).is_float(), overwrite_index);
        for r in 0..WIDTH {
            assert_eq!(copy.get(0, Reg(r)).bits(), s.get_reg(Reg(r)).bits(), "R{r}");
            assert_eq!(
                copy.get_generation_epoch(u32::from(r)),
                s.registers.get_generation_epoch(u32::from(r))
            );
        }
    }
}

#[test]
fn retirement_makes_prior_integer_input_unavailable_on_next_turn() {
    let mut vm = framed_with(false, WIDTH, |code| {
        // R35 is first read as an integer, then defined by a scalar copy,
        // then retired in the continuation. A second MulI must see Unit.
        change(code, &[Opcode::MulI as u8, 34, 24, 30], 2, 35);
    });
    let s = &mut vm.state;
    s.set_reg(Reg(35), Value::from_i64(2));
    let edge = linked(s);
    assert!(edge.linked);
    let items = [0, 1].map(Value::from_i64);
    let incoming = [INCOMING[0], INCOMING[1], INCOMING[2]];
    let before = digest(s);
    assert!(
        edge.closed_body(s, 0, OWNER, incoming, &items[..1], 0)
            .is_some()
    );
    assert!(edge.closed_body(s, 0, OWNER, incoming, &items, 0).is_none());
    assert_eq!(digest(s), before);
    assert_eq!((s.pc(), s.global_instruction_count), (0, 0));
    wire(s, items[0], true);
    assert!(s.get_reg(Reg(35)).is_unit());
    assert_eq!(s.registers.get_generation(35), before[35].1.0 + 1);
}

#[test]
fn delayed_float_output_cannot_be_assumed_to_be_an_integer_input() {
    let mut vm = framed_with(false, WIDTH, |code| {
        change(code, &[Opcode::Mov as u8, 28, 46], 1, 24);
    });
    let s = &mut vm.state;
    let edge = linked(s);
    assert!(edge.reads.is_some() && !edge.linked);
    let before = digest(s);
    let items = [0, 1].map(Value::from_i64);
    assert!(
        edge.closed_body(
            s,
            0,
            OWNER,
            [INCOMING[0], INCOMING[1], INCOMING[2]],
            &items,
            0
        )
        .is_none()
    );
    assert_eq!(digest(s), before);
    wire(s, items[0], true);
    assert!(s.get_reg(Reg(24)).is_float());
}

#[test]
fn an_unlinked_suffix_cannot_supply_feedback_even_if_the_exit_matches() {
    let mut vm = vm(false);
    let s = &mut vm.state;
    let edge = linked(s);
    let mut plan = s.transient.indexed_reads.sites[usize::from(edge.reads.unwrap())]
        .as_mut()
        .unwrap()
        .2
        .take()
        .unwrap();
    let items = [0, 4].map(Value::from_i64);
    let before = digest(s);
    assert!(Shadow::preview(s, &plan, 0, OWNER, INCOMING, &items).is_some());
    // Match the runtime's unlink on a dynamic operand miss. Force a
    // matching resume PC to exercise the independent edge certificate.
    assert!(plan.continuation.take().is_some());
    assert!(Shadow::preview(s, &plan, plan.resume, OWNER, INCOMING, &items).is_none());
    assert_eq!(digest(s), before);
    assert_eq!((s.pc(), s.global_instruction_count), (0, 0));
}
