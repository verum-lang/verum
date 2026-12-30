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
