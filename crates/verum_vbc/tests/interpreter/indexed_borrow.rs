//! An immutable input lives in a caller slot. Compare publication and
//! deoptimization of the indexed block against the wire handlers.
use super::{
    DirectList, FunctionId, I, InterpreterState, Reg, TypeId, TypeRef, Value, VbcModule,
    cbgr_helpers::{CBGR_NO_CHECK_GENERATION, encode_cbgr_ref, encode_cbgr_ref_mut},
    decode_instruction, graph, transient,
};
use crate::{
    FunctionDescriptor,
    bytecode::encode_instructions_with_fixup,
    interpreter::{
        InterpreterError,
        dispatch_table::{DISPATCH_TABLE, handlers::list_storage},
    },
};
use std::sync::Arc;

const SLOTS: u16 = 8;
const COST: u64 = 6;

fn alloc(s: &mut InterpreterState, ty: TypeId, values: &[Value]) -> Value {
    let obj = s
        .heap
        .alloc_with_init(ty, size_of_val(values), |bytes| {
            for (dst, src) in bytes.chunks_exact_mut(size_of::<Value>()).zip(values) {
                dst.copy_from_slice(&src.bits().to_ne_bytes());
            }
        })
        .unwrap();
    Value::from_ptr(obj.as_ptr())
}

fn descriptor(s: &mut InterpreterState, data: Value, len: i64) -> Value {
    alloc(
        s,
        TypeId::LIST,
        &[Value::from_i64(len), Value::from_i64(2), data],
    )
}

pub(super) fn list(s: &mut InterpreterState, numbers: [i64; 2]) -> (Value, Value) {
    let data = alloc(s, TypeId::UNIT, &numbers.map(Value::from_i64));
    (descriptor(s, data, 2), data)
}

fn fixture(dst: Reg) -> (InterpreterState, Value, Value) {
    let mut m = VbcModule::new("frame_input".into());
    let mut f = FunctionDescriptor::new(m.intern_string("step"));
    f.id = FunctionId(0);
    f.register_count = SLOTS;
    let ops = [
        I::LoadUnit { dst: Reg(6) },
        I::GetE {
            dst: Reg(4),
            arr: Reg(0),
            idx: Reg(1),
        },
        I::SetE {
            arr: dst,
            idx: Reg(1),
            value: Reg(4),
        },
        I::DropTyped {
            src: Reg(4),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::GetE {
            dst: Reg(5),
            arr: Reg(0),
            idx: Reg(3),
        },
        I::SetE {
            arr: dst,
            idx: Reg(3),
            value: Reg(5),
        },
        I::Jmp {
            offset: -(COST as i32),
        },
    ];
    encode_instructions_with_fixup(&ops, &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    let mut close = 0;
    decode_instruction(&m.bytecode, &mut close).unwrap();
    let start = close;
    for _ in 1..COST {
        decode_instruction(&m.bytecode, &mut close).unwrap();
    }
    let scope = transient::Cycle {
        header: 0,
        receiver: Reg(7),
        close,
        leaders: Default::default(),
        exits: Default::default(),
    };
    let graph = graph::Flow::link(&m.bytecode, start, SLOTS, scope).unwrap();
    let mut s = InterpreterState::new(Arc::new(m));
    s.transient.indexed_reads.graphs.push(graph);
    for _ in 0..2 {
        s.call_stack
            .push_frame(FunctionId(0), SLOTS, 0, Reg(0))
            .unwrap();
        s.registers.push_frame(SLOTS);
    }
    s.registers.prepare_entry();
    s.set_pc(start as u32);
    let (source, data) = list(&mut s, [7, 9]);
    let (destination, _) = list(&mut s, [0, 0]);
    let cursor = alloc(&mut s, TypeId(TypeId::FIRST_USER + 3), &[Value::unit()]);
    s.registers.set_absolute(0, source);
    s.set_reg(Reg(0), encode_cbgr_ref(0, s.registers.get_generation(0)));
    s.set_reg(Reg(1), Value::from_i64(0));
    s.set_reg(Reg(2), destination);
    s.set_reg(Reg(3), Value::from_i64(1));
    s.set_reg(Reg(7), cursor);
    (s, source, data)
}

fn elements(s: &InterpreterState, owner: Value) -> [i64; 2] {
    let list = DirectList::borrow(s, owner).unwrap();
    [0, 1].map(|i| list.get(i).unwrap().as_i64())
}

fn execute(s: &mut InterpreterState) {
    graph::run(s, s.reg_base(), 0, None);
}

fn decline(s: &mut InterpreterState) {
    let pc = s.pc();
    let before = (0..SLOTS)
        .map(|i| s.get_reg(Reg(i)).bits())
        .collect::<verum_common::List<_>>();
    let owner = s.get_reg(Reg(2));
    let data = elements(s, owner);
    execute(s);
    assert_eq!((s.pc(), s.global_instruction_count), (pc, 0));
    for (r, bits) in before.iter().enumerate() {
        assert_eq!(s.get_reg(Reg(r as u16)).bits(), *bits);
    }
    assert_eq!(elements(s, owner), data);
}

pub(super) fn wire(s: &mut InterpreterState) -> Result<(), InterpreterError> {
    while s.pc() != 0 && s.global_instruction_count < s.config.max_instructions {
        let pc = s.pc();
        let op = s.module.bytecode[pc as usize];
        s.set_pc(pc + 1);
        s.global_instruction_count += 1;
        DISPATCH_TABLE[op as usize](s)?;
    }
    Ok(())
}

#[test]
fn every_fuel_boundary_and_late_fault_match_the_handlers() {
    for limit in 1..=COST {
        for short in [false, true] {
            let run = |fast: bool| {
                let (mut s, _, data) = fixture(Reg(2));
                if short {
                    let source = descriptor(&mut s, data, 1);
                    s.registers.set_absolute(0, source);
                }
                s.config.max_instructions = limit;
                if fast {
                    if limit == COST && !short {
                        execute(&mut s);
                        assert_eq!((s.pc(), s.global_instruction_count), (0, COST));
                    } else {
                        decline(&mut s);
                    }
                }
                let result = wire(&mut s);
                if short && limit >= 4 {
                    assert!(matches!(
                        result,
                        Err(InterpreterError::IndexOutOfBounds {
                            index: 1,
                            length: 1
                        })
                    ));
                    assert_eq!(elements(&s, s.get_reg(Reg(2))), [7, 0]);
                } else {
                    result.unwrap();
                }
                (
                    s.pc(),
                    s.global_instruction_count,
                    [4, 5].map(|r| s.get_reg(Reg(r)).bits()),
                    s.registers.get_generation_epoch(s.reg_base() + 4),
                    elements(&s, s.get_reg(Reg(2))),
                )
            };
            assert_eq!(run(true), run(false), "limit={limit}, short={short}");
        }
    }
}

#[test]
fn same_generation_rebind_observes_new_storage_and_stale_or_nested_references_decline() {
    let (mut s, source, _) = fixture(Reg(2));
    let entry = s.pc();
    execute(&mut s);
    assert_eq!(elements(&s, s.get_reg(Reg(2))), [7, 9]);
    let replacement = list(&mut s, [17, 19]).0;
    s.registers.set_absolute(0, replacement);
    s.set_pc(entry);
    execute(&mut s);
    assert_eq!(s.global_instruction_count, COST * 2);
    assert_eq!(elements(&s, s.get_reg(Reg(2))), [17, 19]);
    s.set_pc(entry);
    s.global_instruction_count = 0;
    let generation = s.registers.get_generation(0);
    let here = s.reg_base() + 6;
    s.set_reg(Reg(6), source);
    for receiver in [
        encode_cbgr_ref_mut(0, generation),
        encode_cbgr_ref(0, generation + 1),
        encode_cbgr_ref(0, CBGR_NO_CHECK_GENERATION),
        encode_cbgr_ref(here, s.registers.get_generation(here)),
        encode_cbgr_ref(2 * u32::from(SLOTS), generation),
    ] {
        s.set_reg(Reg(0), receiver);
        decline(&mut s);
    }
    s.set_reg(Reg(0), encode_cbgr_ref(0, generation));
    s.config.cbgr_enabled = false;
    decline(&mut s);
    s.config.cbgr_enabled = true;
    s.registers
        .set_absolute(0, encode_cbgr_ref(1, s.registers.get_generation(1)));
    s.registers.set_absolute(1, source);
    decline(&mut s);
    s.registers.set_absolute(0, source);
    s.registers.bump_generation(0);
    decline(&mut s);
}

#[test]
fn immutable_loan_never_confers_write_authority_or_overlaps_the_cursor() {
    let (mut s, _, _) = fixture(Reg(0));
    decline(&mut s);
    let (mut s, owner, data) = fixture(Reg(2));
    let dst = s.get_reg(Reg(2));
    for alias in [owner, descriptor(&mut s, data, 2)] {
        s.set_reg(Reg(2), alias);
        decline(&mut s);
    }
    // The borrowed descriptor names the data address and the destination
    // names the header. They must resolve to the same protected allocation.
    let payload = Value::from_ptr(
        data.as_ptr::<u8>()
            .wrapping_add(crate::interpreter::heap::OBJECT_HEADER_SIZE),
    );
    let input = descriptor(&mut s, payload, 2);
    assert_eq!(elements(&s, input), [7, 9]);
    s.registers.set_absolute(0, input);
    decline(&mut s);
    s.registers.set_absolute(0, owner);
    s.set_reg(Reg(2), dst);
    let cursor = s.get_reg(Reg(7));
    for alias in [owner, data] {
        s.set_reg(Reg(7), alias);
        decline(&mut s);
    }
    s.set_reg(Reg(7), cursor);
    let short = descriptor(&mut s, data, 3);
    let shared = alloc(&mut s, TypeId::SHARED, &[owner, Value::unit()]);
    for value in [short, shared] {
        s.registers.set_absolute(0, value);
        decline(&mut s);
    }
    let place = super::cbgr_helpers::resolve_receiver_place(&s, owner).unwrap();
    let view = list_storage::project_view(&mut s, &place, 0, None)
        .unwrap()
        .unwrap();
    s.registers.set_absolute(0, view);
    decline(&mut s);
    s.registers.set_absolute(0, owner);
    decline(&mut s);
}
