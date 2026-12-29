//! A bound producer, a projected index and two non-idempotent stores.
//! Compare both ordinary and private returns, including every stop inside
//! the consumer and a fault after a previously staged store.
use super::*;
use crate::{
    interpreter::{
        InterpreterError,
        dispatch_table::handlers::{cbgr_helpers, list_storage, memory_collections},
    },
    module::Constant,
};

const PREFIX: u64 = ROUND - 9;
const TURN: u64 = PREFIX + 11;

fn descriptor(state: &mut InterpreterState, len: i64, cap: i64, data: Value) -> Value {
    allocate(
        state,
        TypeId::LIST,
        &[Value::from_i64(len), Value::from_i64(cap), data],
    )
}

fn image() -> Interpreter {
    let mut vm = fixture_with(8, Loop::Borrowed, |m| {
        let factor = m.add_constant(Constant::Float(2.0)).0;
        let caller = &mut m.functions[CALLER.0 as usize];
        caller.register_count = 142;
        let start = caller.bytecode_offset as usize;
        let mut pc = start;
        let mut ops = List::new();
        for _ in 0..5 {
            ops.push(decode_instruction(&m.bytecode, &mut pc).unwrap());
        }
        let get = |dst, arr| I::GetE {
            dst: Reg(dst),
            arr: Reg(arr),
            idx: Reg(141),
        };
        let put = |arr| I::SetE {
            arr: Reg(arr),
            idx: Reg(141),
            value: Reg(12),
        };
        let double = || I::BinaryF {
            op: BinaryFloatOp::Mul,
            dst: Reg(12),
            a: Reg(12),
            b: Reg(11),
        };
        ops.extend([
            I::Mov {
                dst: Reg(141),
                src: Reg(2),
            },
            get(12, 5),
            I::LoadK {
                dst: Reg(11),
                const_id: factor,
            },
            double(),
            put(5),
            I::LoadUnit { dst: Reg(12) },
            get(12, 6),
            double(),
            put(7),
            I::DropTyped {
                src: Reg(12),
                type_ref: TypeRef::Concrete(TypeId::FLOAT),
            },
            get(13, 5),
        ]);
        ops.push(I::Jmp {
            offset: -(ops.len() as i32),
        });
        ops[3] = I::JmpIf {
            cond: Reg(2),
            offset: ops.len() as i32 - 3,
        };
        ops.extend([
            I::GetF {
                dst: Reg(2),
                obj: Reg(0),
                field_idx: 0,
            },
            I::Ret { value: Reg(2) },
        ]);
        m.bytecode.truncate(start);
        encode_instructions_with_fixup(&ops, &mut m.bytecode);
        caller.bytecode_length = (m.bytecode.len() - start) as u32;
    });
    let s = &mut vm.state;
    let data = allocate(
        s,
        TypeId::UNIT,
        &[1., 2., 3., 4., 5., 6., 7.].map(Value::from_f64),
    );
    // Distinct headers and registers, one backing. Reads after either store
    // must see the newest version even if the physical register was retired.
    for r in 5..=7 {
        let list = descriptor(s, 7, 7, data);
        s.set_reg(Reg(r), list);
    }
    vm
}

fn contents(s: &InterpreterState, owner: Value) -> List<u64> {
    let list = list_storage::DirectList::borrow(s, owner).unwrap();
    (0..).map_while(|i| list.get(i).map(|v| v.bits())).collect()
}

fn position(s: &InterpreterState, cursor: Value) -> i64 {
    memory_collections::direct_record(s, cursor)
        .unwrap()
        .field(0)
        .unwrap()
        .as_i64()
}

#[test]
fn ordered_aliases_forward_and_publish_only_the_current_versions() {
    for same in [false, true] {
        let mut vm = image();
        let s = &mut vm.state;
        let owner = s.get_reg(Reg(5));
        if same {
            s.set_reg(Reg(6), owner);
            s.set_reg(Reg(7), owner);
        }
        let generation = s.registers.get_generation(12);
        s.config.max_instructions = 4 * TURN;
        enter_cycle(s);
        assert_eq!((s.pc(), s.global_instruction_count), (0, 4 * TURN));
        assert_eq!(s.registers.get_generation(12), generation + 4);
        assert!(s.get_reg(Reg(12)).is_unit());
        assert_eq!(s.get_reg(Reg(13)).try_as_f64(), Some(28.));
        assert_eq!(
            contents(s, owner).as_slice(),
            &[4., 2., 12., 4., 20., 6., 28.].map(f64::to_bits)
        );
        #[cfg(feature = "heap_census")]
        {
            let report = s.heap.census();
            assert_eq!(report.iteration_batches, 1);
            assert_eq!(report.iteration_runs[0].0.full_turns, 3);
        }
    }
}

#[test]
fn second_store_fault_resumes_before_the_first_store_of_that_turn() {
    let mut vm = image();
    let s = &mut vm.state;
    let owner = s.get_reg(Reg(5));
    let cursor = s.get_reg(Reg(0));
    let data = allocate(s, TypeId::UNIT, &[Value::from_f64(9.); 7]);
    let short = descriptor(s, 3, 7, data);
    s.set_reg(Reg(7), short);
    s.config.max_instructions = 4 * TURN;
    enter_cycle(s);
    assert_eq!(s.global_instruction_count, 2 * TURN + PREFIX);
    assert_eq!(position(s, cursor), 6);
    assert!(matches!(next(s), I::GetE { .. }));
    assert_eq!(contents(s, owner)[4], 5f64.to_bits());
    assert_eq!(
        contents(s, short).as_slice(),
        &[4., 9., 12.].map(f64::to_bits)
    );
    s.transient.leave(false);
    assert!(matches!(
        dispatch_loop_table(s),
        Err(InterpreterError::IndexOutOfBounds {
            index: 4,
            length: 3
        })
    ));
    assert_eq!(position(s, cursor), 6);
    assert_eq!(contents(s, owner)[4], 10f64.to_bits());
}

#[test]
fn descriptor_alias_bad_capacity_and_active_projection_keep_the_block_on_wire() {
    for kind in 0..3 {
        let mut vm = image();
        let s = &mut vm.state;
        let owner = s.get_reg(Reg(5));
        let before = contents(s, owner);
        match kind {
            0 => {
                // A backing that is also a descriptor used in the block.
                let alias = descriptor(s, 3, 3, owner);
                s.set_reg(Reg(7), alias);
            }
            1 => {
                let data = allocate(s, TypeId::UNIT, &[Value::from_f64(8.)]);
                let short = descriptor(s, 1, 2, data);
                s.set_reg(Reg(7), short);
            }
            _ => {
                let place = cbgr_helpers::resolve_receiver_place(s, s.get_reg(Reg(7))).unwrap();
                let view = list_storage::project_view(s, &place, 0, None)
                    .unwrap()
                    .unwrap();
                assert_eq!(s.heap.projection_len(view).unwrap(), Some(7));
            }
        }
        enter_cycle(s);
        assert_eq!(s.global_instruction_count, PREFIX);
        assert!(matches!(next(s), I::GetE { .. }));
        assert_eq!(contents(s, owner), before);
    }
}

#[test]
fn store_fuel_and_poll_boundaries_match_the_table() {
    for poll in [false, true] {
        for offset in 1..=3 * TURN {
            let execute = |ordinary| {
                let mut vm = image();
                let s = &mut vm.state;
                let owner = s.get_reg(Reg(5));
                let cursor = s.get_reg(Reg(0));
                s.transient.leave(false);
                s.config.count_instructions = ordinary;
                if poll {
                    s.global_instruction_count = 256 - offset;
                    s.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
                } else {
                    s.config.max_instructions = offset;
                }
                let error = dispatch_loop_table(s).expect_err("forced stop");
                let stack = s
                    .call_stack
                    .iter()
                    .map(|f| (f.function, f.pc))
                    .collect::<List<_>>();
                let scratch = [11u16, 12, 13, 141].map(|r| {
                    (
                        s.registers.get(0, Reg(r)).bits(),
                        s.registers.get_generation_epoch(u32::from(r)),
                    )
                });
                (
                    format!("{error:?}"),
                    stack,
                    s.global_instruction_count,
                    scratch,
                    position(s, cursor),
                    contents(s, owner),
                )
            };
            assert_eq!(execute(false), execute(true), "poll={poll} offset={offset}");
        }
    }
}
