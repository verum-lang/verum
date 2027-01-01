//! Consecutive array constructions. The first temporary scalar's slot is
//! reused for the second descriptor. Only DropTyped retires a generation.
use super::*;
use verum_vbc::jit::JitPolicy;

const SECOND: Reg = Reg(2);
const LEFT: Reg = Reg(5);
const RIGHT: Reg = Reg(7);

fn builds() -> List<I> {
    let mut ops = List::new();
    for (owner, seed, binding, value) in [(ARRAY, SECOND, LEFT, -0.0), (SECOND, Reg(6), RIGHT, 1.5)]
    {
        let mut fill = repeat_ops(49, 0);
        fill.truncate(11); // through the backedge
        fill[1] = I::NewList {
            dst: owner,
            capacity_hint: 0,
        };
        fill[2] = I::LoadF { dst: Reg(4), value };
        fill[3] = I::Mov {
            dst: seed,
            src: Reg(4),
        };
        fill[7] = I::CloneTyped {
            dst: Reg(4),
            src: seed,
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        };
        fill[8] = I::ListPush {
            list: owner,
            val: Reg(4),
        };
        ops.extend(fill);
        ops.push(I::DropTyped {
            src: seed,
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        });
        ops.push(I::Mov {
            dst: binding,
            src: owner,
        });
    }
    ops
}

fn check(vm: &Interpreter, data: *mut u8, len: usize, expected: f64) {
    let object = vm.state.heap.get_object(data).expect("live backing");
    assert!(
        object.data_slice()[..len * size_of::<Value>()]
            .chunks_exact(size_of::<Value>())
            .all(|s| s == Value::from_f64(expected).to_bits().to_ne_bytes())
    );
}

#[test]
fn separate_owners_publish_at_their_own_paid_moves() {
    let mut ops = builds();
    ops.extend([
        I::GetF {
            dst: Reg(0),
            obj: RIGHT,
            field_idx: 2,
        },
        I::Ret { value: Reg(0) },
    ]);
    // First exit, drop and move at 301..303, second at 604..606.
    // At 305 the second list is empty and at 312 it has one live cell.
    for paid in [301u64, 302, 303, 305, 312, 604, 605, 606] {
        let [_, mut fast, mut stepped] = machines_with_registers(&ops, TypeId::INT, 8);
        let stop = |vm: &mut Interpreter, counted| {
            vm.state.config.jit_policy = JitPolicy::Disabled;
            vm.state.config.count_instructions = counted;
            vm.state.config.timeout_ms = 0;
            vm.state.config.max_instructions = 0;
            let old = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
            let start = vm.state.global_instruction_count;
            let before = vm.state.heap.stats().total_allocs;
            vm.state.config.max_instructions = start + paid;
            assert!(matches!(
                vm.execute_function(ID),
                Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == start + paid + 1
            ));
            let s = &vm.state;
            let first = s.get_reg(ARRAY);
            let left = backing_of(vm, first, 49);
            assert_ne!(left, old);
            assert_eq!(s.get_reg(LEFT).to_bits() == first.to_bits(), paid >= 303);
            let versions = [1, 2, 5, 6, 7].map(|r| s.registers.get_generation_epoch(r));
            assert_eq!(versions[1] != versions[3], (302..605).contains(&paid));
            let position = (s.pc(), versions);
            let second = s.get_reg(SECOND);
            if paid == 301 {
                assert_eq!(second.to_bits(), Value::from_f64(-0.0).to_bits());
            } else if paid < 305 {
                assert!(second.is_unit());
            } else {
                let n = match paid {
                    305 => 0,
                    312 => 1,
                    _ => 49,
                };
                let right = backing_of(vm, second, n);
                assert_ne!(right, left);
                assert_ne!(right, old);
                assert_eq!(s.get_reg(RIGHT).to_bits() == second.to_bits(), paid == 606);
                check(vm, right, n as usize, 1.5);
            }
            let allocs = match paid {
                301..=303 => 4,
                305 | 312 => 6,
                _ => 8,
            };
            assert_eq!(s.heap.stats().total_allocs - before, allocs);
            vm.state.global_instruction_count = start + paid;
            vm.state.config.max_instructions = 0;
            let right = dispatch_loop_table(&mut vm.state)
                .unwrap()
                .try_as_i64()
                .unwrap() as *mut u8;
            assert_eq!(vm.state.global_instruction_count - start, 608);
            assert_ne!(right, old);
            assert_ne!(right, left);
            check(vm, old, 49, 1.5);
            check(vm, left, 49, -0.0);
            check(vm, right, 49, 1.5);
            position
        };
        assert_eq!(stop(&mut fast, false), stop(&mut stepped, true));
    }
}

#[test]
fn a_seed_reference_cannot_become_a_loan_of_the_next_owner() {
    let mut ops = builds();
    ops.insert(
        0,
        I::LoadI {
            dst: SECOND,
            value: 1,
        },
    );
    ops.insert(
        1,
        I::Ref {
            dst: Reg(8),
            src: SECOND,
        },
    );
    ops.extend([I::ChkRef { ref_reg: Reg(8) }, I::Ret { value: Reg(0) }]);
    for mut vm in machines_with_registers(&ops, TypeId::INT, 9) {
        vm.state.config.jit_policy = JitPolicy::Disabled;
        vm.state.config.timeout_ms = 0;
        vm.state.config.cbgr_enabled = true;
        assert!(matches!(
            vm.execute_function(ID),
            Err(InterpreterError::CbgrPanic { failure, .. })
                if failure.kind == CbgrViolationKind::GenerationMismatch
                && failure.target == CbgrTarget::Register(2)
        ));
    }
}
