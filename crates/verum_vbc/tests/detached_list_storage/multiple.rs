//! A later constructor must not displace an unrelated earlier reservation.
//! Exercise both drop orders on the same VM, including repeated entries.
use super::*;
use verum_common::Maybe;
use verum_vbc::{Value, interpreter::OBJECT_HEADER_SIZE};

const BUILDERS: [(u16, u16); 3] = [(0, 8), (5, 16), (10, 4)];

fn three_lists(
    copied: Maybe<Reg>,
    reverse: bool,
    verified: bool,
    internal: Maybe<&str>,
) -> (Interpreter, FunctionId) {
    let mut m = (*fixture(Mode::Private, false).state.module).clone();
    let owner = m.functions[1].return_type.clone();
    let method_id = m.intern_string("push").0;
    let entry = FunctionId(m.functions.len() as u32);
    let mut f = FunctionDescriptor::new(m.intern_string("three_lists"));
    f.register_count = 17;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let mut ops = List::from(vec![I::LoadI {
        dst: Reg(15),
        value: 37,
    }]);
    for (base, capacity_hint) in BUILDERS {
        let binding = Reg(base + 1);
        let loan = Reg(base + 2);
        let argument = Reg(base + 3);
        ops.extend([
            I::NewList {
                dst: Reg(base),
                capacity_hint,
            },
            I::Mov {
                dst: binding,
                src: Reg(base),
            },
            I::LoadI {
                dst: argument,
                value: i64::from(base),
            },
            I::RefLocal {
                dst: loan,
                src: binding,
            },
            I::CallM {
                dst: Reg(base + 4),
                receiver: loan,
                method_id,
                args: RegRange::new(argument, 1),
            },
            I::LoadUnit { dst: loan },
        ]);
    }
    if let Some(src) = copied {
        ops.push(I::Mov { dst: Reg(16), src });
    }
    if let Some(method) = internal {
        // Both implementations use the push writer internally. Neither
        // has selected a unary transfer of its original argument.
        ops.push(I::LoadI {
            dst: Reg(14),
            value: 0,
        });
        ops.push(I::CallM {
            dst: Reg(12),
            receiver: Reg(11),
            method_id: m.intern_string(method).0,
            args: if method == "insert" {
                RegRange::new(Reg(14), 2)
            } else {
                RegRange::new(Reg(11), 1)
            },
        });
    }
    // The last builder reaches its own drop directly. Its glue must
    // preserve both independent reservations for the previous two.
    let order = if reverse { [11, 6, 1] } else { [11, 1, 6] };
    for slot in order {
        ops.push(I::DropTyped {
            src: Reg(slot),
            type_ref: owner.clone(),
        });
    }
    ops.push(I::Ret { value: Reg(15) });
    append(&mut m, f, &ops);
    m.header.function_table_count = m.functions.len() as u32;
    let mut vm = if verified {
        InterpreterImage::decode(&serialize_module(&m).unwrap())
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap()
    } else {
        Interpreter::try_new_validated(m.into()).unwrap()
    };
    vm.run_global_ctors().unwrap();
    (vm, entry)
}

#[test]
fn a_copy_revokes_only_its_own_previous_builder_on_every_entry() {
    for reverse in [false, true] {
        for copied in [None, Some(Reg(1)), Some(Reg(6)), Some(Reg(11))] {
            let [(mut ordinary, entry), (mut checked, checked_entry)] =
                [false, true].map(|verified| three_lists(copied, reverse, verified, None));
            assert_eq!(entry, checked_entry);
            let mut retired = 0;
            let mut extra_frees = 0;
            for &(root, cap) in &BUILDERS {
                if copied != Some(Reg(root + 1)) {
                    retired += OBJECT_HEADER_SIZE + usize::from(cap) * size_of::<Value>();
                    extra_frees += 1;
                }
            }
            for run in 0..3 {
                let [baseline, actual] = [&mut ordinary, &mut checked].map(|vm| {
                    let before = vm.state.heap.stats().clone();
                    let bytes = vm.state.heap.allocated();
                    let start = vm.state.global_instruction_count;
                    let result = vm.execute_function(entry).unwrap();
                    assert_eq!(result.try_as_i64(), Some(37));
                    let stats = vm.state.heap.stats();
                    assert_eq!(stats.total_allocs - before.total_allocs, 6);
                    (
                        vm.state.global_instruction_count - start,
                        stats.total_frees - before.total_frees,
                        vm.state.heap.allocated() - bytes,
                    )
                });
                let (steps, frees, bytes) = baseline;
                assert_eq!(frees, 3);
                assert_eq!(
                    actual,
                    (steps, frees + extra_frees, bytes - retired),
                    "reverse={reverse}, copied={copied:?}, run={run}"
                );
            }
        }
    }
}

#[test]
fn internal_stores_cannot_confirm_an_unrelated_method_obligation() {
    for method in ["insert", "extend"] {
        let (mut vm, entry) = three_lists(None, false, true, Some(method));
        for _ in 0..3 {
            let before = vm.state.heap.stats().clone();
            let bytes = vm.state.heap.allocated();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(37));
            let stats = vm.state.heap.stats();
            assert_eq!(stats.total_allocs - before.total_allocs, 6, "{method}");
            assert_eq!(stats.total_frees - before.total_frees, 3, "{method}");
            let retained: usize = BUILDERS
                .iter()
                .map(|&(_, cap)| OBJECT_HEADER_SIZE + usize::from(cap) * size_of::<Value>())
                .sum();
            assert_eq!(vm.state.heap.allocated() - bytes, retained, "{method}");
        }
    }
}
