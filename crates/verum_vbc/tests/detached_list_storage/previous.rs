//! A second independent builder may suspend the first list's storage proof.
//! Only its own completed destructor can release the first backing.
use super::*;
use verum_vbc::{
    Value,
    interpreter::{InterpreterError, OBJECT_HEADER_SIZE},
};

#[derive(Clone, Copy, Debug)]
enum Case {
    Private,
    Copy,
    Address,
    NoDrop,
    Fault,
}

fn pair(case: Case, verified: bool) -> (Interpreter, FunctionId) {
    // Reuse the real List declaration, push selector and two-stage drop glue.
    let mut m = (*fixture(Mode::Private, false).state.module).clone();
    let owner = m.functions[1].return_type.clone();
    let method_id = m.intern_string("push").0;
    let entry = FunctionId(m.functions.len() as u32);
    let mut f = FunctionDescriptor::new(m.intern_string("two_builders"));
    f.register_count = 14;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    // Neither constructor is the initial instruction of a returning builder.
    let mut ops = List::from(vec![I::LoadI {
        dst: Reg(10),
        value: if matches!(case, Case::Fault) { 1 } else { 0 },
    }]);
    for (base, capacity_hint, value) in [(0, 8, 42), (5, 4, 19)] {
        let root = Reg(base);
        let binding = Reg(base + 1);
        let loan = Reg(base + 2);
        let element = Reg(base + 3);
        ops.extend([
            I::NewList {
                dst: root,
                capacity_hint,
            },
            I::Mov {
                src: root,
                dst: binding,
            },
            I::LoadI {
                dst: element,
                value,
            },
            I::RefLocal {
                dst: loan,
                src: binding,
            },
            I::CallM {
                dst: Reg(base + 4),
                receiver: loan,
                method_id,
                args: RegRange::new(element, 1),
            },
            I::LoadUnit { dst: loan },
        ]);
    }
    match case {
        Case::Copy => ops.push(I::Mov {
            dst: Reg(13),
            src: Reg(1),
        }),
        Case::Address => ops.push(I::Ref {
            dst: Reg(13),
            src: Reg(1),
        }),
        _ => {}
    }
    ops.extend([
        I::Len {
            dst: Reg(11),
            arr: Reg(1),
            type_hint: 1,
        },
        I::GetE {
            dst: Reg(12),
            arr: Reg(1),
            idx: Reg(10),
        },
        I::DropTyped {
            src: Reg(6),
            type_ref: owner.clone(),
        },
    ]);
    if !matches!(case, Case::NoDrop) {
        ops.push(I::DropTyped {
            src: Reg(1),
            type_ref: owner,
        });
    }
    ops.push(I::Ret { value: Reg(12) });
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
fn only_the_completed_private_first_owner_retires_its_own_backing() {
    for case in [
        Case::Private,
        Case::Copy,
        Case::Address,
        Case::NoDrop,
        Case::Fault,
    ] {
        let [ordinary, checked] = [false, true].map(|verified| {
            let (mut vm, entry) = pair(case, verified);
            let before = vm.state.heap.stats().clone();
            let bytes = vm.state.heap.allocated();
            let start = vm.state.global_instruction_count;
            let result = vm.execute_function(entry);
            if matches!(case, Case::Fault) {
                assert!(
                    matches!(
                        result,
                        Err(InterpreterError::IndexOutOfBounds {
                            index: 1,
                            length: 1
                        })
                    ),
                    "{result:?}"
                );
            } else {
                assert_eq!(result.unwrap().try_as_i64(), Some(42), "{case:?}");
            }
            let stats = vm.state.heap.stats();
            assert_eq!(stats.total_allocs - before.total_allocs, 4, "{case:?}");
            (
                vm.state.global_instruction_count - start,
                stats.total_frees - before.total_frees,
                vm.state.heap.allocated() - bytes,
            )
        });
        let (steps, frees, bytes) = ordinary;
        let owners = match case {
            Case::Fault => 0,
            Case::NoDrop => 1,
            _ => 2,
        };
        assert_eq!(frees, owners, "{case:?}");
        // The second builder has no alias. Its drop precedes the first
        // owner's drop, and only the fault exits before either drop.
        // Different capacities distinguish the two retirement decisions.
        let first = matches!(case, Case::Private);
        let second = !matches!(case, Case::Fault);
        let backing = |cap: usize| OBJECT_HEADER_SIZE + cap * size_of::<Value>();
        let retired = usize::from(first) * backing(8) + usize::from(second) * backing(4);
        assert_eq!(
            checked,
            (steps, frees + u64::from(first) + u64::from(second), bytes - retired),
            "{case:?}"
        );
    }
}
