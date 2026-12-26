//! Task yields must retain the selected frames, context, and register-backed loans.
use std::sync::Arc;
use verum_vbc::{
    FunctionId, Instruction as I, Reg, RegRange, VbcModule,
    bytecode::encode_instruction,
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    module::{FunctionDescriptor, ParamDescriptor},
    serialize::serialize_module,
    types::{CbgrTier, Mutability, TypeId, TypeRef},
};

fn int() -> TypeRef {
    TypeRef::Concrete(TypeId::INT)
}
fn borrowed_int() -> TypeRef {
    TypeRef::Reference {
        inner: Box::new(int()),
        mutability: Mutability::Immutable,
        tier: CbgrTier::Tier0,
    }
}
fn add(
    module: &mut VbcModule,
    name: &str,
    params: &[TypeRef],
    registers: u16,
    code: &[I],
) -> FunctionId {
    let mut function = FunctionDescriptor::new(module.intern_string(name));
    function.id = FunctionId(module.functions.len() as u32);
    function.return_type = int();
    function.register_count = registers;
    function.bytecode_offset = module.bytecode.len() as u32;
    for (index, ty) in params.iter().enumerate() {
        function.params.push(ParamDescriptor {
            name: module.intern_string(&format!("p{index}")),
            type_ref: ty.clone(),
            ..Default::default()
        });
    }
    for instruction in code {
        encode_instruction(instruction, &mut module.bytecode);
    }
    function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
    module.add_function(function)
}
fn check_both(module: VbcModule, entry: FunctionId, expected: i64) {
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for program in [module, wire] {
        let mut vm = Interpreter::new(Arc::new(program));
        assert_eq!(vm.execute_function(entry).unwrap().as_i64(), expected);
        assert!(vm.state.call_stack.is_empty());
        assert_eq!(vm.state.registers.top(), 0);
    }
}

#[test]
fn a_yield_with_a_live_ancestor_loan_resumes_at_the_next_nested_instruction() {
    let mut module = VbcModule::new("cooperative-borrow".into());
    let observed = module
        .intern_string("the parent must run between the two child writes")
        .0;
    let inner = add(
        &mut module,
        "read_after_yield",
        &[borrowed_int()],
        98,
        &[
            I::LoadI {
                dst: Reg(2),
                value: 3,
            },
            I::LoadI {
                dst: Reg(87),
                value: 11,
            },
            I::TlsSet {
                slot: Reg(2),
                val: Reg(87),
            },
            I::AsyncYield,
            I::LoadI {
                dst: Reg(87),
                value: 19,
            },
            I::TlsSet {
                slot: Reg(2),
                val: Reg(87),
            },
            I::Deref {
                dst: Reg(86),
                ref_reg: Reg(0),
            },
            I::Ret { value: Reg(86) },
        ],
    );
    let child = add(
        &mut module,
        "child",
        &[borrowed_int()],
        92,
        &[
            I::Call {
                dst: Reg(70),
                func_id: inner.0,
                args: RegRange::new(Reg(0), 1),
            },
            I::Ret { value: Reg(70) },
        ],
    );
    let parent = add(
        &mut module,
        "parent",
        &[],
        108,
        &[
            I::LoadI {
                dst: Reg(87),
                value: 73,
            },
            I::Ref {
                dst: Reg(0),
                src: Reg(87),
            },
            I::Spawn {
                dst: Reg(93),
                lexical_types: Vec::new(),
                func_id: child.0,
                args: RegRange::new(Reg(0), 1),
            },
            I::AsyncYield,
            I::LoadI {
                dst: Reg(2),
                value: 3,
            },
            I::TlsGet {
                dst: Reg(3),
                slot: Reg(2),
            },
            I::LoadI {
                dst: Reg(4),
                value: 11,
            },
            I::CmpI {
                op: verum_vbc::instruction::CompareOp::Eq,
                dst: Reg(5),
                a: Reg(3),
                b: Reg(4),
            },
            I::Assert {
                cond: Reg(5),
                message_id: observed,
            },
            I::Await {
                dst: Reg(73),
                task: Reg(93),
            },
            I::Ret { value: Reg(73) },
        ],
    );
    check_both(module, parent, 73);
}

#[test]
fn nested_task_awaits_use_a_work_queue_on_an_ordinary_thread_stack() {
    let mut module = VbcModule::new("deep-task-chain".into());
    let mut entry = add(
        &mut module,
        "leaf",
        &[],
        1,
        &[
            I::AsyncYield,
            I::LoadI {
                dst: Reg(0),
                value: 73,
            },
            I::Ret { value: Reg(0) },
        ],
    );
    for level in 0..512 {
        entry = add(
            &mut module,
            &format!("branch{level}"),
            &[],
            2,
            &[
                I::Spawn {
                    dst: Reg(0),
                    lexical_types: Vec::new(),
                    func_id: entry.0,
                    args: RegRange::new(Reg(0), 0),
                },
                I::Await {
                    dst: Reg(1),
                    task: Reg(0),
                },
                I::Ret { value: Reg(1) },
            ],
        );
    }
    check_both(module, entry, 73);
}

#[test]
fn deferred_closure_arity_is_checked_before_the_child_enters() {
    use verum_common::runtime_diagnostics::AsyncTaskStatus;
    use verum_vbc::Value;

    for required in [0, 1] {
        let mut module = VbcModule::new("deferred-arity".into());
        let driver = add(
            &mut module,
            "driver",
            &[],
            1,
            &[
                I::AsyncYield,
                I::LoadI {
                    dst: Reg(0),
                    value: 11,
                },
                I::Ret { value: Reg(0) },
            ],
        );
        let entry = add(
            &mut module,
            "entry",
            &[int()][..required],
            1,
            &[
                I::LoadI {
                    dst: Reg(0),
                    value: 73,
                },
                I::Ret { value: Reg(0) },
            ],
        );
        module.header.function_table_count = module.functions.len() as u32;
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.state.tasks.enable_diagnostics(4).unwrap();
        let id = vm
            .state
            .tasks
            .spawn_closure_deferred(Value::from_function(entry));
        // A detached failure belongs to the child. Yield returns to the parent.
        assert_eq!(vm.execute_function(driver).unwrap().as_i64(), 11);
        let report = vm.state.tasks.diagnostics_report().unwrap();
        assert!(report.validate());
        let row = &report.rows[0];
        assert_eq!(row.task_id, id.0);
        if required == 0 {
            assert!(row.entered);
            assert_eq!(vm.state.tasks.get(id).unwrap().result.unwrap().as_i64(), 73);
        } else {
            assert_eq!(row.status, AsyncTaskStatus::Failed);
            assert!(!row.entered);
            assert!(
                row.error
                    .as_deref()
                    .unwrap()
                    .contains("CallClosure argument count mismatch")
            );
        }
    }
}
