//! Statically and dynamically dispatched raw transfers preserve the same live Heap cell.
#[cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;
#[cfg(feature = "codegen")]
#[allow(dead_code)]
#[path = "support/selected_stdlib.rs"]
mod selected_stdlib;
use verum_vbc::{
    FunctionId, Instruction as I, Reg, RegRange, VbcModule,
    bytecode::encode_instruction,
    interpreter::Interpreter,
    module::{FunctionDescriptor, ParamDescriptor},
};

fn function(module: &mut VbcModule, name: &str, arity: usize, body: &[I]) -> FunctionId {
    let name = module.intern_string(name);
    let offset = module.bytecode.len() as u32;
    for op in body {
        encode_instruction(op, &mut module.bytecode);
    }
    module.add_function(FunctionDescriptor {
        id: FunctionId(module.functions.len() as u32),
        name,
        params: (0..arity).map(|_| ParamDescriptor::default()).collect(),
        register_count: 3,
        bytecode_offset: offset,
        bytecode_length: module.bytecode.len() as u32 - offset,
        ..Default::default()
    })
}

fn method(module: &mut VbcModule, name: &str, arity: u8) -> FunctionId {
    let selector = module.intern_string(name);
    function(
        module,
        &format!("dispatch_{name}"),
        usize::from(arity) + 1,
        &[
            I::CallM {
                dst: Reg(2),
                receiver: Reg(0),
                method_id: selector.0,
                args: RegRange::new(Reg(1), arity),
            },
            I::Ret { value: Reg(2) },
        ],
    )
}

#[cfg(feature = "codegen")]
#[test]
fn erased_cell_keeps_its_allocating_type_and_rejects_an_unrelated_contract() {
    use verum_fast_parser::Parser;
    use verum_vbc::{Value, codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen}};
    let heap = selected_stdlib::nominal_declaration("base/memory.vr", "Heap", 0);
    let source = Parser::new(r#"
        module erased_cell;
        mount core.base.memory.Heap;
        mount core.base.protocols.Drop;
        type Report is protocol { type Item; fn amount(&self) -> Int; };
        type Other is protocol { fn other(&self) -> Int; };
        type affine Counted is { digit: Int };
        type Bundle<T> is { payload: T };
        static mut COUNT: Int = 0;
        implement Drop for Counted {
            fn drop(&mut self) { unsafe { COUNT = COUNT * 10 + self.digit; } }
        }
        implement<T> Report for Bundle<T> {
            type Item = T;
            fn amount(&self) -> Int { 7 }
        }
        fn make() -> Bundle<Counted> { Bundle { payload: Counted { digit: 7 } } }
        fn good(owner: Heap<dyn Report<Item = Counted>>) {}
        fn bad_member(owner: Heap<dyn Report<Item = Bool>>) {}
        fn bad_bound(owner: Heap<dyn Report<Item = Counted> + Other>) {}
        fn count() -> Int { unsafe { COUNT } }
    "#).parse_module().unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new(""));
    canonical_drop::initialize(&mut compiler);
    compiler.collect_unit_declarations(&[&heap, &source]).unwrap();
    compiler.resolve_pending_imports();
    compiler.compile_unit_items(&[&source], ItemFailurePolicy::Strict).unwrap();
    let mut module = compiler.finalize_module_from_state().unwrap();
    let id = |name| module.find_function_by_name(&format!("erased_cell.{name}")).unwrap();
    let (make, good, bad_member, bad_bound, count) =
        (id("make"), id("good"), id("bad_member"), id("bad_bound"), id("count"));
    let element = module.get_function(make).unwrap().semantic_return.clone().unwrap();
    let selector = module.intern_string("Heap.new");
    let allocate = function(&mut module, "allocate_witnessed_heap", 2, &[
        I::SetCallWitness { type_args: vec![element] },
        I::CallM { dst: Reg(2), receiver: Reg(0), method_id: selector.0, args: RegRange::new(Reg(1), 1) },
        I::Ret { value: Reg(2) },
    ]);
    module.header.function_table_count = module.functions.len() as u32;
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    for image in [module, verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap()] {
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let payload = vm.execute_function(make).unwrap();
        let cell = vm.call(allocate, &[Value::from_small_string("Heap").unwrap(), payload]).unwrap();
        for wrong in [bad_member, bad_bound] {
            let error = vm.call(wrong, &[cell]).unwrap_err();
            assert!(error.to_string().contains("Heap payload type differs"), "{error}");
            assert_eq!(vm.execute_function(count).unwrap().try_as_i64(), Some(0));
        }
        vm.call(good, &[cell]).unwrap();
        assert_eq!(vm.execute_function(count).unwrap().try_as_i64(), Some(7));
    }
}

#[test]
fn only_the_declared_heap_transfers_its_cell() {
    use verum_vbc::{
        Value,
        interpreter::{CbgrViolationKind, InterpreterError},
        types::{TypeId, TypeRef},
    };
    let mut module = VbcModule::new("raw-transfer".into());
    let allocate = method(&mut module, "Heap.new", 1);
    let into = method(&mut module, "core.base.memory.Heap.into_raw", 0);
    let from = method(&mut module, "core.base.memory.Heap.from_raw", 1);
    let consume = method(&mut module, "Heap.into_inner", 0);
    let destroy = function(
        &mut module,
        "drop_cell",
        1,
        &[I::DropRef { src: Reg(0) }, I::Ret { value: Reg(0) }],
    );
    let operations: verum_common::List<_> = [
        "core.base.memory.Heap.into_raw",
        "core.base.memory.Heap.from_raw",
        "foreign.Heap.from_raw",
    ]
    .iter()
    .enumerate()
    .flat_map(|(index, name)| {
        let target = function(
            &mut module,
            name,
            1,
            &[
                I::LoadI {
                    dst: Reg(1),
                    value: 41,
                },
                I::Ret { value: Reg(1) },
            ],
        );
        let args = RegRange::new(Reg(0), 1);
        let dst = Reg(1);
        let func_id = target.0;
        let calls = [
            I::Call { dst, func_id, args },
            I::CallG {
                dst,
                func_id,
                type_args: vec![TypeRef::Concrete(TypeId::I64)],
                args,
            },
        ];
        calls
            .into_iter()
            .enumerate()
            .map(|(kind, call)| {
                let wrapper = function(
                    &mut module,
                    &format!("call_{kind}_{name}"),
                    1,
                    &[call, I::Ret { value: dst }],
                );
                (wrapper, index < 2)
            })
            .collect::<verum_common::List<_>>()
    })
    .collect();
    module.header.function_table_count = module.functions.len() as u32;
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    for module in [
        module,
        verum_vbc::deserialize::deserialize_module(&wire).unwrap(),
    ] {
        verum_vbc::validate::validate_module(&module).unwrap();
        let mut vm = Interpreter::new(module.into());
        let owner = Value::from_small_string("Heap").unwrap();
        let cell = vm.call(allocate, &[owner, Value::from_i64(73)]).unwrap();
        let raw = vm.call(into, &[cell]).unwrap();
        assert_eq!(raw, cell);
        for &(function, canonical) in &operations {
            let result = vm.call(function, &[raw]).unwrap();
            assert_eq!(result, if canonical { raw } else { Value::from_i64(41) });
            assert_eq!(
                vm.call(function, &[Value::from_i64(23)])
                    .unwrap()
                    .try_as_i64(),
                Some(41)
            );
        }
        let restored = vm.call(from, &[owner, raw]).unwrap();
        assert_eq!(
            vm.call(consume, &[restored]).unwrap().try_as_i64(),
            Some(73)
        );
        let dead = vm.call(allocate, &[owner, Value::from_i64(73)]).unwrap();
        vm.call(destroy, &[dead]).unwrap();
        let error = vm.call(from, &[owner, dead]).unwrap_err();
        assert!(
            matches!(error, InterpreterError::CbgrPanic { failure, .. } if failure.kind == CbgrViolationKind::UseAfterFree)
        );
    }
}

#[test]
fn cell_borrows_read_and_write_the_same_value_and_expire_with_the_owner() {
    use verum_vbc::{Value, interpreter::InterpreterError};
    let mut module = VbcModule::new("cell-borrows".into());
    let allocate = method(&mut module, "Heap.new", 1);
    let borrow = method(&mut module, "core.base.memory.Heap.as_ref", 0);
    let borrow_mut = method(&mut module, "core.base.memory.Heap.as_mut", 0);
    let read = function(
        &mut module,
        "read",
        1,
        &[
            I::Deref {
                dst: Reg(1),
                ref_reg: Reg(0),
            },
            I::Ret { value: Reg(1) },
        ],
    );
    let write = function(
        &mut module,
        "write",
        2,
        &[
            I::DerefMut {
                ref_reg: Reg(0),
                value: Reg(1),
            },
            I::Ret { value: Reg(1) },
        ],
    );
    let destroy = function(
        &mut module,
        "drop_cell",
        1,
        &[I::DropRef { src: Reg(0) }, I::Ret { value: Reg(0) }],
    );
    module.header.function_table_count = module.functions.len() as u32;
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    for m in [
        module,
        verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap(),
    ] {
        let mut vm = Interpreter::try_new_validated(m.into()).unwrap();
        let cell = vm
            .call(
                allocate,
                &[
                    Value::from_small_string("Heap").unwrap(),
                    Value::from_i64(17),
                ],
            )
            .unwrap();
        let slot = vm.call(borrow_mut, &[cell]).unwrap();
        vm.call(write, &[slot, Value::from_i64(73)]).unwrap();
        let shared = vm.call(borrow, &[cell]).unwrap();
        assert_eq!(vm.call(read, &[shared]).unwrap().try_as_i64(), Some(73));
        assert!(matches!(
            vm.call(write, &[shared, Value::from_i64(0)]),
            Err(InterpreterError::CapabilityDenied { .. })
        ));
        vm.call(destroy, &[cell]).unwrap();
        assert!(vm.call(read, &[slot]).is_err());
    }
}

#[test]
fn only_the_declared_extractor_consumes_the_cell_before_forwarding() {
    use verum_vbc::{TypeId, TypeRef, Value};
    let mut module = VbcModule::new("take".into());
    let new = method(&mut module, "Heap.new", 1);
    let take = method(&mut module, "core.base.memory.Heap.into_inner", 0);
    let calls = [
        "core.base.memory.Heap.into_inner",
        "foreign.Heap.into_inner",
    ]
    .map(|name| {
        let target = function(
            &mut module,
            name,
            1,
            &[
                I::LoadI {
                    dst: Reg(1),
                    value: 41,
                },
                I::Ret { value: Reg(1) },
            ],
        );
        let dst = Reg(1);
        let args = RegRange::new(Reg(0), 1);
        let func_id = target.0;
        let mut index = 0;
        [
            I::Call { dst, func_id, args },
            I::CallG {
                dst,
                func_id,
                args,
                type_args: [TypeRef::Concrete(TypeId::INT)].into(),
            },
        ]
        .map(|call| {
            index += 1;
            function(
                &mut module,
                &format!("invoke_{}_{index}", target.0),
                1,
                &[call, I::Ret { value: dst }],
            )
        })
    });
    module.header.function_table_count = module.functions.len() as u32;
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    let token = Value::from_small_string("Heap").unwrap();
    for _ in 0..2 {
        for i in 0..2 {
            let cell = vm.call(new, &[token, Value::from_i64(73)]).unwrap();
            assert_eq!(
                vm.call(calls[1][i], &[cell]).unwrap().try_as_i64(),
                Some(41)
            );
            assert_eq!(
                vm.call(calls[0][i], &[cell]).unwrap().try_as_i64(),
                Some(73)
            );
            let second = vm.call(new, &[token, Value::from_i64(37)]).unwrap();
            assert_eq!(vm.call(take, &[second]).unwrap().try_as_i64(), Some(37));
        }
    }
}
