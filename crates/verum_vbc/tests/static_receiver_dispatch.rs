//! Exercise static receivers through real, validated CallM bytecode.
use verum_vbc::{
    FunctionId, Instruction as I, Reg, RegRange, Value, VbcModule,
    bytecode::encode_instruction,
    interpreter::Interpreter,
    module::{FunctionDescriptor, ParamDescriptor},
};

fn entry(m: &mut VbcModule, name: &str, arity: usize, ops: &[I]) -> FunctionId {
    let name = m.intern_string(name);
    let start = m.bytecode.len() as u32;
    for op in ops {
        encode_instruction(op, &mut m.bytecode);
    }
    encode_instruction(&I::Ret { value: Reg(2) }, &mut m.bytecode);
    m.add_function(FunctionDescriptor {
        id: FunctionId(m.functions.len() as u32),
        name,
        params: (0..arity).map(|_| ParamDescriptor::default()).collect(),
        register_count: 3,
        bytecode_offset: start,
        bytecode_length: m.bytecode.len() as u32 - start,
        ..Default::default()
    })
}

fn fixture<const N: usize>(
    methods: [(&str, u8); N],
    declared: &[(&str, usize, i64)],
) -> (Interpreter, [FunctionId; N]) {
    let mut m = VbcModule::new("static_calls".into());
    let ids = methods.map(|(selector, count)| {
        let method_id = m.intern_string(selector).0;
        // Wrapper names must never match a suffix during ordinary dispatch.
        let name = format!("invoke_{}", m.functions.len());
        entry(
            &mut m,
            &name,
            1 + usize::from(count),
            &[I::CallM {
                dst: Reg(2),
                receiver: Reg(0),
                method_id,
                args: RegRange::new(Reg(1), count),
            }],
        )
    });
    for &(name, arity, value) in declared {
        entry(&mut m, name, arity, &[I::LoadI { dst: Reg(2), value }]);
    }
    m.header.function_table_count = m.functions.len() as u32;
    (Interpreter::try_new_validated(m.into()).unwrap(), ids)
}

fn heap_text(vm: &mut Interpreter, name: &str) -> Value {
    let object = vm.state.heap.alloc_text(name.as_bytes()).unwrap();
    Value::from_ptr(object.as_ptr())
}

#[test]
fn numeric_selector_rechecks_representation_and_precision_at_the_same_pc() {
    let (mut vm, [zero, one, epsilon]) = fixture(
        [("zero", 0), ("one", 0), ("epsilon", 0)],
        &[("Meter.zero", 0, 73)],
    );
    for (name, e) in [
        ("Float64", f64::EPSILON),
        ("f32", f64::from(f32::EPSILON)),
        ("Float32", f64::from(f32::EPSILON)),
        ("Float", f64::EPSILON),
    ] {
        let token = vm.alloc_string(name).unwrap();
        assert_eq!(token.is_small_string(), name.len() <= 6);
        let count = vm.state.heap.stats().total_allocs;
        for (method, expected) in [(zero, 0.), (one, 1.), (epsilon, e)] {
            assert_eq!(
                vm.call(method, &[token]).unwrap().try_as_f64(),
                Some(expected)
            );
        }
        assert_eq!(vm.state.heap.stats().total_allocs, count);
    }
    for token in [vm.alloc_string("Int").unwrap(), heap_text(&mut vm, "Int64")] {
        for (method, expected) in [(zero, 0), (one, 1), (epsilon, 0)] {
            assert_eq!(
                vm.call(method, &[token]).unwrap().try_as_i64(),
                Some(expected)
            );
        }
    }
    let meter = vm.alloc_string("Meter").unwrap();
    assert_eq!(vm.call(zero, &[meter]).unwrap().try_as_i64(), Some(73));
}

#[test]
fn heap_new_distinguishes_type_tokens_from_qualified_payloads() {
    let (mut vm, [bare, qualified, dynamic, consume]) = fixture(
        [
            ("new", 1),
            ("Heap.new", 1),
            ("dyn:Heap.new", 0),
            ("Heap.into_inner", 0),
        ],
        &[],
    );
    let short = vm.alloc_string("Heap").unwrap();
    let heap = heap_text(&mut vm, "Heap");
    let payload = Value::from_i64(73);
    for (method, token) in [(bare, short), (bare, heap), (qualified, heap)] {
        let cell = vm.call(method, &[token, payload]).unwrap();
        assert!(cell.is_regular_ptr());
        assert_eq!(vm.call(consume, &[cell]).unwrap().bits(), payload.bits());
    }
    for item in [payload, vm.alloc_string("other").unwrap()] {
        let cell = vm.call(dynamic, &[item]).unwrap();
        assert!(cell.is_regular_ptr());
        assert_eq!(vm.call(consume, &[cell]).unwrap().bits(), item.bits());
    }
}

#[test]
fn text_from_preserves_text_identity_and_routes_nontext_to_the_declared_body() {
    let (mut vm, [from, qualified]) = fixture(
        [("from", 1), ("core.text.Text.from", 1)],
        &[("Text.from", 1, 43)],
    );
    let short = vm.alloc_string("Text").unwrap();
    let heap = heap_text(&mut vm, "Text");
    let items = [
        vm.alloc_string("abc").unwrap(),
        vm.alloc_string("a\0λ-long").unwrap(),
    ];
    for method in [from, qualified] {
        for token in [short, heap] {
            for item in items {
                let value = vm.call(method, &[token, item]).unwrap();
                assert_eq!(value.bits(), item.bits());
            }
        }
    }
    let declared = vm.call(from, &[short, Value::from_i64(17)]).unwrap();
    assert_eq!(declared.try_as_i64(), Some(43));
}

#[test]
fn epoch_selectors_require_an_exact_name_before_any_side_effect() {
    let (mut vm, [current, max, advance, raw]) = fixture(
        [
            ("current", 0),
            ("Epoch.max_value", 0),
            ("advance", 0),
            ("current_epoch", 0),
        ],
        &[],
    );
    let short = vm.alloc_string("Epoch").unwrap();
    let heap = heap_text(&mut vm, "Epoch");
    let start = vm.state.heap.epoch() as i64;
    assert_eq!(
        vm.call(current, &[short]).unwrap().try_as_i64(),
        Some(start)
    );
    assert!(vm.call(advance, &[heap]).unwrap().is_unit());
    assert_eq!(
        vm.call(current, &[heap]).unwrap().try_as_i64(),
        Some(start + 1)
    );
    assert_eq!(
        vm.call(raw, &[Value::from_i64(19)]).unwrap().try_as_i64(),
        Some(start + 1)
    );
    assert_eq!(
        vm.call(max, &[short]).unwrap().try_as_i64(),
        Some(i64::from(u32::MAX))
    );
    let wrong = vm.alloc_string("Epoch\0other").unwrap();
    assert!(vm.call(advance, &[wrong]).is_err());
    assert_eq!(vm.state.heap.epoch() as i64, start + 1);
}

#[test]
fn qualified_heap_new_distinguishes_a_text_argument_from_a_type_name() {
    use verum_vbc::{TypeId, TypeRef, interpreter::InterpreterError};

    let mut m = VbcModule::new("heap_receivers".into());
    let [dynamic, qualified, consume] =
        ["dyn:Heap.new", "Heap.new", "Heap.into_inner"].map(|name| {
            let method_id = m.intern_string(name).0;
            let ops = [
                I::SetCallWitness {
                    type_args: [TypeRef::Concrete(TypeId::TEXT)].into(),
                },
                I::CallM {
                    dst: Reg(2),
                    receiver: Reg(0),
                    method_id,
                    args: RegRange::new(Reg(1), 0),
                },
            ];
            let first = usize::from(name == "Heap.into_inner");
            entry(&mut m, &format!("invoke_{method_id}"), 1, &ops[first..])
        });
    m.header.function_table_count = m.functions.len() as u32;
    let mut vm = Interpreter::try_new_validated(m.into()).unwrap();
    for selector in [dynamic, qualified] {
        let short = vm.alloc_string("Heap").unwrap();
        let heap = heap_text(&mut vm, "Heap");
        for item in [short, heap, vm.alloc_string("other").unwrap()] {
            let cell = vm.call(selector, &[item]).unwrap();
            assert!(cell.is_regular_ptr());
            let out = vm.call(consume, &[cell]).unwrap();
            assert_eq!(out.bits(), item.bits());
        }
    }

    // A managed receiver still needs a witness. Its bytes cannot turn
    // the request into a successful allocation containing Unit.
    for name in ["dyn:Heap.new", "Heap.new"] {
        let (mut vm, [allocate, take]) = fixture([(name, 0), ("Heap.into_inner", 0)], &[]);
        let short = vm.alloc_string("Heap").unwrap();
        let cell = vm.call(allocate, &[short]).unwrap();
        assert_eq!(vm.call(take, &[cell]).unwrap().bits(), short.bits());
        let managed = heap_text(&mut vm, "Heap");
        assert!(matches!(
            vm.call(allocate, &[managed]),
            Err(InterpreterError::InvalidOperand { .. })
        ));
    }
}
