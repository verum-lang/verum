//! Public VBC dispatch, including a live destination across backing refusal.
use verum_common::layout::MAX_ALLOCATION_SIZE;
use verum_vbc::{
    FunctionId, Instruction as I, Reg, RegRange, TypeId, Value, VbcModule,
    bytecode::encode_instruction,
    interpreter::{Interpreter, InterpreterError, OBJECT_HEADER_SIZE, ObjectFlags},
    module::{FunctionDescriptor, ParamDescriptor},
};

fn entry(m: &mut VbcModule, name: &str, op: I) -> FunctionId {
    let name = m.intern_string(name);
    let start = m.bytecode.len() as u32;
    encode_instruction(&op, &mut m.bytecode);
    encode_instruction(&I::Ret { value: Reg(2) }, &mut m.bytecode);
    m.add_function(FunctionDescriptor {
        id: FunctionId(m.functions.len() as u32),
        name,
        params: (0..3).map(|_| ParamDescriptor::default()).collect(),
        register_count: 3,
        bytecode_offset: start,
        bytecode_length: m.bytecode.len() as u32 - start,
        ..Default::default()
    })
}

fn shape(vm: &Interpreter, value: Value, ty: TypeId, cap: usize) -> (u32, u64, u32) {
    let lookup = |v: Value| {
        vm.state
            .heap
            .get_object(v.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
            .unwrap()
    };
    let owner = lookup(value);
    let table = ty != TypeId::LIST;
    assert_eq!(owner.type_id(), ty);
    assert_eq!(
        owner.data_slice().len(),
        (3 + usize::from(table)) * size_of::<Value>()
    );
    let field = |i: usize| {
        Value::from_bits(u64::from_ne_bytes(
            owner.data_slice()[i * 8..i * 8 + 8].try_into().unwrap(),
        ))
    };
    assert_eq!(field(0).try_as_i64(), Some(0));
    assert_eq!(field(1).try_as_i64(), Some(cap as i64));
    if table {
        assert_eq!(field(3).try_as_i64(), Some(0));
    }
    let backing = lookup(field(2));
    assert_eq!(
        backing.type_id(),
        if table { TypeId::UNIT } else { TypeId::LIST }
    );
    assert_eq!(
        backing.header().flags.contains(ObjectFlags::HASH_BUCKETS),
        table
    );
    assert_eq!(
        backing.data_slice().len(),
        cap * (1 + usize::from(table)) * size_of::<Value>()
    );
    (owner.generation(), field(2).to_bits(), backing.generation())
}

#[test]
fn static_callm_keeps_the_old_owner_on_repeated_backing_refusal() {
    let mut m = VbcModule::new("constructor".into());
    let mut method = |name: &str, n| {
        let method_id = m.intern_string(name).0;
        entry(
            &mut m,
            &format!("invoke_{name}"),
            I::CallM {
                dst: Reg(2),
                receiver: Reg(0),
                method_id,
                args: RegRange::new(Reg(1), n),
            },
        )
    };
    let new = method("new", 0);
    let reserve = method("with_capacity", 1);
    let map_has = entry(
        &mut m,
        "map_has",
        I::MapContains {
            dst: Reg(2),
            map: Reg(0),
            key: Reg(1),
        },
    );
    let set_has = entry(
        &mut m,
        "set_has",
        I::SetContains {
            dst: Reg(2),
            set: Reg(0),
            elem: Reg(1),
        },
    );
    m.header.function_table_count = m.functions.len() as u32;
    let mut vm = Interpreter::try_new_validated(m.into()).unwrap();

    for (name, ty) in [
        ("List", TypeId::LIST),
        ("Map", TypeId::MAP),
        ("Set", TypeId::SET),
    ] {
        let token = Value::from_small_string(name).unwrap();
        let old = vm
            .call(new, &[token, Value::unit(), Value::unit()])
            .unwrap();
        let expected = shape(&vm, old, ty, 16);
        let stride = if ty == TypeId::LIST {
            size_of::<Value>()
        } else {
            size_of::<[Value; 2]>()
        };
        // One element beyond the single-allocation limit. Refused before reservation.
        let count = MAX_ALLOCATION_SIZE / stride + 1;
        let live = (vm.state.heap.object_count(), vm.state.heap.allocated());
        for _ in 0..3 {
            let before = vm.state.heap.stats().clone();
            let err = vm
                .call(reserve, &[token, Value::from_i64(count as i64), old])
                .unwrap_err();
            assert!(
                matches!(err, InterpreterError::OutOfMemory { requested, .. } if requested == count * stride)
            );
            assert_eq!(vm.state.get_reg(Reg(2)).to_bits(), old.to_bits());
            let heap = &vm.state.heap;
            assert_eq!((heap.object_count(), heap.allocated()), live);
            assert_eq!(heap.stats().total_allocs - before.total_allocs, 1);
            assert_eq!(heap.stats().total_frees - before.total_frees, 1);
            assert_eq!(shape(&vm, old, ty, 16), expected);
            // Discard only the failed entry frame after inspecting its destination.
            assert_eq!(vm.state.call_stack.depth(), 1);
            let frame = vm.state.call_stack.pop_frame().unwrap();
            vm.state.registers.pop_frame(frame.reg_base);
        }
        for n in [-1_i64, 3, 19] {
            let result = vm.call(reserve, &[token, Value::from_i64(n), old]).unwrap();
            let cap = if ty == TypeId::LIST && n > 0 {
                n
            } else {
                n.max(16)
            };
            shape(&vm, result, ty, cap as usize);
            assert_eq!(shape(&vm, old, ty, 16), expected);
            if ty != TypeId::LIST {
                let has = if ty == TypeId::MAP { map_has } else { set_has };
                let found = vm
                    .call(has, &[result, Value::unit(), Value::unit()])
                    .unwrap();
                assert_eq!(found.try_as_bool(), Some(false));
            }
        }
    }
}
