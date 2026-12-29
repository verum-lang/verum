//! A transfer must use the same carriers and grants as the raw byte leaves.
use verum_vbc::{
    Value, VbcModule,
    bytecode::encode_instruction,
    deserialize::deserialize_module_validated,
    instruction::{CbgrSubOpcode as C, Instruction as I, Reg, SystemSubOpcode as Op},
    interpreter::{Interpreter, InterpreterError, InterpreterResult},
    module::{FunctionDescriptor, FunctionId},
    serialize::serialize_module,
    value::{Capabilities, FatRef},
};

fn wire(image: &VbcModule) -> VbcModule {
    deserialize_module_validated(&serialize_module(image).unwrap()).unwrap()
}

fn function(module: &mut VbcModule, name: &str, first: I, result: Reg) {
    let mut function = FunctionDescriptor::new(module.strings.intern(name));
    function.id = FunctionId(module.functions.len() as u32);
    function.register_count = 4;
    function.bytecode_offset = module.bytecode.len() as u32;
    for instruction in [first, I::Ret { value: result }] {
        encode_instruction(&instruction, &mut module.bytecode);
    }
    function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
    module.functions.push(function);
}

fn fixture() -> Interpreter {
    let mut module = VbcModule::new("spans".into());
    for (name, op) in [
        ("copy", Op::CMemcpy),
        ("move", Op::CMemmove),
        ("fill", Op::CMemset),
    ] {
        function(
            &mut module,
            name,
            I::FfiExtended {
                sub_op: op as u8,
                operands: [0u8, 1, 2].as_slice().into(),
            },
            Reg(0),
        );
    }
    for (name, op, operands, result) in [
        ("project", C::RefField, &[3u8, 0, 1][..], Reg(3)),
        ("allocate", C::AllocateUser, &[3, 0, 1], Reg(3)),
        ("retire", C::Invalidate, &[0], Reg(0)),
        ("free", C::DeallocUser, &[3, 0], Reg(0)),
    ] {
        function(
            &mut module,
            name,
            I::CbgrExtended {
                sub_op: op as u8,
                operands: operands.into(),
            },
            result,
        );
    }
    Interpreter::try_new_validated(wire(&module).into()).unwrap()
}

fn run(vm: &mut Interpreter, name: &str, args: [Value; 3]) -> InterpreterResult<Value> {
    let entry = vm.state.module.find_function_by_name(name).unwrap();
    vm.execute_function_with_args(entry, &args)
}

#[test]
fn checked_and_external_spans_agree_for_both_address_tags_and_move_directions() {
    let n = Value::from_i64;
    for tracked in [true, false] {
        let mut vm = fixture();
        let mut data = [1u8, 2, 3, 4, 5, 6, 7, 8, 9];
        let base = data.as_mut_ptr();
        let p = |i| Value::from_ptr(base.wrapping_add(i));
        let a = |i| n(base.wrapping_add(i) as i64);
        if tracked {
            vm.state.cbgr_bridge_extents.insert(base.addr(), data.len());
        }
        for op in ["copy", "move", "fill"] {
            assert_eq!(run(&mut vm, op, [n(0), n(0), n(0)]).unwrap(), n(0));
        }
        assert_eq!(run(&mut vm, "copy", [a(6), p(1), n(3)]).unwrap(), a(6));
        assert_eq!(data, [1, 2, 3, 4, 5, 6, 2, 3, 4]);
        assert_eq!(run(&mut vm, "move", [p(3), a(1), n(5)]).unwrap(), p(3));
        assert_eq!(data, [1, 2, 3, 2, 3, 4, 5, 6, 4]);
        run(&mut vm, "move", [a(1), p(3), n(5)]).unwrap();
        assert_eq!(data, [1, 2, 3, 4, 5, 6, 5, 6, 4]);
        run(&mut vm, "move", [a(1), a(1), n(5)]).unwrap();
        run(&mut vm, "fill", [p(1), n(-257), n(2)]).unwrap();
        assert_eq!(data, [1, 255, 255, 4, 5, 6, 5, 6, 4]);
        vm.state.cbgr_bridge_extents.remove(&base.addr());
    }
}

#[test]
fn invalid_lengths_bounds_addresses_and_overlaps_do_not_change_the_buffer() {
    let initial = [1u8, 2, 3, 4, 5, 6, 7, 8, 9];
    let mut data = initial;
    let base = data.as_mut_ptr();
    let n = Value::from_i64;
    let a = |i| n(base.wrapping_add(i) as i64);
    let too_large = n(verum_common::layout::MAX_ALLOCATION_SIZE as i64 + 1);
    for (op, args) in [
        ("copy", [a(0), a(1), n(3)]),
        ("copy", [a(2), a(1), n(3)]),
        ("copy", [a(0), a(5), n(3)]),
        ("move", [a(5), a(1), n(3)]),
        ("fill", [a(7), n(71), n(1)]),
        ("fill", [a(0), Value::from_bool(true), n(1)]),
        ("fill", [a(0), n(71), too_large]),
        ("move", [a(1), a(0), n(-1)]),
        ("copy", [a(1), n(0), n(1)]),
        ("fill", [n(-1), n(71), n(1)]),
        ("fill", [n(i64::MAX), n(71), n(2)]),
        ("fill", [n(7), n(71), n(1)]),
    ] {
        let mut vm = fixture();
        // Two canaries beyond the declared payload make short spans observable.
        vm.state.cbgr_bridge_extents.insert(base.addr(), 7);
        run(&mut vm, op, args).unwrap_err();
        vm.state.cbgr_bridge_extents.remove(&base.addr());
        assert_eq!(data, initial, "{op} {args:?}");
    }
}

#[test]
fn repeated_interior_access_rechecks_current_owner_rights() {
    use std::sync::atomic::{AtomicU16, Ordering};
    use verum_common::layout::{ALLOCATION_HEADER_CAPABILITIES_OFFSET, ALLOCATION_HEADER_SIZE};

    let mut vm = fixture();
    let n = Value::from_i64;
    let allocation = run(&mut vm, "allocate", [n(8), n(8), n(0)]).unwrap();
    let base = allocation.try_as_i64().unwrap();
    assert!(base > 0);
    let header = base as usize - ALLOCATION_HEADER_SIZE as usize;
    assert!(vm.state.cbgr_allocations.contains(&header));
    let interior = n(base + 3);
    for _ in 0..2 {
        run(&mut vm, "fill", [interior, n(71), n(5)]).unwrap();
    }

    // SAFETY: AllocateUser issued this live, aligned header. Only the fixture
    // changes these rights, with no guest call or release during each swap.
    let set_rights = |bits| unsafe {
        let ptr = (header + ALLOCATION_HEADER_CAPABILITIES_OFFSET as usize) as *const AtomicU16;
        (*ptr).swap(bits, Ordering::SeqCst)
    };
    let original = set_rights(Capabilities::READ_ONLY.0);
    let write = run(&mut vm, "fill", [interior, n(99), n(5)]);
    let mut before = [0u8; 5];
    let dest = Value::from_ptr(before.as_mut_ptr());
    let read = run(&mut vm, "copy", [dest, interior, n(5)]);
    set_rights(original);
    assert!(matches!(
        write,
        Err(InterpreterError::CapabilityDenied { .. })
    ));
    read.unwrap();
    assert_eq!(before, [71; 5]);
    run(&mut vm, "fill", [interior, n(99), n(5)]).unwrap();
    run(&mut vm, "free", [allocation, n(0), n(0)]).unwrap();
}

#[test]
fn inserting_a_predecessor_can_turn_a_cached_hit_into_a_one_past_miss() {
    let mut vm = fixture();
    let n = Value::from_i64;
    let mut memory = [0u8; 16];
    let base = memory.as_mut_ptr() as usize;
    let mark = n((base + 6) as i64);
    vm.state.cbgr_bridge_extents.insert(base, memory.len());
    run(&mut vm, "fill", [mark, n(41), n(4)]).unwrap();

    // The closer entry shadows the first, even where its payload ends.
    vm.state.cbgr_bridge_extents.insert(base + 2, 4);
    for _ in 0..2 {
        assert!(matches!(
            run(&mut vm, "fill", [mark, n(97), n(4)]),
            Err(InterpreterError::InvalidOperand { message }) if message.contains("one past")
        ));
    }
    assert_eq!(&memory[6..10], &[41; 4]);
    vm.state.cbgr_bridge_extents.remove(&(base + 2));
    run(&mut vm, "fill", [mark, n(97), n(4)]).unwrap();
    assert_eq!(&memory[6..10], &[97; 4]);
    vm.state.cbgr_bridge_extents.remove(&base);
}

#[test]
fn interior_addresses_lose_access_when_the_bridge_is_retired() {
    let mut vm = fixture();
    let n = Value::from_i64;
    let allocation = run(&mut vm, "allocate", [n(8), n(8), n(0)]).unwrap();
    let base = allocation.try_as_i64().unwrap();
    assert_ne!(base, 0);
    let interior = n(base + 3);
    run(&mut vm, "fill", [interior, n(71), n(5)]).unwrap();
    run(&mut vm, "retire", [allocation, n(0), n(0)]).unwrap();
    let mut target = [0u8; 5];
    let dest = Value::from_ptr(target.as_mut_ptr());
    for (op, args) in [
        ("copy", [dest, interior, n(5)]),
        ("move", [interior, dest, n(5)]),
        ("fill", [interior, n(1), n(5)]),
    ] {
        assert!(matches!(
            run(&mut vm, op, args),
            Err(InterpreterError::CbgrViolation { .. })
        ));
    }
    assert_eq!(target, [0; 5]);
    run(&mut vm, "free", [allocation, n(0), n(0)]).unwrap();
    assert!(!vm.state.cbgr_bridge_extents.contains_key(&(base as usize)));
}

#[test]
fn slices_check_stride_length_and_rights_before_use() {
    let mut data = [1u8, 2, 3, 4];
    let base = data.as_mut_ptr();
    let n = Value::from_i64;
    let view = |caps, stride| {
        let mut slice = FatRef::slice(base, 0, 0, caps, 2);
        slice.reserved = stride;
        Value::from_fat_ref(slice)
    };
    let read = view(Capabilities::READ_ONLY, 1);
    let write = view(Capabilities::new(Capabilities::WRITE), 1);
    let ptr = Value::from_ptr(base.wrapping_add(2));
    for args in [[read, ptr, n(1)], [ptr, write, n(1)]] {
        assert!(matches!(
            run(&mut fixture(), "copy", args),
            Err(InterpreterError::CapabilityDenied { .. })
        ));
    }
    run(&mut fixture(), "fill", [write, n(73), n(3)]).unwrap_err();
    run(
        &mut fixture(),
        "fill",
        [view(Capabilities::MUT_EXCLUSIVE, 2), n(73), n(1)],
    )
    .unwrap_err();
    assert_eq!(data, [1, 2, 3, 4]);
    run(&mut fixture(), "copy", [write, ptr, n(2)]).unwrap();
    assert_eq!(data, [3, 4, 3, 4]);
}

#[test]
fn logical_bytes_use_tagged_slots_and_expire_with_their_owner() {
    let n = Value::from_i64;
    let mut vm = fixture();
    let owner = vm.state.heap.alloc(verum_vbc::TypeId(40_001), 24).unwrap();
    let slots = owner.data_ptr().cast::<[Value; 3]>();
    // SAFETY: owner retains the three complete, aligned slots through the read below.
    unsafe {
        slots.write([n(101), n(0x1234), n(103)]);
    }
    let field = run(
        &mut vm,
        "project",
        [Value::from_ptr(owner.as_ptr()), n(0), n(0)],
    )
    .unwrap();
    let mut byte = 0u8;
    let out = Value::from_ptr(std::ptr::from_mut(&mut byte));
    run(&mut vm, "copy", [out, field, n(1)]).unwrap();
    assert_eq!(byte, 0x34);
    run(&mut vm, "fill", [field, n(0x178), n(1)]).unwrap();
    run(&mut vm, "fill", [field, n(42), n(2)]).unwrap_err();
    // SAFETY: the live owner still contains these initialized slots.
    assert_eq!(unsafe { slots.read() }, [n(101), n(0x78), n(103)]);
    // SAFETY: only the checked projection ticket is used after retirement.
    unsafe {
        vm.state.heap.free(owner);
    }
    assert!(matches!(
        run(&mut vm, "copy", [out, field, n(1)]),
        Err(InterpreterError::CbgrViolation { .. })
    ));
    assert_eq!(byte, 0x34);
}

#[cfg(feature = "codegen")]
#[test]
fn source_and_wire_dispatch_by_identity_and_keep_real_bodies() {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::VbcCodegen;
    let input = r#"module spans;
        @intrinsic("memset") fn paint(a:Int,b:Int,n:Int)->Int;
        @intrinsic("memset") fn body(a:Int,b:Int,n:Int)->Int { 73 }
        fn invoke(f:fn(Int,Int,Int)->Int,a:Int,b:Int,n:Int)->Int { f(a,b,n) }
        fn direct(a:Int,b:Int,n:Int)->Int { paint(a,b,n) }
        fn indirect(a:Int,b:Int,n:Int)->Int { invoke(paint,a,b,n) }
        fn distinct(a:Int,b:Int,n:Int)->Int { invoke(body,a,b,n) }
    "#;
    let ast = Parser::new(input).parse_module().unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    for image in [wire(&module), module] {
        let n = Value::from_i64;
        for name in ["spans.direct", "spans.indirect", "spans.distinct"] {
            let mut vm = Interpreter::try_new_validated(image.clone().into()).unwrap();
            let mut data = [1u8, 2, 3, 4];
            let dst = n(data.as_mut_ptr().wrapping_add(1) as i64);
            let result = run(&mut vm, name, [dst, n(0x123), n(2)]).unwrap();
            if name == "spans.distinct" {
                assert_eq!(result, n(73));
                assert_eq!(data, [1, 2, 3, 4]);
            } else {
                assert_eq!(result, dst);
                assert_eq!(data, [1, 35, 35, 4]);
                run(&mut vm, name, [dst, n(73), n(-1)]).unwrap_err();
                assert_eq!(data, [1, 35, 35, 4]);
            }
        }
    }
}
