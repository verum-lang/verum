//! Sized scalar operations preserve checked projection storage and rights.
use verum_vbc::{
    bytecode::encode_instruction,
    deserialize::deserialize_module,
    instruction::{CbgrSubOpcode as C, Instruction as I, MemSubOpcode as M, Reg},
    interpreter::{Interpreter, InterpreterError, InterpreterResult, Object},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    serialize::serialize_module,
    types::TypeId,
    value::{Capabilities, Value},
};

fn cbgr(op: C, operands: &[u8]) -> I {
    I::CbgrExtended {
        sub_op: op as u8,
        operands: operands.into(),
    }
}
fn mem(op: M, operands: &[u8]) -> I {
    I::MemExtended {
        sub_op: op as u8,
        operands: operands.into(),
    }
}
fn function(module: &mut VbcModule, name: &str, body: &[I]) {
    let mut descriptor = FunctionDescriptor::new(module.strings.intern(name));
    descriptor.id = FunctionId(module.functions.len() as u32);
    descriptor.register_count = 8;
    descriptor.bytecode_offset = module.bytecode.len() as u32;
    for instruction in body {
        encode_instruction(instruction, &mut module.bytecode);
    }
    descriptor.bytecode_length = module.bytecode.len() as u32 - descriptor.bytecode_offset;
    module.functions.push(descriptor);
}
fn fixture() -> Interpreter {
    let mut module = VbcModule::new("managed_scalar_projection".into());
    function(
        &mut module,
        "field",
        &[cbgr(C::RefField, &[4, 0, 1]), I::Ret { value: Reg(4) }],
    );
    for (name, allowed) in [
        ("readonly", Capabilities::READ),
        ("writeonly", Capabilities::WRITE),
    ] {
        function(
            &mut module,
            name,
            &[
                cbgr(
                    C::CapAttenuate,
                    &[4, 0, allowed as u8, (allowed >> 8) as u8],
                ),
                I::Ret { value: Reg(4) },
            ],
        );
    }
    function(
        &mut module,
        "span",
        &[
            I::RefMut {
                dst: Reg(4),
                src: Reg(0),
            },
            cbgr(C::RefSlice, &[5, 4, 1, 2]),
            I::Ret { value: Reg(5) },
        ],
    );
    function(
        &mut module,
        "element",
        &[
            cbgr(C::RefListElement, &[4, 0, 1]),
            I::Ret { value: Reg(4) },
        ],
    );
    function(
        &mut module,
        "mutable_element",
        &[cbgr(C::RefListElement, &[4, 0, 1, 2]), I::Ret { value: Reg(4) }],
    );
    function(&mut module, "swap", &[mem(M::Swap, &[0, 1]), I::RetV]);
    function(&mut module, "value", &[I::Deref { dst: Reg(1), ref_reg: Reg(0) }, I::Ret { value: Reg(1) }]);

    for (width, load, store) in [
        (1, M::RawLoadU8, M::RawStoreU8),
        (4, M::RawLoadI32, M::RawStoreI32),
        (8, M::RawLoadI64, M::RawStoreI64),
    ] {
        function(&mut module, &format!("load{width}"), &[
            mem(load, &[4, 0]), I::Ret { value: Reg(4) },
        ]);
        function(&mut module, &format!("store{width}"), &[
            mem(store, &[4, 0, 1]), I::Ret { value: Reg(4) },
        ]);
    }
    function(&mut module, "ptr_read", &[
        mem(M::PtrRead, &[4, 0, 8]), I::Ret { value: Reg(4) },
    ]);
    function(&mut module, "ptr_write", &[
        mem(M::PtrWrite, &[0, 1, 8]), I::RetV,
    ]);

    for width in [1, 2, 4, 8] {
        function(&mut module, &format!("atomic_load{width}"), &[
            I::AtomicLoad { dst: Reg(4), ptr: Reg(0), ordering: 1, size: width },
            I::Ret { value: Reg(4) },
        ]);
        function(&mut module, &format!("atomic_store{width}"), &[
            I::AtomicStore { ptr: Reg(0), val: Reg(1), ordering: 2, size: width }, I::RetV,
        ]);
        function(&mut module, &format!("atomic_cas{width}"), &[
            I::AtomicCas { dst: Reg(4), ptr: Reg(0), expected: Reg(1), desired: Reg(2), ordering: 3, size: width },
            I::Ret { value: Reg(4) },
        ]);
        function(&mut module, &format!("atomic_add{width}"), &[
            verum_vbc::instruction::AtomicRmwOp::Add.encode(Reg(4), Reg(0), Reg(1), width),
            I::Ret { value: Reg(4) },
        ]);
        function(&mut module, &format!("atomic_register{width}"), &[
            I::RefMut { dst: Reg(2), src: Reg(0) },
            verum_vbc::instruction::AtomicRmwOp::Add.encode(Reg(4), Reg(2), Reg(1), width),
            I::Ret { value: Reg(0) },
        ]);

        function(
            &mut module,
            &format!("read{width}"),
            &[mem(M::DerefRaw, &[4, 0, width]), I::Ret { value: Reg(4) }],
        );
        function(
            &mut module,
            &format!("signed{width}"),
            &[
                mem(M::DerefRawSigned, &[4, 0, width]),
                I::Ret { value: Reg(4) },
            ],
        );
        function(
            &mut module,
            &format!("write{width}"),
            &[mem(M::DerefMutRaw, &[0, 1, width]), I::RetV],
        );
    }
    let wire = serialize_module(&module).unwrap();
    let decoded = deserialize_module(&wire).unwrap();
    Interpreter::try_new_validated(decoded.into()).expect("validated wire consumer")
}
fn call(vm: &mut Interpreter, name: &str, args: &[Value]) -> InterpreterResult<Value> {
    let id = vm.state.module.find_function_by_name(name).unwrap();
    vm.execute_function_with_args(id, args)
}
fn field(vm: &mut Interpreter, initial: Value) -> (Object, Value) {
    let owner = vm.state.heap.alloc(TypeId(40_001), 24).unwrap();
    // SAFETY: the fresh allocation has exactly three initialized Value slots.
    unsafe {
        let slots = owner.data_ptr().cast::<Value>();
        slots.write(Value::from_i64(91));
        slots.add(1).write(initial);
        slots.add(2).write(Value::from_i64(93));
    }
    let projection = call(vm, "field", &[Value::from_ptr(owner.as_ptr())]).unwrap();
    (owner, projection)
}
fn assert_slots(owner: &Object, middle: Value) {
    // SAFETY: all callers retain this live three-slot allocation.
    let slots = unsafe { std::slice::from_raw_parts(owner.data_ptr().cast::<Value>(), 3) };
    assert_eq!(slots, &[Value::from_i64(91), middle, Value::from_i64(93)]);
}
fn packed(vm: &mut Interpreter) -> (Object, Object, Value, Value) {
    let backing = vm.state.heap.alloc(TypeId::U8, 3).unwrap();
    let owner = vm.state.heap.alloc_array(TypeId::BYTE_LIST, 3).unwrap();
    // SAFETY: the backing is three bytes; the owner has three Value fields.
    unsafe {
        std::ptr::copy_nonoverlapping([11u8, 254, 99].as_ptr(), backing.data_ptr(), 3);
        let slots = owner.data_ptr().cast::<Value>();
        slots.write(Value::from_i64(3));
        slots.add(1).write(Value::from_i64(3));
        slots.add(2).write(Value::from_ptr(backing.as_ptr()));
    }
    let span = call(
        vm,
        "span",
        &[
            Value::from_ptr(owner.as_ptr()),
            Value::from_i64(0),
            Value::from_i64(3),
        ],
    )
    .unwrap();
    let element = call(vm, "element", &[span, Value::from_i64(1)]).unwrap();
    (owner, backing, span, element)
}
fn assert_bytes(backing: &Object, middle: u8) {
    // SAFETY: the caller retains the live three-byte backing.
    assert_eq!(
        unsafe { std::slice::from_raw_parts(backing.data_ptr(), 3) },
        &[11, middle, 99]
    );
}
fn denied(result: InterpreterResult<Value>, required: u16) {
    assert!(
        matches!(result, Err(InterpreterError::CapabilityDenied { required: actual, .. }) if actual & u64::from(required) != 0),
        "{result:?}"
    );
}
fn stale(result: InterpreterResult<Value>) {
    assert!(
        matches!(result, Err(InterpreterError::CbgrViolation { .. })),
        "{result:?}"
    );
}
fn invalid(result: InterpreterResult<Value>) {
    assert!(
        matches!(result, Err(InterpreterError::InvalidOperand { .. })),
        "{result:?}"
    );
}

#[test]
fn sized_register_stores_require_the_issued_grant_and_complete_slot() {
    for mutable in [false, true] {
        for width in [1, 4, 8] {
            let mut module = VbcModule::new("register_write".into());
            function(&mut module, "assign", &[
                I::RefChecked { dst: Reg(2), src: Reg(0), mutable },
                mem(M::DerefMutRaw, &[2, 1, width]),
                I::Ret { value: Reg(0) },
            ]);
            module.header.function_table_count = module.functions.len() as u32;
            module.header.bytecode_size = module.bytecode.len() as u32;
            let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
            for image in [module, wire] {
                let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
                let result = call(&mut vm, "assign", &[Value::from_i64(7), Value::from_i64(73)]);
                if width != 8 {
                    invalid(result);
                } else if mutable {
                    assert_eq!(result.unwrap().try_as_i64(), Some(73));
                } else {
                    denied(result, Capabilities::WRITE);
                }
            }
        }
    }
}

#[test]
fn full_width_loads_preserve_managed_value_encoding() {
    for expected in [
        Value::from_i64(-73),
        Value::from_f64(3.25),
        Value::from_bool(true),
        Value::from_char('λ'),
    ] {
        let mut vm = fixture();
        let (owner, projection) = field(&mut vm, expected);
        assert_eq!(
            call(&mut vm, "read8", &[projection]).unwrap().bits(),
            expected.bits()
        );
        assert_slots(&owner, expected);
    }
    let mut vm = fixture();
    let (_, projection) = field(&mut vm, Value::from_i64(-73));
    assert_eq!(
        call(&mut vm, "signed8", &[projection])
            .unwrap()
            .try_as_i64(),
        Some(-73)
    );
}

#[test]
fn full_width_writes_update_only_the_selected_value_slot() {
    for expected in [
        Value::from_i64(73),
        Value::from_f64(-1.5),
        Value::from_bool(false),
        Value::from_char('界'),
    ] {
        let mut vm = fixture();
        let (owner, projection) = field(&mut vm, Value::from_i64(7));
        call(&mut vm, "write8", &[projection, expected]).unwrap();
        assert_slots(&owner, expected);
        assert_eq!(
            call(&mut vm, "read8", &[projection]).unwrap().bits(),
            expected.bits()
        );
    }
}

#[test]
fn readonly_scalar_projection_reads_but_refuses_writes() {
    let mut vm = fixture();
    let (owner, projection) = field(&mut vm, Value::from_i64(7));
    let readonly = call(&mut vm, "readonly", &[projection]).unwrap();
    assert_eq!(
        call(&mut vm, "read8", &[readonly]).unwrap().try_as_i64(),
        Some(7)
    );
    denied(
        call(&mut vm, "write8", &[readonly, Value::from_i64(99)]),
        Capabilities::WRITE,
    );
    assert_slots(&owner, Value::from_i64(7));
}

#[test]
fn writeonly_scalar_projection_cannot_authorize_a_read() {
    let mut vm = fixture();
    let (owner, projection) = field(&mut vm, Value::from_i64(7));
    let writeonly = call(&mut vm, "writeonly", &[projection]).unwrap();
    denied(call(&mut vm, "read8", &[writeonly]), Capabilities::READ);
    call(&mut vm, "write8", &[writeonly, Value::from_i64(73)]).unwrap();
    assert_slots(&owner, Value::from_i64(73));
}

#[test]
fn retired_scalar_owner_refuses_reads_and_writes() {
    let mut vm = fixture();
    let (owner, projection) = field(&mut vm, Value::from_i64(7));
    // SAFETY: no direct access follows retirement; only the saved checked ticket is used.
    unsafe {
        vm.state.heap.free(owner);
    }
    let _replacement = field(&mut vm, Value::from_i64(99));
    stale(call(&mut vm, "read8", &[projection]));
    stale(call(&mut vm, "signed8", &[projection]));
    stale(call(&mut vm, "write8", &[projection, Value::from_i64(73)]));
}

#[test]
fn a_foreign_heap_cannot_use_the_projection_ticket() {
    let mut issuer = fixture();
    let (_, projection) = field(&mut issuer, Value::from_i64(7));
    let mut foreign = fixture();
    stale(call(&mut foreign, "read8", &[projection]));
    stale(call(
        &mut foreign,
        "write8",
        &[projection, Value::from_i64(73)],
    ));
}

#[test]
fn partial_access_cannot_reinterpret_or_corrupt_a_value_slot() {
    let mut vm = fixture();
    let (owner, projection) = field(&mut vm, Value::from_f64(3.25));
    for width in [1, 2, 4] {
        invalid(call(&mut vm, &format!("read{width}"), &[projection]));
        invalid(call(&mut vm, &format!("signed{width}"), &[projection]));
        invalid(call(
            &mut vm,
            &format!("write{width}"),
            &[projection, Value::from_i64(0)],
        ));
        assert_slots(&owner, Value::from_f64(3.25));
    }
}

#[test]
fn packed_byte_scalar_access_uses_the_declared_encoding() {
    let mut vm = fixture();
    let (_, backing, _, projection) = packed(&mut vm);
    assert_eq!(
        call(&mut vm, "read1", &[projection]).unwrap().try_as_i64(),
        Some(254)
    );
    assert_eq!(
        call(&mut vm, "signed1", &[projection])
            .unwrap()
            .try_as_i64(),
        Some(-2)
    );
    call(&mut vm, "write1", &[projection, Value::from_i64(73)]).unwrap();
    assert_bytes(&backing, 73);
}

#[test]
fn packed_byte_rejects_wider_access_and_out_of_range_values() {
    let mut vm = fixture();
    let (_, backing, _, projection) = packed(&mut vm);
    for width in [2, 4, 8] {
        invalid(call(&mut vm, &format!("read{width}"), &[projection]));
        invalid(call(
            &mut vm,
            &format!("write{width}"),
            &[projection, Value::from_i64(0)],
        ));
    }
    for value in [
        Value::from_i64(-1),
        Value::from_i64(256),
        Value::from_bool(true),
    ] {
        invalid(call(&mut vm, "write1", &[projection, value]));
    }
    assert_bytes(&backing, 254);
}

#[test]
fn scalar_consumers_reject_sequence_views() {
    let mut vm = fixture();
    let (_, backing, span, _) = packed(&mut vm);
    invalid(call(&mut vm, "read1", &[span]));
    invalid(call(&mut vm, "write1", &[span, Value::from_i64(0)]));
    assert_bytes(&backing, 254);
}

#[test]
fn packed_readonly_and_retired_backing_retain_their_guards() {
    let mut vm = fixture();
    let (_, backing, _, projection) = packed(&mut vm);
    let readonly = call(&mut vm, "readonly", &[projection]).unwrap();
    assert_eq!(
        call(&mut vm, "read1", &[readonly]).unwrap().try_as_i64(),
        Some(254)
    );
    denied(
        call(&mut vm, "write1", &[readonly, Value::from_i64(0)]),
        Capabilities::WRITE,
    );
    // SAFETY: retirement is followed only by checked-ticket operations.
    unsafe {
        vm.state.heap.free(backing);
    }
    stale(call(&mut vm, "read1", &[projection]));
    stale(call(&mut vm, "write1", &[projection, Value::from_i64(0)]));
}

#[test]
fn scalar_projection_never_exports_an_unchecked_address() {
    let mut vm = fixture();
    let (_, projection) = field(&mut vm, Value::from_i64(7));
    assert!(projection.try_as_thin_ref().is_none());
}

#[test]
fn fixed_width_operations_preserve_projection_grants_and_adjacent_cells() {
    for (load, store, value) in [
        ("load1", "store1", 254),
        ("load4", "store4", -42),
        ("load8", "store8", i64::MIN + 1),
        ("ptr_read", "ptr_write", 73),
    ] {
        let mut vm = fixture();
        let (owner, slot) = field(&mut vm, Value::from_i64(7));
        let reader = call(&mut vm, "readonly", &[slot]).unwrap();
        let writer = call(&mut vm, "writeonly", &[slot]).unwrap();
        let operand = Value::from_i64(value);
        denied(call(&mut vm, store, &[reader, operand]), Capabilities::WRITE);
        denied(call(&mut vm, load, &[writer]), Capabilities::READ);
        assert_slots(&owner, Value::from_i64(7));
        call(&mut vm, store, &[writer, operand]).unwrap();
        assert_eq!(call(&mut vm, load, &[reader]).unwrap().try_as_i64(), Some(value));
        assert_slots(&owner, operand);
    }
}

#[test]
fn narrow_integer_operations_validate_packed_width_and_lifetime() {
    let mut vm = fixture();
    let (_, backing, _, byte) = packed(&mut vm);
    let reader = call(&mut vm, "readonly", &[byte]).unwrap();
    assert_eq!(call(&mut vm, "load1", &[reader]).unwrap().try_as_i64(), Some(254));
    denied(call(&mut vm, "store1", &[reader, Value::from_i64(0)]), Capabilities::WRITE);
    invalid(call(&mut vm, "load4", &[byte]));
    invalid(call(&mut vm, "store4", &[byte, Value::from_i64(0)]));
    assert_bytes(&backing, 254);
    call(&mut vm, "store1", &[byte, Value::from_i64(257)]).unwrap();
    assert_bytes(&backing, 1);
    // SAFETY: only the revoked ticket is used after retiring the backing.
    unsafe { vm.state.heap.free(backing) };
    stale(call(&mut vm, "load1", &[byte]));
    stale(call(&mut vm, "store1", &[byte, Value::from_i64(0)]));
}

#[test]
fn narrow_native_access_accepts_pointer_and_integer_addresses_without_alignment() {
    let mut vm = fixture();
    for integer_address in [false, true] {
        let mut bytes = [0x55_u8; 8];
        let pointer = bytes.as_mut_ptr().wrapping_add(1);
        let address = if integer_address {
            Value::from_i64(pointer as i64)
        } else {
            Value::from_ptr(pointer)
        };
        let operand = Value::from_i64(0xffff_ffd6);
        let stored = call(&mut vm, "store4", &[address, operand]).unwrap();
        assert_eq!(stored.try_as_i64(), Some(0));
        assert_eq!(&bytes[1..5], &(-42_i32).to_ne_bytes());
        assert_eq!(call(&mut vm, "load4", &[address]).unwrap().try_as_i64(), Some(-42));
        let previous = bytes;
        call(&mut vm, "store1", &[address, Value::from_i64(-1)]).unwrap();
        assert_eq!(call(&mut vm, "load1", &[address]).unwrap().try_as_i64(), Some(255));
        assert_eq!(bytes[0], 0x55);
        assert_eq!(&bytes[2..], &previous[2..]);
        assert_eq!(&bytes[5..], &[0x55; 3]);
    }
    for address in [Value::from_i64(-1), Value::nil(), Value::from_i64(0)] {
        assert!(call(&mut vm, "load4", &[address]).is_err());
        assert!(call(&mut vm, "store1", &[address, Value::from_i64(7)]).is_err());
    }
}

#[test]
fn native_scalar_pointer_reads_and_writes_keep_their_contract() {
    let mut vm = fixture();
    let mut storage = -42_i32;
    let pointer = Value::from_ptr(std::ptr::from_mut(&mut storage));
    assert_eq!(
        call(&mut vm, "signed4", &[pointer]).unwrap().try_as_i64(),
        Some(-42)
    );
    assert_eq!(
        call(&mut vm, "read4", &[pointer]).unwrap().try_as_i64(),
        Some(u32::MAX as i64 - 41)
    );
    call(&mut vm, "write4", &[pointer, Value::from_i64(73)]).unwrap();
    assert_eq!(storage, 73);
}

#[test]
fn swap_checks_both_encodings_and_permissions_before_writing() {
    let mut vm = fixture();
    let (owner, ordinary) = field(&mut vm, Value::from_i64(99));
    let (_, backing, _, byte) = packed(&mut vm);
    call(&mut vm, "swap", &[ordinary, byte]).unwrap();
    assert_slots(&owner, Value::from_i64(254));
    assert_bytes(&backing, 99);

    let readonly = call(&mut vm, "readonly", &[byte]).unwrap();
    for args in [[readonly, ordinary], [ordinary, readonly]] {
        denied(call(&mut vm, "swap", &args), Capabilities::WRITE);
        assert_slots(&owner, Value::from_i64(254));
        assert_bytes(&backing, 99);
    }

    call(&mut vm, "write8", &[ordinary, Value::from_i64(300)]).unwrap();
    for args in [[byte, ordinary], [ordinary, byte]] {
        invalid(call(&mut vm, "swap", &args));
        assert_slots(&owner, Value::from_i64(300));
        assert_bytes(&backing, 99);
    }

    // SAFETY: the surviving field is used directly; only its checked peer ticket is used after retirement.
    unsafe { vm.state.heap.free(backing) };
    for args in [[byte, ordinary], [ordinary, byte]] {
        stale(call(&mut vm, "swap", &args));
        assert_slots(&owner, Value::from_i64(300));
    }
}

#[test]
fn a_writable_indexed_borrow_requires_an_exclusive_live_source() {
    let mut vm = fixture();
    let (_, backing, span, _) = packed(&mut vm);
    let index = Value::from_i64(1);
    let read = call(&mut vm, "readonly", &[span]).unwrap();
    denied(call(&mut vm, "mutable_element", &[read, index]), Capabilities::WRITE);
    assert_bytes(&backing, 254);
    for index in [-1, 3] {
        assert!(matches!(call(&mut vm, "mutable_element", &[span, Value::from_i64(index)]),
            Err(InterpreterError::IndexOutOfBounds { .. })));
    }
    let reference = call(&mut vm, "mutable_element", &[span, index]).unwrap();
    call(&mut vm, "write1", &[reference, Value::from_i64(73)]).unwrap();
    assert_bytes(&backing, 73);
}

#[test]
fn packed_array_element_borrows_retain_the_owner_format_and_permissions() {
    let mut vm = fixture();
    let owner = vm.state.heap.alloc(TypeId::F32, 8).unwrap();
    // SAFETY: the fresh inline buffer has space for the two f32 values.
    unsafe {
        owner.data_ptr().cast::<f32>().write(1.25);
        owner.data_ptr().cast::<f32>().add(1).write(3.5);
    }
    let extent = call(&mut vm, "span", &[Value::from_ptr(owner.as_ptr()), Value::from_i64(0), Value::from_i64(2)]).unwrap();
    let left = call(&mut vm, "mutable_element", &[extent, Value::from_i64(0)]).unwrap();
    let right = call(&mut vm, "mutable_element", &[extent, Value::from_i64(1)]).unwrap();
    call(&mut vm, "swap", &[left, right]).unwrap();
    assert_eq!(call(&mut vm, "value", &[right]).unwrap().try_as_f64(), Some(1.25));

    assert_eq!(call(&mut vm, "read4", &[right]).unwrap().try_as_i64(), Some(i64::from(1.25_f32.to_bits())));
    let shared = call(&mut vm, "readonly", &[extent]).unwrap();
    denied(call(&mut vm, "mutable_element", &[shared, Value::from_i64(1)]), Capabilities::WRITE);
    let other = call(&mut vm, "element", &[shared, Value::from_i64(1)]).unwrap();
    stale(call(&mut vm, "read4", &[right]));
    assert_eq!(call(&mut vm, "value", &[left]).unwrap().try_as_f64(), Some(3.5));
    invalid(call(&mut vm, "read8", &[other]));

    let mut unowned = extent.as_fat_ref();
    unowned.offset = 0;
    invalid(call(&mut vm, "element", &[Value::from_fat_ref(unowned), Value::from_i64(0)]));
    let mut wrong = extent.as_fat_ref();
    wrong.reserved = 4;
    invalid(call(&mut vm, "element", &[Value::from_fat_ref(wrong), Value::from_i64(0)]));

    // SAFETY: the remaining operations consult checked tickets and never dereference freed storage.
    unsafe { vm.state.heap.free(owner); }
    stale(call(&mut vm, "read4", &[left]));
    stale(call(&mut vm, "element", &[extent, Value::from_i64(0)]));
}

fn validate_field_program(module: &VbcModule) -> verum_vbc::error::VbcResult<VbcModule> {
    verum_vbc::deserialize::deserialize_module_validated(&serialize_module(module).unwrap())
}

#[test]
fn field_selectors_follow_wide_registers_and_fill_the_operand_envelope() {
    use verum_vbc::encoding::{decode_record_field_projection, encode_reg, encode_varint};
    for (dst, base, selector) in [(127, 128, 1), (512, 256, 129), (130, 1, u32::MAX)] {
        let mut operands = Vec::new();
        encode_reg(Reg(dst), &mut operands);
        encode_reg(Reg(base), &mut operands);
        encode_varint(u64::from(selector), &mut operands);
        assert_eq!(decode_record_field_projection(&operands, &mut 0).unwrap(),
            ([Reg(dst), Reg(base)], selector));
    }
    let mut overflow = vec![0, 1];
    encode_varint(u64::from(u32::MAX) + 1, &mut overflow);
    for operands in [&[0x80][..], &[0, 1, 0x80], &[0, 1, 2, 0], &overflow] {
        for op in [C::RefField, C::RefFieldNamed] {
            let mut module = VbcModule::new("record_projection".into());
            function(&mut module, "malformed", &[cbgr(op, operands), I::RetV]);
            assert!(validate_field_program(&module).is_err(), "{op:?} {operands:?}");
            assert!(matches!(
                Interpreter::new(module.into()).execute_function(FunctionId(0)),
                Err(InterpreterError::InvalidBytecode { .. })
            ), "{op:?} {operands:?}");
        }
    }
}

#[test]
fn record_projections_validate_both_registers_and_the_name_namespace() {
    let mut valid = VbcModule::new("field_projection".into());
    let name = valid.intern_string("selected-field").0;
    assert!(name < 127);
    assert!(valid.get_string(verum_vbc::types::StringId(name + 1)).is_none());
    function(&mut valid, "valid", &[
        cbgr(C::RefFieldNamed, &[0, 1, name as u8]),
        cbgr(C::RefField, &[0, 1, 2]),
        I::RetV,
    ]);
    validate_field_program(&valid).unwrap();
    for (op, operands) in [
        (C::RefField, [8, 1, 0]),
        (C::RefFieldNamed, [0, 8, name as u8]),
        (C::RefFieldNamed, [0, 1, name as u8 + 1]),
        (C::RefFieldNamed, [0, 1, 127]),
    ] {
        let mut module = valid.clone();
        function(&mut module, "invalid", &[cbgr(op, &operands), I::RetV]);
        assert!(validate_field_program(&module).is_err(), "{op:?} {operands:?}");
    }
}

#[test]
fn atomic_instructions_address_the_issued_numeric_slot() {
    for (width, number) in [(1, 0x7d), (2, 0x8001), (4, 0xfc00_0001), (8, i64::MIN + 23)] {
        let mut vm = fixture();
        let initial = Value::from_i64(number);
        let one = Value::from_i64(1);
        let (owner, projection) = field(&mut vm, initial);
        let readonly = call(&mut vm, "readonly", &[projection]).unwrap();
        let writeonly = call(&mut vm, "writeonly", &[projection]).unwrap();
        let load = format!("atomic_load{width}");
        let store = format!("atomic_store{width}");
        let cas = format!("atomic_cas{width}");
        let add = format!("atomic_add{width}");

        assert_eq!(call(&mut vm, &load, &[readonly]).unwrap().as_i64(), number);
        denied(call(&mut vm, &load, &[writeonly]), Capabilities::READ);
        denied(call(&mut vm, &store, &[readonly, one]), Capabilities::WRITE);
        denied(call(&mut vm, &cas, &[writeonly, initial, one]), Capabilities::READ);
        denied(call(&mut vm, &add, &[readonly, one]), Capabilities::WRITE);
        assert_slots(&owner, initial);

        assert_eq!(call(&mut vm, &add, &[projection, one]).unwrap().as_i64(), number);
        let incremented = Value::from_i64(number + 1);
        call(&mut vm, &cas, &[projection, initial, one]).unwrap();
        assert_eq!(call(&mut vm, &load, &[readonly]).unwrap().as_i64(), number + 1);
        call(&mut vm, &cas, &[projection, incremented, one]).unwrap();
        assert_slots(&owner, one);
        call(&mut vm, &store, &[writeonly, Value::from_i64(73)]).unwrap();
        assert_slots(&owner, Value::from_i64(73));
        assert_eq!(call(&mut vm, &format!("atomic_register{width}"), &[initial, one]).unwrap().as_i64(), number + 1);

        // SAFETY: all further operations use only the saved checked reference.
        unsafe { vm.state.heap.free(owner) };
        stale(call(&mut vm, &load, &[projection]));
        stale(call(&mut vm, &store, &[projection, one]));
    }
}

#[test]
fn packed_atomic_element_preserves_bounds_and_permissions() {
    let mut vm = fixture();
    let (_owner, backing, span, element) = packed(&mut vm);
    let readonly = call(&mut vm, "readonly", &[element]).unwrap();
    let one = Value::from_i64(1);
    let writable = call(&mut vm, "mutable_element", &[span, one]).unwrap();
    assert_eq!(call(&mut vm, "atomic_load1", &[readonly]).unwrap().as_i64(), 254);
    denied(call(&mut vm, "atomic_add1", &[readonly, one]), Capabilities::WRITE);
    invalid(call(&mut vm, "atomic_load2", &[writable]));
    invalid(call(&mut vm, "atomic_store1", &[span, one]));
    assert_eq!(call(&mut vm, "atomic_add1", &[writable, one]).unwrap().as_i64(), 254);
    assert_bytes(&backing, 255);
    let null = call(&mut vm, "atomic_load4", &[Value::nil()]);
    assert!(matches!(null, Err(InterpreterError::NullPointer | InterpreterError::NullPointerAt { .. })), "{null:?}");
}
