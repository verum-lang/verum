//! The static TLS opcodes and the user-facing SyncExtended family have
//! independent slot numbers and share the lifetime of the interpreter state.
use crate::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instructions, deserialize::deserialize_module, instruction::SyncSubOpcode,
    interpreter::Interpreter, module::ParamDescriptor, serialize::serialize_module,
};

#[test]
fn user_tls_survives_host_entries_until_explicit_state_reset() {
    let mut module = VbcModule::new("tls_lifetime".into());
    // Setters receive a value in r0. Readers write r0. Both use slot 7 in r1.
    let mut entry = |name: &str, op: I, result: TypeId| {
        let mut function = FunctionDescriptor::new(module.intern_string(name));
        function.id = FunctionId(module.functions.len() as u32);
        function.register_count = 2;
        function.return_type = TypeRef::Concrete(result);
        let ret = if result == TypeId::UNIT {
            function.params.push(ParamDescriptor {
                name: module.intern_string("value"),
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..Default::default()
            });
            I::RetV
        } else {
            I::Ret { value: Reg(0) }
        };
        function.bytecode_offset = module.bytecode.len() as u32;
        function.bytecode_length = encode_instructions(
            &[
                I::LoadI {
                    dst: Reg(1),
                    value: 7,
                },
                op,
                ret,
            ],
            &mut module.bytecode,
        ) as u32;
        module.add_function(function)
    };
    let sync = |op: SyncSubOpcode, registers: [u8; 2]| I::SyncExtended {
        sub_op: op.to_byte(),
        operands: registers.into(),
    };
    let set = entry("set", sync(SyncSubOpcode::TlsSlotSet, [1, 0]), TypeId::UNIT);
    let get = entry("get", sync(SyncSubOpcode::TlsSlotGet, [0, 1]), TypeId::PTR);
    let has = entry("has", sync(SyncSubOpcode::TlsSlotHas, [0, 1]), TypeId::BOOL);
    let static_set = entry(
        "static_set",
        I::TlsSet {
            slot: Reg(1),
            val: Reg(0),
        },
        TypeId::UNIT,
    );
    let static_get = entry(
        "static_get",
        I::TlsGet {
            dst: Reg(0),
            slot: Reg(1),
        },
        TypeId::INT,
    );
    module.header.function_table_count = module.functions.len() as u32;

    let wire = serialize_module(&module).unwrap();
    let mut vm = Interpreter::try_new_validated(deserialize_module(&wire).unwrap().into()).unwrap();
    let check = |vm: &mut Interpreter, occupied, address| {
        let present = vm.execute_function(has).unwrap();
        let pointer = vm.execute_function(get).unwrap();
        assert_eq!(present.try_as_bool(), Some(occupied));
        // An absent pointer is integer zero. A nil return must fail this check.
        assert_eq!(pointer.bits(), Value::from_i64(address).bits());
    };
    vm.execute_function_with_args(static_set, &[Value::from_i64(91)])
        .unwrap();
    check(&mut vm, false, 0);
    vm.execute_function_with_args(set, &[Value::from_i64(73)])
        .unwrap();
    check(&mut vm, true, 73);
    assert_eq!(
        vm.execute_function(static_get).unwrap().try_as_i64(),
        Some(91)
    );

    vm.state.reset();
    assert!(vm.state.tls_get(7).is_none());
    check(&mut vm, false, 0);
    vm.execute_function_with_args(set, &[Value::from_i64(37)])
        .unwrap();
    check(&mut vm, true, 37);
    assert!(vm.state.tls_get(7).is_none());
}
