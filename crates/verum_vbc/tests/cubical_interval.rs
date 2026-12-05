#![cfg(feature = "codegen")]

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

use verum_common::List;
use verum_vbc::{
    Instruction, Reg, VbcModule,
    bytecode::encode_instructions,
    deserialize::deserialize_module_validated,
    instruction::CubicalSubOpcode,
    interpreter::Interpreter,
    module::{FunctionDescriptor, FunctionId},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

#[test]
fn published_interval_operations_compute_all_endpoint_pairs() {
    let source = stdlib_client::module(
        include_str!("fixtures/cubical_interval.symbols"),
        include_str!("fixtures/cubical_interval.vr"),
    );
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let interval = module.types.iter().find(|ty| {
            module.get_string(ty.name) == Some("I")
                && ty.origin_module.and_then(|id| module.get_string(id)) == Some("core.math.hott")
        }).expect("declared interval owner");
        assert!(interval.alias_target.is_none());
        assert_eq!(interval.alias_storage_target(), Some(&TypeRef::Concrete(TypeId::I64)));
        let entry = module.find_function_by_name("public_interval.main").unwrap();
        let equal = module.find_function_by_name("core.math.cubical.interval_eq").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
        use verum_vbc::Value;
        for operands in [
            [Value::from_i64(0), Value::from_i64(19)],
            [Value::from_bool(true), Value::from_i64(1)],
        ] {
            let error = vm.execute_function_with_args(equal, &operands).unwrap_err();
            assert!(error.to_string().contains("invalid cubical interval coordinate"), "{error}");
        }
    }
}

fn operation_image(operation: u8, inputs: &[Instruction], arguments: &[u16]) -> VbcModule {
    let mut module = VbcModule::new("interval_input".into());
    let mut instructions: List<_> = inputs.iter().cloned().collect();
    instructions.push(Instruction::CubicalExtended {
        sub_op: operation,
        dst: Reg(2),
        args: arguments.iter().copied().map(Reg).collect(),
    });
    instructions.push(Instruction::Ret { value: Reg(2) });
    encode_instructions(&instructions, &mut module.bytecode);
    let mut entry = FunctionDescriptor::new(module.intern_string("interval_input.main"));
    entry.id = FunctionId(0);
    entry.register_count = 3;
    entry.bytecode_length = module.bytecode.len() as u32;
    entry.return_type = TypeRef::Concrete(TypeId::I64);
    module.add_function(entry);
    module.header.function_table_count = 1;
    module
}

#[test]
fn cubical_instructions_refuse_invalid_coordinates_and_bytecode_operands() {
    use CubicalSubOpcode::{IntervalI0, IntervalJoin, IntervalMeet, IntervalRev};
    let inputs = [
        Instruction::LoadI { dst: Reg(0), value: 0 },
        Instruction::LoadI { dst: Reg(1), value: 17 },
    ];
    for (operation, args) in [(IntervalRev, &[1][..]), (IntervalMeet, &[1, 0]), (IntervalJoin, &[0, 1])] {
        let module = operation_image(operation.to_byte(), &inputs, args);
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            let error = vm.execute_function(FunctionId(0)).unwrap_err();
            assert!(error.to_string().contains("invalid cubical interval coordinate"), "{error}");
        }
    }
    for (operation, args, expected) in [
        (IntervalMeet.to_byte(), &[0][..], "operand count"),
        (IntervalI0.to_byte(), &[0], "operand count"),
        (0xff, &[], "unknown cubical operation"),
        (IntervalRev.to_byte(), &[3], "out of bounds"),
    ] {
        let module = operation_image(operation, &inputs, args);
        let error = verum_vbc::validate::validate_module(&module).unwrap_err();
        assert!(error.to_string().contains(expected), "{error}");
    }
}
