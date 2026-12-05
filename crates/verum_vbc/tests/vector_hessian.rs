//! The wire format and the typed registry share the public vector Hessian contract.

use verum_vbc::{
    Instruction, Reg, VbcModule,
    bytecode::encode_instructions,
    deserialize::deserialize_module_validated,
    format::VECTOR_HESSIAN_VERSION,
    instruction::{MlSubOpcode, Opcode},
    intrinsics::lookup_intrinsic,
    module::FunctionDescriptor,
    serialize::serialize_module,
    types::{CbgrTier, Mutability, TypeId, TypeRef},
    validate::validate_module,
};

fn image(operation: MlSubOpcode, registers: &[u8], version: u16) -> VbcModule {
    let mut module = VbcModule::new("hessian_abi".into());
    let name = module.intern_string("hessian_abi.run");
    let mut data = vec![operation as u8];
    verum_vbc::encoding::encode_varint(registers.len() as u64, &mut data);
    data.extend_from_slice(registers);
    let program = [
        Instruction::Raw {
            opcode: Opcode::MlExtended,
            data,
        },
        Instruction::Ret { value: Reg(0) },
    ];
    encode_instructions(&program, &mut module.bytecode);
    module.add_function(FunctionDescriptor {
        name,
        register_count: 3,
        bytecode_length: module.bytecode.len() as u32,
        ..Default::default()
    });
    module.header.function_table_count = module.functions.len() as u32;
    module.header.version_minor = version;
    module
}

#[test]
fn readers_validate_each_operand_and_the_operation_version() {
    for (operation, registers) in [
        (MlSubOpcode::HessianBegin, &[0, 1][..]),
        (MlSubOpcode::HessianFinish, &[0, 1, 2][..]),
        (MlSubOpcode::HessianProduct, &[0, 1, 2, 1][..]),
    ] {
        let module = image(operation, registers, VECTOR_HESSIAN_VERSION);
        validate_module(&module).unwrap();
        let wire = serialize_module(&module).unwrap();
        deserialize_module_validated(&wire).unwrap();
        let mut old = wire.clone();
        old[6..8].copy_from_slice(&(VECTOR_HESSIAN_VERSION - 1).to_le_bytes());
        assert!(deserialize_module_validated(&old).is_err(), "{operation:?}");
        let mut trailing = registers.to_vec();
        trailing.push(0);
        let mut outside = registers.to_vec();
        *outside.last_mut().unwrap() = 3;
        for bad in [
            &registers[..registers.len() - 1],
            trailing.as_slice(),
            outside.as_slice(),
            &[0x80][..],
        ] {
            let module = image(operation, bad, VECTOR_HESSIAN_VERSION);
            assert!(
                validate_module(&module).is_err(),
                "{operation:?} accepted {bad:?}"
            );
        }
    }
}

fn list_of(base: TypeId, item: TypeId) -> TypeRef {
    TypeRef::Instantiated {
        base,
        args: vec![TypeRef::Concrete(item)],
    }
}

fn borrow(list: TypeRef, mutability: Mutability, tier: CbgrTier) -> TypeRef {
    TypeRef::Reference {
        inner: Box::new(list),
        mutability,
        tier,
    }
}

fn accepts(name: &str, arguments: &[&TypeRef], output: &TypeRef) -> bool {
    lookup_intrinsic(name)
        .unwrap()
        .intrinsic
        .opcode_signature_error(arguments.iter().map(|arg| Some(*arg)), Some(output), |_| {
            None
        })
        .is_none()
}

#[test]
fn recording_needs_the_declared_float_storage_and_scalar_result() {
    let int = TypeRef::Concrete(TypeId::I64);
    let float = TypeRef::Concrete(TypeId::F64);
    let list = list_of(TypeId::LIST, TypeId::F64);
    let point = borrow(list.clone(), Mutability::Immutable, CbgrTier::Tier0);
    assert!(accepts("HESSIAN_BEGIN", &[&point], &int));
    assert!(accepts("HESSIAN_FINISH", &[&int, &float], &list));
    assert!(accepts("HESSIAN_PRODUCT", &[&int, &float, &point], &list));
    for wrong in [
        list.clone(),
        float.clone(),
        borrow(
            list_of(TypeId::LIST, TypeId::U8),
            Mutability::Immutable,
            CbgrTier::Tier0,
        ),
        borrow(
            list_of(TypeId(401), TypeId::F64),
            Mutability::Immutable,
            CbgrTier::Tier0,
        ),
        borrow(list.clone(), Mutability::Mutable, CbgrTier::Tier0),
        borrow(list.clone(), Mutability::Immutable, CbgrTier::Tier1),
    ] {
        assert!(!accepts("HESSIAN_BEGIN", &[&wrong], &int));
        assert!(!accepts("HESSIAN_PRODUCT", &[&int, &float, &wrong], &list));
    }
    assert!(!accepts("HESSIAN_BEGIN", &[&point, &point], &int));
    assert!(!accepts("HESSIAN_FINISH", &[&int, &int], &list));
    assert!(!accepts("HESSIAN_FINISH", &[&int, &float], &point));
    assert!(!accepts("HESSIAN_PRODUCT", &[&int, &float], &list));
}
