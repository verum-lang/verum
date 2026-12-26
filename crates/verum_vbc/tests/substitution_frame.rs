//! Borrowed VM witnesses must agree with the owned monomorphizer environment.
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, TypeRef, VbcModule,
    bytecode::encode_instruction,
    instruction::{Reg, RegRange},
    interpreter::{Interpreter, InterpreterError},
    mono::{SubstitutionError, TypeSubstitution},
    types::{MAX_TYPE_REF_NODES, TypeId, TypeParamDescriptor, TypeParamId},
};

fn var(slot: u16) -> TypeRef {
    TypeRef::Generic(TypeParamId(slot))
}

fn rank(inner: TypeRef) -> TypeRef {
    TypeRef::Rank2Function {
        type_param_count: 1,
        is_async: false,
        params: vec![var(0)],
        return_type: Box::new(inner),
        contexts: Default::default(),
    }
}

// Observe the full result, including nested arguments, before a consumer
// can reduce it to a head TypeId. The PC follows the failing type operand.
fn check(ids: &[u16], args: &[TypeRef], ty: TypeRef) -> Result<TypeRef, SubstitutionError> {
    let mut module = VbcModule::new("frame".into());
    let mut caller = FunctionDescriptor::new(module.intern_string("caller"));
    caller.id = FunctionId(0);
    caller.register_count = 1;
    encode_instruction(
        &I::CallG {
            dst: Reg(0),
            func_id: 1,
            args: RegRange::default(),
            type_args: args.to_vec(),
        },
        &mut module.bytecode,
    );
    encode_instruction(&I::RetV, &mut module.bytecode);
    caller.bytecode_length = module.bytecode.len() as u32;
    module.add_function(caller);

    let mut body = FunctionDescriptor::new(module.intern_string("body"));
    body.id = FunctionId(1);
    body.register_count = 1;
    body.type_params
        .extend(ids.iter().map(|slot| TypeParamDescriptor {
            id: TypeParamId(*slot),
            ..Default::default()
        }));
    let owned = TypeSubstitution::from_function(&body, args)
        .unwrap()
        .apply(&ty);
    body.bytecode_offset = module.bytecode.len() as u32;
    encode_instruction(
        &I::SetCallWitness {
            type_args: vec![ty],
        },
        &mut module.bytecode,
    );
    let after = module.bytecode.len() - body.bytecode_offset as usize;
    encode_instruction(&I::RetV, &mut module.bytecode);
    body.bytecode_length = module.bytecode.len() as u32 - body.bytecode_offset;
    module.add_function(body);
    let mut vm = Interpreter::try_new(module.into()).unwrap();
    let result = vm.execute_function(FunctionId(0));
    match &owned {
        Ok(expected) => {
            result.unwrap();
            assert_eq!(
                vm.state.pending_call_witness.as_deref(),
                Some(std::slice::from_ref(expected))
            );
        }
        Err(reason) => {
            let error = result.unwrap_err();
            assert!(
                matches!(&error, InterpreterError::InvalidBytecode { pc, message }
                if *pc == after && *message == reason.to_string()),
                "{error:?}"
            );
            assert!(vm.state.pending_call_witness.is_none());
        }
    }
    owned
}

#[test]
fn compact_and_indexed_frames_bind_the_same_sparse_prefix() {
    let slots = [17, 5, 29, 9, 13, 1, 11, 51, 3, 77];
    let shadow = TypeRef::Concrete(TypeId::TEXT);
    for width in [1, 8, 9, 10] {
        let mut supplied = [const { TypeRef::Concrete(TypeId::INT) }; 10];
        supplied[width - 1] = shadow.clone();
        let slot = slots[width - 1];
        let result = check(
            &slots,
            &supplied[..width],
            rank(TypeRef::Tuple(vec![var(0), var(slot + 1), var(78)])),
        )
        .unwrap();
        let tail = if width == 10 { shadow.clone() } else { var(78) };
        assert_eq!(
            result,
            rank(TypeRef::Tuple(vec![var(0), shadow.clone(), tail]))
        );
    }
}

#[test]
fn duplicate_declaration_ids_and_legacy_indexed_vectors_keep_their_own_order() {
    let args = [
        TypeRef::Concrete(TypeId::INT),
        TypeRef::Concrete(TypeId::TEXT),
    ];
    assert_eq!(check(&[3, 3], &args, var(3)).unwrap(), args[1]);
    assert_eq!(check(&[1], &args, var(1)).unwrap(), args[1]);
    assert_eq!(
        check(&[], &args, rank(var(1))).unwrap(),
        rank(args[0].clone())
    );
    let mut wide = vec![args[0].clone(); 9];
    wide[8] = args[1].clone();
    assert_eq!(
        check(&[7; 9], &wide, rank(var(8))).unwrap(),
        rank(args[1].clone())
    );
}

#[test]
fn simultaneous_replacements_keep_free_parameters_and_report_lift_overflow() {
    let ids = [7, 0];
    let ty = rank(var(8));
    assert_eq!(
        check(&ids, &[var(0), TypeRef::Concrete(TypeId::INT)], ty.clone()).unwrap(),
        rank(var(1))
    );
    assert_eq!(
        check(&ids, &[var(u16::MAX)], ty),
        Err(SubstitutionError::GenericIndexOverflow {
            index: u16::MAX,
            shift: 1
        })
    );
}

#[test]
fn array_extents_and_the_expanded_node_budget_are_still_checked() {
    let array = TypeRef::Instantiated {
        base: TypeId::ARRAY,
        args: vec![TypeRef::Concrete(TypeId::INT), var(4)],
    };
    assert_eq!(
        check(&[4], &[TypeRef::ConstValue(-1)], array.clone()),
        Err(SubstitutionError::InvalidArrayExtent)
    );
    assert_eq!(
        check(&[4], &[TypeRef::ConstValue(5)], array).unwrap(),
        TypeRef::Array {
            element: Box::new(TypeRef::Concrete(TypeId::INT)),
            length: 5
        }
    );
    for n in [MAX_TYPE_REF_NODES - 2, MAX_TYPE_REF_NODES - 1] {
        let arg = TypeRef::Tuple(vec![TypeRef::Concrete(TypeId::INT); n]);
        let output = check(&[4], &[arg], TypeRef::Tuple(vec![var(4)]));
        if n == MAX_TYPE_REF_NODES - 2 {
            output.unwrap();
        } else {
            assert_eq!(output, Err(SubstitutionError::TypeNodeLimit));
        }
    }
}
