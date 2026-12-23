//! Generic equality needs evidence for the operands at this program point.
use verum_vbc::{
    bytecode::{decode_instructions, encode_instructions_with_fixup},
    instruction::{CompareOp, Instruction as I, Reg},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    mono::{BytecodeSpecializer, InstantiationGraph, TypeSubstitution},
    types::{TypeId, TypeParamId, TypeRef},
};

fn comparison(protocol_id: u32) -> I {
    I::CmpG {
        eq: true,
        dst: Reg(4),
        a: Reg(2),
        b: Reg(1),
        protocol_id,
    }
}

fn specialize(parameters: [TypeRef; 2], first: I, second: I, protocol_id: u32) -> I {
    let mut module = VbcModule::new("compare".into());
    let mut function = FunctionDescriptor::new(module.intern_string("probe"));
    function.id = FunctionId(0);
    function.register_count = 5;
    function.return_type = TypeRef::Concrete(TypeId::BOOL);
    for ty in parameters
        .into_iter()
        .chain([TypeRef::Concrete(TypeId::BOOL)])
    {
        function.params.push(ParamDescriptor {
            type_ref: ty,
            ..Default::default()
        });
    }
    encode_instructions_with_fixup(
        &[
            first,
            second,
            comparison(protocol_id),
            I::Ret { value: Reg(4) },
        ],
        &mut module.bytecode,
    );
    function.bytecode_length = module.bytecode.len() as u32;
    module.functions.push(function);
    module.header.function_table_count = 1;
    let mut substitution = TypeSubstitution::empty();
    substitution.bind(TypeParamId(0), TypeRef::Concrete(TypeId::F32));
    substitution.bind(TypeParamId(0x8000), TypeRef::Concrete(TypeId::INT));
    let graph = InstantiationGraph::new();
    let body = BytecodeSpecializer::new(&module, &substitution, &graph)
        .specialize(&module.functions[0], &[])
        .unwrap();
    decode_instructions(&body.bytecode).unwrap()[2].clone()
}

fn copy_left() -> I {
    I::Mov {
        dst: Reg(2),
        src: Reg(0),
    }
}

#[test]
fn numeric_specialization_requires_matching_current_operands() {
    let float = TypeRef::Generic(TypeParamId(0));
    let integer = TypeRef::Generic(TypeParamId(0x8000));
    assert!(matches!(
        specialize([float.clone(), float.clone()], copy_left(), I::Nop, 0),
        I::CmpF {
            op: CompareOp::Eq,
            ..
        }
    ));
    assert!(matches!(
        specialize([integer.clone(), integer.clone()], copy_left(), I::Nop, 0),
        I::CmpI {
            op: CompareOp::Eq,
            ..
        }
    ));
    assert_eq!(
        specialize([integer, float.clone()], copy_left(), I::Nop, 0),
        comparison(0)
    );
    assert_eq!(
        specialize(
            [float.clone(), float.clone()],
            copy_left(),
            I::LoadI {
                dst: Reg(2),
                value: 7
            },
            0
        ),
        comparison(0)
    );
    assert_eq!(
        specialize([float.clone(), float.clone()], copy_left(), I::Nop, 19),
        comparison(19)
    );
}

#[test]
fn unrelated_numeric_bindings_cannot_erase_text_equality_or_cross_a_join() {
    let text = TypeRef::Concrete(TypeId::TEXT);
    assert_eq!(
        specialize([text.clone(), text], copy_left(), I::Nop, 0),
        comparison(0)
    );
    let float = TypeRef::Generic(TypeParamId(0));
    // On the taken edge r2 retains the condition, not the copied value.
    assert_eq!(
        specialize(
            [float.clone(), float],
            I::JmpIf {
                cond: Reg(2),
                offset: 2
            },
            copy_left(),
            0
        ),
        comparison(0)
    );
}
