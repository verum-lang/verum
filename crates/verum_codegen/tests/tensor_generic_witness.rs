//! A retained generic template and a concrete caller have independent
//! obligations. A numerical representation cannot come from the output dtype.
#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;

use verum_codegen::llvm::{
    LlvmLoweringError, LoweringConfig, VbcToLlvmLowering,
    verum_llvm::{context::Context, values::AnyValue},
};
use verum_common::Text;
use verum_vbc::{
    Instruction, Reg, VbcModule,
    instruction::RegRange,
    types::{TypeParamId, TypeRef},
};

const NAME: &str = "core.math.tensor.materialize";

fn image(declaration: &str) -> VbcModule {
    let source = format!(
        "fn {declaration}, shape: &[USize], dtype: Int) -> TensorStorage {{
            @vbc(TENSOR_FROM_SLICE, data, shape, dtype)
        }}"
    );
    let module = joined_task::module_from_units("math/tensor.vr TensorStorage", "math/tensor.vr", &source, &[]);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let mut wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for function in &mut wire.functions {
        let start = function.bytecode_offset as usize;
        let mut ops = verum_vbc::bytecode::decode_instructions(
            &wire.bytecode[start..start + function.bytecode_length as usize],
        )
        .unwrap();
        verum_vbc::bytecode::jump_offsets_to_instr_indices(&mut ops);
        function.instructions = Some(ops);
    }
    wire
}

fn lower(module: &VbcModule) -> Result<Text, LlvmLoweringError> {
    let ctx = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &ctx,
        LoweringConfig::debug("tensor_generic_witness").with_debug_info(false),
    );
    lowering.lower_module(module)?;
    lowering.module().verify().unwrap();
    Ok(lowering
        .module()
        .get_function(NAME)
        .unwrap()
        .print_to_string()
        .to_string()
        .into())
}

#[test]
fn unresolved_method_witness_does_not_lower_a_dead_tensor_read() {
    let mut generic = image("materialize<T>(data: &[T]");
    let id = generic.find_function_by_name(NAME).unwrap();
    let method_id = generic.intern_string("core.collections.slice.Slice.len").0;
    let body = generic
        .get_function_mut(id)
        .unwrap()
        .instructions
        .as_mut()
        .unwrap();
    // A minimal source image does not include the collections implementation.
    body.insert(
        0,
        Instruction::CallM {
            dst: Reg(3),
            receiver: Reg(0),
            method_id,
            args: RegRange::new(Reg(1), 0),
        },
    );
    for prefix in [
        Instruction::SetCallWitness {
            type_args: vec![TypeRef::Generic(TypeParamId(0))],
        },
        Instruction::BindMethodReceiver {
            type_ref: TypeRef::Generic(TypeParamId(0)),
        },
        Instruction::BindProtocolReceiver {
            receiver: TypeRef::Concrete(verum_vbc::types::TypeId::INT),
            application: TypeRef::Generic(TypeParamId(0)),
        },
    ] {
        let mut candidate = generic.clone();
        candidate.get_function_mut(id).unwrap().instructions.as_mut().unwrap().insert(0, prefix);
        let ir = lower(&candidate).unwrap();
        assert!(ir.contains("verum_panic") && ir.contains("unreachable"), "{ir}");
        assert!(!ir.contains("verum_tensor_from_sequence"), "{ir}");
    }
}

#[test]
fn live_tensor_input_still_requires_concrete_numeric_evidence() {
    for declaration in ["materialize<T>(data: &[T]", "materialize(data: &[USize]"] {
        assert!(
            matches!(
                lower(&image(declaration)),
                Err(LlvmLoweringError::UnsupportedInstruction(reason))
                    if reason.contains("established numeric element type")
            ),
            "{declaration}"
        );
    }
    for declaration in ["materialize(data: &[Float]", "materialize(data: &[Float32]"] {
        let ir = lower(&image(declaration)).unwrap();
        assert!(ir.contains("verum_tensor_from_sequence"), "{ir}");
    }
}
