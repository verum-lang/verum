//! T5507. Monomorphization owns the native input but must isolate all other readers.
use super::VbcMonomorphizationPhase;
use crate::phases::{
    CompilationPhase, ExecutionTier, LanguageProfile, OptimizationLevel, PhaseContext, PhaseData,
    PhaseInput, VbcModuleData, VbcTierStats, VerifyMode,
};
use std::sync::Arc;
use verum_vbc::{
    bytecode::encode_instructions_with_fixup,
    instruction::{Instruction, Reg},
    module::{FunctionDescriptor, VbcModule},
    types::{TypeId, TypeParamId, TypeRef},
};

fn program() -> VbcModule {
    let mut module = VbcModule::new("client".into());
    let body = vec![
        Instruction::LoadI {
            dst: Reg(0),
            value: 7,
        },
        Instruction::Ret { value: Reg(0) },
    ];
    let length = encode_instructions_with_fixup(&body, &mut module.bytecode);
    let mut entry = FunctionDescriptor::new(module.strings.intern("client.main"));
    entry.return_type = TypeRef::Concrete(TypeId::INT);
    entry.bytecode_length = length as u32;
    entry.instructions = Some(body);
    entry.register_count = 1;
    module.add_function(entry);
    let mut declaration = FunctionDescriptor::new(module.strings.intern("generic"));
    declaration.return_type = TypeRef::Generic(TypeParamId(0));
    module.add_function(declaration);
    module
}

#[test]
fn unique_program_keeps_the_descriptor_instruction_and_bytecode_allocations() {
    let input = Arc::new(program());
    assert!(!input.bytecode.is_empty());
    let descriptors = input.functions.as_ptr();
    let body = input.functions[0].instructions.as_ref().unwrap().as_ptr();
    let bytes = input.bytecode.as_ptr();

    let output = VbcMonomorphizationPhase::new()
        .without_cache()
        .monomorphize_program(input, Some("client.main"))
        .unwrap();

    assert_eq!(output.functions.as_ptr(), descriptors);
    assert_eq!(
        output.functions[0].instructions.as_ref().unwrap().as_ptr(),
        body
    );
    assert_eq!(output.bytecode.as_ptr(), bytes);
    assert!(!output.functions[0].is_generic);
    assert!(output.functions[1].is_generic);
}

#[test]
fn recovery_does_not_change_shared_or_borrowed_inputs() {
    let original = Arc::new(program());
    let mut phase = VbcMonomorphizationPhase::new().without_cache();
    let shared = phase
        .monomorphize_program(Arc::clone(&original), Some("client.main"))
        .unwrap();
    let borrowed = phase.monomorphize(&original).unwrap();
    assert!(!original.functions[1].is_generic);
    for result in [shared, borrowed] {
        assert!(result.functions[1].is_generic);
        assert_eq!(result.bytecode, original.bytecode);
        assert_ne!(result.functions.as_ptr(), original.functions.as_ptr());
    }
}

#[test]
fn consuming_phase_preserves_tier_stats_and_input_storage() {
    let module = program();
    let descriptors = module.functions.as_ptr();
    let payload = VbcModuleData {
        module,
        tier_stats: VbcTierStats {
            tier0_refs: 2,
            tier1_refs: 3,
            tier2_refs: 5,
            promotion_rate: 0.25,
        },
    };
    let input = PhaseInput {
        data: PhaseData::Vbc([payload].into_iter().collect()),
        context: PhaseContext {
            profile: LanguageProfile::Application,
            target_tier: ExecutionTier::Aot,
            verify_mode: VerifyMode::Auto,
            opt_level: OptimizationLevel::O0,
        },
    };
    let result = VbcMonomorphizationPhase::new()
        .without_cache()
        .execute(input)
        .unwrap();
    let PhaseData::Vbc(outputs) = result.data else {
        panic!("expected VBC output");
    };
    assert_eq!(outputs.len(), 1);
    assert_eq!(outputs[0].module.functions.as_ptr(), descriptors);
    let stats = &outputs[0].tier_stats;
    assert_eq!(
        (stats.tier0_refs, stats.tier1_refs, stats.tier2_refs),
        (2, 3, 5)
    );
    assert_eq!(stats.promotion_rate, 0.25);
}

#[test]
fn owned_program_still_rejects_missing_entry_and_damaged_code() {
    let mut broken = program();
    broken.functions[0].instructions = None;
    broken.bytecode.pop();
    for (module, entry, message) in [
        (program(), "other.main", "cannot resolve project entry"),
        (broken, "client.main", "exceeds module bytecode"),
    ] {
        let errors = VbcMonomorphizationPhase::new()
            .without_cache()
            .monomorphize_program(Arc::new(module), Some(entry))
            .unwrap_err();
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].code(), Some("E0801"));
        assert!(errors[0].message().contains(message), "{errors:?}");
    }
}
