use super::*;
use crate::instruction::Instruction;
use crate::module::SourceDefinitionIdentity;

fn body(module: &mut VbcModule, ordinal: u32, owner: &str, scope: u8) {
    let mut desc = FunctionDescriptor::new(module.intern_string("edit"));
    desc.id = FunctionId(ordinal);
    desc.origin_module = Some(module.intern_string(owner));
    desc.has_source_body = true;
    desc.source_definition = Some(SourceDefinitionIdentity {
        version: 1,
        digest: [7; 32],
        implementation_scope: Some([scope; 32]),
    });
    desc.bytecode_offset = module.bytecode.len() as u32;
    crate::bytecode::encode_instruction(&Instruction::RetV, &mut module.bytecode);
    desc.bytecode_length = module.bytecode.len() as u32 - desc.bytecode_offset;
    module.functions.push(desc);
}

#[test]
fn legacy_ordinals_respect_committed_and_same_batch_identities() {
    let mut linker = VbcLinker::new("aarch64-apple-darwin");
    let mut prefix = VbcModule::new("prefix".into());
    body(&mut prefix, 0, "left", 1);
    linker.add_user_module(prefix).unwrap();

    let mut a = VbcModule::new("a".into());
    body(&mut a, 4, "left", 1);
    body(&mut a, 8, "right", 1);
    body(&mut a, 9, "left", 2);
    let mut b = VbcModule::new("b".into());
    body(&mut b, 4, "left", 1);
    body(&mut b, 6, "right", 1);
    body(&mut b, 9, "left", 3);
    let batch = [a, b];
    let predicted = linker.populate_archive_wide_remap(&batch).unwrap();
    let ids = &predicted.legacy_function_ids;
    assert_eq!(ids.len(), 4);
    assert_eq!(ids[&4], Some(FunctionId(0)));
    assert_eq!(ids[&6], Some(FunctionId(1)));
    assert_eq!(ids[&8], Some(FunctionId(1)));
    assert_eq!(ids[&9], None);
    assert_eq!(linker.dedup_functions.len(), 1);
    for module in &batch {
        linker.append_with_fallback(module, &predicted).unwrap();
    }
    let merged = linker.finalize();
    assert_eq!(merged.functions.len(), 4);
    for (index, (owner, scope)) in [("left", 1), ("right", 1), ("left", 2), ("left", 3)]
        .into_iter()
        .enumerate()
    {
        let descriptor = &merged.functions[index];
        assert_eq!(descriptor.id, FunctionId(index as u32));
        assert_eq!(
            merged.get_string(descriptor.origin_module.unwrap()),
            Some(owner)
        );
        assert_eq!(
            descriptor.source_definition.unwrap().implementation_scope,
            Some([scope; 32])
        );
    }
}

#[test]
fn failed_slot_prediction_cannot_publish_a_partial_identity() {
    // Exercise u32 exhaustion without allocating a synthetic 4-billion-function module.
    let Ok(past_end) = usize::try_from(u64::from(u32::MAX) + 1) else {
        return;
    };
    let linker = VbcLinker::new("aarch64-apple-darwin");
    let mut user = VbcModule::new("user".into());
    body(&mut user, 4, "left", 1);
    body(&mut user, 5, "left", 1);
    body(&mut user, 6, "right", 1);
    let inputs = [user];
    assert!(matches!(
        linker.predict_legacy_functions(&inputs, past_end - 1),
        Err(LinkError::DanglingReference {
            kind: "function table overflow",
            source_id: 6
        })
    ));
    assert!(linker.dedup_functions.is_empty());
    let retried = linker.predict_legacy_functions(&inputs, 0).unwrap();
    assert_eq!(retried[&4], Some(FunctionId(0)));
    assert_eq!(retried[&5], Some(FunctionId(0)));
    assert_eq!(retried[&6], Some(FunctionId(1)));
}
