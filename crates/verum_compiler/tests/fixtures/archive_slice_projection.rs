//! Only the actual selected generic slice projection may inherit synchrony.
use super::check_client;
use std::sync::Arc;
use verum_common::Text;
use verum_types::core_metadata::{ArchiveSynchrony, CoreMetadata};
use verum_vbc::{
    Instruction, Mutability, TypeId, TypeRef, VbcModule,
    bytecode::{decode_instructions, encode_instructions},
};

const METHOD: &str = "core.collections.slice.Slice.len";
const LEAF: &str = "core.intrinsics.memory.slice_len";
const CLIENT: &str = r#"module consumer;
    fn inspect(bytes: &[Byte]) -> Int {
        let read: fn(&[Byte]) -> Int = fn(x: &[Byte]) -> Int { x.len() };
        read(bytes)
    }"#;

fn verify(metadata: &mut Arc<CoreMetadata>, modules: &[&VbcModule], expected: bool, reason: &str) {
    let mut graph = ArchiveSynchrony::default();
    for module in modules {
        graph.observe(module);
    }
    graph.publish(Arc::make_mut(metadata));
    let descriptor = metadata.functions.get(&Text::from(METHOD)).unwrap();
    let site = descriptor.source_signature.as_ref().unwrap().span;
    let key = (
        "core.collections.slice".into(),
        site.file_id.raw(),
        site.start,
        site.end,
    );
    assert_eq!(
        metadata.synchronous_bodies.contains_key(&key),
        expected,
        "{reason}"
    );
}

#[test]
fn the_archived_slice_method_needs_both_exact_bodies_and_the_checked_handoff() {
    let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive().unwrap();
    let mut metadata = verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().unwrap();
    let mut methods = archive.load_module("core.collections").unwrap();
    let mut leaves = archive.load_module("core.intrinsics").unwrap();
    let method = methods.find_function_by_name(METHOD).unwrap();
    let leaf = leaves.find_function_by_name(LEAF).unwrap();
    let original = methods.get_function(method).unwrap().clone();
    let start = original.bytecode_offset as usize;
    let body =
        decode_instructions(&methods.bytecode[start..start + original.bytecode_length as usize])
            .unwrap();
    let [_, Instruction::CallG { func_id, .. }, _, _] = body.as_slice() else {
        panic!("positive control requires the selected generic call, got {body:?}")
    };
    let selected = methods
        .external_function_names
        .iter()
        .find(|(id, _)| id.0 == *func_id)
        .copied()
        .unwrap();
    assert_eq!(methods.get_string(selected.1), Some(LEAF));
    verify(
        &mut metadata,
        &[&methods, &leaves],
        true,
        "declared slice projection",
    );
    {
        let check = check_client(&metadata);
        for source in [
            CLIENT.to_owned(),
            CLIENT
                .replace("fn inspect(", "fn inspect<T>(")
                .replace("[Byte]", "[T]"),
        ] {
            let found = check(&source);
            assert!(found.is_empty(), "{source}: {found:?}");
        }
        let bad = CLIENT
            .replace("fn inspect(", "fn inspect(op: async fn() -> Int, ")
            .replace("x.len()", "op()");
        let found = check(&bad);
        assert!(
            found.iter().any(|error| error.starts_with("E400")),
            "{found:?}"
        );
    }
    verify(&mut metadata, &[&methods], false, "missing callee");
    let found = check_client(&metadata)(CLIENT);
    assert!(
        found.iter().any(|error| error.starts_with("E400")),
        "{found:?}"
    );
    verify(
        &mut metadata,
        &[&methods, &leaves, &leaves],
        false,
        "duplicate definition",
    );
    methods.external_function_names.push(selected);
    verify(
        &mut metadata,
        &[&methods, &leaves],
        false,
        "duplicate import identity",
    );
    methods.external_function_names.pop();

    for reason in [
        "missing borrow receipt",
        "wrong receiver",
        "wrong projected type",
        "mutable slice",
        "generic witness",
    ] {
        let altered = methods.get_function_mut(method).unwrap();
        match reason {
            "missing borrow receipt" => altered.value_uses = None,
            "wrong receiver" => altered.source_receiver = None,
            "wrong projected type" => {
                altered.semantic_return = Some(TypeRef::Concrete(TypeId::BOOL))
            }
            "mutable slice" => {
                let TypeRef::Reference { mutability, .. } =
                    altered.semantic_params.as_mut().unwrap()[0]
                        .as_mut()
                        .unwrap()
                else {
                    panic!("slice reference")
                };
                *mutability = Mutability::Mutable;
            }
            "generic witness" => {
                let mut changed = body.clone();
                let Instruction::CallG { type_args, .. } = &mut changed[1] else {
                    unreachable!()
                };
                type_args[0] = TypeRef::Concrete(TypeId::BOOL);
                let offset = methods.bytecode.len();
                encode_instructions(&changed, &mut methods.bytecode);
                let size = methods.bytecode.len() - offset;
                let declaration = methods.get_function_mut(method).unwrap();
                declaration.bytecode_offset = offset as u32;
                declaration.bytecode_length = size as u32;
            }
            _ => unreachable!(),
        }
        verify(&mut metadata, &[&methods, &leaves], false, reason);
        *methods.get_function_mut(method).unwrap() = original.clone();
    }
    let old = leaves.get_function(leaf).unwrap().clone();
    leaves.get_function_mut(leaf).unwrap().has_source_body = false;
    verify(
        &mut metadata,
        &[&methods, &leaves],
        false,
        "missing leaf body",
    );
    *leaves.get_function_mut(leaf).unwrap() = old;
    let key = Text::from(METHOD);
    let declaration = Arc::make_mut(&mut metadata)
        .functions
        .get_mut(&key)
        .unwrap();
    let owner = declaration.parent_type.replace("Unrelated".into());
    verify(
        &mut metadata,
        &[&methods, &leaves],
        false,
        "wrong catalogue in metadata",
    );
    Arc::make_mut(&mut metadata)
        .functions
        .get_mut(&key)
        .unwrap()
        .parent_type = owner;
    verify(
        &mut metadata,
        &[&leaves, &methods],
        true,
        "restored in opposite load order",
    );
}
