//! Checked source copies must be local to one lowering, including in a reused session.
use super::{CodegenInputs, CompilationPipeline};
use crate::{CompilerOptions, Session};
use std::sync::Arc;
use verum_ast::{
    FunctionDecl, ItemKind, Module,
    source_signature::{PureWriteEvidence, pure_write_evidence},
};
use verum_fast_parser::VerumParser;
use verum_vbc::{
    codegen::VbcCodegen, deserialize::deserialize_module_validated, serialize::serialize_module,
};

fn parsed(session: &Session, owner: &str, body: &str) -> Arc<Module> {
    let source = format!("module {owner}; {body}");
    let id = session
        .load_source_string(&source, format!("{owner}.vr").into())
        .unwrap();
    let module = VerumParser::new().parse_module_str(&source, id).unwrap();
    session.cache_module(id, module.clone());
    Arc::new(module)
}

fn function(module: &Module) -> &FunctionDecl {
    for item in &module.items {
        if let ItemKind::Function(function) = &item.kind {
            return function;
        }
    }
    panic!("missing fixture function")
}

fn assert_publishable(module: &Module) {
    assert_eq!(
        pure_write_evidence(function(module)),
        Some(PureWriteEvidence::Body)
    );
    let image = VbcCodegen::new().compile_module(module).unwrap();
    let wire = serialize_module(&image).unwrap();
    deserialize_module_validated(&wire).unwrap();
}

const QUERY: &str = r#"meta fn query<T>() -> Bool { @intrinsic("target_has_atomic", T) }"#;

#[test]
fn native_frontend_preserves_checked_bodies_without_stamping_parsed_modules() {
    let mut session = Session::new(CompilerOptions::default());
    let original = parsed(&session, "alpha", QUERY);
    let sibling = parsed(&session, "bravo", "pure fn answer() -> Int { 73 }");
    let mut pipeline = CompilationPipeline::new(&mut session);
    pipeline
        .project_modules
        .insert("bravo".into(), Arc::clone(&sibling));
    let mut entry = original.as_ref().clone();
    let siblings = pipeline.check_codegen_unit(&mut entry).unwrap();
    let sources = pipeline
        .materialize_codegen_sources(&entry, CodegenInputs::Project(siblings))
        .unwrap();
    assert_publishable(&sources.entry);
    assert_eq!(sources.siblings.len(), 1);
    assert_publishable(&sources.siblings[0]);
    for parsed in [&original, &sibling] {
        let cached = pipeline.session.get_module(parsed.file_id).unwrap();
        assert_eq!(pure_write_evidence(function(parsed)), None);
        assert_eq!(pure_write_evidence(function(&cached)), None);
    }
}

#[test]
fn runtime_entry_does_not_inherit_sibling_evidence_at_matching_offsets() {
    let mut session = Session::new(CompilerOptions::default());
    let entry = parsed(&session, "alpha", QUERY);
    let sibling = parsed(&session, "bravo", QUERY);
    let (a, b) = (function(&entry).span, function(&sibling).span);
    assert_eq!((a.start, a.end), (b.start, b.end));
    assert_ne!(a.file_id, b.file_id);
    let mut pipeline = CompilationPipeline::new(&mut session);
    pipeline.project_modules.insert("bravo".into(), sibling);
    let siblings = pipeline.check_loaded_project_siblings(&entry).unwrap();
    let sources = pipeline
        .materialize_codegen_sources(&entry, CodegenInputs::Project(siblings))
        .unwrap();
    assert_publishable(&sources.siblings[0]);
    assert_eq!(pure_write_evidence(function(&sources.entry)), None);
    let unchecked = VbcCodegen::new().compile_module(&sources.entry).unwrap();
    let error = serialize_module(&unchecked).expect_err("unchecked entry was published");
    assert!(error.to_string().contains("pure write evidence"), "{error}");
}

#[test]
fn sibling_failure_leaves_entry_and_prior_siblings_uncommitted() {
    let mut session = Session::new(CompilerOptions::default());
    let mut entry = parsed(&session, "alpha", QUERY).as_ref().clone();
    let valid = parsed(&session, "bravo", "pure fn answer() -> Int { 73 }");
    let invalid = parsed(&session, "delta", "pure fn invalid() -> Int { false }");
    let mut pipeline = CompilationPipeline::new(&mut session);
    pipeline
        .project_modules
        .insert("bravo".into(), Arc::clone(&valid));
    pipeline.project_modules.insert("delta".into(), invalid);
    assert!(pipeline.check_codegen_unit(&mut entry).is_err());
    assert!(pipeline.session.has_errors());
    assert_eq!(pure_write_evidence(function(&entry)), None);
    assert_eq!(pure_write_evidence(function(&valid)), None);
}

#[test]
fn replacing_a_checked_sibling_at_the_same_path_and_file_id_is_rejected() {
    let mut session = Session::new(CompilerOptions::default());
    let entry = parsed(&session, "alpha", QUERY);
    let sibling = parsed(&session, "bravo", "pure fn answer() -> Int { 73 }");
    let mut pipeline = CompilationPipeline::new(&mut session);
    pipeline
        .project_modules
        .insert("bravo".into(), Arc::clone(&sibling));
    let siblings = pipeline.check_loaded_project_siblings(&entry).unwrap();
    let replacement = VerumParser::new()
        .parse_module_str(
            "module bravo; pure fn answer() -> Int { 19 }",
            sibling.file_id,
        )
        .unwrap();
    assert_eq!(function(&sibling).span, function(&replacement).span);
    pipeline
        .project_modules
        .insert("bravo".into(), Arc::new(replacement));
    let error = pipeline
        .materialize_codegen_sources(&entry, CodegenInputs::Project(siblings))
        .err()
        .expect("stale sibling check accepted");
    assert!(
        error
            .to_string()
            .contains("source changed after checking sibling bravo"),
        "{error}"
    );
}
