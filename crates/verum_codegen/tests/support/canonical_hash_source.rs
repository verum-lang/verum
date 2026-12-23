//! Complete selected declarations for the actual scalar Hash/default contract.
//! This is a focused dependency closure, not whole-standard-library admission.
use verum_common::Text;

/// This partial image imports two pure slice operations. Check their actual
/// bodies together before serializing either the root or qualified fixture.
pub fn compile(source: &str) -> verum_vbc::VbcModule {
    use verum_ast::{ItemKind, decl::ImplItemKind, source_signature::needs_pure_write_evidence};
    let mut ast = verum_fast_parser::Parser::new(source)
        .parse_module()
        .unwrap();
    let mut suppliers = ast.clone();
    suppliers.items.retain_mut(|item| match &mut item.kind {
        ItemKind::Function(f) => needs_pure_write_evidence(f),
        ItemKind::Impl(decl) => {
            decl.items.retain(|entry| {
                matches!(
                    &entry.kind, ImplItemKind::Function(f) if needs_pure_write_evidence(f)
                )
            });
            !decl.items.is_empty()
        }
        _ => false,
    });
    if !suppliers.items.is_empty() {
        let mut checker = verum_types::TypeChecker::new();
        checker.register_primitives();
        checker.register_builtins();
        let mut errors = verum_common::List::new();
        let declarations = checker.with_prepared_module(&suppliers, |checker| {
            errors.extend(checker.check_prepared_module_bodies(&suppliers));
        });
        errors.extend(declarations);
        errors.extend(checker.take_deferred_errors());
        assert!(errors.is_empty(), "{errors:?}");
        let diagnostics = checker.diagnostic_sources();
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        checker.commit_resolved_call_targets(&mut ast);
    }
    verum_vbc::codegen::VbcCodegen::new()
        .compile_module(&ast)
        .expect("source VBC")
}

pub fn canonical_hash_source() -> Text {
    let protocols = include_str!("../../../../core/base/protocols.vr");
    let start = protocols
        .find("public type Hash is protocol")
        .expect("Hash source");
    let end = protocols
        .find("// Clone Protocol")
        .expect("following protocol");
    let mut source = Text::from(&protocols[start..end]);
    let primitives = include_str!("../../../../core/base/primitives.vr");
    for declaration in ["implement Hash for Int {", "implement Hash for () {"] {
        let start = primitives.find(declaration).expect("primitive Hash source");
        let end = start + primitives[start..].find("\n}\n").expect("impl end") + 3;
        source.push_str(&primitives[start..end]);
    }
    source.push_str(" implement Int { ");
    for signature in [
        "public fn wrapping_mul(self, rhs: Int)",
        "public fn rotate_left(self, n: Int)",
    ] {
        let start = primitives
            .find(signature)
            .expect("hasher primitive dependency");
        let end = start + primitives[start..].find("\n    }").expect("method end") + 6;
        source.push_str(&primitives[start..end]);
    }
    source.push_str(" }");

    // DefaultHasher.write calls the actual slice extension. Keep the whole
    // selected method and its registered primitive, not a test replacement.
    let slices = include_str!("../../../../core/collections/slice.vr");
    let start = slices
        .find("implement<T> [T] {")
        .expect("slice implementation");
    let end = start
        + slices[start..]
            .find("    /// Check if slice is empty.")
            .expect("next method");
    source.push_str(&slices[start..end]);
    source.push_str(" } ");
    let memory = include_str!("../../../../core/intrinsics/memory.vr");
    let start = memory
        .find("public pure fn slice_len<T>(")
        .expect("registered slice primitive");
    let end = start + memory[start..].find('\n').expect("intrinsic end");
    source.push_str(&memory[start..end]);
    source
}
