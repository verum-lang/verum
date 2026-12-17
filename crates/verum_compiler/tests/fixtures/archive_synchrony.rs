//! A body-free signature alone cannot establish synchrony.
use super::{consumer_errors, produce, publish};
use verum_types::core_metadata::encode_metadata;
use verum_vbc::types::PropertySet;

const PROVIDER: &str = r#"
    module archive.equalities;
    public fn reading() -> Int { 73 }
    public fn read_twice() -> Int { let one = reading(); reading() }
"#;

const CLIENT: &str = r#"
    module archive.client;
    mount archive.equalities.read_twice;
    fn local() -> Int { read_twice() }
    fn use_local() { let checked_read: fn() -> Int = local; }
"#;

#[test]
fn projecting_a_slot_pointer_is_synchronous_but_does_not_authorize_other_operations() {
    use verum_vbc::{Instruction, bytecode::decode_instructions, instruction::Opcode};

    let source = r#"
        module archive.equalities;
        @intrinsic("ctx_slot_get_pointer")
        fn read_slot(slot: Int) -> &unsafe Byte;
        public fn reading() -> Int {
            let pointer = read_slot(61);
            pointer as Int
        }
        public fn read_twice() -> Int { let one = reading(); reading() }
    "#;
    let mut module = produce(source, false);
    let id = module
        .find_function_by_name("archive.equalities.reading")
        .unwrap();
    let f = module.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    let end = start + f.bytecode_length as usize;
    let ops = decode_instructions(&module.bytecode[start..end]).unwrap();
    let index = ops
        .iter()
        .position(|op| matches!(op, Instruction::CvtToI { .. }))
        .unwrap();
    let metadata = publish(&module).unwrap();
    for eager in [false, true] {
        let issues = consumer_errors(&metadata, CLIENT, eager);
        assert!(issues.is_empty(), "{issues:?}");
    }
    // Same register layout, distinct operation. A declaration or source
    // signature cannot confer synchrony on a different archived instruction.
    let mut prefix = Default::default();
    verum_vbc::bytecode::encode_instructions(&ops[..index], &mut prefix);
    let offset = start + prefix.len();
    assert_eq!(module.bytecode[offset], Opcode::CvtToI as u8);
    module.bytecode[offset] = Opcode::CvtToF as u8;
    module.get_function_mut(id).unwrap().instructions = None;
    let metadata = publish(&module).unwrap();
    for eager in [false, true] {
        let issues = consumer_errors(&metadata, CLIENT, eager);
        assert!(issues.iter().any(|e| e.starts_with("E400")), "{issues:?}");
    }
}

#[test]
fn construction_uses_only_proved_synchronous_calls() {
    for interface in [true, false] {
        let metadata = publish(&produce(PROVIDER, interface)).expect("publish");
        for eager in [false, true] {
            let issues = consumer_errors(&metadata, CLIENT, eager);
            if interface {
                assert!(
                    issues.iter().any(|issue| issue.starts_with("E400")),
                    "{issues:?}"
                );
            } else {
                assert!(issues.is_empty(), "eager={eager} {issues:?}");
                let suspending = CLIENT.replace("fn local()", "async fn local()");
                let errors = consumer_errors(&metadata, &suspending, eager);
                assert!(
                    errors.iter().any(|issue| issue.starts_with("E400")),
                    "{errors:?}"
                );
            }
        }
    }
}

#[test]
fn a_suspending_or_missing_dependency_does_not_authorize_its_caller() {
    let mut provider = produce(PROVIDER, false);
    let id = provider
        .functions
        .iter()
        .find(|f| {
            provider
                .get_string(f.name)
                .is_some_and(|name| name.ends_with(".reading"))
        })
        .expect("callee")
        .id;
    let mut metadata = publish(&provider).expect("publish");
    assert_eq!(metadata.synchronous_bodies.len(), 2);
    let key = metadata.synchronous_bodies.keys().next().unwrap().clone();
    let old = metadata.synchronous_bodies.remove(&key).unwrap();
    metadata
        .synchronous_bodies
        .insert(("other".into(), key.1, key.2, key.3), old);
    assert!(encode_metadata(&metadata).is_err());
    provider.get_function_mut(id).unwrap().properties |= PropertySet::ASYNC;
    let metadata = publish(&provider).expect("callee with Async property");
    assert!(metadata.synchronous_bodies.is_empty());
    for eager in [false, true] {
        let errors = consumer_errors(&metadata, CLIENT, eager);
        assert!(
            errors.iter().any(|issue| issue.starts_with("E400")),
            "{errors:?}"
        );
    }
}

#[test]
fn implicit_prelude_keeps_the_builtin_but_lexical_assertions_have_their_own_bound() {
    use super::{parse, publish_in};
    use verum_common::Shared;
    use verum_types::{
        TypeChecker, core_metadata::CoreMetadata, module_projection::project_modules,
    };
    use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

    fn issues(metadata: &CoreMetadata, source: &str) -> verum_common::List<verum_common::Text> {
        let metadata = Shared::new(metadata.clone()).into_arc();
        let mut registry = verum_modules::ModuleRegistry::new();
        for module in project_modules(&metadata, None, |_| registry.allocate_id()).unwrap() {
            registry.register(module);
        }
        let mut checker = TypeChecker::new_with_core(metadata);
        checker.set_module_registry_direct(registry);
        checker.set_current_module_path("client");
        checker.register_primitives();
        checker.register_builtins();
        let mut ast = parse(source);
        checker.register_stdlib_types_for_module(&ast);
        verum_ast::prelude::inject_implicit_prelude_mount(&mut ast);
        let mut errors = checker.prepare_module_declarations(&ast);
        for item in &ast.items {
            if let Err(error) = checker.check_item(item) {
                errors.push(error);
            }
        }
        errors.extend(checker.take_deferred_errors());
        errors
            .iter()
            .chain(checker.diagnostic_sources())
            .map(|error| {
                format!(
                    "{} {error}",
                    error.to_diagnostic().code().unwrap_or("unclassified")
                )
                .into()
            })
            .collect()
    }

    let owner = verum_ast::prelude::IMPLICIT_PRELUDE;
    let prelude = parse(
        r#"module core.prelude;
        public fn assert(condition: Bool, msg: Text = "failed") {}"#,
    );
    let provider = VbcCodegen::with_config(CodegenConfig::new(owner))
        .compile_module(&prelude)
        .unwrap();
    let metadata = publish_in(owner, &provider).unwrap();
    let positive = issues(
        &metadata,
        "fn verify() { assert(true); } fn client_fn() { let action: fn() = verify; }",
    );
    assert!(positive.is_empty(), "{positive:?}");
    for source in [
        "fn client_fn(assert: async fn(Bool)) { let action: fn() = || assert(false); }",
        "fn client_fn(probe: async fn() -> Bool) { let action: fn() = || assert(probe()); }",
    ] {
        let negative = issues(&metadata, source);
        assert!(
            negative.iter().any(|issue| issue.starts_with("E400")),
            "{negative:?}"
        );
    }
}

#[test]
fn panic_text_retirement_in_an_archive_is_synchronous_only_with_checked_code() {
    let source = r#"
        module archive.equalities;
        public fn signal(message: Text) -> ! { @intrinsic("panic", message) }
        public fn located(message: Text, file: Text, line: Int, column: Int) -> ! {
            @intrinsic("panic_impl", message, file, line, column)
        }
    "#;
    let client = r#"
        module archive.client;
        mount archive.equalities.{signal, located};
        fn use_signal() {
            let first: fn() -> Int = || { signal("fail"); 73 };
            let second: fn() -> Int = || { located("fail", "client", 5, 4); 73 };
        }
    "#;
    let mut actual = produce(source, false);
    let metadata = publish(&actual).unwrap();
    let signature_only = publish(&produce(source, true)).unwrap();
    for eager in [false, true] {
        let issues = consumer_errors(&metadata, client, eager);
        assert!(issues.is_empty(), "eager={eager} {issues:?}");
        let errors = consumer_errors(&signature_only, client, eager);
        assert!(errors.iter().any(|e| e.starts_with("E400")), "{errors:?}");
    }
    let id = actual
        .functions
        .iter()
        .find(|f| {
            actual
                .get_string(f.name)
                .is_some_and(|name| name.ends_with(".signal"))
        })
        .unwrap()
        .id;
    actual.get_function_mut(id).unwrap().properties |= PropertySet::ASYNC;
    let changed = publish(&actual).unwrap();
    for eager in [false, true] {
        let errors = consumer_errors(&changed, client, eager);
        assert!(errors.iter().any(|e| e.starts_with("E400")), "{errors:?}");
    }
}

#[test]
fn exact_imported_edges_require_one_body_and_one_binding() {
    use verum_types::core_metadata::ArchiveSynchrony;
    use verum_vbc::{
        FunctionId, Instruction,
        bytecode::{decode_instructions, encode_instructions},
        stub_ranges,
    };

    let module = produce(PROVIDER, false);
    let mut metadata = publish(&module).unwrap();
    let callee = module
        .find_function_by_name("archive.equalities.reading")
        .unwrap();
    let caller = module
        .find_function_by_name("archive.equalities.read_twice")
        .unwrap();
    let label = module.get_function(callee).unwrap().name;
    for raw in [stub_ranges::STAGE3_BASE, stub_ranges::XMOD_FRESH_BAND_BASE] {
        for mutation in [
            "none",
            "unknown",
            "ambiguous",
            "suffix",
            "missing",
            "async",
            "collision",
        ] {
            let mut m = module.clone();
            let id = FunctionId(if mutation == "collision" {
                callee.0
            } else {
                raw
            });
            let f = m.get_function(caller).unwrap();
            let bytes = &m.bytecode[f.bytecode_offset as usize..][..f.bytecode_length as usize];
            let mut body = decode_instructions(bytes).unwrap();
            let mut changed = false;
            for op in &mut body {
                if let Instruction::Call { func_id, .. } = op {
                    assert_eq!(*func_id, callee.0);
                    *func_id = id.0;
                    changed = true;
                }
            }
            assert!(changed);
            let offset = m.bytecode.len();
            encode_instructions(&body, &mut m.bytecode);
            let length = m.bytecode.len() - offset;
            let f = m.get_function_mut(caller).unwrap();
            f.bytecode_offset = offset as u32;
            f.bytecode_length = length as u32;
            f.instructions = None;
            if mutation != "unknown" {
                let target = if mutation == "suffix" {
                    m.intern_string("reading")
                } else {
                    label
                };
                m.external_function_names.push((id, target));
            }
            match mutation {
                "ambiguous" => m.external_function_names.push((id, label)),
                "missing" => m.get_function_mut(callee).unwrap().has_source_body = false,
                "async" => m.get_function_mut(callee).unwrap().properties |= PropertySet::ASYNC,
                _ => {}
            }
            let mut proof = ArchiveSynchrony::default();
            proof.observe(&m);
            proof.publish(&mut metadata);
            for eager in [false, true] {
                let issues = consumer_errors(&metadata, CLIENT, eager);
                if mutation == "none" {
                    assert!(issues.is_empty(), "{raw} {issues:?}");
                } else {
                    assert!(
                        issues.iter().any(|e| e.starts_with("E400")),
                        "{raw} {mutation}: {issues:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn archived_text_copy_and_literal_do_not_prove_callback_dispatch() {
    use verum_types::core_metadata::ArchiveSynchrony;
    use verum_vbc::{
        Instruction, TypeId, TypeRef,
        bytecode::{decode_instructions, encode_instructions},
        module::Constant,
    };

    let provider = r#"
        module archive.equalities;
        public fn signal_at(msg: Text, file: Text, line: Int, column: Int) -> ! {
            @intrinsic("panic_impl", msg, file, line, column)
        }
        public fn signal(msg: Text) -> ! { signal_at(msg, "", 0, 0) }
        public fn notify(hook: fn()) { hook(); }
    "#;
    let client = r#"
        module archive.client;
        mount archive.equalities.signal;
        fn check() {
            let action: fn(Int) -> Int = |x: Int| -> Int {
                if x > 0 { x } else { signal("missing") }
            };
        }
    "#;
    let module = produce(provider, false);
    let mut metadata = publish(&module).unwrap();
    let id = module
        .find_function_by_name("archive.equalities.signal")
        .unwrap();
    let f = module.get_function(id).unwrap();
    let bytes = &module.bytecode[f.bytecode_offset as usize..][..f.bytecode_length as usize];
    let code = decode_instructions(bytes).unwrap();
    let constant = code
        .iter()
        .find_map(|op| match op {
            Instruction::LoadK { const_id, .. } => Some(*const_id as usize),
            _ => None,
        })
        .unwrap();
    assert!(matches!(module.constants[constant], Constant::String(_)));
    let clone = code
        .iter()
        .position(|op| {
            matches!(
                op,
                Instruction::CloneTyped {
                    type_ref: TypeRef::Concrete(TypeId::TEXT),
                    ..
                }
            )
        })
        .unwrap();
    for mutation in [
        "none",
        "callable",
        "unknown",
        "invalid_string",
        "different_constant",
        "missing",
        "suspends",
    ] {
        let mut m = module.clone();
        let mut changed = code.clone();
        match mutation {
            "invalid_string" => {
                m.constants[constant] = Constant::String(verum_vbc::types::StringId(u32::MAX))
            }
            "different_constant" => m.constants[constant] = Constant::Function(id),
            "unknown" => {
                if let Instruction::LoadK { const_id, .. } = changed
                    .iter_mut()
                    .find(|op| matches!(op, Instruction::LoadK { .. }))
                    .unwrap()
                {
                    *const_id = u32::MAX;
                }
            }
            "callable" => {
                if let Instruction::CloneTyped { type_ref, .. } = &mut changed[clone] {
                    let notify = m
                        .find_function_by_name("archive.equalities.notify")
                        .unwrap();
                    *type_ref = m.get_function(notify).unwrap().params[0].type_ref.clone();
                    assert!(matches!(type_ref, TypeRef::Function { .. }));
                }
            }
            "missing" => m.get_function_mut(id).unwrap().has_source_body = false,
            "suspends" => m.get_function_mut(id).unwrap().properties |= PropertySet::ASYNC,
            _ => {}
        }
        let offset = m.bytecode.len();
        encode_instructions(&changed, &mut m.bytecode);
        let length = m.bytecode.len() - offset;
        let f = m.get_function_mut(id).unwrap();
        f.bytecode_offset = offset as u32;
        f.bytecode_length = length as u32;
        f.instructions = None;
        let mut graph = ArchiveSynchrony::default();
        graph.observe(&m);
        graph.publish(&mut metadata);
        for eager in [false, true] {
            let got = consumer_errors(&metadata, client, eager);
            if mutation == "none" {
                assert!(got.is_empty(), "{got:?}");
            } else {
                assert!(
                    got.iter().any(|err| err.starts_with("E400")),
                    "{mutation}: {got:?}"
                );
            }
        }
    }
}
