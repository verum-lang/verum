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
fn archived_scalar_sum_checks_both_short_circuit_paths() {
    use std::sync::OnceLock;
    use verum_types::core_metadata::{ProjectionArchive, TypeDescriptorKind};
    use verum_vbc::{
        Instruction::*, Reg,
        archive::{ArchiveBuilder, VbcArchive},
        bytecode,
        value_use::ValueUsePlan,
    };

    const SOURCE: &str = r#"
        module archive.equalities;
        public type Choice<T> is Absent | Present(T);
        public fn convert<S,D>(v:S) -> D { @intrinsic("transmute", v) }
        public fn read_slot(n:Int) -> Int { n }
        public fn occupied(n:Int) -> Bool { n != 0 }
        public fn fetch<T>(slot:Int) -> Choice<T> {
            let raw = read_slot(slot);
            if raw == 0 && !occupied(slot) {
                Choice.Absent
            } else {
                Choice.Present(convert<Int,T>(raw))
            }
        }
    "#;
    const CLIENT: &str = r#"
        module archive.client;
        mount archive.equalities.{Choice, fetch};
        fn install() { let action: fn() -> Choice<Int> = || fetch<Int>(61); }
    "#;

    fn loader<const N: usize>() -> Option<&'static VbcArchive> {
        static FIXTURES: [OnceLock<VbcArchive>; 5] = [const { OnceLock::new() }; 5];
        Some(FIXTURES[N].get_or_init(|| {
            let mut module = produce(SOURCE, false);
            let id = module
                .find_function_by_name("archive.equalities.fetch")
                .unwrap();
            let f = module.get_function(id).unwrap();
            let start = f.bytecode_offset as usize;
            let end = start + f.bytecode_length as usize;
            let mut ops = bytecode::decode_instructions(&module.bytecode[start..end]).unwrap();
            bytecode::jump_offsets_to_instr_indices(&mut ops);
            let left = ops
                .iter()
                .position(|op| matches!(op, JmpNot { .. }))
                .unwrap();
            let right = ops
                .iter()
                .rposition(|op| matches!(op, JmpNot { .. }))
                .unwrap();
            let JmpNot { cond, offset } = ops[left] else {
                unreachable!()
            };
            assert_eq!(left + offset as usize, right);
            assert!(matches!(ops[right], JmpNot { cond: c, .. } if c == cond));
            let test = (left + 1..right)
                .find(|&i| matches!(ops[i], Call { .. }))
                .unwrap();
            let mut inserted = None;
            match N {
                0 => {}
                1 | 4 => {
                    // The predicate can read the always-live parameter directly.
                    // Use a fresh scalar instead. Its sole definition either
                    // dominates the split or is skipped by the left operand.
                    let fresh = Reg(f.register_count);
                    assert!(fresh.0 < 64);
                    let cast = ops
                        .iter()
                        .position(|op| matches!(op, CallG { .. }))
                        .unwrap();
                    assert!(right < cast - 1);
                    let (Mov { dst, src }, CallG { args, .. }) = (&ops[cast - 1], &ops[cast]) else {
                        unreachable!()
                    };
                    assert_eq!((*dst, args.count), (args.start, 1));
                    let copy = Mov { dst: fresh, src: *src };
                    ops[cast - 1] = Mov { dst: *dst, src: fresh };
                    let position = if N == 1 {
                        let JmpNot { offset, .. } = &mut ops[left] else {
                            unreachable!()
                        };
                        *offset += 1;
                        left + 1
                    } else {
                        left
                    };
                    ops.insert(position, copy);
                    inserted = Some(position);
                }
                2 => {
                    // An earlier comparison retired this temporary.
                    let dead = ops[..left]
                        .iter()
                        .rev()
                        .find_map(|op| match op {
                            DropTyped { src, .. } => Some(*src),
                            _ => None,
                        })
                        .unwrap();
                    let Call { args, .. } = &mut ops[test] else {
                        unreachable!()
                    };
                    args.start = dead;
                }
                3 => {
                    // Redirect the skip onto the instruction after the join.
                    let JmpNot { offset, .. } = &mut ops[left] else {
                        unreachable!()
                    };
                    *offset += 1;
                }
                _ => unreachable!(),
            }
            let mut bytes = Default::default();
            bytecode::encode_instructions_with_fixup(&ops, &mut bytes);
            let offset = module.append_bytecode(&bytes);
            let f = module.get_function_mut(id).unwrap();
            f.instructions = None;
            f.bytecode_offset = offset;
            f.bytecode_length = bytes.len() as u32;
            if let Some(position) = inserted {
                f.register_count += 1;
                if let Some(plan) = &mut f.value_uses {
                    for receipt in &mut plan.uses {
                        if receipt.instruction as usize >= position {
                            receipt.instruction += 1;
                        }
                    }
                }
            }
            if let Some(plan) = f.value_uses.take() {
                f.value_uses = Some(ValueUsePlan::new(&ops, plan.uses, f).unwrap());
            }
            let mut builder = ArchiveBuilder::new();
            builder.add_module(super::OWNER, &module, &[]).unwrap();
            builder.finish()
        }))
    }

    let check = |metadata: &super::CoreMetadata, accept: bool, case: &str| {
        for eager in [false, true] {
            let errors = consumer_errors(metadata, CLIENT, eager);
            if accept {
                assert!(errors.is_empty(), "{case} eager={eager} {errors:?}");
            } else {
                assert!(
                    errors.iter().any(|e| e.starts_with("E400 ")),
                    "{case} eager={eager} {errors:?}"
                );
            }
        }
    };
    for (case, load, accept) in [
        ("original", loader::<0> as ProjectionArchive, true),
        ("dominating-input", loader::<4>, true),
        ("conditional-input", loader::<1>, false),
        ("retired-input", loader::<2>, false),
        ("jump-past-join", loader::<3>, false),
    ] {
        let archive = load().unwrap();
        archive.load_module(super::OWNER).expect("loadable member");
        let mut metadata = super::archive_to_core_metadata(archive).unwrap();
        metadata.bind_runtime_archive(load);
        check(&metadata, accept, case);
        if case != "original" {
            continue;
        }
        let target = super::Text::from("archive.equalities.occupied");
        let f = metadata.functions.get(&target).unwrap();
        let span = f.source_signature.as_ref().unwrap().span;
        let owner = f.origin_module_path.as_ref().unwrap_or(&f.module_path);
        let site = (owner.clone(), span.file_id.raw(), span.start, span.end);
        let mut unproved = metadata.clone();
        unproved.synchronous_bodies.remove(&site).unwrap();
        check(&unproved, false, "unproved-predicate");
        let mut method = metadata.clone();
        method.functions.get_mut(&target).unwrap().parent_type = Some("Choice".into());
        check(&method, false, "predicate-as-method");
        let mut moved = metadata.clone();
        moved.functions.get_mut(&target).unwrap().origin_module_path = Some("archive.other".into());
        check(&moved, false, "moved-predicate");
        let mut opaque = metadata.clone();
        opaque
            .types
            .get_mut(&"archive.equalities.Choice".into())
            .unwrap()
            .kind = TypeDescriptorKind::Opaque;
        check(&opaque, false, "opaque-sum");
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

#[test]
fn closed_record_factory_requires_complete_uninterrupted_construction() {
    use verum_types::core_metadata::ArchiveSynchrony;
    use verum_vbc::{
        FunctionId, Instruction, RegRange, TypeId, TypeRef,
        bytecode::{decode_instructions, encode_instructions},
    };

    let provider = r#"
        module archive.equalities;
        public type ProofCell<T> is { apply: pure fn(T) -> T };
        public type ProofBundle<A,B> is {
            forward: pure fn(A) -> B,
            proof: ProofCell<A>,
        };
        public fn make_bundle<T>() -> ProofBundle<T,T> {
            ProofBundle {
                forward: |x:T| x,
                proof: ProofCell { apply: |x:T| x },
            }
        }
    "#;
    let client = r#"
        module archive.client;
        mount archive.equalities.{ProofBundle, make_bundle};
        fn install() { let construct: fn(Int) -> ProofBundle<Int,Int> = |i:Int| { make_bundle<Int>() }; }
    "#;
    let module = produce(provider, false);
    let mut metadata = publish(&module).unwrap();
    let id = module
        .find_function_by_name("archive.equalities.make_bundle")
        .unwrap();
    let f = module.get_function(id).unwrap();
    let span = f.source_signature.as_ref().unwrap().span;
    let site = (
        verum_common::Text::from("archive.equalities"),
        span.file_id.raw(),
        span.start,
        span.end,
    );
    assert!(metadata.synchronous_bodies.contains_key(&site));
    for eager in [false, true] {
        let accepted = consumer_errors(&metadata, client, eager);
        assert!(accepted.is_empty(), "eager={eager}: {accepted:?}");
        let mut missing = metadata.clone();
        missing.synchronous_bodies.remove(&site).unwrap();
        let rejected = consumer_errors(&missing, client, eager);
        assert!(
            rejected.iter().any(|d| d.starts_with("E400")),
            "eager={eager}: {rejected:?}"
        );
    }
    let code = decode_instructions(
        &module.bytecode[f.bytecode_offset as usize..][..f.bytecode_length as usize],
    )
    .unwrap();
    let Instruction::New {
        dst: root, type_id, ..
    } = code[0]
    else {
        panic!("{code:?}")
    };
    let root_index = module.type_index_by_id(TypeId(type_id)).unwrap();
    let inner = code
        .iter()
        .rposition(|op| matches!(op, Instruction::New { .. }))
        .unwrap();
    assert_ne!(inner, 0);
    let leaf = code
        .iter()
        .rposition(|op| matches!(op, Instruction::NewClosure { .. }))
        .unwrap();
    assert!(leaf > inner);
    let Instruction::NewClosure { func_id, dst, .. } = code[leaf] else {
        unreachable!()
    };
    for mutation in [
        "control",
        "missing source",
        "missing field",
        "foreign child",
        "overlap",
        "capture",
        "missing environment",
        "wrong target",
        "wrong binder",
        "async",
        "invoke",
        "wrong slot",
        "incomplete",
        "wrong return",
        "after return",
    ] {
        let mut wire = module.clone();
        let mut ops = code.clone();
        match mutation {
            "control" => {}
            "missing source" => wire.types[root_index].source_declaration = None,
            "missing field" => wire.types[root_index].fields[1].declaration_type = None,
            "foreign child" => {
                let Instruction::New { type_id: child, .. } = &mut ops[inner] else {
                    unreachable!()
                };
                *child = type_id;
            }
            "overlap" => {
                let Instruction::New { dst, .. } = &mut ops[inner] else {
                    unreachable!()
                };
                *dst = root;
            }
            "capture" => {
                let Instruction::NewClosure { captures, .. } = &mut ops[leaf] else {
                    unreachable!()
                };
                captures.push(root);
            }
            "missing environment" => {
                wire.get_function_mut(FunctionId(func_id))
                    .unwrap()
                    .closure_capture_count = None;
            }
            "wrong target" => {
                let Instruction::NewClosure { func_id, .. } = &mut ops[leaf] else {
                    unreachable!()
                };
                *func_id = id.0;
            }
            "wrong binder" => {
                let Instruction::NewClosure { lexical_types, .. } = &mut ops[leaf] else {
                    unreachable!()
                };
                lexical_types[0] = TypeRef::Concrete(TypeId::INT);
            }
            "async" => {
                wire.get_function_mut(FunctionId(func_id))
                    .unwrap()
                    .properties |= PropertySet::ASYNC
            }
            "invoke" => ops.insert(
                leaf + 1,
                Instruction::CallClosure {
                    dst,
                    closure: dst,
                    args: RegRange::new(root, 1),
                },
            ),
            "wrong slot" => {
                let Instruction::SetF { field_idx, .. } = &mut ops[leaf + 1] else {
                    unreachable!()
                };
                *field_idx += 1;
            }
            "incomplete" => {
                ops.remove(leaf + 1);
            }
            "wrong return" => {
                let Instruction::Ret { value } = ops.last_mut().unwrap() else {
                    unreachable!()
                };
                *value = dst;
            }
            "after return" => ops.push(Instruction::Ret { value: root }),
            _ => unreachable!(),
        }
        let start = wire.bytecode.len();
        encode_instructions(&ops, &mut wire.bytecode);
        let length = wire.bytecode.len() - start;
        let changed = wire.get_function_mut(id).unwrap();
        changed.bytecode_offset = start as u32;
        changed.bytecode_length = length as u32;
        changed.instructions = None;
        let mut graph = ArchiveSynchrony::default();
        graph.observe(&wire);
        graph.publish(&mut metadata);
        assert_eq!(
            metadata.synchronous_bodies.contains_key(&site),
            mutation == "control",
            "{mutation}"
        );
    }
}

#[test]
fn synchronous_record_construction_keeps_borrow_call_and_cleanup_obligations() {
    use verum_types::core_metadata::ArchiveSynchrony;
    use verum_vbc::{
        Instruction, TypeId, TypeRef,
        bytecode::{decode_instructions, encode_instructions},
    };

    let provider = r#"
        module archive.equalities;
        public type Notice is { message: Text, line: Int };
        public fn line_of(info: &Notice) -> Int { info.line }
        public fn inspect(message: Text, line: Int) -> Int {
            let info = Notice { message: message, line: line };
            line_of(&info)
        }
        public fn dispatch(callback: fn() -> Int) -> Int { callback() }
    "#;
    let module = produce(provider, false);
    let mut metadata = publish(&module).unwrap();
    let id = module
        .find_function_by_name("archive.equalities.inspect")
        .unwrap();
    let read = module
        .find_function_by_name("archive.equalities.line_of")
        .unwrap();
    let indirect = module
        .find_function_by_name("archive.equalities.dispatch")
        .unwrap();
    let callable = module.get_function(indirect).unwrap().params[0]
        .type_ref
        .clone();
    assert!(matches!(callable, TypeRef::Function { .. }));
    let site = |id| {
        let span = module
            .get_function(id)
            .unwrap()
            .source_signature
            .as_ref()
            .unwrap()
            .span;
        (
            verum_common::Text::from("archive.equalities"),
            span.file_id.raw(),
            span.start,
            span.end,
        )
    };
    let f = module.get_function(id).unwrap();
    let code = decode_instructions(
        &module.bytecode[f.bytecode_offset as usize..][..f.bytecode_length as usize],
    )
    .unwrap();
    let record = code
        .iter()
        .find_map(|op| match op {
            Instruction::New { type_id, .. } => Some(TypeId(*type_id)),
            _ => None,
        })
        .expect("record allocation");
    let position = |predicate: fn(&Instruction) -> bool| code.iter().position(predicate).unwrap();
    let copy = position(|op| matches!(op, Instruction::CloneTyped { .. }));
    let init = position(|op| matches!(op, Instruction::SetF { .. }));
    let handler = position(|op| matches!(op, Instruction::TryBegin { .. }));
    let call = position(|op| matches!(op, Instruction::Call { .. }));
    let cleanup = code
        .iter()
        .position(|op| {
            matches!(
                op, Instruction::DropTyped { type_ref: TypeRef::Concrete(t), .. } if *t == record
            )
        })
        .expect("record cleanup");
    assert!(code.iter().any(|op| matches!(op, Instruction::Ref { .. })));
    for mutation in [
        "none",
        "field",
        "receiver",
        "size",
        "opaque_field",
        "bad_target",
        "absent_decl",
        "custom_drop",
        "unknown_capture",
        "no_inputs",
        "interrupted",
        "stale_copy",
        "unknown_call",
        "suspending_call",
        "indirect",
    ] {
        let mut m = module.clone();
        let mut changed = code.clone();
        let descriptor = m.types.iter_mut().find(|ty| ty.id == record).unwrap();
        match mutation {
            "field" => {
                let Instruction::SetF { field_idx, .. } = &mut changed[init] else {
                    unreachable!()
                };
                *field_idx = 1;
            }
            "receiver" => {
                let Instruction::SetF { obj, .. } = &mut changed[init] else {
                    unreachable!()
                };
                obj.0 = 0;
            }
            "size" => {
                let alloc = position(|op| matches!(op, Instruction::New { .. }));
                let Instruction::New { field_count, .. } = &mut changed[alloc] else {
                    unreachable!()
                };
                *field_count += 1;
            }
            "opaque_field" => {
                descriptor.fields[0].type_ref = callable.clone();
                descriptor.fields[0].declaration_type = Some(callable.clone());
            }
            "absent_decl" => descriptor.fields[0].declaration_type = None,
            "custom_drop" => descriptor.drop_fn = Some(read.0),
            "unknown_capture" => {
                let Instruction::DropTyped { type_ref, .. } = &mut changed[cleanup] else {
                    unreachable!()
                };
                *type_ref = callable.clone();
            }
            "no_inputs" => m.get_function_mut(id).unwrap().semantic_params = None,
            "interrupted" | "bad_target" => {
                let Instruction::TryBegin { handler_offset } = &mut changed[handler] else {
                    unreachable!()
                };
                *handler_offset = if mutation == "interrupted" {
                    0
                } else {
                    i32::MAX
                };
            }
            "stale_copy" => {
                let Instruction::CloneTyped { src, .. } = &mut changed[copy] else {
                    unreachable!()
                };
                src.0 = 1;
            }
            "suspending_call" => m.get_function_mut(read).unwrap().properties |= PropertySet::ASYNC,
            "unknown_call" | "indirect" => {
                let Instruction::Call { func_id, .. } = &mut changed[call] else {
                    unreachable!()
                };
                *func_id = if mutation == "indirect" {
                    indirect.0
                } else {
                    u32::MAX
                };
            }
            "none" => {}
            _ => unreachable!(),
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
        assert_eq!(
            metadata.synchronous_bodies.contains_key(&site(id)),
            mutation == "none",
            "{mutation}"
        );
        assert!(!metadata.synchronous_bodies.contains_key(&site(indirect)));
    }
}

#[test]
fn transparent_copy_and_structural_sum_cleanup_require_the_declared_owners() {
    use verum_types::core_metadata::ArchiveSynchrony;
    use verum_vbc::{
        Instruction, TypeRef,
        bytecode::{decode_instructions, encode_instructions},
    };

    let source = r#"
        module archive.equalities;
        public type Handle is (Int);
        public type Problem is { code: Int, message: Text };
        public type Reply<T, E> is Value(T) | Rejected(E);
        public fn take_handle(handle: Handle) -> Int { 73 }
        public fn inspect(handle: Handle, reply: Reply<Int, Problem>) -> Int {
            let current: Handle = handle;
            take_handle(current)
        }
        public fn invoke(hook: fn() -> Int) -> Int { hook() }
    "#;
    let module = produce(source, false);
    let mut metadata = publish(&module).unwrap();
    let id = module
        .find_function_by_name("archive.equalities.inspect")
        .unwrap();
    let take = module
        .find_function_by_name("archive.equalities.take_handle")
        .unwrap();
    let invoke = module
        .find_function_by_name("archive.equalities.invoke")
        .unwrap();
    let callable = module.get_function(invoke).unwrap().params[0]
        .type_ref
        .clone();
    assert!(matches!(callable, TypeRef::Function { .. }));
    let f = module.get_function(id).unwrap();
    let span = f.source_signature.as_ref().unwrap().span;
    let key = (
        verum_common::Text::from("archive.equalities"),
        span.file_id.raw(),
        span.start,
        span.end,
    );
    let code = decode_instructions(
        &module.bytecode[f.bytecode_offset as usize..][..f.bytecode_length as usize],
    )
    .unwrap();
    let type_id = |name: &str| {
        module
            .types
            .iter()
            .find(|declaration| module.get_string(declaration.name) == Some(name))
            .unwrap()
            .id
    };
    let handle = type_id("Handle");
    let reply = type_id("Reply");
    let problem = type_id("Problem");
    assert!(code.iter().any(|op| matches!(op, Instruction::CloneTyped { type_ref: TypeRef::Concrete(id), .. } if *id == handle)), "{code:?}");
    assert!(code.iter().any(|op| matches!(op, Instruction::DropTyped { type_ref: TypeRef::Concrete(id), .. } if *id == handle)), "{code:?}");
    let drop = code.iter().position(|op| matches!(op,
        Instruction::DropTyped { type_ref: TypeRef::Instantiated { base, .. }, .. } if *base == reply
    )).unwrap_or_else(|| panic!("expected structural cleanup: {code:?}"));
    let call = code
        .iter()
        .position(|op| matches!(op, Instruction::Call { .. }))
        .unwrap();
    for mutation in [
        "none",
        "foreign_wrapper",
        "custom_clone",
        "missing_payload",
        "unknown_wrapper",
        "wrong_scalar",
        "invalid_reg",
        "foreign_sum",
        "wrong_binder",
        "foreign_record",
        "custom_drop",
        "absent_field",
        "callable",
        "open_type",
        "async",
        "unknown_call",
    ] {
        let mut m = module.clone();
        let mut changed = code.clone();
        let foreign = m.intern_string("another.owner");
        let index = |id| module.type_index_by_id(id).unwrap();
        match mutation {
            "wrong_scalar" => {
                let payload = &mut m.types[index(handle)].fields[0];
                payload.type_ref = TypeRef::Concrete(verum_vbc::TypeId::BOOL);
                payload.declaration_type = Some(payload.type_ref.clone());
            }
            "invalid_reg" => {
                let op = changed.iter_mut().find(|op| matches!(op, Instruction::CloneTyped { type_ref: TypeRef::Concrete(id), .. } if *id == handle)).unwrap();
                let Instruction::CloneTyped { src, .. } = op else {
                    unreachable!()
                };
                src.0 = f.register_count;
            }
            "foreign_wrapper" => m.types[index(handle)].origin_module = Some(foreign),
            "custom_clone" => m.types[index(handle)].clone_fn = Some(invoke.0),
            "missing_payload" => m.types[index(handle)].fields[0].declaration_type = None,
            "unknown_wrapper" => m.types[index(handle)].source_declaration = None,
            "foreign_sum" => m.types[index(reply)].origin_module = Some(foreign),
            "wrong_binder" => {
                let field = &mut m.types[index(reply)].variants[1].fields[0];
                let binder = module.types[index(reply)].type_params[0].id;
                field.type_ref = TypeRef::Generic(binder);
                field.declaration_type = Some(field.type_ref.clone());
            }
            "foreign_record" => m.types[index(problem)].origin_module = Some(foreign),
            "custom_drop" => m.types[index(problem)].drop_fn = Some(invoke.0),
            "absent_field" => m.types[index(problem)].fields[1].declaration_type = None,
            "callable" | "open_type" => {
                let Instruction::DropTyped {
                    type_ref: TypeRef::Instantiated { args, .. },
                    ..
                } = &mut changed[drop]
                else {
                    unreachable!()
                };
                args[1] = if mutation == "callable" {
                    callable.clone()
                } else {
                    TypeRef::Generic(module.types[index(reply)].type_params[1].id)
                };
            }
            "async" => m.get_function_mut(take).unwrap().properties |= PropertySet::ASYNC,
            "unknown_call" => {
                let Instruction::Call { func_id, .. } = &mut changed[call] else {
                    unreachable!()
                };
                *func_id = u32::MAX;
            }
            "none" => {}
            _ => unreachable!(),
        }
        let start = m.bytecode.len();
        encode_instructions(&changed, &mut m.bytecode);
        let length = m.bytecode.len() - start;
        let f = m.get_function_mut(id).unwrap();
        f.bytecode_offset = start as u32;
        f.bytecode_length = length as u32;
        f.instructions = None;
        let mut graph = ArchiveSynchrony::default();
        graph.observe(&m);
        graph.publish(&mut metadata);
        assert_eq!(
            metadata.synchronous_bodies.contains_key(&key),
            mutation == "none",
            "{mutation}"
        );
    }
}

#[test]
fn scope_presence_proves_only_the_actual_null_test_and_checked_slot_read() {
    use verum_types::core_metadata::ArchiveSynchrony;
    use verum_vbc::{
        Instruction,
        bytecode::{decode_instructions, encode_instructions},
        instruction::{MemSubOpcode, SysSubOpcode},
    };

    let module = produce(
        r#"
        module archive.equalities;
        @intrinsic("ctx_slot_get_pointer")
        fn read_slot(slot: Int) -> &unsafe Byte;
        public fn present(slot: Int) -> Bool {
            let pointer = read_slot(slot);
            !pointer.is_null()
        }
        public fn initialized() -> Bool { present(12) }
        "#,
        false,
    );
    let mut metadata = publish(&module).unwrap();
    let client = r#"
        module archive.client;
        mount archive.equalities.initialized;
        fn observe() -> Bool { initialized() }
        fn use_scope() { let check: fn() -> Bool = observe; }
    "#;
    let id = module
        .find_function_by_name("archive.equalities.present")
        .unwrap();
    let f = module.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    let ops =
        decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize]).unwrap();
    let limit = u8::try_from(f.register_count).unwrap();
    assert!(limit < 128);
    let mut check = |ops: &[Instruction], expect_sync: bool| {
        let mut changed = module.clone();
        let offset = changed.bytecode.len() as u32;
        encode_instructions(ops, &mut changed.bytecode);
        let length = changed.bytecode.len() as u32 - offset;
        let function = changed.get_function_mut(id).unwrap();
        function.bytecode_offset = offset;
        function.bytecode_length = length;
        function.instructions = None;
        let mut graph = ArchiveSynchrony::default();
        graph.observe(&changed);
        graph.publish(&mut metadata);
        for eager in [false, true] {
            let errors = consumer_errors(&metadata, client, eager);
            if expect_sync {
                assert!(errors.is_empty(), "{errors:?}");
            } else {
                assert!(
                    errors.iter().any(|error| error.starts_with("E400")),
                    "{errors:?}"
                );
            }
        }
    };
    check(&ops, true);
    for is_slot in [true, false] {
        let at = ops
            .iter()
            .position(|op| match op {
                Instruction::SysExtended { sub_op, .. } if is_slot => {
                    *sub_op == SysSubOpcode::ContextSlotGetPointer as u8
                }
                Instruction::MemExtended { sub_op, .. } if !is_slot => {
                    *sub_op == MemSubOpcode::PtrIsNull as u8
                }
                _ => false,
            })
            .expect("source must exercise both operations");
        let mut different = ops.clone();
        match &mut different[at] {
            Instruction::SysExtended { sub_op, .. } => {
                *sub_op = SysSubOpcode::ContextSlotClear as u8
            }
            Instruction::MemExtended { sub_op, .. } => *sub_op = MemSubOpcode::DerefRaw as u8,
            _ => unreachable!(),
        }
        check(&different, false);
        for bytes in [
            &[0][..],
            &[0, 0, 0],
            &[limit, 0],
            &[0, limit],
            &[0, 0x80],
            &[0x80, 0, 0],
        ] {
            let mut malformed = ops.clone();
            match &mut malformed[at] {
                Instruction::SysExtended { operands, .. }
                | Instruction::MemExtended { operands, .. } => {
                    operands.clear();
                    operands.extend_from_slice(bytes);
                }
                _ => unreachable!(),
            }
            check(&malformed, false);
        }
    }
}

#[test]
fn tensor_leases_need_both_runtime_plans_and_the_published_owner() {
    use verum_types::core_metadata::ArchiveSynchrony;
    use verum_vbc::{Instruction, bytecode::decode_instructions};

    let source = r#"
        module core.math.tensor;
        @opaque
        type TensorStorage is {};
        fn retain(input: TensorStorage) -> TensorStorage {
            let copy = input;
            copy
        }
    "#;
    let owner = "core.math.tensor";
    let module = super::VbcCodegen::with_config(super::CodegenConfig::new(owner))
        .compile_module(&super::parse(source))
        .unwrap();
    let id = module
        .find_function_by_name("core.math.tensor.retain")
        .unwrap();
    let f = module.get_function(id).unwrap();
    let span = f.source_signature.as_ref().unwrap().span;
    let site = (owner.into(), span.file_id.raw(), span.start, span.end);
    let start = f.bytecode_offset as usize;
    let ops =
        decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize]).unwrap();
    assert!(
        ops.iter()
            .any(|op| matches!(op, Instruction::CloneTyped { .. }))
    );
    assert!(
        ops.iter()
            .any(|op| matches!(op, Instruction::DropTyped { .. }))
    );
    let slot = module
        .types
        .iter()
        .position(|d| module.get_string(d.name) == Some("TensorStorage"))
        .unwrap();
    let mut metadata = super::publish_in(owner, &module).unwrap();
    for case in ["valid", "drop", "clone", "foreign", "stale"] {
        let mut altered = module.clone();
        match case {
            "drop" => altered.types[slot].drop_fn = Some(id.0),
            "clone" => altered.types[slot].clone_fn = Some(id.0),
            "foreign" => {
                let foreign = altered.intern_string("other.tensor");
                altered.types[slot].origin_module = Some(foreign);
            }
            "stale" => {
                metadata
                    .types
                    .get_mut(&"core.math.tensor.TensorStorage".into())
                    .unwrap()
                    .source_declaration
                    .as_mut()
                    .unwrap()
                    .span
                    .start += 1;
            }
            _ => {}
        }
        let mut graph = ArchiveSynchrony::default();
        graph.observe(&altered);
        graph.publish(&mut metadata);
        assert_eq!(
            metadata.synchronous_bodies.contains_key(&site),
            case == "valid",
            "{case}"
        );
    }
}
