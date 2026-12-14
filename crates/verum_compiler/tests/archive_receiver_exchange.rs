//! Check the declaration-only path used by clients consuming a baked archive.
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, core_metadata::CoreMetadata, module_projection::project_modules};

#[test]
fn stored_loans_still_require_a_proved_exchange_for_every_write() {
    let metadata = verum_compiler::embedded_stdlib_metadata::get_runtime_metadata()
        .expect("fresh embedded stdlib");
    verify_archived_iterator(&metadata);
}

fn verify_archived_iterator(metadata: &std::sync::Arc<CoreMetadata>) {
    let mut registry = verum_modules::ModuleRegistry::new();
    for module in project_modules(metadata, None, |_| registry.allocate_id()).unwrap() {
        registry.register(module);
    }
    let check = |source: &str| {
        let mut program = Parser::new(source).parse_module().unwrap();
        let mut checker = TypeChecker::new_with_core(metadata.clone());
        checker.set_module_registry_direct(registry.clone());
        checker.set_current_module_path("consumer");
        checker.register_primitives();
        checker.register_builtins();
        checker.register_stdlib_types_for_module(&program);
        verum_ast::prelude::inject_implicit_prelude_mount(&mut program);
        let mut errors = List::new();
        let setup = checker.with_prepared_module(&program, |checker| {
            for item in &program.items {
                if let Err(error) = checker.check_item(item) {
                    errors.push(error);
                }
            }
        });
        errors.extend(setup);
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
            .collect::<List<Text>>()
    };
    let source = r#"
        mount core.base.maybe.{Maybe, MaybeIter};
        fn touch<T>(place: &mut T);
        fn repeat() {
            let opt = Maybe.Some(42);
            let mut iter = opt.iter();
            {
                let first = iter.next();
                assert(first.is_some());
                assert_eq(*first.unwrap(), 42);
            }
            let second = iter.next();
            assert(second.is_none());
        }"#;
    for program in [
        source.to_owned(),
        source
            .replace("opt.iter()", "opt.as_ref()")
            .replace("iter.next()", "iter.take()"),
    ] {
        let errors = check(&program);
        assert!(errors.is_empty(), "{errors:?}");
    }
    for marker in ["let first =", "let second ="] {
        let invalid = source.replace(marker, &format!("touch(&mut iter); {marker}"));
        let errors = check(&invalid);
        assert!(
            errors
                .iter()
                .any(|error| error.starts_with("E312") && error.contains("possible write")),
            "{errors:?}"
        );
    }
    let stolen = source
        .replace("let opt =", "let mut opt =")
        .replace("opt.iter();", "opt.iter(); let stolen = opt.take();");
    let errors = check(&stolen);
    assert!(
        errors
            .iter()
            .any(|error| error.starts_with("E310") && error.contains("opt")),
        "{errors:?}"
    );
}

#[test]
fn receiver_exchange_requires_the_selected_body_and_unique_dependencies() {
    let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive().expect("fresh stdlib");
    let metadata =
        verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().expect("fresh stdlib");
    verify_archive_mutations(archive, &metadata);
}

fn verify_archive_mutations(archive: &verum_vbc::archive::VbcArchive, metadata: &CoreMetadata) {
    use verum_types::core_metadata::ArchiveExchanges;
    use verum_vbc::bytecode::{decode_instructions, encode_instructions};
    use verum_vbc::{Instruction, Reg, VbcModule};

    // Keep the real executable and only those sidecar rows this chain can use.
    let mut module = archive.load_module("core.base").unwrap();
    let take = "core.base.maybe.Maybe.take";
    let next = "core.base.maybe.MaybeIter.next";
    let swap = "core.base.memory.replace";
    let mut surface = CoreMetadata::default();
    for name in [take, next, swap] {
        let key = Text::from(name);
        let f = metadata.functions.get(&key).unwrap();
        if let Some(parent) = &f.parent_type {
            surface
                .types
                .insert(parent.clone(), metadata.types.get(parent).unwrap().clone());
        }
        surface.functions.insert(key, f.clone());
    }
    let present = |module: &VbcModule, surface: &CoreMetadata, duplicate: bool| {
        let mut checked = surface.clone();
        let mut graph = ArchiveExchanges::default();
        graph.observe(module);
        if duplicate {
            graph.observe(module);
        }
        graph.publish(&mut checked);
        let proved = |name: &str| {
            let f = checked.functions.get(&Text::from(name)).unwrap();
            let owner = f.origin_module_path.as_ref().unwrap_or(&f.module_path);
            let span = f.source_signature.as_ref().unwrap().span;
            checked.receiver_exchanges.contains_key(&(
                owner.clone(),
                span.file_id.raw(),
                span.start,
                span.end,
            ))
        };
        (proved(take), proved(next))
    };
    assert_eq!(present(&module, &surface, false), (true, true));
    assert_eq!(present(&module, &surface, true), (false, false));
    for name in [next, take, swap] {
        let mut competing = surface.clone();
        let mut other = surface.functions.get(&Text::from(name)).unwrap().clone();
        other.name = "other".into();
        competing.functions.insert(other.name.clone(), other);
        assert_eq!(present(&module, &competing, false), (name == next, false));
    }
    for (name, change) in [
        (next, "unknown write"),
        (next, "witness"),
        (next, "field"),
        (take, "tag"),
        (take, "slot"),
        (take, "truncated"),
        (swap, "write"),
        (swap, "input"),
        (swap, "result"),
        (swap, "arity"),
        (swap, "budget"),
    ] {
        let i = module
            .functions
            .iter()
            .position(|f| module.get_string(f.name) == Some(name))
            .unwrap();
        let original = module.functions[i].clone();
        let start = original.bytecode_offset as usize;
        let end = start + original.bytecode_length as usize;
        let limit = module.bytecode.len();
        let mut body = decode_instructions(&module.bytecode[start..end]).unwrap();
        let candidate = &mut module.functions[i];
        match change {
            "arity" => {
                // A mismatched semantic operand vector must never index a
                // register beyond the malformed executable declaration.
                candidate.params.truncate(1);
                candidate
                    .source_signature
                    .as_mut()
                    .unwrap()
                    .params
                    .truncate(1);
                candidate.register_count = 1;
            }
            "budget" => candidate.register_count = u16::MAX,
            "truncated" => candidate.bytecode_offset = u32::MAX,
            _ => {
                let mut changed = false;
                if matches!(change, "write" | "unknown write") {
                    body.insert(
                        0,
                        Instruction::SetF {
                            obj: Reg(0),
                            field_idx: 0,
                            value: Reg(0),
                        },
                    );
                    changed = true;
                } else {
                    for op in &mut body {
                        match (op, change) {
                            (Instruction::SetCallWitness { type_args }, "witness") => {
                                type_args.clear()
                            }
                            (Instruction::CbgrExtended { operands, .. }, "field") => {
                                operands[2] = 1
                            }
                            (Instruction::MakeVariantTyped { tag, .. }, "tag") => *tag = 1,
                            (Instruction::CallG { args, .. }, "slot") => args.start = Reg(1),
                            (Instruction::MemExtended { operands, .. }, "input") => operands[2] = 0,
                            (Instruction::Ret { value }, "result") => *value = Reg(1),
                            _ => continue,
                        }
                        changed = true;
                        break;
                    }
                }
                assert!(changed, "operation not found: {change}");
                candidate.bytecode_offset = limit as u32;
                encode_instructions(&body, &mut module.bytecode);
                candidate.bytecode_length = (module.bytecode.len() - limit) as u32;
            }
        }
        assert_eq!(
            present(&module, &surface, false),
            (name == next, false),
            "{change}"
        );
        module.bytecode.truncate(limit);
        module.functions[i] = original;
    }
}
