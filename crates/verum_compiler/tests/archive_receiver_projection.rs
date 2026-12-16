//! A checked receiver projection must keep its source and call evidence
//! when crossing a declaration-only archive boundary.
use verum_common::{List, Text};
use verum_types::core_metadata::CoreMetadata;

#[test]
fn projected_storage_requires_the_exact_executable_and_dependencies() {
    let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive().expect("fresh stdlib");
    let metadata =
        verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().expect("fresh stdlib");
    verify_archive_mutations(archive, &metadata);
}

#[test]
fn repeated_exclusive_calls_need_disjoint_selected_input_storage() {
    let metadata =
        verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().expect("fresh stdlib");
    verify_clients(&metadata);
    verify_detached(
        &metadata,
        verum_compiler::embedded_stdlib_vbc::get_runtime_archive,
    );
}

fn verify_detached(
    metadata: &std::sync::Arc<CoreMetadata>,
    loader: verum_types::core_metadata::ProjectionArchive,
) {
    let wire = bincode::serialize(&metadata.receiver_projections).unwrap();
    let mut candidate = std::sync::Arc::new((**metadata).clone());
    let restore = |candidate: &mut std::sync::Arc<CoreMetadata>| {
        let checked = std::sync::Arc::get_mut(candidate).unwrap();
        checked.receiver_projections = bincode::deserialize(&wire).unwrap();
        checked
            .receiver_projection_members
            .clone_from(&metadata.receiver_projection_members);
    };
    // A standalone declaration sidecar never establishes an executable write bound.
    restore(&mut candidate);
    verify_call(&candidate, false);
    // The very same records gain authority only when the archive agrees.
    std::sync::Arc::get_mut(&mut candidate)
        .unwrap()
        .bind_receiver_projections(loader);
    verify_call(&candidate, true);
    for mutation in ["read", "destination", "inventory"] {
        restore(&mut candidate);
        let checked = std::sync::Arc::get_mut(&mut candidate).unwrap();
        let declared = checked
            .functions
            .get(&Text::from(
                "core.async.stream.StreamForEachConcurrent.poll",
            ))
            .unwrap();
        let span = declared.source_signature.as_ref().unwrap().span;
        let key = (
            declared
                .origin_module_path
                .as_ref()
                .unwrap_or(&declared.module_path)
                .clone(),
            span.file_id.raw(),
            span.start,
            span.end,
        );
        let row = checked
            .receiver_projections
            .get_mut(&key)
            .expect("driver row");
        let mut bytes = bincode::serialize(&row).unwrap();
        match mutation {
            "read" => {
                // Keep declaration, receiver and field order intact. Change
                // only the serialized exclusive projection to a value read.
                let prefix = bincode::serialize(&Text::from("stream")).unwrap();
                let next = bincode::serialize(&Text::from("source_done")).unwrap();
                let marker = prefix
                    .iter()
                    .copied()
                    .chain(2u32.to_le_bytes())
                    .chain(next)
                    .collect::<List<_>>();
                let positions = bytes
                    .windows(marker.len())
                    .enumerate()
                    .filter_map(|(n, s)| (s == marker.as_slice()).then_some(n))
                    .collect::<List<_>>();
                assert_eq!(positions.len(), 1);
                let pos = positions[0] + prefix.len();
                bytes[pos..pos + 4].copy_from_slice(&0u32.to_le_bytes());
            }
            "destination" => {
                // The last u32 is the selected static target of the final call.
                *bytes.last_mut().unwrap() ^= 1;
            }
            "inventory" => checked.receiver_projection_members[0].1 ^= 1,
            _ => unreachable!(),
        }
        *row = bincode::deserialize(&bytes).unwrap();
        checked.bind_receiver_projections(loader);
        verify_call(&candidate, false);
    }
    // Use the previously admitted, cached row too. Mutating the selected
    // storage must invalidate the proof even after a successful replay.
    restore(&mut candidate);
    std::sync::Arc::get_mut(&mut candidate)
        .unwrap()
        .bind_receiver_projections(loader);
    verify_call(&candidate, true);
    replace_stream_storage(std::sync::Arc::get_mut(&mut candidate).unwrap());
    verify_call(&candidate, false);
}

// Replace S by Bool without changing the method, field name, index,
// access mode, or the paired executable. Keep every lookup alias in sync.
fn replace_stream_storage(metadata: &mut CoreMetadata) {
    let key = Text::from("core.async.stream.StreamForEachConcurrent");
    let original = metadata
        .types
        .get(&key)
        .unwrap()
        .source_declaration
        .clone()
        .unwrap();
    for descriptor in metadata.types.values_mut() {
        if descriptor.source_declaration.as_ref() != Some(&original) {
            continue;
        }
        let declaration = descriptor.source_declaration.as_mut().unwrap();
        let verum_ast::TypeDeclBody::Record(fields) = &mut declaration.body else {
            panic!("expected a source record")
        };
        let field = fields
            .iter_mut()
            .find(|f| f.name.name.as_str() == "stream")
            .unwrap();
        let boolean = verum_ast::Type::bool(field.ty.span);
        assert_ne!(field.ty, boolean);
        field.ty = boolean;
        let verum_types::core_metadata::TypeDescriptorKind::Record { fields } =
            &mut descriptor.kind
        else {
            panic!("expected an ABI record")
        };
        fields
            .iter_mut()
            .find(|f| f.name.as_str() == "stream")
            .unwrap()
            .ty = "Bool".into();
    }
}

fn verify_clients(metadata: &std::sync::Arc<CoreMetadata>) {
    verify_call(metadata, true);
}
fn verify_call(metadata: &std::sync::Arc<CoreMetadata>, paired: bool) {
    use verum_fast_parser::Parser;
    use verum_types::{TypeChecker, module_projection::project_modules};
    let mut registry = verum_modules::ModuleRegistry::new();
    for module in project_modules(metadata, None, |_| registry.allocate_id()).unwrap() {
        registry.register(module);
    }
    let check_site = |source: &str, share: bool| {
        let mut program = Parser::new(source).parse_module().unwrap();
        if share {
            let mut calls = 0;
            let mut site = None;
            for item in &mut program.items {
                let verum_ast::ItemKind::Function(f) = &mut item.kind else {
                    continue;
                };
                let Some(verum_ast::FunctionBody::Block(block)) = &mut f.body else {
                    continue;
                };
                for stmt in &mut block.stmts {
                    if let verum_ast::StmtKind::Let {
                        value: Some(expr), ..
                    } = &mut stmt.kind
                        && matches!(&expr.kind, verum_ast::ExprKind::MethodCall {method,..} if method.name.as_str()=="poll")
                    {
                        expr.span = *site.get_or_insert(expr.span);
                        calls += 1;
                    }
                }
            }
            assert_eq!(calls, 3);
        }

        let mut checker = TypeChecker::new_with_core(metadata.clone());
        checker.set_module_registry_direct(registry.clone());
        checker.set_current_module_path("consumer");
        checker.register_primitives();
        checker.register_builtins();
        checker.register_stdlib_types_for_module(&program);
        verum_ast::prelude::inject_implicit_prelude_mount(&mut program);
        let mut errors = List::new();
        let setup = checker.with_prepared_module(&program, |checker| {
            errors.extend(checker.check_prepared_module_bodies(&program));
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
    let check = |source: &str| check_site(source, false);
    let source = r#"
        mount core.async.future.Future;
        mount core.async.poll.Poll;
        mount core.async.stream.{Stream, StreamExt};
        mount core.async.waker.{Context, noop_context};
        mount core.base.Maybe;

        type Step is { done: Bool };
        implement Stream for Step {
            type Item = Int;
            fn poll_next(&mut self, cx: &mut Context) -> Poll<Maybe<Int>> {
                if self.done {return Poll.Ready(Maybe.None);}
                self.done = true;
                Poll.Pending
            }
        }
        type Job is { index: Int };
        implement Future for Job {
            type Output = ();
            fn poll(&mut self, cx: &mut Context) -> Poll<()> { Poll.Ready(()) }
        }
        pure fn create(index: Int) -> Job {Job {index}}
        fn run() {
            let mut cx=noop_context();
            let source=Step { done:false };
            let mut driver=source.for_each_concurrent(Maybe.Some(1),create);
            assert(driver.poll(&mut cx) is Poll.Pending);
            assert(driver.poll(&mut cx) is Poll.Ready(_));
        }
    "#;
    let accepted = check(source);
    if !paired {
        assert!(
            accepted
                .iter()
                .any(|e| e.starts_with("E310") && e.contains("cx")),
            "{accepted:?}"
        );
        assert!(
            accepted
                .iter()
                .any(|e| e.starts_with("E312") && e.contains("driver")),
            "{accepted:?}"
        );
        return;
    }
    assert!(accepted.is_empty(), "{accepted:?}");
    // Macro expansions can reuse a span. Agreement must include the
    // actual receiver, even if the method declaration and result match.
    let repeated = source
        .replace(
            "assert(driver.poll(&mut cx) is Poll.Pending);",
            "let a=driver.poll(&mut cx);",
        )
        .replace(
            "assert(driver.poll(&mut cx) is Poll.Ready(_));",
            "let b=driver.poll(&mut cx); let c=driver.poll(&mut cx);",
        );
    let identical = check_site(&repeated, true);
    assert!(identical.is_empty(), "{identical:?}");
    let other = repeated.replace(
        "fn run()",
        r#"
        type OtherJob is { done: Bool };
        implement Future for OtherJob {
            type Output=();
            fn poll(&mut self,cx:&mut Context)->Poll<()> { Poll.Ready(()) }
        }
        pure fn create_other(index:Int)->OtherJob {OtherJob {done:false}}
        fn run()"#,
    );
    for setup in [
        "let mut peer=Job {index:0};",
        "let seed=Step {done:false};let mut peer=seed.for_each_concurrent(Maybe.Some(1),create_other);",
    ] {
        let separated = other.replace(
            "let a=driver.poll(&mut cx);",
            &format!("{setup} let mut distinct=noop_context();let a=peer.poll(&mut distinct);"),
        );
        let standalone = check(&separated);
        assert!(standalone.is_empty(), "{standalone:?}");
        let merged = check_site(&separated, true);
        assert!(
            merged
                .iter()
                .any(|e| e.starts_with("E310") && e.contains("cx")),
            "{merged:?}"
        );
        assert!(
            merged
                .iter()
                .any(|e| e.starts_with("E312") && e.contains("driver")),
            "{merged:?}"
        );
    }
    let stale = source
        .replace("fn run()", "fn touch<T>(place:&mut T); fn run()")
        .replace(
            "assert(driver.poll(&mut cx) is Poll.Pending);",
            "touch(&mut driver);",
        );
    let errors = check(&stale);
    assert!(
        errors
            .iter()
            .any(|e| e.starts_with("E312") && e.contains("driver")),
        "{errors:?}"
    );
    let retained = source
        .replace("done: Bool", "done: Bool, previous: &Context")
        .replace("self.done = true;", "self.previous = cx; self.done = true;")
        .replace(
            "let source=Step { done:false };",
            "let old=noop_context(); let source=Step { done:false, previous:&old };",
        );
    let single = check(&retained.replace("assert(driver.poll(&mut cx) is Poll.Ready(_));", ""));
    assert!(single.is_empty(), "{single:?}");
    for invalid in [
        retained,
        source
            .replace("fn run()", "fn run(action:fn(Int)->Job)")
            .replace("Some(1),create", "Some(1),action"),
    ] {
        let rejected = check(&invalid);
        assert!(
            rejected
                .iter()
                .any(|e| e.starts_with("E310") && e.contains("cx")),
            "{rejected:?}"
        );
        assert!(
            rejected
                .iter()
                .any(|e| e.starts_with("E312") && e.contains("driver")),
            "{rejected:?}"
        );
    }
}

fn verify_archive_mutations(archive: &verum_vbc::archive::VbcArchive, metadata: &CoreMetadata) {
    use verum_types::core_metadata::ArchiveExchanges;
    use verum_vbc::bytecode::{decode_instructions, encode_instructions};
    use verum_vbc::{CbgrSubOpcode, Instruction, Reg, VbcModule};
    const DRIVER: &str = "core.async.stream.StreamForEachConcurrent.poll";
    let mut module = archive.load_module("core.async").unwrap();
    let mut surface = CoreMetadata::default();
    surface.declaration_type_bindings = module.declaration_type_bindings.clone();
    for name in [
        DRIVER,
        "core.async.stream.poll_pending_futures",
        "core.async.stream.spawn_concurrent_futures",
        "core.async.waker.Context.waker",
    ] {
        let key = Text::from(name);
        let function = metadata.functions.get(&key).unwrap();
        if let Some(parent) = &function.parent_type {
            surface
                .types
                .insert(parent.clone(), metadata.types.get(parent).unwrap().clone());
        }
        surface.functions.insert(key, function.clone());
    }
    let present = |module: &VbcModule, surface: &CoreMetadata, duplicate: bool| {
        let mut checked = surface.clone();
        let mut graph = ArchiveExchanges::default();
        graph.observe(module);
        if duplicate {
            graph.observe(module)
        }
        graph.publish(&mut checked);
        !checked.receiver_projections.is_empty()
    };
    assert!(present(&module, &surface, false));
    assert!(!present(&module, &surface, true));
    for name in surface.functions.keys() {
        let mut incomplete = surface.clone();
        incomplete.functions.remove(name);
        assert!(!present(&module, &incomplete, false), "missing {name}");
        let mut ambiguous = surface.clone();
        let mut other = surface.functions.get(name).unwrap().clone();
        other.name = "other".into();
        ambiguous.functions.insert(other.name.clone(), other);
        assert!(!present(&module, &ambiguous, false), "ambiguous {name}");
    }
    let mut wrong_owner = surface.clone();
    wrong_owner
        .functions
        .get_mut(&Text::from(DRIVER))
        .unwrap()
        .origin_module_path = Some("foreign".into());
    assert!(!present(&module, &wrong_owner, false));
    let mut wrong_fields = surface.clone();
    let owner = surface
        .functions
        .get(&Text::from(DRIVER))
        .unwrap()
        .parent_type
        .as_ref()
        .unwrap();
    let verum_types::core_metadata::TypeDescriptorKind::Record { fields } =
        &mut wrong_fields.types.get_mut(owner).unwrap().kind
    else {
        panic!("expected a record")
    };
    fields.swap(0, 1);
    assert!(!present(&module, &wrong_fields, false));
    let mut changed = surface.clone();
    replace_stream_storage(&mut changed);
    assert!(!present(&module, &changed, false));
    let mut rebound = surface.clone();
    rebound
        .declaration_type_bindings
        .entry("core.async.waker".into())
        .or_default()
        .insert("Waker".into(), Some("foreign.Waker".into()));
    assert!(!present(&module, &rebound, false));
    let index = module
        .functions
        .iter()
        .position(|f| module.get_string(f.name) == Some(DRIVER))
        .unwrap();
    let normal = module.functions[index].clone();
    let start = normal.bytecode_offset as usize;
    let valid =
        decode_instructions(&module.bytecode[start..][..normal.bytecode_length as usize]).unwrap();
    let limit = module.bytecode.len();
    for mutation in [
        "receiver",
        "unknown write",
        "read only",
        "field",
        "retarget",
        "witness",
        "result",
        "budget",
        "truncated",
    ] {
        let mut body = valid.clone();
        let mut candidate = normal.clone();
        match mutation {
            "budget" => candidate.register_count = u16::MAX,
            "truncated" => candidate.bytecode_offset = u32::MAX,
            _ => {
                let mut changed = false;
                if mutation == "unknown write" {
                    body.insert(
                        0,
                        Instruction::SetF {
                            obj: Reg(0),
                            field_idx: 0,
                            value: Reg(1),
                        },
                    );
                    changed = true;
                } else {
                    for op in &mut body {
                        match (mutation, op) {
                            ("receiver", Instruction::CallG { args, .. }) => args.start = Reg(0),
                            ("read only", Instruction::CbgrExtended { sub_op, operands })
                                if *sub_op == CbgrSubOpcode::CapAttenuate as u8 =>
                            {
                                operands[2] |= 2
                            }
                            ("field", Instruction::CbgrExtended { sub_op, operands })
                                if *sub_op == CbgrSubOpcode::RefField as u8 =>
                            {
                                operands[2] = 255
                            }
                            ("retarget", Instruction::CallG { func_id, .. }) => {
                                *func_id = normal.id.0
                            }
                            ("witness", Instruction::CallG { type_args, .. }) => type_args.clear(),
                            ("result", Instruction::Ret { value }) => *value = Reg(1),
                            _ => continue,
                        }
                        changed = true;
                        break;
                    }
                }
                assert!(changed, "missing site for {mutation}");
                candidate.bytecode_offset = limit as u32;
                encode_instructions(&body, &mut module.bytecode);
                candidate.bytecode_length = (module.bytecode.len() - limit) as u32;
            }
        }
        module.functions[index] = candidate;
        assert!(!present(&module, &surface, false), "{mutation}");
        module.functions[index] = normal.clone();
        module.bytecode.truncate(limit);
    }
}
