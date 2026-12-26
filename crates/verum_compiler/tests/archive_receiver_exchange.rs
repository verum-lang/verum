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

#[path = "fixtures/archive_slice_projection.rs"]
mod archive_slice_projection;

fn check_client(metadata: &std::sync::Arc<CoreMetadata>) -> impl Fn(&str) -> List<Text> + '_ {
    let mut registry = verum_modules::ModuleRegistry::new();
    for module in project_modules(metadata, None, |_| registry.allocate_id()).unwrap() {
        registry.register(module);
    }
    move |source: &str| {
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
    }
}

fn verify_archived_iterator(metadata: &std::sync::Arc<CoreMetadata>) {
    let check = check_client(metadata);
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
                    .as_mut().map(std::sync::Arc::make_mut)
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

const IMPORTED_EXCHANGE: &str = r#"
    mount core.base.memory.drop;
    mount core.base.memory.replace as replace_value;
    fn store<T>(@noescape slot: &mut T, value: T) {
        let previous: T = replace_value(slot, value);
        drop(previous);
    }"#;

#[test]
fn archived_exchange_follows_the_selected_function_and_keeps_input_loans() {
    let metadata =
        verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().expect("fresh stdlib");
    let check = check_client(&metadata);
    let valid = check(IMPORTED_EXCHANGE);
    assert!(valid.is_empty(), "{valid:?}");
    let shadowed = IMPORTED_EXCHANGE.replace(
        "mount core.base.memory.replace as replace_value;",
        "fn replace_value<T>(slot: &mut T, value: T) -> T;",
    );
    let errors = check(&shadowed);
    assert!(
        errors
            .iter()
            .any(|error| error.starts_with("E312") && error.contains("slot")),
        "{errors:?}"
    );
    let stolen = format!(
        "{IMPORTED_EXCHANGE}
        fn bad(input: &Int) -> &Int {{
            let mut p = input;
            {{ let local = 73; store(&mut p, &local); }}
            p
        }}"
    );
    let errors = check(&stolen);
    assert!(
        errors
            .iter()
            .any(|error| error.starts_with("E312") && error.contains("local")),
        "{errors:?}"
    );
}

// Keep the metadata rows needed by this client. No declaration can grant
// itself a write footprint when detached from its own executable.
fn exchange_surface() -> CoreMetadata {
    let full =
        verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().expect("fresh stdlib");
    let mut m = CoreMetadata::default();
    m.version = full.version;
    m.module_reexports.entry("core.prelude".into()).or_default();
    m.receiver_projection_members = full.receiver_projection_members.clone();
    for name in ["core.base.memory.drop", "core.base.memory.replace"] {
        let key = Text::from(name);
        m.functions
            .insert(key.clone(), full.functions.get(&key).unwrap().clone());
    }
    m.bind_runtime_archive(verum_compiler::embedded_stdlib_vbc::get_runtime_archive);
    m
}

fn expect_slot_errors(metadata: CoreMetadata, rejected: bool) {
    let errors = check_client(&std::sync::Arc::new(metadata))(IMPORTED_EXCHANGE);
    assert_eq!(errors.len(), usize::from(rejected), "{errors:?}");
    assert!(
        errors
            .iter()
            .all(|e| e.starts_with("E312") && e.contains("slot")),
        "{errors:?}"
    );
}

#[test]
fn archived_exchange_rejects_stale_or_ambiguous_declarations() {
    let selected = exchange_surface();
    expect_slot_errors(selected.clone(), false);
    let key = Text::from("core.base.memory.replace");
    let mut detached = selected.clone();
    detached.runtime_archive = None;
    expect_slot_errors(detached, true);
    let mut stale = selected.clone();
    stale.receiver_projection_members[0].1 ^= 1;
    expect_slot_errors(stale, true);
    let mut swapped = selected.clone();
    swapped.functions.get_mut(&key).unwrap().params.swap(0, 1);
    expect_slot_errors(swapped, true);
    let mut foreign = selected.clone();
    foreign.functions.get_mut(&key).unwrap().module_path = "core.intrinsics".into();
    expect_slot_errors(foreign, true);
    let mut ambiguous = selected;
    let mut alias = ambiguous.functions.get(&key).unwrap().clone();
    alias.name = "core.base.memory.other".into();
    ambiguous.functions.insert(alias.name.clone(), alias);
    expect_slot_errors(ambiguous, true);
}

#[test]
fn archived_exchange_requires_owned_input_and_verified_transfer_control_flow() {
    use std::sync::OnceLock;
    use verum_vbc::{
        Instruction,
        archive::{ArchiveBuilder, VbcArchive},
        bytecode,
        instruction::CompareOp,
        value_use::ValueUsePlan,
    };

    fn altered_archive(change: usize) -> VbcArchive {
        let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive().unwrap();
        let mut module = archive.load_module("core.base").unwrap();
        let key = module
            .functions
            .iter()
            .position(|f| module.get_string(f.name) == Some("core.base.memory.replace"))
            .unwrap();
        let f = &mut module.functions[key];
        match change {
            0 => {}
            1 => {
                f.has_source_body = false;
                f.owned_value_parameters = false;
                f.source_definition = None;
            }
            2 => f.owned_value_parameters = false,
            3 => f.value_uses.as_mut().unwrap().signature_hash[0] ^= 1,
            4 => {
                // Reseal both the body and signature after reversing the
                // copy/transfer choice. A valid seal alone proves no semantics.
                let start = f.bytecode_offset as usize;
                let end = start + f.bytecode_length as usize;
                let mut ops = bytecode::decode_instructions(&module.bytecode[start..end]).unwrap();
                bytecode::jump_offsets_to_instr_indices(&mut ops);
                let cmp = ops
                    .iter_mut()
                    .find_map(|op| match op {
                        Instruction::CmpI { op, .. } if *op == CompareOp::Eq => Some(op),
                        _ => None,
                    })
                    .unwrap();
                *cmp = CompareOp::Ne;
                let receipt = f.value_uses.take().unwrap();
                f.value_uses = Some(ValueUsePlan::new(&ops, receipt.uses, f).unwrap());
                let mut bytes = List::new().into();
                bytecode::encode_instructions_with_fixup(&ops, &mut bytes);
                module.bytecode[start..end].copy_from_slice(&bytes);
            }
            _ => unreachable!(),
        }
        let mut builder = ArchiveBuilder::new().with_compression();
        builder.add_module("core.base", &module, &[]).unwrap();
        let result = builder.finish();
        result
            .load_module("core.base")
            .expect("mutation remains loadable");
        result
    }
    fn loader<const N: usize>() -> Option<&'static VbcArchive> {
        static FIXTURES: [OnceLock<VbcArchive>; 5] = [const { OnceLock::new() }; 5];
        Some(FIXTURES[N].get_or_init(|| altered_archive(N)))
    }
    for (index, load) in [
        loader::<0> as verum_types::core_metadata::ProjectionArchive,
        loader::<1>,
        loader::<2>,
        loader::<3>,
        loader::<4>,
    ]
    .into_iter()
    .enumerate()
    {
        let mut metadata = exchange_surface();
        metadata.receiver_projection_members = load()
            .unwrap()
            .index
            .iter()
            .map(|entry| (entry.name.as_str().into(), entry.content_hash))
            .collect();
        metadata.bind_runtime_archive(load);
        expect_slot_errors(metadata, index != 0);
    }
}

const LENDING_RECORD: &str = r#"
    module consumer;
    mount core.context.provider.Provider;
    fn loans() {
        let mut factory = Provider.new(fn() -> Int { 42 });
        let mut supplied = Provider.of(7);
        let first: &Int = factory.get_ref();
        assert(factory.is_resolved());
        assert_eq(*first, 42);
        let second: &Int = supplied.get_ref();
        assert(supplied.is_resolved());
        assert_eq(*second, 7);
    }
"#;

#[test]
fn lending_writes_keep_shared_observation_and_conflicts_distinct() {
    let metadata = verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().unwrap();
    let check = check_client(&metadata);
    let errors = check(LENDING_RECORD);
    assert!(errors.is_empty(), "{errors:?}");
    for receiver in ["factory", "supplied"] {
        let conflict = check(&LENDING_RECORD.replace(
            &format!("assert({receiver}.is_resolved())"),
            &format!("{receiver}.reset()"),
        ));
        assert!(
            conflict
                .iter()
                .any(|e| e.starts_with("E310") && e.contains(receiver)),
            "{conflict:?}"
        );
    }
    // A bounded update does not turn an unknown pre-call origin into an owned one.
    let unknown = check(
        r#"
        module consumer;
        mount core.context.provider.Provider;
        fn make() -> Provider<Int>;
        fn opaque() {
            let mut p = make();
            let r: &Int = p.get_ref();
            assert(p.is_resolved());
            assert_eq(*r, 7);
        }
    "#,
    );
    assert!(
        unknown
            .iter()
            .any(|e| e.starts_with("E312") && e.contains("possible write")),
        "{unknown:?}"
    );
}

#[test]
fn lending_writes_require_a_scoped_field_call_and_read_only_reborrow() {
    use std::sync::{Arc, OnceLock};
    use verum_vbc::{
        Instruction,
        archive::{ArchiveBuilder, VbcArchive},
        bytecode,
        instruction::CbgrSubOpcode,
        value_use::ValueUsePlan,
    };
    fn fixture<const CHANGE: usize>() -> Option<&'static VbcArchive> {
        static CASES: [OnceLock<VbcArchive>; 4] = [const { OnceLock::new() }; 4];
        Some(CASES[CHANGE].get_or_init(|| {
            let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive().unwrap();
            let mut m = archive.load_module("core.context").unwrap();
            let key = if CHANGE == 1 {
                "core.context.provider.ProviderStorage.resolve"
            } else {
                "core.context.provider.Provider.get_ref"
            };
            let index = m
                .functions
                .iter()
                .position(|f| m.get_string(f.name) == Some(key))
                .unwrap();
            let f = &mut m.functions[index];
            if CHANGE == 1 {
                f.value_uses.as_mut().unwrap().signature_hash[0] ^= 1;
            } else if CHANGE != 0 {
                let start = f.bytecode_offset as usize;
                let end = start + f.bytecode_length as usize;
                let mut ops = bytecode::decode_instructions(&m.bytecode[start..end]).unwrap();
                bytecode::jump_offsets_to_instr_indices(&mut ops);
                if CHANGE == 2 {
                    // The witness still names a checked call, but passes the
                    // whole receiver in place of its one projected field.
                    let first = ops
                        .iter_mut()
                        .find_map(|op| match op {
                            Instruction::Mov { src, .. } => Some(src),
                            _ => None,
                        })
                        .unwrap();
                    *first = verum_vbc::Reg(0);
                } else {
                    // Change the borrowed capability while keeping a valid plan.
                    let mask = ops
                        .iter_mut()
                        .find_map(|op| match op {
                            Instruction::CbgrExtended { sub_op, operands }
                                if *sub_op == CbgrSubOpcode::CapAttenuate as u8 =>
                            {
                                Some(operands)
                            }
                            _ => None,
                        })
                        .unwrap();
                    let byte = mask.len() - 2;
                    mask[byte] |= 2;
                }
                let receipt = f.value_uses.take().unwrap();
                f.value_uses = Some(ValueUsePlan::new(&ops, receipt.uses, f).unwrap());
                let mut wire = List::new().into();
                bytecode::encode_instructions_with_fixup(&ops, &mut wire);
                m.bytecode[start..end].copy_from_slice(&wire);
            }
            let mut builder = ArchiveBuilder::new().with_compression();
            builder.add_module("core.context", &m, &[]).unwrap();
            builder
                .add_module("core.base", &archive.load_module("core.base").unwrap(), &[])
                .unwrap();
            let archive = builder.finish();
            archive.load_module("core.context").unwrap();
            archive
        }))
    }
    let original = verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().unwrap();
    let mut metadata = Arc::new((*original).clone());
    for (i, load) in [
        fixture::<0> as verum_types::core_metadata::ProjectionArchive,
        fixture::<1>,
        fixture::<2>,
        fixture::<3>,
    ]
    .into_iter()
    .enumerate()
    {
        let m = Arc::get_mut(&mut metadata).unwrap();
        m.receiver_projection_members = load()
            .unwrap()
            .index
            .iter()
            .map(|e| (e.name.as_str().into(), e.content_hash))
            .collect();
        m.bind_runtime_archive(load);
        let check = check_client(&metadata);
        let errors = check(LENDING_RECORD);
        if i == 0 {
            assert!(errors.is_empty(), "{errors:?}");
        } else {
            for name in ["factory", "supplied"] {
                assert!(
                    errors.iter().any(|e| e.starts_with("E312")
                        && e.contains(name)
                        && e.contains("possible write")),
                    "mutation {i} {errors:?}"
                );
            }
        }
    }
}

const ARCHIVED_RECORD_CONSTRUCTION: &str = r#"
    module consumer;
    mount core.context.provider.Provider;
    fn cache() {
        let mut factory = Provider.new(fn() -> Int { 42 });
        let mut supplied = Provider.of(7);
        assert_eq(factory.get(), 42);
        assert_eq(supplied.get(), 7);
        factory.reset();
        supplied.reset();
        assert(!factory.is_resolved());
        assert_eq(factory.get(), 42);
        assert_eq(supplied.get(), 7);
    }
"#;

#[test]
fn archived_record_transfers_retain_the_actual_payload_and_exclusive_loan() {
    let metadata = verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().unwrap();
    let check = check_client(&metadata);
    let errors = check(ARCHIVED_RECORD_CONSTRUCTION);
    assert!(errors.is_empty(), "{errors:?}");
    let conflict = check(
        r#"
        module consumer;
        mount core.context.provider.Provider;
        fn conflict() {
            let mut p = Provider.of(8);
            let borrowed: &Int = p.get_ref();
            p.reset();
            assert_eq(*borrowed, 8);
        }
        "#,
    );
    assert!(
        conflict
            .iter()
            .any(|error| error.starts_with("E310") && error.contains("p")),
        "{conflict:?}"
    );
    let absent = check(
        r#"
        module consumer;
        mount core.context.provider.Provider;
        fn supply(x: Int) -> Provider<Int>;
        fn opaque() {
            let mut p = supply(7);
            p.get();
            p.reset();
        }
        "#,
    );
    assert!(
        absent
            .iter()
            .any(|error| error.starts_with("E312") && error.contains("possible write")),
        "{absent:?}"
    );
}

#[test]
fn archived_record_constructor_requires_a_paired_verified_body_on_every_path() {
    use std::sync::{Arc, OnceLock};
    use verum_vbc::{
        Instruction,
        archive::{ArchiveBuilder, VbcArchive},
        bytecode,
        instruction::CompareOp,
        value_use::ValueUsePlan,
    };

    fn paired<const ALTER: usize>() -> Option<&'static VbcArchive> {
        static PAIRS: [OnceLock<VbcArchive>; 5] = [const { OnceLock::new() }; 5];
        Some(PAIRS[ALTER].get_or_init(|| {
            let archive = verum_compiler::embedded_stdlib_vbc::get_runtime_archive().unwrap();
            let mut module = archive.load_module("core.context").unwrap();
            if ALTER != 0 {
                let names: &[&str] = if ALTER == 1 {
                    &[
                        "core.context.provider.Provider.of",
                        "core.context.provider.Provider.new",
                    ]
                } else {
                    &["core.context.provider.ScopedProvider.new"]
                };
                for &name in names {
                    let slot = module
                        .functions
                        .iter()
                        .position(|f| module.get_string(f.name) == Some(name))
                        .unwrap();
                    let f = &mut module.functions[slot];
                    let start = f.bytecode_offset as usize;
                    let end = start + f.bytecode_length as usize;
                    let mut ops =
                        bytecode::decode_instructions(&module.bytecode[start..end]).unwrap();
                    bytecode::jump_offsets_to_instr_indices(&mut ops);
                    // Reseal each mutation. The body itself must still prove
                    // the field source, transfer and both retirement paths.
                    if ALTER == 2 {
                        let field = ops
                            .iter_mut()
                            .find_map(|op| match op {
                                Instruction::SetF {
                                    field_idx: 0,
                                    value,
                                    ..
                                } => Some(value),
                                _ => None,
                            })
                            .unwrap();
                        assert_eq!(field.0, 0);
                        field.0 = 1;
                    } else if ALTER == 3 {
                        let unwind = ops
                            .iter_mut()
                            .rev()
                            .find_map(|op| match op {
                                Instruction::DropTyped { src, .. } => Some(src),
                                _ => None,
                            })
                            .unwrap();
                        assert_eq!(unwind.0, 1);
                        unwind.0 = 0;
                    } else if ALTER == 4 {
                        let cleared = ops
                            .iter_mut()
                            .find_map(|op| match op {
                                Instruction::LoadUnit { dst } => Some(dst),
                                _ => None,
                            })
                            .unwrap();
                        assert_eq!(cleared.0, 1);
                        cleared.0 = 0;
                    } else if name.ends_with(".of") {
                        let index = ops
                            .iter_mut()
                            .find_map(|op| match op {
                                Instruction::SetVariantData { field, .. } if *field == 1 => {
                                    Some(field)
                                }
                                _ => None,
                            })
                            .unwrap();
                        *index = 0;
                    } else {
                        let cmp = ops
                            .iter_mut()
                            .find_map(|op| match op {
                                Instruction::CmpI { op, .. } if *op == CompareOp::Eq => Some(op),
                                _ => None,
                            })
                            .unwrap();
                        *cmp = CompareOp::Ne;
                    }
                    let receipt = f.value_uses.take().unwrap();
                    f.value_uses = Some(ValueUsePlan::new(&ops, receipt.uses, f).unwrap());
                    let mut wire = List::new().into();
                    bytecode::encode_instructions_with_fixup(&ops, &mut wire);
                    module.bytecode[start..end].copy_from_slice(&wire);
                }
            }
            let mut builder = ArchiveBuilder::new().with_compression();
            builder.add_module("core.context", &module, &[]).unwrap();
            let archive = builder.finish();
            archive.load_module("core.context").unwrap();
            archive
        }))
    }

    let original = verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().unwrap();
    let mut metadata = Arc::new((*original).clone());
    for (alter, load) in [
        paired::<0> as verum_types::core_metadata::ProjectionArchive,
        paired::<1>,
        paired::<2>,
        paired::<3>,
        paired::<4>,
    ]
    .into_iter()
    .enumerate()
    {
        let m = Arc::get_mut(&mut metadata).unwrap();
        m.receiver_projection_members = load()
            .unwrap()
            .index
            .iter()
            .map(|e| (e.name.as_str().into(), e.content_hash))
            .collect();
        m.bind_runtime_archive(load);
        let pair = check_client(&metadata)(
            r#"
            module consumer;
            mount core.context.provider.ScopedProvider;
            fn check() {
                let action: fn() -> Int = || {
                    let inner = ScopedProvider.new(62, -77);
                    73
                };
            }
        "#,
        );
        if alter > 1 {
            assert!(
                pair.iter().any(|e| e.starts_with("E400 ")),
                "{alter} {pair:?}"
            );
            continue;
        }
        assert!(pair.is_empty(), "{alter} {pair:?}");
        let valid = alter == 0;
        let errors = check_client(&metadata)(ARCHIVED_RECORD_CONSTRUCTION);
        let callback = check_client(&metadata)(ARCHIVED_SCALAR_CONSTRUCTION);
        if valid {
            assert!(callback.is_empty(), "{callback:?}");
        } else {
            expect_unproved_callback(&callback);
        }
        if valid {
            assert!(errors.is_empty(), "{errors:?}");
        } else {
            for name in ["factory", "supplied"] {
                assert!(
                    errors.iter().any(|e| e.starts_with("E312")
                        && e.contains(name)
                        && e.contains("possible write")),
                    "{errors:?}"
                );
            }
        }
    }
}

const ARCHIVED_SCALAR_CONSTRUCTION: &str = r#"
    module consumer;
    mount core.context.provider.Provider;
    fn chain() {
        let mut p = Provider.new(fn() -> Int { 5 });
        let mut fm = p.flat_map(fn(x: Int) -> Provider<Int> { Provider.of(x + 100) });
        assert_eq(fm.get(), 105);
    }
"#;

fn expect_unproved_callback(errors: &List<Text>) {
    assert!(
        errors.iter().any(|error| error.starts_with("E400")
            && error.contains("excludes {Async}")
            && error.contains("Provider<Int>")),
        "{errors:?}"
    );
}

#[test]
fn archived_record_constructor_proves_only_the_selected_scalar_invocation() {
    let metadata = verum_compiler::embedded_stdlib_metadata::get_runtime_metadata().unwrap();
    let check = check_client(&metadata);
    let errors = check(ARCHIVED_SCALAR_CONSTRUCTION);
    assert!(errors.is_empty(), "{errors:?}");

    let pending = ARCHIVED_SCALAR_CONSTRUCTION
        .replace("fn chain()", "fn chain(work: async fn(Int) -> Int)")
        .replace("x + 100", "work(x)");
    expect_unproved_callback(&check(&pending));

    let mut unpaired = (*metadata).clone();
    unpaired.receiver_projection_members.clear();
    expect_unproved_callback(&check_client(&std::sync::Arc::new(unpaired))(
        ARCHIVED_SCALAR_CONSTRUCTION,
    ));

    let mut foreign = (*metadata).clone();
    foreign
        .functions
        .get_mut(&Text::from("core.context.provider.Provider.of"))
        .unwrap()
        .origin_module_path = Some("other.provider".into());
    expect_unproved_callback(&check_client(&std::sync::Arc::new(foreign))(
        ARCHIVED_SCALAR_CONSTRUCTION,
    ));
}
