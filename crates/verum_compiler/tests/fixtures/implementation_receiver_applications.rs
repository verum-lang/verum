use super::{
    CodegenConfig, CoreMetadata, OWNER, TypeChecker, VbcCodegen, VbcModule, consumer_errors,
    errors, parse, publish,
};
use verum_ast::ItemKind;
use verum_ast::Module;
use verum_ast::source_implementation::AssociatedImplementationSource;
use verum_ast::source_signature::{
    checked_implementation_applications, set_checked_implementation_applications,
};
use verum_ast::ty::WherePredicateKind;
use verum_ast::ty::{ConsumedApplicationCondition, ConsumedApplicationPart};
use verum_common::List;

const IMPLEMENTATIONS: &str = r#"
    public type Pull is protocol {
        type Item;
        fn pull(&mut self) -> MaybeValue<Self.Item>;
    };
    public type Cursor<Tag, F> is { public tag: Tag, public slot: MaybeValue<F> };
    implement<F: Work, Tag> Pull for Cursor<Tag, F> {
        type Item = F.Value;
        fn pull(&mut self) -> MaybeValue<F.Value> {
            match by_slot(&mut self.slot) {
                MaybeValue.Ready(Completion.Finished(value)) => MaybeValue.Ready(value),
                _ => MaybeValue.Pending,
            }
        }
    }
    public type Quiet<Tag, F> is { public tag: Tag, public slot: MaybeValue<F> };
    implement<Tag, F: Work> Pull for Quiet<Tag, F> {
        type Item = F.Value;
        fn pull(&mut self) -> MaybeValue<F.Value> { MaybeValue.Pending }
    }
"#;

fn checked_producer(associated: bool, explicit: bool) -> Module {
    checked_producer_with(associated, explicit, IMPLEMENTATIONS)
}

fn checked_producer_with(associated: bool, explicit: bool, implementations: &str) -> Module {
    let enclosing = super::associated_consumption_source();
    let source = format!(
        "{}\n{}\n{implementations}",
        enclosing,
        super::borrowed_slot_applications::provider("F.Value", false)
    );
    let source = if explicit {
        source.replace(
            "type Value=F.Value;",
            r#"
            type Value=F.Value;
            fn finish(mut self) -> Completion<Self,F.Value> {
                match self.read_inner() {
                    MaybeValue.Ready(number) => Completion.Finished(number),
                    MaybeValue.Pending => Completion.Waiting(self),
                }
            }
        "#,
        )
    } else {
        source
    };
    let source = if associated {
        source
    } else {
        source
            .replace("type Value;", "")
            .replace("type Value=F.Value;", "")
            .replace("Self.Value", "Int")
            .replace("F.Value", "Int")
    };
    let mut ast = parse(&source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, &source);
    assert!(
        failures.is_empty(),
        "declaring implementations: {failures:#?}"
    );
    checker.commit_resolved_call_targets(&mut ast);
    ast
}

fn cursor_condition() -> ConsumedApplicationCondition {
    ConsumedApplicationCondition {
        receiver: List::from_iter([
            ConsumedApplicationPart::Parameter(1),
            ConsumedApplicationPart::Nominal {
                owner: "archive.equalities.Both".into(),
                arguments: 1,
            },
        ]),
        protocol: "archive.equalities.Driver".into(),
        method: "finish".into(),
        arguments: 0,
    }
}

#[test]
fn associated_assignments_check_the_selected_cursor_body_during_declaration_preparation() {
    let enclosing = super::associated_consumption_source();
    let slot = super::borrowed_slot_applications::provider("F.Value", false);
    for (cursor, output, value, accepted) in [
        ("Cursor", "Int", "self.value", true),
        ("Cursor", "&Int", "&self.value", false),
        ("Quiet", "&Int", "&self.value", true),
    ] {
        let source = format!(r#"
            {enclosing}
            {slot}
            {IMPLEMENTATIONS}
            type Chosen is {{value:Int}};
            implement Work for Chosen {{
                type Value = {output};
                fn read(&mut self, clock:&mut Tick)->MaybeValue<{output}> {{
                    MaybeValue.Ready({value})
                }}
            }}
            type Sequence is protocol {{ type State: Pull; }};
            type Feed is ();
            implement Sequence for Feed {{ type State={cursor}<Int,Chosen>; }}
        "#);
        let ast = parse(&source);
        for registered in [true, false] {
            let mut checker = TypeChecker::with_minimal_context();
            checker.register_primitives();
            if registered {
                let mut registry = verum_modules::ModuleRegistry::new();
                registry.register(verum_modules::ModuleInfo::new(
                    verum_modules::ModuleId::new(0),
                    verum_modules::ModulePath::from_str(OWNER),
                    ast.clone(),
                    verum_ast::FileId::new(0),
                    source.as_str().into(),
                ));
                checker.set_module_registry_direct(registry);
            }
            checker.set_current_module_path(OWNER);
            checker.register_stdlib_types_for_module(&ast);
            let diagnostics = errors(&mut checker, &source);
            if accepted {
                assert!(diagnostics.is_empty(), "{cursor} {output} registered={registered}: {diagnostics:#?}");
            } else {
                assert!(diagnostics.iter().any(|error| error.starts_with("E312 ")),
                    "{cursor} {output} registered={registered}: {diagnostics:#?}");
            }
        }
    }
}

fn check_missing_or_invalid_conditions(
    reopened: &VbcModule,
    condition: &ConsumedApplicationCondition,
) {
    let mut missing = reopened.clone();
    let mut stripped = 0;
    for descriptor in &mut missing.types {
        for entry in &mut descriptor.protocols {
            let Some(carrier) = &entry.source_implementation else {
                continue;
            };
            let mut block = carrier.declaration().unwrap();
            if checked_implementation_applications(&block).is_none_or(|rows| rows.is_empty()) {
                continue;
            }
            let mut bad = block.clone();
            let clause = bad.generic_where_clause.as_mut().unwrap();
            let receipt = clause
                .predicates
                .iter()
                .find(|p| {
                    matches!(
                        p.kind,
                        WherePredicateKind::ImplementationReceiverApplications(_)
                    )
                })
                .unwrap()
                .clone();
            clause.predicates.push(receipt);
            assert!(AssociatedImplementationSource::new(OWNER.into(), &bad).is_err());
            let mut wrong_slot = condition.clone();
            wrong_slot.receiver[0] = ConsumedApplicationPart::Parameter(3);
            let mut bad = block.clone();
            set_checked_implementation_applications(&mut bad, List::from_single(wrong_slot));
            assert!(AssociatedImplementationSource::new(OWNER.into(), &bad).is_err());
            block
                .generic_where_clause
                .as_mut()
                .unwrap()
                .predicates
                .retain(|p| {
                    !matches!(
                        p.kind,
                        WherePredicateKind::ImplementationReceiverApplications(_)
                    )
                });
            entry.source_implementation = Some(
                AssociatedImplementationSource::new(carrier.origin_module().into(), &block)
                    .unwrap(),
            );
            stripped += 1;
        }
    }
    assert_eq!(stripped, 1);
    assert!(
        publish(&missing)
            .unwrap_err()
            .contains("consuming implementation receiver")
    );
}

fn check_clients(metadata: &CoreMetadata, associated: bool, explicit: bool) {
    for eager in [false, true] {
        for (fields, output, read, valid) in [
            ("value:Int", "Int", "MaybeValue.Ready(self.value)", true),
            ("saved:&Int", "&Int", "MaybeValue.Ready(self.saved)", true),
            ("value:Int", "&Int", "MaybeValue.Ready(&self.value)", false),
            ("value:Int", "&Tick", "MaybeValue.Ready(clock)", false),
            (
                "saved:&Tick",
                "Int",
                "self.saved=clock; MaybeValue.Pending",
                false,
            ),
            // The body-free override has no derivation for a returned receiver
            // that contains a reference, even if this particular member is idle.
            ("saved:&Tick", "Int", "MaybeValue.Pending", !explicit),
        ] {
            if !associated && output != "Int" {
                continue;
            }
            let witness = if associated {
                format!("type Value = {output};")
            } else {
                String::new()
            };
            for (kind, invoke) in [
                ("Cursor", "slot.pull()"),
                ("Cursor", "forward(slot)"),
                ("Quiet", "slot.pull()"),
                ("Quiet", "forward(slot)"),
            ] {
                let client = format!(
                    r#"
                        mount archive.equalities.{{MaybeValue,Completion,Tick,Work,Pull,Cursor,Quiet}};
                        type Chosen is {{ {fields} }};
                        implement Work for Chosen {{
                            {witness}
                            fn read(&mut self, clock:&mut Tick) -> MaybeValue<{output}> {{ {read} }}
                        }}
                        fn forward<N:Pull>(node:&mut N) -> MaybeValue<N.Item> {{ node.pull() }}
                        fn examine(slot:&mut {kind}<Int,Chosen>) {{ let result = {invoke}; }}
                    "#
                );
                let diagnostics = consumer_errors(metadata, &client, eager);
                if valid || kind == "Quiet" {
                    assert!(
                        diagnostics.is_empty(),
                        "associated={associated} explicit={explicit} eager={eager}\n{client}\n{diagnostics:#?}"
                    );
                } else {
                    assert!(
                        !diagnostics.is_empty()
                            && diagnostics.iter().all(|e| e.starts_with("E312 ")),
                        "associated={associated} explicit={explicit} eager={eager}\n{client}\n{diagnostics:#?}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_module_function_called_inside_an_implementation_keeps_its_own_result_conditions() {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_modules::{
        ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
    };

    let source = format!(
        "{}\n{}",
        super::associated_consumption_source(),
        super::borrowed_slot_applications::provider("F.Value", false)
    );
    let file = FileId::new(1);
    let module = FastParser::new().parse_module_str(&source, file).unwrap();
    let id = ModuleId::new(1);
    let path = ModulePath::from_str(OWNER);
    let mut entry = ModuleInfo::new(id, path.clone(), module.clone(), file, source.into());
    entry.exports = extract_exports_from_module(&module, id, &path).unwrap();
    let mut registry = ModuleRegistry::new();
    registry.register(entry);

    let ast = checked_producer(true, false);
    let mut generator = VbcCodegen::with_config(CodegenConfig::new(OWNER));
    let image = generator.collect_declaration_interface(&[&ast]).unwrap();
    let wire = verum_vbc::serialize::serialize_module(&image).unwrap();
    let reopened = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
    let metadata = publish(&reopened).unwrap();

    for (fields, output, read, allowed) in [
        ("outside: &Int", "&Int", "self.outside", true),
        ("inline: Int", "&Int", "&self.inline", false),
        ("outside: &Int", "(Int, &Int)", "(*self.outside, self.outside)", true),
        ("outside: &Int, inline: Int", "(Int, &Int)", "(*self.outside, &self.inline)", false),
        ("outside: &Int", "(Int, &Int)", "(*self.outside, &clock.step)", false),
    ] {
        for (import, call) in [
            ("mount archive.equalities.by_slot;", "by_slot"),
            ("", "archive.equalities.by_slot"),
        ] {
            let client = format!(
                r#"
                mount archive.equalities.{{MaybeValue,Completion,Tick,Work}};
                {import}
                type Reading is {{ {fields} }};
                implement Work for Reading {{
                    type Value = {output};
                    fn read(&mut self, clock: &mut Tick) -> MaybeValue<{output}> {{
                        MaybeValue.Ready({read})
                    }}
                }}
                type Holder is {{ slot: MaybeValue<Reading> }};
                implement Holder {{
                    fn pull(&mut self) -> MaybeValue<{output}> {{
                        match {call}(&mut self.slot) {{
                            MaybeValue.Ready(Completion.Finished(n)) => MaybeValue.Ready(n),
                            _ => MaybeValue.Pending,
                        }}
                    }}
                }}
                fn examine(slot: &mut Holder) {{ let result = slot.pull(); }}
            "#
            );
            let mut checker = TypeChecker::with_minimal_context();
            checker.register_primitives();
            checker.set_current_cog("archive");
            checker.set_current_module_path("archive.client");
            checker.set_module_registry_direct(registry.clone());
            checker.register_stdlib_types_for_module(&parse(&client));
            let mut from_source = errors(&mut checker, &client);
            for diagnostic in checker.diagnostics().iter().filter(|d| d.is_error()) {
                from_source.push(
                    format!(
                        "{} {}",
                        diagnostic.code().unwrap_or("unclassified"),
                        diagnostic.message()
                    )
                    .into(),
                );
            }
            for (tier, diagnostics) in [
                ("source", from_source),
                ("lazy", consumer_errors(&metadata, &client, false)),
                ("eager", consumer_errors(&metadata, &client, true)),
            ] {
                if allowed {
                    assert!(diagnostics.is_empty(), "{tier} {call} {read}: {diagnostics:#?}");
                } else {
                    assert!(
                        !diagnostics.is_empty()
                            && diagnostics.iter().all(|d| d.starts_with("E312 ")),
                        "{tier} {call} {read}: {diagnostics:#?}"
                    );
                }
            }
        }
    }
}

#[test]
fn receiver_aliases_restore_the_implementation_arguments_in_declaration_order() {
    let through = r#"
        public type Local<Tag, F> is { public tag: Tag, public slot: MaybeValue<F> };
        public type Through<F, Tag> is Local<Tag, F>;
        implement<F: Work, Tag> Pull for Through<F, Tag> {
            type Item = F.Value;
            fn pull(&mut self) -> MaybeValue<F.Value> {
                match by_slot(&mut self.slot) {
                    MaybeValue.Ready(Completion.Finished(value)) => MaybeValue.Ready(value),
                    _ => MaybeValue.Pending,
                }
            }
        }
    "#;
    let ast = checked_producer_with(true, false, &format!("{IMPLEMENTATIONS}\n{through}"));
    let mut through_condition = cursor_condition();
    through_condition.receiver[0] = ConsumedApplicationPart::Parameter(0);
    let conditions: List<_> = ast.items.iter().filter_map(|item| match &item.kind {
        ItemKind::Impl(block) => checked_implementation_applications(block),
        _ => None,
    }).collect();
    assert!(conditions.contains(&std::slice::from_ref(&through_condition)),
        "the alias owns F in slot 0, not the expanded record's slot 1: {conditions:#?}");
    let mut generator = VbcCodegen::with_config(CodegenConfig::new(OWNER));
    let interface = generator.collect_declaration_interface(&[&ast]).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&interface).unwrap();
    let reopened = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let metadata = publish(&reopened).unwrap();

    // The alias is transparent for dispatch, but the encoded implementation
    // must still belong to its own declaration and not to the underlying record.
    let mut misplaced = metadata.clone();
    misplaced.implementations.iter_mut()
        .find(|implementation| implementation.target_type.as_str() == "Through")
        .expect("aliased Pull implementation")
        .target_type = "Local".into();
    for eager in [false, true] {
        let diagnostics = consumer_errors(&misplaced, r#"
            mount archive.equalities.{Local, Through, Pull};
            fn inspect(source: &Local<Int, Int>) {}
        "#, eager);
        assert!(diagnostics.iter().any(|d| d.starts_with("E405 ")
            && d.contains("source implementation differs from its metadata protocol or target owner")),
            "misplaced owner, eager={eager}: {diagnostics:#?}");
    }
    for (receiver, allowed) in [
        ("External", true),
        ("Inner", false),
        ("Reordered<Saved, Inline>", true),
        ("Reordered<Inline, Saved>", false),
        ("Chained<Saved>", true),
        ("Chained<Inline>", false),
        ("Identity<Identity<External>>", true),
        ("Identity<Identity<Inner>>", false),
        // An imported implementation written on the reordered alias must
        // also refuse the inline child when dispatch uses the nominal target.
        ("Local<Inline, Saved>", true),
        ("Local<Saved, Inline>", false),
        ("Through<Saved, Inline>", true),
        ("Through<Inline, Saved>", false),
    ] {
        let client = format!(r#"
            mount archive.equalities.{{MaybeValue, Tick, Work, Pull, Cursor, Local, Through}};
            type Saved is {{ field: &Int }};
            type Inline is {{ field: Int }};
            implement Work for Saved {{
                type Value = &Int;
                fn read(&mut self, clock: &mut Tick) -> MaybeValue<&Int> {{ MaybeValue.Ready(self.field) }}
            }}
            implement Work for Inline {{
                type Value = &Int;
                fn read(&mut self, clock: &mut Tick) -> MaybeValue<&Int> {{ MaybeValue.Ready(&self.field) }}
            }}
            type External is Cursor<Inline, Saved>;
            type Inner is Cursor<Saved, Inline>;
            type Reordered<F, Tag> is Cursor<Tag, F>;
            type Chained<F> is Reordered<F, Int>;
            type Identity<T> is T;
            fn examine(source: &mut {receiver}) {{ let result = source.pull(); }}
        "#);
        for eager in [false, true] {
            let diagnostics = consumer_errors(&metadata, &client, eager);
            if allowed {
                assert!(diagnostics.is_empty(), "{receiver}, eager={eager}: {diagnostics:#?}");
            } else {
                assert!(!diagnostics.is_empty() && diagnostics.iter().all(|d| d.starts_with("E312 ")),
                    "{receiver}, eager={eager}: {diagnostics:#?}");
            }
        }
    }
}

#[test]
fn selected_mutable_receiver_applications_survive_a_body_free_import() {
    let condition = cursor_condition();
    for (associated, interface_only, explicit) in [
        (true, true, false),
        (false, true, false),
        (false, false, false),
        (false, false, true),
    ] {
        let ast = checked_producer(associated, explicit);
        let declarations: List<_> = ast
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ItemKind::Impl(block) => Some(checked_implementation_applications(block)),
                _ => None,
            })
            .collect();
        let mut generator = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let image = if interface_only {
            generator.collect_declaration_interface(&[&ast])
        } else {
            generator.compile_module(&ast)
        }
        .expect("checked public producer");
        let wire = verum_vbc::serialize::serialize_module(&image).unwrap();
        let reopened = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata =
            publish(&reopened).expect("independent archive publisher and sidecar decoder");
        check_clients(&metadata, associated, explicit);
        assert!(
            declarations.contains(&Some(std::slice::from_ref(&condition))),
            "{declarations:#?}"
        );

        check_missing_or_invalid_conditions(&reopened, &condition);
        let prior = super::before_consuming_receiver_borrows(&image);
        let mut mislabeled = verum_vbc::serialize::serialize_module(&prior).unwrap();
        mislabeled[6..8].copy_from_slice(&107u16.to_le_bytes());
        let error = verum_vbc::deserialize::deserialize_module_validated(&mislabeled).unwrap_err();
        assert!(error.to_string().contains("2.108"), "{error}");
    }
}
