use super::{CoreMetadata, OWNER, consumer_errors};
use verum_ast::source_signature::{
    checked_borrowed_parameter_results, checked_consumed_applications,
    validate_published_source_signature,
};
use verum_ast::ty::WherePredicateKind;

pub(super) fn provider(output: &str, restore_pending: bool) -> String {
    let mut source = format!(
        r#"
        public fn by_slot<F>(slot: &mut MaybeValue<F>) -> MaybeValue<Completion<F, {output}>>
        where F: Work {{
            let previous: MaybeValue<F> = @intrinsic("replace", slot, MaybeValue.Pending);
            match previous {{
                MaybeValue.Ready(work) => MaybeValue.Ready(consume(work)),
                MaybeValue.Pending => MaybeValue.Pending,
            }}
        }}
    "#
    );
    if restore_pending {
        source.push_str(r#"
            public fn progress<F: Work>(slot: &mut MaybeValue<F>) -> Bool {
                match by_slot(slot) {
                    MaybeValue.Ready(Completion.Waiting(work)) => {
                        let previous: MaybeValue<F> = @intrinsic("replace", slot, MaybeValue.Ready(work));
                        false
                    }
                    MaybeValue.Ready(Completion.Finished(_)) => true,
                    MaybeValue.Pending => false,
                }
            }
        "#);
    }
    source
}

pub(super) fn check_clients(metadata: &CoreMetadata, associated: bool) {
    let header = |name: &str| {
        metadata
            .functions
            .get(&format!("{OWNER}.{name}").as_str().into())
            .unwrap()
            .source_signature
            .as_deref()
            .unwrap()
    };
    let condition = checked_consumed_applications(header("consume")).unwrap();
    assert_eq!(condition.len(), 1);
    let providers: &[&str] = if associated {
        &["by_slot"]
    } else {
        &["by_slot", "progress"]
    };
    for &name in providers {
        let declaration = header(name);
        assert!(declaration.body.is_none());
        assert_eq!(checked_consumed_applications(declaration), Some(condition));
        assert!(checked_borrowed_parameter_results(declaration).is_none());
        let mut incomplete = declaration.clone();
        incomplete
            .generic_where_clause
            .as_mut()
            .unwrap()
            .predicates
            .retain(|p| !matches!(p.kind, WherePredicateKind::ConsumedApplications(_)));
        assert!(
            validate_published_source_signature(&incomplete, false)
                .expect_err("the slot's selected application must be recorded")
                .contains("applied consuming")
        );
    }

    let check = |fields: &str, output: &str, read: &str, call: &str, allowed: bool| {
        let inputs = if associated {
            "by_slot"
        } else {
            "by_slot,progress"
        };
        let witness = if associated {
            format!("type Value = {output};")
        } else {
            String::new()
        };
        let client = format!(
            r#"
            mount archive.equalities.{{MaybeValue,Completion,Tick,Work,{inputs}}};
            type Chosen is {{ {fields} }};
            implement Work for Chosen {{
                {witness}
                fn read(&mut self, clock: &mut Tick) -> MaybeValue<{output}> {{ {read} }}
            }}
            {call}
        "#
        );
        for eager in [false, true] {
            let diagnostics = consumer_errors(metadata, &client, eager);
            if allowed {
                assert!(
                    diagnostics.is_empty(),
                    "eager={eager}\n{client}\n{diagnostics:#?}"
                );
            } else {
                assert!(
                    !diagnostics.is_empty() && diagnostics.iter().all(|e| e.starts_with("E312 ")),
                    "eager={eager}\n{client}\n{diagnostics:#?}"
                );
            }
        }
    };
    let scalar = r#"
        fn examine() -> Int {
            let mut slot = MaybeValue.Ready(Chosen { value: 73 });
            match by_slot(&mut slot) { MaybeValue.Ready(Completion.Finished(n)) => n, _ => 0 }
        }
    "#;
    check(
        "value: Int",
        "Int",
        "MaybeValue.Ready(self.value)",
        scalar,
        true,
    );
    let pending = r#"
        fn examine(outside: &Tick) -> Int {
            let mut slot = MaybeValue.Ready(Chosen { saved: outside });
            match by_slot(&mut slot) { MaybeValue.Ready(Completion.Waiting(work)) => work.saved.step, _ => 0 }
        }
    "#;
    let preserved = "MaybeValue.Pending";
    let changed = "self.saved = clock; MaybeValue.Pending";
    check("saved: &Tick", "Int", preserved, pending, true);
    check("saved: &Tick", "Int", changed, pending, false);
    if associated {
        let recover = r#"
            fn examine(outside: &Int) -> Int {
                let mut slot = MaybeValue.Ready(Chosen { saved: outside });
                match by_slot(&mut slot) { MaybeValue.Ready(Completion.Finished(n)) => *n, _ => 0 }
            }
        "#;
        check(
            "saved: &Int",
            "&Int",
            "MaybeValue.Ready(self.saved)",
            recover,
            true,
        );
        let input = "fn examine(slot: &mut MaybeValue<Chosen>) { let output = by_slot(slot); }";
        check(
            "waiting: Bool, value: Int",
            "Int",
            "if !self.waiting { self.waiting = true; return MaybeValue.Pending; } MaybeValue.Ready(self.value)",
            input,
            true,
        );
        check(
            "waiting: Bool, outside: &Int",
            "&Int",
            "if !self.waiting { let saved = self.outside; self.waiting = true; return MaybeValue.Ready(saved); } MaybeValue.Pending",
            input,
            true,
        );
        check(
            "waiting: Bool, value: Int",
            "&Int",
            "if !self.waiting { self.waiting = true; return MaybeValue.Ready(&self.value); } MaybeValue.Pending",
            input,
            false,
        );
        check(
            "waiting: Bool, saved: &Tick",
            "Int",
            "if !self.waiting { self.saved = clock; return MaybeValue.Pending; } MaybeValue.Ready(73)",
            input,
            false,
        );
        check(
            "value: Int",
            "&Int",
            "MaybeValue.Ready(&self.value)",
            input,
            false,
        );
        check(
            "value: Int",
            "&Tick",
            "MaybeValue.Ready(clock)",
            input,
            false,
        );
    } else {
        for call in [
            "fn examine(slot: &mut MaybeValue<Chosen>) -> Bool { progress(slot) }",
            "fn examine(slot: &mut MaybeValue<Chosen>) -> Bool { let advance = progress; advance(slot) }",
        ] {
            check("saved: &Tick", "Int", preserved, call, true);
            check("saved: &Tick", "Int", changed, call, false);
        }
    }
}
