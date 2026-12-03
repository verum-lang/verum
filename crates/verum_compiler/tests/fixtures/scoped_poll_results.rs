use super::*;

#[test]
fn borrowed_poll_operand_survives_independent_publication() {
    let provider = r#"
        module archive.equalities;
        public type Tick is { value: Int };
        public type Step<T> is Pending | Done(T);
        public type Work is protocol {
            type Item;
            fn step(&mut self, clock: &mut Tick) -> Step<Self.Item>;
            fn finish(mut self) -> Self.Item {
                let mut clock = Tick { value: 3 };
                loop {
                    match self.step(&mut clock) {
                        Step.Done(value) => return value,
                        Step.Pending => {},
                    }
                }
            }
        };
    "#;
    let mut ast = parse(provider);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, provider);
    assert!(failures.is_empty(), "provider: {failures:#?}");
    checker.commit_resolved_call_targets(&mut ast);

    let external = r#"
        type Counter is { pending: Bool, value: &Int };
        implement Work for Counter {
            type Item = &Int;
            fn step(&mut self, clock: &mut Tick) -> Step<&Int> {
                if self.pending { self.pending = false; Step.Pending }
                else { Step.Done(self.value) }
            }
        }
        fn run(value: &Int) -> &Int { Counter { pending: true, value }.finish() }
    "#;
    let scalar = r#"
        type Counter is { value: Int };
        implement Work for Counter {
            type Item = Int;
            fn step(&mut self, clock: &mut Tick) -> Step<Int> {
                Step.Done(self.value)
            }
        }
        fn run() -> Int { Counter { value: 73 }.finish() }
    "#;
    let stores_borrow = r#"
        type Slot is { saved: Step<&Int> };
        type Counter is { slot: &mut Slot };
        implement Work for Counter {
            type Item = Int;
            fn step(&mut self, clock: &mut Tick) -> Step<Int> {
                self.slot.saved = Step.Done(&clock.value);
                Step.Done(73)
            }
        }
        fn run(slot: &mut Slot) -> Int { Counter { slot }.finish() }
    "#;
    let stores_on_drop = r#"
        type Drop is protocol { fn drop(&mut self); };
        type Slot is { saved: Step<&Int> };
        type affine Save is { target: &mut Slot, value: &Int };
        implement Drop for Save {
            fn drop(&mut self) { self.target.saved = Step.Done(self.value); }
        }
        type Counter is { slot: &mut Slot };
        implement Work for Counter {
            type Item = Int;
            fn step(&mut self, clock: &mut Tick) -> Step<Int> {
                let deferred = Save { target: self.slot, value: &clock.value };
                Step.Done(73)
            }
        }
        fn run(slot: &mut Slot) -> Int { Counter { slot }.finish() }
    "#;
    let returned_borrow = |source: &str| {
        format!(
            r#"
        type Counter is {{ value: Int }};
        implement Work for Counter {{
            type Item = &Int;
            fn step(&mut self, clock: &mut Tick) -> Step<&Int> {{
                Step.Done({source})
            }}
        }}
        fn run() -> &Int {{ Counter {{ value: 73 }}.finish() }}
    "#
        )
    };
    let from_clock = returned_borrow("&clock.value");
    let from_receiver = returned_borrow("&self.value");
    for interface in [false, true] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            codegen.collect_declaration_interface(&[&ast])
        } else {
            codegen.compile_module(&ast)
        }
        .expect("checked consuming default");
        let metadata = publish(&module).expect("validated archive");
        for eager in [false, true] {
            for (name, source, allowed) in [
                ("external reference", external, true),
                ("owned value", scalar, true),
                ("clock address", from_clock.as_str(), false),
                ("receiver address", from_receiver.as_str(), false),
                ("write through borrowed receiver", stores_borrow, false),
                ("local destructor writes the borrow", stores_on_drop, false),
            ] {
                let source = format!("mount archive.equalities.{{Tick,Step,Work}};\n{source}");
                let errors = consumer_errors(&metadata, &source, eager);
                assert!(
                    if allowed {
                        errors.is_empty()
                    } else {
                        errors.iter().any(|e| e.starts_with("E312 "))
                    },
                    "{name}, interface={interface}, eager={eager}: {errors:#?}"
                );
            }
        }
    }
}
