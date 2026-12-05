use super::*;
use verum_ast::source_implementation::AssociatedImplementationSource;
use verum_ast::source_signature::{
    checked_consumed_applications, checked_implementation_applications,
    set_checked_implementation_applications,
};
use verum_ast::ty::{ConsumedApplicationCondition, ConsumedApplicationPart};

const DECLARATIONS: &str = r#"
    module archive.equalities;
    public type Duplicate is protocol { fn duplicate(&self) -> Self; };
    public type Produce is protocol { type Item; fn take(&mut self) -> Self.Item; };
    public type Pairs is protocol {
        type Item;
        fn pair(&mut self) -> (Self.Item, Self.Item);
        fn idle(&mut self) -> Int;
    };
    public type Holder<I> is { public source: I };
    public fn copies<T: Duplicate>(item: T) -> (T, T) {
        let saved = item.duplicate();
        (item, saved)
    }
    public fn from_holder<T: Duplicate, I: Produce<Item = T>>(holder: &mut Holder<I>) -> (T, T) {
        copies<T>(holder.source.take())
    }
"#;
const PROJECTED: &str = r#"
    implement<I: Produce> Pairs for Holder<I> where I.Item: Duplicate {
        type Item = I.Item;
        fn pair(&mut self) -> (I.Item, I.Item) { copies<I.Item>(self.source.take()) }
        fn idle(&mut self) -> Int { 73 }
    }
"#;
const EQUALITY_BOUND: &str = r#"
    implement<T: Duplicate, I: Produce<Item = T>> Pairs for Holder<I> {
        type Item = T;
        fn pair(&mut self) -> (T, T) { from_holder<T,I>(self) }
        fn idle(&mut self) -> Int { 73 }
    }
"#;
const CLIENT: &str = r#"
    type Entry is { tag: Int, stored: &Int };
    type Feed is { outside: &Int };
    implement Produce for Feed {
        type Item = Entry;
        fn take(&mut self) -> Entry { Entry { tag: 3, stored: self.outside } }
    }
    implement Duplicate for Entry {
        fn duplicate(&self) -> Entry { Entry { tag: self.tag, stored: self.stored } }
    }
"#;

fn requirement(projection: bool) -> ConsumedApplicationCondition {
    ConsumedApplicationCondition {
        receiver: List::from_single(ConsumedApplicationPart::BorrowedInput {
            parameter: 0,
            projection: projection.then(|| ("archive.equalities.Produce".into(), "Item".into())),
            implementation_method: projection.then(|| "pair".into()),
        }),
        protocol: "archive.equalities.Duplicate".into(),
        method: "duplicate".into(),
        arguments: 0,
    }
}

fn check_declared_slots(program: &VbcModule, metadata: &CoreMetadata) {
    let function = metadata
        .functions
        .get(&Text::from("archive.equalities.from_holder"))
        .unwrap()
        .source_signature
        .as_ref()
        .unwrap();
    assert_eq!(
        checked_consumed_applications(function),
        Some(std::slice::from_ref(&requirement(false)))
    );
    let mut found = 0;
    for descriptor in &program.types {
        for implementation in &descriptor.protocols {
            let Some(source) = &implementation.source_implementation else {
                continue;
            };
            let block = source.declaration().unwrap();
            let Some([row]) = checked_implementation_applications(&block) else {
                continue;
            };
            assert_eq!(row, &requirement(true));
            found += 1;
            let mut malformed = row.clone();
            malformed.arguments = 1;
            let mut other = block.clone();
            set_checked_implementation_applications(&mut other, List::from_single(malformed));
            assert!(
                AssociatedImplementationSource::new(source.origin_module().into(), &other).is_err()
            );
            for member in [None, Some("undefined".into())] {
                let mut malformed = row.clone();
                let ConsumedApplicationPart::BorrowedInput {
                    implementation_method,
                    ..
                } = &mut malformed.receiver[0]
                else {
                    unreachable!()
                };
                *implementation_method = member;
                set_checked_implementation_applications(&mut other, List::from_single(malformed));
                assert!(
                    AssociatedImplementationSource::new(source.origin_module().into(), &other)
                        .is_err()
                );
            }
        }
    }
    assert_eq!(found, 1);
}

#[test]
fn check_borrowed_input_under_its_selected_implementation() {
    check_borrowed_input(PROJECTED);
}

#[test]
fn a_protocol_method_can_bind_its_item_through_an_implementation_equality() {
    check_borrowed_input(EQUALITY_BOUND);
}

#[test]
fn an_equality_bound_protocol_implementation_preserves_an_inherent_method() {
    let inherent = "implement<I> Holder<I> { public fn idle(&mut self) -> Bool { true } }";
    for declarations in [
        format!("{DECLARATIONS}{EQUALITY_BOUND}{inherent}"),
        format!("{DECLARATIONS}{inherent}{EQUALITY_BOUND}"),
    ] {
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_current_module_path(OWNER);
        let failures = errors(&mut checker, &declarations);
        assert!(failures.is_empty(), "{failures:?}");
        let mut ast = parse(&declarations);
        checker.commit_resolved_call_targets(&mut ast);
        let interface = VbcCodegen::with_config(CodegenConfig::new(OWNER))
            .collect_declaration_interface(&[&ast])
            .unwrap();
        let metadata = publish(&interface).unwrap();
        for eager in [false, true] {
            let caller = format!(
                "module archive.client; mount archive.equalities.{{Duplicate,Produce,Pairs,Holder}}; {CLIENT}
                 fn call(holder: &mut Holder<Feed>) -> Bool {{ holder.idle() }}"
            );
            let failures = consumer_errors(&metadata, &caller, eager);
            assert!(failures.is_empty(), "eager={eager}: {failures:?}");
            let wrong_type = caller.replace("-> Bool { holder.idle()", "-> Int { holder.idle()");
            let failures = consumer_errors(&metadata, &wrong_type, eager);
            assert!(
                failures.iter().any(|error| error.starts_with("E400")),
                "{failures:?}"
            );
        }
    }
}

fn check_borrowed_input(implementation: &str) {
    let provider = format!("{DECLARATIONS}{implementation}");
    let mut ast = parse(&provider);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let diagnostics = errors(&mut checker, &provider);
    assert!(diagnostics.is_empty(), "provider: {diagnostics:?}");
    checker.commit_resolved_call_targets(&mut ast);
    let incorrect = CLIENT.replace("stored: self.stored", "stored: &self.tag");
    let common = "fn run(outside: &Int) -> Int { let mut holder: Holder<Feed> = Holder { source: Feed { outside } };";
    let method =
        format!("{common} let (first, last): (Entry, Entry) = holder.pair(); *last.stored }}");
    let free = format!(
        "{common} let (first, last): (Entry, Entry) = from_holder<Entry, Feed>(&mut holder); *last.stored }}"
    );
    let idle = format!("{common} holder.idle() }}");
    let expired = "fn run() -> &Int { let n = 73; let mut holder: Holder<Feed> = Holder { source: Feed {outside:&n} }; let (first, last): (Entry,Entry) = holder.pair(); last.stored }";
    let numeric = CLIENT
        .replace("stored: &Int", "stored: Int")
        .replace("stored: self.outside", "stored: *self.outside");
    let numeric_call = method.replace("*last.stored", "last.stored");
    let mut mismatches = List::new();
    for interface in [true, false] {
        let mut generator = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let program = if interface {
            generator.collect_declaration_interface(&[&ast])
        } else {
            generator.compile_module(&ast)
        }
        .expect("checked borrowed input producer");
        let wire = verum_vbc::serialize::serialize_module(&program).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish(&decoded).unwrap();
        check_declared_slots(&decoded, &metadata);
        let mut mislabeled = wire.clone();
        mislabeled[6..8].copy_from_slice(&123u16.to_le_bytes());
        let why = verum_vbc::deserialize::deserialize_module_validated(&mislabeled)
            .unwrap_err()
            .to_string();
        assert!(why.contains("2.124"), "{why}");
        for eager in [false, true] {
            for (name, declaration, body, valid) in [
                ("method external", CLIENT, method.as_str(), true),
                ("free external", CLIENT, free.as_str(), true),
                ("method inline", incorrect.as_str(), method.as_str(), false),
                ("free inline", incorrect.as_str(), free.as_str(), false),
                ("unrelated method", incorrect.as_str(), idle.as_str(), true),
                ("expired stored reference", CLIENT, expired, false),
                (
                    "owned scalar",
                    numeric.as_str(),
                    numeric_call.as_str(),
                    true,
                ),
            ] {
                let client = format!(
                    "module archive.client; mount archive.equalities.{{Duplicate,Produce,Pairs,Holder,from_holder}}; {declaration} {body}"
                );
                let got = consumer_errors(&metadata, &client, eager);
                if got.is_empty() != valid || (!valid && !got.iter().any(|e| e.starts_with("E312")))
                {
                    mismatches.push(format!(
                        "interface={interface} eager={eager} {name}: {got:?}"
                    ));
                }
            }
        }
    }
    assert!(mismatches.is_empty(), "{mismatches:#?}");
}
