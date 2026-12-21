#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

fn run(source: &str) {
    let ast = Parser::new(source).parse_module().unwrap();
    for unit_entry in [false, true] {
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("app"));
        let module = if unit_entry {
            compiler.collect_unit_declarations(&[&ast]).unwrap();
            compiler
                .compile_unit_items(&[&ast], ItemFailurePolicy::Strict)
                .unwrap();
            compiler.finalize_module_from_state().unwrap()
        } else {
            compiler.compile_module(&ast).unwrap()
        };
        let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        let module = verum_vbc::deserialize::deserialize_module(&wire).unwrap();
        verum_vbc::validate::validate_module(&module).unwrap();
        let entry = module.find_function_by_name("app.main").unwrap();
        let result = Interpreter::new(module.into())
            .execute_function(entry)
            .unwrap_or_else(|error| panic!("unit_entry={unit_entry}: {error:?}"));
        assert_eq!(result.try_as_i64(), Some(73), "unit_entry={unit_entry}");
    }
}

#[test]
fn a_refined_text_observes_its_declared_base_borrow() {
    run(r#"
        module app;
        type Observe is protocol { fn observe(&self) -> Int; };
        type Label is Text { true };
        implement Observe for Text {
            fn observe(&self) -> Int { 72 }
        }
        implement Observe for Label {
            fn observe(&self) -> Int { 13 }
        }
        fn widen(value: &Label) -> Int {
            let carrier: &Text = value;
            carrier.observe() + 1
        }
        fn main() -> Int {
            let value: Label = "id";
            widen(&value)
        }
    "#);
}

#[test]
fn a_refined_integer_observes_its_declared_base_borrow() {
    run(r#"
        module app;
        type Observe is protocol { fn observe(&self) -> Int; };
        type Positive is Int { self > 0 };
        implement Observe for Int {
            fn observe(&self) -> Int { *self }
        }
        implement Observe for Positive {
            fn observe(&self) -> Int { 13 }
        }
        fn widen(value: &Positive) -> Int {
            let carrier: &Int = value;
            carrier.observe() + 1
        }
        fn main() -> Int {
            let value: Positive = 72;
            widen(&value)
        }
    "#);
}

#[test]
fn generic_protocol_dispatch_preserves_refined_text_receiver_and_base_delegation() {
    run(r#"
        module app;
        type Observe is protocol { fn observe(&self) -> Int; };
        type Label is Text { true };
        type AliasToLabel is Label;
        implement Observe for Text {
            fn observe(&self) -> Int { 72 }
        }
        implement Observe for Label {
            fn observe(&self) -> Int {
                let base: &Text = self;
                base.observe() + 1
            }
        }
        fn read<T: Observe>(value: &T) -> Int {
            value.observe()
        }
        fn outer<U: Observe>(value: &U) -> Int {
            read(value)
        }
        fn main() -> Int {
            let value: Label = "id";
            let aliased: AliasToLabel = "id";
            let raw: Text = "id";
            assert_eq(read(&raw), 72);
            assert_eq(read(&value), 73);
            assert_eq(read<Label>(&value), 73);
            assert_eq(outer(&value), 73);
            read(&aliased)
        }
    "#);
}

#[test]
fn generic_protocol_dispatch_preserves_refined_int_receiver_even_when_impl_follows_main() {
    run(r#"
        module app;
        type Observe is protocol { fn observe(&self) -> Int; };
        type Positive is Int { self > 0 };
        fn read<T: Observe>(value: &T) -> Int {
            value.observe()
        }
        fn main() -> Int {
            let pos: Positive = 72;
            let raw: Int = 72;
            assert_eq(read(&raw), 72);
            read(&pos)
        }
        implement Observe for Int {
            fn observe(&self) -> Int { *self }
        }
        implement Observe for Positive {
            fn observe(&self) -> Int {
                let base: &Int = self;
                base.observe() + 1
            }
        }
    "#);
}

#[test]
fn generic_protocol_dispatch_inherits_base_protocol_when_refined_alias_implements_other_protocol() {
    run(r#"
        module app;
        type Observe is protocol { fn observe(&self) -> Int; };
        type Tag is protocol { fn tag(&self) -> Int; };
        type Label is Text { true };
        implement Observe for Text {
            fn observe(&self) -> Int { 73 }
        }
        implement Tag for Label {
            fn tag(&self) -> Int { 11 }
        }
        fn read<T: Observe>(value: &T) -> Int {
            value.observe()
        }
        fn main() -> Int {
            let value: Label = "id";
            read(&value)
        }
    "#);
}

#[test]
fn undeclared_protocol_on_refined_alias_does_not_hijack_inherent_or_other_protocol_method() {
    let source = r#"
        module app;
        type Observe is protocol { fn observe(&self) -> Int; };
        type Other is protocol { fn observe(&self) -> Int; };
        type Unobserved is Text { true };
        implement Unobserved {
            fn observe(&self) -> Int { 99 }
        }
        implement Other for Unobserved {
            fn observe(&self) -> Int { 88 }
        }
        fn read<T: Observe>(value: &T) -> Int {
            value.observe()
        }
        fn main() -> Int {
            let value: Unobserved = "id";
            read(&value)
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("app"));
    let module = compiler.compile_module(&ast).unwrap();
    let entry = module.find_function_by_name("app.main").unwrap();
    let result = Interpreter::new(module.into()).execute_function(entry);
    assert!(
        result.is_err(),
        "undeclared Observe on Unobserved must fail dispatch instead of running inherent/Other observe, got {result:?}"
    );
}

#[test]
fn unrefined_impl_bearing_alias_in_generic_container_matches_contextual_target_without_widening_refined_aliases() {
    let list_mod = Parser::new(r#"
        module core.collections.list;
        public type IntoList<T> is { items: List<T> };
        public type IntoIterator is protocol {
            type Item;
            type IntoIter;
            fn into_iter(self) -> Self.IntoIter;
        };
        public type List<T> is { len: Int };
        implement<T> IntoIterator for List<T> {
            type Item = T;
            type IntoIter = IntoList<T>;
            fn into_iter(self) -> IntoList<T> { IntoList { items: self } }
        }
        implement<T> IntoList<T> {
            public fn next(&mut self) -> Maybe<T> { Maybe.None }
        }
    "#).parse_module().unwrap();
    let map_mod = Parser::new(r#"
        module core.collections.map;
        public type Map<K, V> is { len: Int };
    "#).parse_module().unwrap();
    let agent_mod = Parser::new(r#"
        module core.math.agent;
        mount core.collections.list.{List, IntoList, IntoIterator};
        mount core.collections.map.Map;
        mount core.math.internal.Value;
        public type Store is { count: Int };
        implement Store {
            public fn add(&mut self, metadata: Map<Text, Value>) { let _ = metadata; }
            public fn add_batch(&mut self, metadata_list: List<Map<Text, Value>>) {
                let mut metadata: IntoList<Map<Text, U64>> = metadata_list.into_iter();
                let _ = metadata.next();
            }
            public fn add_batch_aliased(&mut self, metadata_list: List<Map<Text, Value>>) {
                let mut metadata: IntoList<Map<Text, Value>> = metadata_list.into_iter();
                let _ = metadata.next();
            }
        }
    "#).parse_module().unwrap();
    let internal_mod = Parser::new(r#"
        module core.math.internal;
        public type Value is U64;
        implement Value {
            public fn from_int(i: Int) -> Self { i as U64 }
        }
    "#).parse_module().unwrap();

    for modules in [
        vec![&list_mod, &map_mod, &agent_mod, &internal_mod],
        vec![&list_mod, &map_mod, &internal_mod, &agent_mod],
    ] {
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("core.math"));
        compiler.collect_unit_declarations(&modules).unwrap();
        compiler
            .compile_unit_items(&modules, ItemFailurePolicy::Strict)
            .unwrap();
        compiler.finalize_module_from_state().unwrap();
    }

    // Negative control: a refined alias nested inside a generic container
    // MUST NOT silently equate to its base type under contextual matching.
    let refined_bad = Parser::new(r#"
        module core.math.bad_refined;
        mount core.collections.list.{List, IntoList, IntoIterator};
        public type Label is Text { true };
        public fn reject_widening(labels: List<Label>) {
            let mut it: IntoList<Text> = labels.into_iter();
            let _ = it.next();
        }
    "#).parse_module().unwrap();
    let mut compiler = VbcCodegen::with_config(CodegenConfig::new("core.math.bad_refined"));
    compiler
        .collect_unit_declarations(&[&list_mod, &refined_bad])
        .unwrap();
    let err = compiler
        .compile_unit_items(&[&list_mod, &refined_bad], ItemFailurePolicy::Strict)
        .unwrap_err();
    assert!(
        err.to_string().contains("conflicting source argument evidence"),
        "expected refined alias container widening to be rejected, got: {err}"
    );
}
