use verum_ast::{FileId, ItemKind};
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{
    ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
};
use verum_types::TypeChecker;

fn errors(consumer: &str, providers: &[(&str, &str)]) -> List<Text> {
    inspect(consumer, providers, |_, _| {})
}

fn inspect(
    consumer: &str,
    providers: &[(&str, &str)],
    observe: impl FnOnce(&TypeChecker, &verum_ast::Module),
) -> List<Text> {
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_current_cog("demo");
    checker.set_current_module_path("demo.main");
    let mut registry = ModuleRegistry::new();
    for (index, (owner, source)) in providers
        .iter()
        .chain(std::iter::once(&("demo.main", consumer)))
        .enumerate()
    {
        let file_id = FileId::new(index as u32);
        let ast = FastParser::new()
            .parse_module_str(source, file_id)
            .expect("source grammar");
        let id = ModuleId::new(index as u32);
        let path = ModulePath::from_str(owner);
        let mut module = ModuleInfo::new(id, path.clone(), ast.clone(), file_id, (*source).into());
        module.exports = extract_exports_from_module(&ast, id, &path).expect("source exports");
        registry.register(module);
    }
    checker.set_module_registry_direct(registry.clone());
    let ast = FastParser::new()
        .parse_module_str(consumer, FileId::new(providers.len() as u32))
        .expect("consumer grammar");
    checker.register_stdlib_types_for_module(&ast);
    let mut errors = List::new();
    for item in &ast.items {
        if let ItemKind::Mount(import) = &item.kind {
            if let Err(error) = checker.process_import(import, "demo.main", &registry) {
                errors.push(format!("{error:?}").into());
            }
        }
    }
    for item in &ast.items {
        let result = match &item.kind {
            ItemKind::Type(decl) => checker.register_type_declaration(decl),
            ItemKind::Impl(decl) => checker.register_impl_block(decl),
            ItemKind::Function(decl) => checker.register_function_signature(decl),
            _ => continue,
        };
        if let Err(error) = result {
            errors.push(format!("{error:?}").into());
        }
    }
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(format!("{error:?}").into());
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|e| e.is_error())
            .map(|e| Text::from(format!("{e:?}"))),
    );
    observe(&checker, &ast);
    errors
}

fn acceptance(source: &str, expected: bool) {
    let found = errors(source, &[]);
    assert_eq!(found.is_empty(), expected, "{source}\n{found:?}");
}

#[test]
fn exact_value_argument_controls_protocol_satisfaction() {
    for (required, accepted) in [(1, true), (2, false)] {
        acceptance(
            &format!(
                r#"
            type Choice<N: meta Int> is protocol {{}};
            type Item is {{ id: Int }};
            implement Choice<1> for Item {{}}
            fn need<T: Choice<{required}>>(value: T) -> Int {{ 7 }}
            fn probe(value: Item) -> Int {{ need(value) }}
        "#
            ),
            accepted,
        );
    }
}

#[test]
fn mixed_type_and_value_slots_keep_their_positions() {
    for (args, accepted) in [("Int, 1", true), ("Int, 2", false), ("Text, 1", false)] {
        acceptance(
            &format!(
                r#"
            type Choice<T, N: meta Int> is protocol {{}};
            type Item is {{ id: Int }};
            implement Choice<Int, 1> for Item {{}}
            fn need<T: Choice<{args}>>(value: T) -> Int {{ 7 }}
            fn probe(value: Item) -> Int {{ need(value) }}
        "#
            ),
            accepted,
        );
    }
}

#[test]
fn declared_roles_reject_type_value_confusion() {
    for source in [
        "type P<T> is protocol {}; type Item is {id:Int}; implement P<1> for Item {}",
        "type P<N:meta Int> is protocol {}; type Item is {id:Int}; implement P<Int> for Item {}",
        "type P<N:meta Int> is protocol {}; type Item is {id:Int}; implement P<true> for Item {}",
    ] {
        acceptance(source, false);
    }
}

#[test]
fn positional_roster_requires_exact_arity() {
    for arguments in ["", "<1, 2>"] {
        acceptance(
            &format!(
                "type P<N:meta Int> is protocol {{}}; type Item is {{id:Int}}; implement P{arguments} for Item {{}}"
            ),
            false,
        );
    }
}

#[test]
fn type_defaults_are_substituted_in_declaration_order() {
    acceptance(
        r#"
        type P<A, B=A> is protocol {};
        type Item is {id:Int};
        implement P<Int> for Item {}
        fn need<T:P<Int,Int>>(value:T)->Int { 7 }
        fn probe(value:Item)->Int { need(value) }
    "#,
        true,
    );
}

#[test]
fn checked_integer_arguments_preserve_expression_value() {
    for (argument, accepted) in [("(1 + 2)", true), ("(2 + 2)", false)] {
        acceptance(
            &format!(
                r#"
            type P<N:meta Int> is protocol {{}};
            type Item is {{id:Int}};
            implement P<3> for Item {{}}
            fn need<T:P<{argument}>>(value:T)->Int {{7}}
            fn probe(value:Item)->Int {{need(value)}}
        "#
            ),
            accepted,
        );
    }
}

#[test]
fn unevaluated_or_overflowed_values_do_not_become_runtime_types() {
    for argument in ["(1 / 0)", "(9223372036854775807 + 1)", "source()", "1i32"] {
        acceptance(
            &format!(
                r#"
            fn source()->Int {{1}}
            type P<N:meta Int> is protocol {{}};
            type Item is {{id:Int}};
            implement P<{argument}> for Item {{}}
        "#
            ),
            false,
        );
    }
}

#[test]
fn different_value_instances_coexist_and_exact_repetition_conflicts() {
    for (second, accepted) in [(2, true), (1, false)] {
        acceptance(
            &format!(
                r#"
            type Choice<T, N:meta Int> is protocol {{}};
            type Item is {{id:Int}};
            implement Choice<Int,1> for Item {{}}
            implement Choice<Int,{second}> for Item {{}}
            fn need<T:Choice<Int,2>>(value:T)->Int {{7}}
            fn probe(value:Item)->Int {{need(value)}}
        "#
            ),
            accepted,
        );
    }
}

#[test]
fn inherited_self_default_uses_the_constrained_receiver() {
    for (required, accepted) in [("Item", true), ("Int", false)] {
        acceptance(
            &format!(
                r#"
            type P<Rhs=Self> is protocol {{}};
            type Item is {{id:Int}};
            implement P for Item {{}}
            fn need<T:P<{required}>>(value:T)->Int {{7}}
            fn probe(value:Item)->Int {{need(value)}}
        "#
            ),
            accepted,
        );
    }
    acceptance(
        r#"
        type P<Rhs=Self> is protocol {};
        type Item is {id:Int};
        implement P for Item {}
        fn need<T:P>(value:T)->Int {7}
        fn probe(value:Item)->Int {need(value)}
    "#,
        true,
    );
}

#[test]
fn invalid_application_in_a_bound_cannot_be_silently_removed() {
    for clause in ["<T:P<true>>", "<T> where T:P<true>"] {
        // The where form follows the return type in Verum.
        let source = if clause.contains("where") {
            "type P<N:meta Int> is protocol {}; fn f<T>(x:T)->Int where T:P<true> {7}".to_owned()
        } else {
            format!("type P<N:meta Int> is protocol {{}}; fn f{clause}(x:T)->Int {{7}}")
        };
        acceptance(&source, false);
    }
}

#[test]
fn symbolic_or_refined_values_require_their_own_evidence() {
    // A declaration-owned integer can be instantiated for two independent calls.
    acceptance(r#"
        type P<N:meta Int> is protocol {}; type Item is {id:Int};
        implement<N:meta Int> P<N> for Item {}
        fn at_two<S:P<2>>(item:S)->Int {2}
        fn at_three<S:P<3>>(item:S)->Int {3}
        fn run(first:Item,second:Item)->Int {at_two(first)+at_three(second)}
    "#, true);
    for source in [
        "type P<N:meta Bool> is protocol {}; type Item is {id:Int}; implement P<true> for Item {}",
        "type P<T> is protocol {}; type Item is {id:Int}; implement<N:meta Int> P<N> for Item {}",
    ] {
        acceptance(source, false);
    }
}

#[test]
fn imported_default_uses_its_owner_not_callers_type_parameter() {
    let provider = "public type Alias is { id:Int }; public type Choice<T=Alias> is protocol {};";
    let source = r#"
        mount demo.provider.Choice;
        mount demo.provider.Alias as Original;
        type Item is {id:Int};
        implement Choice<Original> for Item {}
        fn need<Alias, T:Choice>(other:Alias,value:T)->Int {7}
        fn probe(value:Item)->Int {need(1,value)}
    "#;
    let found = errors(source, &[("demo.provider", provider)]);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn missing_owner_default_cannot_borrow_callers_generic() {
    let provider = "public type Choice<T=Absent> is protocol {};";
    let source = r#"
        mount demo.provider.Choice;
        type Item is {id:Int};
        implement Choice<Int> for Item {}
        fn need<Absent, T:Choice>(other:Absent,value:T)->Int {7}
    "#;
    let found = errors(source, &[("demo.provider", provider)]);
    assert!(
        !found.is_empty(),
        "missing owner default became caller variable"
    );
}

#[test]
fn compound_type_positions_cannot_borrow_a_value_binder() {
    for argument in ["(N,Int)", "&N", "[N]", "fn()->N", "Packet<N>"] {
        acceptance(
            &format!(
                r#"
            type P<T> is protocol {{}};
            type Packet<T> is {{value:T}};
            type Item is {{id:Int}};
            implement<N:meta Int> P<{argument}> for Item {{}}
        "#
            ),
            false,
        );
    }
}

#[test]
fn explicit_lifetime_arguments_require_represented_evidence() {
    for source in [
        "type P is protocol {}; type Item is {id:Int}; implement P<'a> for Item {}",
        "type P<'a> is protocol {}; type Item is {id:Int}; implement P<'a> for Item {}",
    ] {
        acceptance(source, false);
    }
}

#[test]
fn implementation_named_equality_cannot_disappear() {
    acceptance(
        r#"
        type P is protocol {};
        type Item is {id:Int};
        implement P<Ghost=Int> for Item {}
    "#,
        false,
    );
}

#[test]
fn nested_nominal_values_are_types_and_keep_exact_identity() {
    for (required, accepted) in [(3, true), (4, false)] {
        acceptance(
            &format!(
                r#"
            type Buffer<N:meta Int> is {{value:Int}};
            type P<T> is protocol {{}};
            type Item is {{id:Int}};
            implement P<Buffer<3>> for Item {{}}
            fn need<T:P<Buffer<{required}>>>(value:T)->Int {{7}}
            fn probe(value:Item)->Int {{need(value)}}
        "#
            ),
            accepted,
        );
    }
}

#[test]
fn nominal_alias_cannot_hide_a_value_in_an_ordinary_type_slot() {
    let found = errors(
        r#"
        type Packet<T> is {value:T};
        type Bad<N:meta Int> is Packet<N>;
        type P<T> is protocol {};
        type Item is {id:Int};
        implement P<Bad<3>> for Item {}
    "#,
        &[],
    );
    assert!(
        found.iter().any(|error| {
            error.contains("E407")
                && error.contains("demo.main.Packet.T")
                && error.contains("wrong kind")
                && error.contains("found N: meta Int")
        }),
        "{found:?}"
    );
    acceptance(
        r#"
        type Packet<T> is {value:T};
        type Good<T> is Packet<T>;
        type P<T> is protocol {};
        type Item is {id:Int};
        implement P<Good<Int>> for Item {}
    "#,
        true,
    );
}

#[test]
fn value_carrier_uses_preceding_declared_type_argument() {
    for (carrier, accepted) in [("Int", true), ("Bool", false)] {
        acceptance(
            &format!(
                r#"
            type Choice<T,N:meta T> is protocol {{}};
            type Item is {{id:Int}};
            implement Choice<{carrier},3> for Item {{}}
        "#
            ),
            accepted,
        );
    }
}

#[test]
fn imported_value_binder_cannot_become_a_type_parameter() {
    let provider = r#"
        public type P<T> is protocol {};
        public type Item is {id:Int};
        implement<N:meta Int> P<N> for Item {}
    "#;
    let source = r#"
        mount demo.provider.{P,Item};
        fn need<T:P<Int>>(value:T)->Int {7}
        fn probe(value:Item)->Int {need(value)}
    "#;
    let found = errors(source, &[("demo.provider", provider)]);
    assert!(
        found
            .iter()
            .any(|error| error.contains("type parameter") || error.contains("value")),
        "{found:?}"
    );
}

#[test]
fn function_value_binder_cannot_become_a_type_bound_argument() {
    acceptance(
        r#"
        type P<T> is protocol {};
        fn need<N:meta Int,T:P<N>>(value:T)->Int {7}
    "#,
        false,
    );
}
#[test]
fn mixed_alias_slots_preserve_exact_value_identity() {
    for (required, accepted) in [(3, true), (4, false)] {
        acceptance(
            &format!(
                r#"
            type Buffer<T,N:meta Int> is {{value:T}};
            type Sized<N:meta Int,T> is Buffer<T,N>;
            type P<T> is protocol {{}};
            type Item is {{id:Int}};
            implement P<Sized<3,Int>> for Item {{}}
            fn need<T:P<Buffer<Int,{required}>>>(value:T)->Int {{7}}
            fn probe(value:Item)->Int {{need(value)}}
        "#
            ),
            accepted,
        );
    }
}

#[test]
fn imported_meta_alias_uses_its_own_declared_slots() {
    let provider = r#"
        public type Buffer<T,N:meta Int> is {value:T};
        public type Sized<N:meta Int,T> is Buffer<T,N>;
    "#;
    for (required, accepted) in [(3, true), (4, false)] {
        let source = format!(
            r#"
            mount demo.provider.{{Buffer,Sized}};
            type P<T> is protocol {{}};
            type Item is {{id:Int}};
            implement P<Sized<3,Int>> for Item {{}}
            fn need<T:P<Buffer<Int,{required}>>>(value:T)->Int {{7}}
            fn probe(value:Item)->Int {{need(value)}}
        "#
        );
        let found = errors(&source, &[("demo.provider", provider)]);
        assert_eq!(found.is_empty(), accepted, "{source}\n{found:?}");
    }
}

#[test]
fn protocol_headers_forward_an_exact_declared_integer_index() {
    let provider = r#"
        public type Dimension<N:meta Int> is protocol {};
        public type Indexed<N:meta Int> is protocol extends Dimension<N> {};
        public type Observation<N:meta Int,S:Dimension<N>> is protocol {};
    "#;
    for (required, expected) in [(3,true),(4,false)] {
        let consumer = format!(r#"
            mount demo.model.{{Dimension, Indexed, Observation}};
            type Sample is {{ id:Int }};
            implement Dimension<3> for Sample {{}}
            implement Indexed<3> for Sample {{}}
            implement Observation<3,Sample> for Sample {{}}
            fn need<S:Dimension<{required}>>(value:S)->Int {{7}}
            fn through<S:Indexed<3>>(value:S)->Int {{need(value)}}
            fn run(value:Sample)->Int {{through(value)}}
        "#);
        let found = errors(&consumer, &[("demo.model",provider)]);
        assert_eq!(found.is_empty(),expected,"required {required}: {found:?}");
    }
}

#[test]
fn symbolic_protocol_indices_reject_unproved_domains_and_unbound_names() {
    for source in [
        "type P<N:meta Int> is protocol {}; type Q<T> is protocol extends P<T> {};",
        "type P<N:meta Int> is protocol {}; type Q<N:meta Int> is protocol extends P<N> {}; type Db is {}; implement P<2> for Db {} implement Q<3> for Db {}",
        "type P<N:meta Int> is protocol {}; type Q<N:meta Bool> is protocol extends P<N> {};",
        "type P<N:meta Int> is protocol {}; type Q<M:meta Int> is protocol extends P<N> {};",
        "type P<N:meta Int> is protocol {}; type Q<N:meta Int> is protocol extends P<(N+1)> {};",
        "type P<N:meta Int> is protocol {}; type Q<N:meta Int,S:P<N>> is protocol {}; type Db is {}; implement P<2> for Db {} implement Q<3,Db> for Db {}",
    ] {
        acceptance(source, false);
    }
}

#[test]
fn universally_indexed_implementation_only_proves_its_declared_relation() {
    for (first,second,ok) in [(3,3,true),(4,4,true),(3,4,false)] {
        acceptance(&format!(r#"
            type Equal<A: meta Int,B:meta Int> is protocol {{}};
            type Item is {{ id:Int }};
            implement<N:meta Int> Equal<N,N> for Item {{}}
            fn need<S:Equal<{first},{second}>>(item:S)->Int {{2}}
            fn probe(item:Item)->Int {{need(item)}}
        "#),ok);
    }
}

#[test]
fn default_method_body_uses_the_same_protocol_value_owner() {
    acceptance(r#"
        type Origin<N:meta Int> is protocol {};
        type Indexed<N:meta Int> is protocol extends Origin<N> {
            fn id(&self)->Int {7}
        };
        type Db is {slot:Int}; implement Origin<4> for Db {} implement Indexed<4> for Db {}
        fn use_index<S:Indexed<4>>(item:S)->Int { item.id() }
        fn probe(item:Db)->Int { use_index(item) }
    "#, true);
}

#[test]
fn default_protocol_arguments_follow_the_bound_subject() {
    let declarations = r#"
        type Paired<Rhs=Self> is protocol {};
        type Eligible is protocol {};
        type Same is { id: Int };
        type Different is { id: Int };
        implement Paired for Same {}
        implement Paired<Int> for Different {}
        type Wrapper<T> is { value: T };
        implement<T: Paired> Eligible for Wrapper<T> {}
        implement<T> Wrapper<T> {
            fn bounded(&self, value: T) -> T where T: Paired { value }
        }
        fn need<T: Eligible>(item: T) -> Int { 1 }
    "#;
    for (element, accepted) in [("Same", true), ("Different", false)] {
        for call in ["need(wrapper)", "wrapper.bounded(value).id"] {
            let source = format!(
                "{declarations} fn probe(wrapper: Wrapper<{element}>, value: {element}) -> Int {{ {call} }}"
            );
            acceptance(&source, accepted);
        }
    }
}

#[test]
fn explicit_rhs_and_nominal_bounds_keep_their_declared_subjects() {
    let declarations = r#"
        type Paired<Rhs=Self> is protocol {};
        type Same is { id: Int };
        type Different is { id: Int };
        implement Paired for Same {}
        implement Paired<Int> for Different {}
        type Matched<T: Paired> is { value: T };
        type AgainstInt<T: Paired<Int>> is { value: T };
    "#;
    for (name, element, accepted) in [
        ("Matched", "Same", true), ("Matched", "Different", false),
        ("AgainstInt", "Different", true), ("AgainstInt", "Same", false),
    ] {
        let source = format!(
            "{declarations} fn probe(value: {element}) -> {name}<{element}> {{ {name} {{ value: value }} }}"
        );
        acceptance(&source, accepted);
    }
}

#[test]
fn subscript_selects_its_protocol_application_by_key() {
    let protocols = ("core.base.protocols", r#"
        public type Index<K> is protocol {
            type Output;
            fn index(&self, key: K) -> &Self.Output;
        };
    "#);
    let integer = "implement Index<Int> for Dual { type Output = Int; fn index(&self, key: Int) -> &Int { &self.number } }";
    let text = "implement Index<Text> for Dual { type Output = Bool; fn index(&self, key: Text) -> &Bool { &self.flag } }";
    for implementations in [format!("{integer} {text}"), format!("{text} {integer}")] {
        let provider = format!(
            "mount core.base.protocols.Index; public type Dual is {{ number: Int, flag: Bool }}; {implementations}"
        );
        let modules = [protocols, ("demo.dual", provider.as_str())];
        for (body, accepted) in [
            ("fn number(d: &Dual) -> &Int { &d[0] }", true),
            ("fn flag(d: &Dual) -> Bool { d[\"enabled\"] }", true),
            ("fn wrong_output(d: &Dual) -> Bool { d[0] }", false),
            ("fn wrong_key(d: &Dual) -> Int { d[false] }", false),
        ] {
            let source = format!("mount demo.dual.Dual; {body}");
            let found = errors(&source, &modules);
            assert_eq!(found.is_empty(), accepted, "{source}: {found:#?}");
        }
    }
}

fn indexed_map_modules() -> [(&'static str, &'static str); 2] {
    let protocols = ("core.base.protocols", r#"
        public type Index<K> is protocol { type Output; fn index(&self, k: K) -> &Self.Output; };
        public type IndexMut<K> is protocol extends Index<K> { fn index_mut(&mut self, k: K) -> &mut Self.Output; };
    "#);
    let provider = ("core.collections.map", r#"
        mount core.base.protocols.Index;
        public type Map<K, V> is { key: K, value: V };
        implement<K, V> Index<K> for Map<K, V> {
            type Output = V;
            fn index(&self, k: K) -> &V { &self.value }
        }
    "#);
    [protocols, provider]
}

#[test]
fn rejected_map_entry_keeps_the_declared_index_contract() {
    use verum_types::TypeError;

    for (entry, token, want, got) in [
        ("73: 7", "73", "Text", "Int"),
        (r#""Ada": false"#, "false", "Int", "Bool"),
    ] {
        // The annotated function checks its body. The unannotated nested
        // binding synthesizes the type of its initializer block.
        for (prefix, suffix) in [("", ""), ("let result = { ", " }; result")] {
            let source = format!(
                r#"mount core.collections.map.Map;
                   fn read() -> Int {{
                       {prefix}let scores: Map<Text, Int> = {{ {entry} }};
                       if scores["Ada"] == 7 && scores["Lin"] == 11 {{ 73 }} else {{ 11 }}{suffix}
                   }}"#
            );
            let found = inspect(&source, &indexed_map_modules(), |checker, _| {
                let errors = checker.diagnostic_sources();
                let [TypeError::Mismatch { expected, actual, span, .. }] = errors.as_slice() else {
                    panic!("{source}: {errors:#?}");
                };
                assert_eq!((expected.as_str(), actual.as_str()), (want, got), "{source}");
                let start = source.find(token).unwrap() as u32;
                assert_eq!((span.start, span.end), (start, start + token.len() as u32));
            });
            assert_eq!(found.len(), 1, "{source}: {found:#?}");
            assert!(found[0].contains("E400"), "{source}: {found:#?}");
        }
    }
}

#[test]
fn recovered_map_binding_still_checks_the_key_and_output() {
    for use_site in [r#"let bad = scores[19];"#, r#"let bad: Bool = scores["Ada"];"#] {
        let mut at_use = List::new();
        for (value, count) in [("7", 1), ("false", 2)] {
            let source = format!(
                r#"mount core.collections.map.Map as Scores;
                   fn read() -> Int {{
                       let scores: Scores<Text, Int> = {{ "Ada": {value} }};
                       {use_site}
                       0
                   }}"#
            );
            let found = inspect(&source, &indexed_map_modules(), |checker, _| {
                let start = source.find(use_site).unwrap() as u32;
                let errors = checker.diagnostic_sources();
                let mut matches = errors.iter().filter(|e| {
                    e.span().start >= start && e.span().end <= start + use_site.len() as u32
                });
                let Some(verum_types::TypeError::Mismatch { expected, actual, span, .. }) = matches.next() else {
                    panic!("{source}: no type mismatch at use: {errors:#?}");
                };
                assert!(matches.next().is_none(), "{source}: duplicate error at use: {errors:#?}");
                // Changing the literal shifts the use site, but its diagnostic must stay the same.
                at_use.push((expected.clone(), actual.clone(), span.start - start, span.end - start));
            });
            assert_eq!(found.len(), count, "{source}: {found:#?}");
        }
        assert_eq!(at_use[0], at_use[1], "{use_site}");
    }
}

#[test]
fn concrete_index_owns_its_key_domain_and_output_but_not_mutable_access() {
    let [protocols, provider] = indexed_map_modules();
    for (body, accepted) in [
        ("fn read(scores: Map<Int, Int>) -> Int { scores[-1] }", true),
        ("fn read(scores: &Map<Int, Bool>) -> Bool { scores[-1] }", true),
        ("fn read(scores: &Map<Int, Bool>) -> &Bool { &scores[-1] }", true),
        ("fn read(scores: &Map<Int, Bool>) -> Int { scores[-1] }", false),
        ("fn read(scores: &Map<Text, Int>) -> Int { scores[-1] }", false),
        ("fn write(scores: &mut Map<Int, Int>) { scores[73] = 9; }", false),
        ("fn write(scores: &mut Map<Int, Int>) { scores[-1] = 9; }", false),
        ("fn write(scores: &mut Map<Int, Int>) -> &mut Int { &mut scores[0] }", false),
    ] {
        let source = format!("mount core.collections.map.Map; {body}");
        let found = errors(&source, &[protocols, provider]);
        assert_eq!(found.is_empty(), accepted, "{source}: {found:#?}");
    }

    // Neither the key nor the result of an unrelated Map<A, B> is
    // prescribed by the order of its type parameters.
    let other = ("demo.other", r#"
        mount core.base.protocols.Index;
        public type Map<A, B> is { first: A, second: B };
        implement<A, B> Index<B> for Map<A, B> {
            type Output = A;
            fn index(&self, k: B) -> &A { &self.first }
        }
    "#);
    for (body, accepted) in [
        ("fn read(m: &Map<Bool, Int>) -> Bool { m[-1] }", true),
        ("fn wrong(m: &Map<Bool, Int>) -> Int { m[0] }", false),
        ("fn wrong(m: &Map<Bool, Int>) -> Int { m[true] }", false),
    ] {
        let source = format!("mount demo.other.Map; {body}");
        let found = errors(&source, &[protocols, other]);
        assert_eq!(found.is_empty(), accepted, "{source}: {found:#?}");
    }
}

#[test]
fn positional_and_unresolved_indices_still_reject_negative_literals() {
    let providers = [
        ("core.collections.list", "public type List<T> is { item: T };"),
        ("demo.unindexed", "public type Map<K, V> is { key: K, value: V };"),
    ];
    for receiver in ["[Int; 2]", "&[Int]", "List<Int>", "Text", "Map<Int, Int>"] {
        let source = format!(
            "mount core.collections.list.List; mount demo.unindexed.Map; fn read(xs: {receiver}) {{ let x = xs[-1]; }}"
        );
        let found = errors(&source, &providers);
        assert!(
            found.iter().any(|e| e.contains("negative index") || e.contains("negative indices")),
            "{source}: {found:#?}",
        );
    }
}

#[test]
fn exclusive_index_uses_the_key_of_each_projected_place() {
    let protocols = ("core.base.protocols", r#"
        public type Index<K> is protocol { type Output; fn index(&self, k: K) -> &Self.Output; };
        public type IndexMut<K> is protocol extends Index<K> { fn index_mut(&mut self, k: K) -> &mut Self.Output; };
    "#);
    let provider = ("demo.storage", r#"
        mount core.base.protocols.{Index, IndexMut};
        public type Cell is { public value: Int };
        implement Cell { public fn change(&mut self) { self.value = 7; } }
        public type Slots is { integer: Int, cell: Cell };
        implement Index<Int> for Slots { type Output = Int; fn index(&self, k: Int) -> &Int { &self.integer } }
        implement IndexMut<Int> for Slots { fn index_mut(&mut self, k: Int) -> &mut Int { &mut self.integer } }
        implement Index<Text> for Slots { type Output = Cell; fn index(&self, k: Text) -> &Cell { &self.cell } }
    "#);
    for body in [
        "fn read(s: &Slots) -> &Cell { &s[\"entry\"] }",
        "fn assign(s: &mut Slots) { s[2] = 7; }",
        "fn change(s: &mut Slots) { s[2] += 9; }",
        "fn borrow(s: &mut Slots) -> &mut Int { &mut s[2] }",
        "fn store(xs: &mut [Int]) { xs[0] = 8; }",
        "fn range(xs: &mut [Int]) -> &mut [Int] { &mut xs[1..] }",
    ] {
        let found = errors(&format!("mount demo.storage.{{Cell, Slots}}; {body}"), &[protocols, provider]);
        assert!(found.is_empty(), "{body}: {found:#?}");
    }
    for body in [
        "fn assign(s: &mut Slots, next: Cell) { s[\"entry\"] = next; }",
        "fn borrow(s: &mut Slots) -> &mut Cell { &mut s[\"entry\"] }",
        "fn field(s: &mut Slots) { s[\"entry\"].value += 1; }",
        "fn method(s: &mut Slots) { s[\"entry\"].change(); }",
        "fn nested(xs: &mut [Slots]) -> &mut Int { &mut xs[0][\"entry\"].value }",
    ] {
        let found = errors(&format!("mount demo.storage.{{Cell, Slots}}; {body}"), &[protocols, provider]);
        assert!(found.iter().any(|error| error.contains("IndexMut") && error.contains("Text")),
            "{body}: {found:#?}");
    }
    for (bound, accepted) in [("IndexMut<Int>", true), ("Index<Int>", false), ("IndexMut<Text>", false)] {
        let source = format!("mount core.base.protocols.{{Index, IndexMut}}; fn loan<T: {bound}>(s: &mut T) -> &mut T.Output {{ &mut s[2] }}");
        let found = errors(&source, &[protocols]);
        assert_eq!(found.is_empty(), accepted, "{source}: {found:#?}");
    }
}

#[test]
fn explicit_keyed_method_and_brackets_share_the_selected_application() {
    let protocols = r#"
        module core.base.protocols;
        public type Index<K> is protocol { type Output; fn index(&self, key: K) -> &Self.Output; };
    "#;
    let header = r#"
        module demo.main;
        mount core.base.protocols.Index;
        type Dual is { n: Int, flag: Bool };
    "#;
    let integer = "implement Index<Int> for Dual { type Output = Int; fn index(&self, k: Int) -> &Int { &self.n } }";
    let text = "implement Index<Text> for Dual { type Output = Bool; fn index(&self, k: Text) -> &Bool { &self.flag } }";
    for (first, second) in [(integer, text), (text, integer)] {
        let base = format!("{header}\n{first}\n{second}");
        let registry = [("core.base.protocols", protocols)];
        let good = format!(r#"{base}
            fn read(d: &Dual) -> Int {{
                let flag: &Bool = d.index("flag");
                let number: &Int = d.index(1);
                if *flag && d["flag"] {{ *number + d[0] }} else {{ 0 }}
            }}
        "#);
        let rejected = errors(&good, &registry);
        assert!(rejected.is_empty(), "{rejected:?}");
        for bad in ["*d.index(true)", "d[true]"] {
            let consumer = format!("{base}\nfn read(d: &Dual) -> Int {{ {bad} }}");
            assert!(!errors(&consumer, &registry).is_empty(), "{consumer}");
        }
    }
}

#[test]
fn method_overload_uses_the_distinguishing_operand_in_a_user_protocol() {
    let prefix = r#"
        module demo.main;
        type Pick<K> is protocol { fn pick(&self, enabled: Bool, value: K) -> Int; };
        type Marker is { n: Int };
    "#;
    let int = "implement Pick<Int> for Marker { fn pick(&self, enabled: Bool, value: Int) -> Int { value } }";
    let text = "implement Pick<Text> for Marker { fn pick(&self, enabled: Bool, value: Text) -> Int { self.n } }";
    for (first, second) in [(int, text), (text, int)] {
        let good = format!(r#"{prefix}
            {first}
            {second}
            fn read(m: &Marker) -> Int {{ m.pick(true, "a") + m.pick(false, 12) }}"#);
        acceptance(&good, true);
        acceptance(&good.replace("false, 12", "false, true"), false);
    }
}

#[test]
fn equal_method_operands_keep_contextual_result_selection() {
    acceptance(r#"
        module demo.main;
        type Convert<T> is protocol { fn convert(&self) -> T; };
        type Dual is { n: Int, flag: Bool };
        implement Convert<Int> for Dual { fn convert(&self) -> Int { self.n } }
        implement Convert<Bool> for Dual { fn convert(&self) -> Bool { self.flag } }
        fn read(d: &Dual) -> Int {
            let n: Int = d.convert();
            let flag: Bool = d.convert();
            if flag { n } else { 0 }
        }
    "#, true);
}

#[test]
fn universal_index_keeps_its_declared_key_and_output() {
    let protocols = ("core.base.protocols", r#"
        public type Index<K> is protocol { type Output; fn index(&self, k: K) -> &Self.Output; };
        public type IndexMut<K> is protocol extends Index<K> { fn index_mut(&mut self, k: K) -> &mut Self.Output; };
    "#);
    for body in [
        "fn loan<T: IndexMut<Int>>(s: &mut T) -> &mut T.Output { &mut s[2] }",
        "fn loan<T: Index<Text>>(s: &T) -> &T.Output { &s[\"flag\"] }",
        "fn loan<K, T: Index<K>>(s: &T, k: K) -> &T.Output { &s[k] }",
        "fn store<T: IndexMut<Int, Output=Int>>(s: &mut T) { s[0] = 42; }",
        "fn store<T: IndexMut<Int>>(s: &mut T) where T.Output = Int { s[0] = 42; }",
        "fn get<T: Index<Text, Output=Bool> + Index<Int, Output=Int>>(s: &T) -> (Bool, Int) { (s[\"x\"], s[0]) }",
        "fn store<T: IndexMut<Int, Output=Int> + IndexMut<Text, Output=Bool>>(s: &mut T) { s[0] = 7; s[\"x\"] = true; }",
        "fn same<A>(a: &A, b: &A) {} fn pair<T: Index<Int> + Index<Text>>(s: &T) { same(&s[0], &s[1]); }",
    ] {
        let source = format!("mount core.base.protocols.{{Index, IndexMut}}; {body}");
        let found = errors(&source, &[protocols]);
        assert!(found.is_empty(), "{body}: {found:#?}");
    }
    for body in [
        "fn store<T: IndexMut<Int>>(s: &mut T) { s[0] = 42; }",
        "fn get<T: Index<Int>>(s: &T) -> Int { s[0] }",
        "fn get<T>(s: &T) -> Int { s[0] }",
        "fn get<T: Index<Text, Output=Bool>>(s: &T) -> Bool { s[0] }",
        "fn store<T: IndexMut<Text, Output=Bool> + IndexMut<Int, Output=Int>>(s: &mut T) { s[\"x\"] = 7; }",
        "fn same<A>(a: &A, b: &A) {} fn pair<T: Index<Int> + Index<Text>>(s: &T) { same(&s[0], &s[\"x\"]); }",
        "type Other<K> is protocol { type Output; }; fn get<T: Other<Int, Output=Int>>(s: &T) -> Int { s[0] }",
    ] {
        let source = format!("mount core.base.protocols.{{Index, IndexMut}}; {body}");
        assert!(!errors(&source, &[protocols]).is_empty(), "{body}");
    }
}

#[test]
fn writing_an_integer_requires_that_equality_at_each_instantiation() {
    let protocols = ("core.base.protocols", r#"
        public type Index<K> is protocol { type Output; fn index(&self, k: K) -> &Self.Output; };
        public type IndexMut<K> is protocol extends Index<K> { fn index_mut(&mut self, k: K) -> &mut Self.Output; };
    "#);
    for element in ["Int", "Bool"] {
        let source = format!(r#"
            mount core.base.protocols.{{Index, IndexMut}};
            type Flags is {{ entry: {element}, text_flag: Bool }};
            implement Index<Text> for Flags {{ type Output=Bool; fn index(&self, k:Text) -> &Bool {{ &self.text_flag }} }}
            implement IndexMut<Text> for Flags {{ fn index_mut(&mut self, k:Text) -> &mut Bool {{ &mut self.text_flag }} }}
            implement Index<Int> for Flags {{ type Output={element}; fn index(&self, n:Int) -> &{element} {{ &self.entry }} }}
            implement IndexMut<Int> for Flags {{ fn index_mut(&mut self, n:Int) -> &mut {element} {{ &mut self.entry }} }}
            fn write<T: IndexMut<Int, Output=Int>>(s:&mut T) {{ s[0] = 42; }}
            fn use_slot(s:&mut Flags) {{ write(s); }}
        "#);
        let found = errors(&source, &[protocols]);
        assert_eq!(found.is_empty(), element == "Int", "{element}: {found:#?}");
    }
}

#[test]
fn refined_subscript_selects_an_exact_or_wider_key_and_its_write_permission() {
    let protocols = ("core.base.protocols", r#"
        public type Index<K> is protocol { type Output; fn index(&self, k: K) -> &Self.Output; };
        public type IndexMut<K> is protocol extends Index<K> { fn index_mut(&mut self, k: K) -> &mut Self.Output; };
    "#);
    let header = r#"
        mount core.base.protocols.{Index, IndexMut};
        type Positive is Int{> 0};
        type Negative is Int{< 0};
        type Cells is { number: Int, flag: Bool };
    "#;
    let wide = r#"
        implement Index<Int> for Cells { type Output = Int; fn index(&self, k: Int) -> &Int { &self.number } }
        implement IndexMut<Int> for Cells { fn index_mut(&mut self, k: Int) -> &mut Int { &mut self.number } }
    "#;
    let narrow = "implement Index<Positive> for Cells { type Output = Bool; fn index(&self, k: Positive) -> &Bool { &self.flag } }";
    let writable = "implement IndexMut<Positive> for Cells { fn index_mut(&mut self, k: Positive) -> &mut Bool { &mut self.flag } }";
    let check = |implementations: &str, body: &str, accepted| {
        let source = format!("{header} {implementations} {body}");
        let found = errors(&source, &[protocols]);
        assert_eq!(found.is_empty(), accepted, "{body}: {found:#?}");
    };
    for implementations in [format!("{wide} {narrow}"), format!("{narrow} {wide}")] {
        check(&implementations, "fn read(c: &Cells, k: Positive) -> Bool { c[k] }", true);
        check(&implementations, "fn read(c: &Cells, k: Positive) -> Int { c[k] }", false);
        check(&implementations, "fn write(c: &mut Cells, k: Positive) { c[k] = true; }", false);
        check(&implementations, "fn write(c: &mut Cells, k: Int) { if k < 4 { c[k] = 1; } }", true);
        check(&format!("{implementations} {writable}"), "fn write(c: &mut Cells, k: Positive) { c[k] = true; }", true);
    }
    check(wide, "fn write(c: &mut Cells, k: Positive) { c[k] = 1; }", true);
    check(narrow, "fn read(c: &Cells, k: Negative) -> Bool { c[k] }", false);
    check(&format!("{narrow} {writable}"), "fn write(c: &mut Cells, k: Negative) { c[k] = true; }", false);
    for (body, accepted) in [
        ("fn write<T: IndexMut<Int, Output=Int>>(s: &mut T, k: Positive) { s[k] = 42; }", true),
        ("fn read<T: Index<Positive, Output=Bool> + Index<Int, Output=Int>>(s: &T, k: Positive) -> Bool { s[k] }", true),
        ("fn read<T: Index<Int, Output=Int> + Index<Positive, Output=Bool>>(s: &T, k: Positive) -> Bool { s[k] }", true),
        ("fn read<T: Index<Int, Output=Int> + Index<Positive, Output=Bool>>(s: &T, k: Positive) -> Int { s[k] }", false),
        ("fn write<T: IndexMut<Int, Output=Int> + Index<Positive, Output=Bool>>(s: &mut T, k: Positive) { s[k] = true; }", false),
        ("fn read<T: Index<Positive, Output=Bool>>(s: &T, k: Negative) -> Bool { s[k] }", false),
    ] {
        check("", body, accepted);
    }
}

#[test]
fn declared_list_writes_check_the_integral_key_and_concrete_element() {
    let list = ("core.collections.list", "public type List<T> is { buffer: &unsafe T };");
    for (body, accepted) in [
        ("fn store(s: &mut List<Bool>, i: USize) { s[i] = true; }", true),
        ("fn store(s: &mut List<Bool>, i: Bool) { s[i] = true; }", false),
        ("fn store(s: &mut List<Bool>, i: USize) { s[i] = 42; }", false),
    ] {
        let source = format!("mount core.collections.list.List; {body}");
        let found = errors(&source, &[list]);
        assert_eq!(found.is_empty(), accepted, "{body}: {found:#?}");
    }
}

#[test]
fn map_literal_retains_the_declared_owner_key_and_value() {
    use verum_ast::{ExprKind, StmtKind, decl::FunctionBody};
    use verum_types::ty::Type;

    let map = ("core.collections.map", "public type Map<K, V> is { key: K, value: V };");
    let prelude = ("core.prelude", "public mount core.collections.map.Map;");
    for (mount, annotation) in [
        ("mount core.prelude.*;", ""),
        ("mount core.prelude.*;", ": Map<Text, Int>"),
        ("mount core.collections.map.Map;", ""),
        ("mount core.collections.map.Map;", ": Map<Text, Int>"),
        ("mount core.collections.map.Map as Scores;", ": Scores<Text, Int>"),
        ("type Map<K, V> is { key: K, value: V };", ""),
    ] {
        let source = format!(
            r#"{mount} fn read() {{ let scores{annotation} = {{ "Ada": 7, "Lin": 11 }}; }}"#
        );
        let found = inspect(&source, &[map, prelude], |checker, ast| {
            let ItemKind::Function(function) = &ast.items.last().unwrap().kind else {
                panic!("expected the consumer");
            };
            let Some(FunctionBody::Block(body)) = &function.body else {
                panic!("expected a function block");
            };
            let StmtKind::Let { value: Some(value), .. } = &body.stmts[0].kind else {
                panic!("expected a binding");
            };
            assert!(matches!(value.kind, ExprKind::MapLiteral { .. }));
            let ty = checker.checked_expression_type(value.span);
            let Some(Type::Named { path, args }) = &ty else {
                panic!("{source}: expected a declaration, got {ty:?}");
            };
            assert_eq!(path.to_string(), "core.collections.map.Map", "{source}");
            assert_eq!(args.as_slice(), &[Type::Text, Type::Int], "{source}");
        });
        assert!(found.is_empty(), "{source}: {found:#?}");
    }
}

#[test]
fn map_literal_rejects_foreign_destinations_and_bad_entries() {
    let record = "public type Map<K, V> is { key: K, value: V };";
    let modules = [("core.collections.map", record), ("demo.other", record)];
    for consumer in [
        "type Map<K, V> is { key: K, value: V };",
        "mount demo.other.Map;",
        "mount demo.other.Map as Other;",
    ] {
        let head = if consumer.contains(" as Other") { "Other" } else { "Map" };
        let source = format!("{consumer} fn read() {{ let table: {head}<Int, Int> = {{ 73: 123 }}; }}");
        let found = errors(&source, &modules);
        let owner = if consumer.starts_with("type ") { "demo.main.Map" } else { "demo.other.Map" };
        assert!(
            found.iter().any(|e| e.contains("E400")
                && e.contains(owner) && e.contains("core.collections.map.Map")),
            "{source}: {found:#?}",
        );
    }
    for binding in [
        r#"let table: Map<Text, Int> = { 73: 123 };"#,
        r#"let table: Map<Text, Int> = { "Ada": false };"#,
        r#"let table = { "Ada": 1, 73: 123 };"#,
        r#"let table = { "Ada": 1, "Lin": false };"#,
    ] {
        let source = format!("mount core.collections.map.Map; fn read() {{ {binding} }}");
        let found = errors(&source, &modules);
        assert!(!found.is_empty(), "{source} unexpectedly accepted");
    }
}

#[test]
fn map_literal_requires_the_visible_canonical_declaration() {
    let source = "fn read() { let table = { 73: 123 }; }";
    let record = "public type Map<K, V> is { key: K, value: V };";
    let private = "type Map<K, V> is { key: K, value: V };";
    let variant = "public type Map<K, V> is Empty | Entry(K, V);";
    for provider in [
        ("demo.other", record),
        ("core.collections", record),
        ("core.collections.map", private),
        ("core.collections.map", variant),
    ] {
        let found = errors(source, &[provider]);
        assert!(!found.is_empty(), "{provider:?} supplied map literal authority");
    }
}

#[test]
fn checked_map_literal_retains_its_construction_before_a_call_conversion() {
    use verum_ast::Span;
    use verum_types::Type;

    let map = ("core.collections.map", "public type Map<K,V> is { key: K, value: V };");
    let literal = r#"{ "Ada": 73 }"#;
    for parameter in ["Map<Text, Int>", "&Map<Text, Int>"] {
        let source = format!(
            "mount core.collections.map.Map; fn size(x: {parameter}) -> Int {{ 1 }}
             fn probe() -> Int {{ size({literal}) }}"
        );
        let found = inspect(&source, &[map], |checker, ast| {
            let start = source.find(literal).unwrap() as u32;
            let span = Span::new(start, start + literal.len() as u32, ast.file_id);
            let operation = checker.checked_operation_type(span).expect("checked literal");
            let exported = checker.take_type_registry();
            assert_eq!(exported.lookup_operation_type(span), Some(&operation));
            assert!(operation.checked_map_literal_application(span).is_some());
            let Type::Named { path, args } = operation else {
                panic!("expected the selected record before auto-borrow");
            };
            assert_eq!(path.to_string(), "core.collections.map.Map");
            assert_eq!(args.as_slice(), &[Type::Text, Type::Int]);
        });
        assert!(found.is_empty(), "{source}: {found:?}");
    }
}

#[test]
fn a_failed_initializer_does_not_produce_a_live_linear_value() {
    let found = errors(
        "type linear Token is { id: Int }; fn main() { let token: Token = false; }", &[]);
    assert_eq!(found.len(), 1, "{found:#?}");
    assert!(found[0].contains("Token") && found[0].contains("Bool"), "{found:#?}");
}
