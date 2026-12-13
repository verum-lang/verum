#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen};

#[test]
fn closed_defaults_require_providers_for_the_receiver_and_each_applied_argument() {
    let source = r#"
        module conditional;
        type Ready is protocol {};
        type Source is protocol {
            type Item;
            fn ordinary(&self) -> Int { 1 }
            fn receiver(&self) -> Int where Self: Ready { 2 }
            fn element(&self) -> Int where Self.Item: Ready { 4 }
        };
        type Enabled is ();
        type Missing is ();
        type Pair<A, B> is { first: A, last: B };
        type Cursor<T> is { value: T };
        type Ordinary<T> is { value: T };
        type Open<A> is { value: A };
        implement Ready for Enabled {}
        implement<A: Ready, B: Ready> Ready for Pair<A, B> {}
        implement Ready for Cursor<Enabled> {}
        implement Source for Cursor<Enabled> { type Item = Pair<Enabled, Enabled>; }
        implement Source for Cursor<Missing> { type Item = Pair<Enabled, Missing>; }
        implement Source for Ordinary<Missing> { type Item = Pair<Missing, Enabled>; }
        implement<A> Source for Open<A> { type Item = A; }
    "#;
    let compile = |text: &str| {
        let ast = Parser::new(text).parse_module().unwrap();
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("conditional"));
        cg.collect_unit_declarations(&[&ast])?;
        cg.resolve_pending_imports();
        cg.compile_default_methods_with_policy(ItemFailurePolicy::Strict)?;
        cg.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)?;
        cg.finalize_module_from_state()
    };
    let module = compile(source).unwrap();
    let count = |method: &str| {
        let name = format!("conditional.{method}");
        module.functions.iter().filter(|function| {
            module.get_string(function.name).is_some_and(|symbol| {
                symbol.split('#').next() == Some(name.as_str())
            })
        }).count()
    };
    assert_eq!(count("Cursor.ordinary"), 2);
    assert_eq!(count("Cursor.receiver"), 1);
    assert_eq!(count("Cursor.element"), 1);
    assert_eq!(count("Ordinary.ordinary"), 1);
    assert_eq!(count("Ordinary.receiver"), 0);
    assert_eq!(count("Ordinary.element"), 0);
    assert_eq!(count("Open.element"), 1);
    for method in ["element", "receiver"] {
        let rejected = format!(
            "{source} fn denied(c: Ordinary<Missing>) -> Int {{ c.{method}() }}"
        );
        assert!(compile(&rejected).is_err(), "{method}");
    }
}

#[test]
fn only_contradicted_associated_equalities_exclude_a_default() {
    let source = Parser::new(
        r#"
        module gates;
        type Outcome<T> is Count(T) | Done;
        type Source is protocol {
            type Item;
            fn restricted<T>(&self) -> Bool where Self.Item = Outcome<T> { true }
            fn general(&self) -> Bool { true }
        };
        type Marker is protocol extends Source {};
        type Unrelated is protocol { type Item; };
        type Missing is { n: Int };
        type Fixed is { n: Int };
        type Possible is { n: Int };
        type Generic<A> is { value: A };
        type Scalar<A> is { value: A };
        type Mixed<A> is { value: A };
        implement Unrelated for Missing { type Item = Int; }
        implement Source for Missing {}
        implement Source for Fixed { type Item = Int; }
        implement Source for Possible { type Item = Outcome<Int>; }
        implement<A> Source for Generic<A> { type Item = A; }
        implement Marker for Scalar<USize> {}
        implement Marker for Mixed<ISize> {}
        implement gates.Source for Scalar<ISize> { type Item = ISize; }
        implement Source for Scalar<USize> { type Item = USize; }
        implement Source for Scalar<Int> { type Item = Int; }
        implement Source for Scalar<Bool> { type Item = Bool; }
        implement Source for Mixed<ISize> { type Item = ISize; }
        implement Source for Mixed<USize> { type Item = Outcome<USize>; }
        fn main() -> Int {
            let ready = Possible { n: 0 };
            let ordinary = Fixed { n: 0 };
            if ready.restricted<Int>() && ordinary.general() { 73 } else { 0 }
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("gates"));
    cg.collect_unit_declarations(&[&source]).unwrap();
    cg.resolve_pending_imports();
    cg.compile_default_methods_with_policy(ItemFailurePolicy::Strict)
        .unwrap();
    cg.compile_unit_items(&[&source], ItemFailurePolicy::Strict)
        .unwrap();
    let module = cg.finalize_module_from_state().unwrap();
    let present = |ty: &str, method: &str| {
        let name = format!("{ty}.{method}");
        module.functions.iter().any(|f| {
            module
                .get_string(f.name)
                .is_some_and(|key| key == name || key.ends_with(&format!(".{name}")))
        })
    };
    assert!(!present("Fixed", "restricted"));
    assert!(!present("Scalar", "restricted"));
    for ty in ["Fixed", "Scalar", "Possible", "Generic", "Mixed"] {
        assert!(present(ty, "general"), "{ty}");
    }
    for ty in ["Possible", "Generic", "Mixed", "Missing"] {
        assert!(present(ty, "restricted"), "{ty}");
    }
    let entry = module.find_function_by_name("gates.main").unwrap();
    let value = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry)
        .unwrap();
    assert_eq!(value.try_as_i64(), Some(73));
}

#[test]
fn imported_protocol_defaults_keep_their_declaration_identity() {
    let provider = Parser::new(
        r#"
        module library.protocols;
        public type Source is protocol {
            type Item;
            fn restricted<T, E>(&self) -> Bool where Self.Item = Result<T, E> { true }
            fn general(&self) -> Bool { true }
        };
    "#,
    )
    .parse_module()
    .unwrap();
    let receiver = Parser::new(
        r#"
        module app;
        mount library.protocols.{Source};
        type Cursor is { position: Int };
        implement Source for Cursor { type Item = Int; }
    "#,
    )
    .parse_module()
    .unwrap();
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("library.protocols"));
    producer.collect_unit_declarations(&[&provider]).unwrap();
    let protocols = producer.export_protocols();
    let provider = producer.finalize_module_from_state().unwrap();
    for load_descriptor in [false, true] {
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("app"));
        cg.import_protocols(&protocols);
        if load_descriptor {
            cg.import_bootstrap_nominal_dependencies(&[&receiver], &[&provider])
                .unwrap();
        }
        cg.collect_unit_declarations(&[&receiver]).unwrap();
        cg.resolve_pending_imports();
        cg.compile_default_methods_with_policy(ItemFailurePolicy::Strict)
            .unwrap();
        let functions = cg.export_functions();
        assert!(functions.contains_key("Cursor.general"));
        assert!(!functions.contains_key("Cursor.restricted"));
        let module = cg.finalize_module_from_state().unwrap();
        let cursor = module
            .types
            .iter()
            .find(|ty| module.get_string(ty.name) == Some("Cursor"))
            .unwrap();
        let id = cursor.protocols[0].protocol;
        let owner = module.types.iter().find(|ty| ty.id.0 == id.0).unwrap();
        assert_eq!(
            owner.origin_module.and_then(|name| module.get_string(name)),
            Some("library.protocols")
        );
    }
}

#[test]
fn inherited_default_equality_uses_the_protocols_nominal_dependency() {
    let provider = r#"
        module lib.stream;
        public type Verdict<T, E> is | Accepted(T) | Rejected(E);
        public type Signal is | Ready | Failed(Int);
        public type Stream is protocol {
            type Item;
            fn local_tag(&self) -> Int {
                let value: Signal = Signal.Failed(7);
                match value { Signal.Failed(n) => n, Signal.Ready => 0 }
            }
            fn take(&mut self) -> Self.Item;
            fn tag(&self, value: Verdict<Int, Int>) -> Int {
                match value { Verdict.Accepted(_) => 1, Verdict.Rejected(_) => 2 }
            }
            fn inspect<T, E>(mut self) -> Int where Self.Item = Verdict<T, E> {
                match self.take() { Verdict.Accepted(_) => 1, Verdict.Rejected(_) => 2 }
            }
        };
    "#;
    let foreign = Parser::new("module decoy; public type Verdict<T, E> is | Unrelated(T, E);")
        .parse_module()
        .unwrap();
    let decoy = VbcCodegen::with_config(CodegenConfig::new("decoy"))
        .compile_module(&foreign)
        .unwrap();
    for (imports, item, take, guard, expected) in [
        ("", "Piece", "Piece.Root", true, Ok(false)),
        (
            "mount decoy.{Verdict};",
            "Verdict<Int, Int>",
            "Verdict.Unrelated(1, 2)",
            true,
            Ok(false),
        ),
        (
            "mount lib.stream.{Verdict};",
            "Verdict<Int, Int>",
            "Verdict.Accepted(4)",
            true,
            Ok(true),
        ),
        (
            "mount decoy.{Verdict}; mount lib.stream.{Verdict as Original};",
            "Original<Int, Int>",
            "Original.Accepted(4)",
            true,
            Ok(true),
        ),
        ("", "Piece", "Piece.Root", false, Err("no declared tag")),
    ] {
        let src = if guard {
            provider.into()
        } else {
            provider.replace(" where Self.Item = Verdict<T, E>", "")
        };
        let src = Parser::new(&src).parse_module().unwrap();
        let mut producer = VbcCodegen::with_config(CodegenConfig::new("lib"));
        producer.collect_unit_declarations(&[&src]).unwrap();
        let protocols = producer.export_protocols();
        let module = producer.finalize_module_from_state().unwrap();

        let src = format!(
            "module app.path; mount lib.stream.{{Stream}}; {imports}
            type Piece is | Root | Leaf(Int);
            type Cursor is {{ at: Int }};
            implement Stream for Cursor {{
                type Item = {item};
                fn take(&mut self) -> {item} {{ {take} }}
            }}"
        );
        let receiver = Parser::new(&src).parse_module().unwrap();
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("app"));
        compiler.import_protocols(&protocols);
        compiler
            .import_bootstrap_nominal_dependencies(&[&receiver], &[&module, &decoy])
            .unwrap();
        compiler.collect_unit_declarations(&[&receiver]).unwrap();
        compiler.resolve_pending_imports();
        let result = compiler.compile_default_methods_with_policy(ItemFailurePolicy::Strict);
        match expected {
            Ok(present) => {
                result.unwrap_or_else(|e| panic!("{imports} {item}: {e}"));
                assert!(compiler.export_functions().contains_key("Cursor.local_tag"));
                assert!(compiler.export_functions().contains_key("Cursor.tag"));
                assert_eq!(
                    compiler.export_functions().contains_key("Cursor.inspect"),
                    present,
                    "{imports}"
                );
            }
            Err(message) => assert!(result.unwrap_err().to_string().contains(message)),
        }
    }
}

#[test]
fn a_referenced_protocol_does_not_own_the_implementors_module_scope() {
    let facade = Parser::new("module app; public mount .platform.{Timer};")
        .parse_module()
        .unwrap();
    let implementor = Parser::new(
        "module app.marker; public type Marker is { n: Int };
        implement Eq for Marker { fn eq(&self, other: &Self) -> Bool { true } }",
    )
    .parse_module()
    .unwrap();
    let source = Parser::new("module app.platform.clock; public type Timer is { n: Int };")
        .parse_module()
        .unwrap();
    let unit = [&facade, &implementor];
    let first = VbcCodegen::with_config(CodegenConfig::new("app"))
        .collect_declaration_interface(&unit)
        .unwrap();
    let foreign = VbcCodegen::with_config(CodegenConfig::new("app.platform"))
        .collect_declaration_interface(&[&source])
        .unwrap();
    assert!(
        first
            .types
            .iter()
            .any(|ty| first.get_string(ty.name) == Some("Eq")
                && ty.kind == verum_vbc::types::TypeKind::Protocol
                && ty.origin_module.is_none())
    );
    let mut resolved = VbcCodegen::with_config(CodegenConfig::new("app"));
    resolved
        .import_bootstrap_nominal_dependencies_with_resolver(&unit, &[&first, &foreign], |name| {
            (name == "app.platform.Timer").then(|| "app.platform.clock.Timer".into())
        })
        .unwrap();
    let resolved = resolved.collect_declaration_interface(&unit).unwrap();
    for phase in [&first, &resolved] {
        assert!(!phase.declaration_type_bindings.contains_key(&"app".into()));
    }
}

#[test]
fn a_default_requires_the_protocol_of_this_applied_receiver() {
    let source = r#"
        module bounded;
        type SizedCursor is protocol { fn count(&self) -> Int; };
        type Walking is protocol {
            fn report(&self) -> Int where Self: SizedCursor { self.count() }
        };
        type Cursor<T> is { value: T };
        implement Walking for Cursor<Int> {}
        implement Walking for Cursor<Bool> {}
        implement Walking for Cursor<Text> {}
        implement SizedCursor for Cursor<Bool> { fn count(&self) -> Int { 17 } }
        implement SizedCursor for Cursor<Text> { fn count(&self) -> Int { 31 } }
        fn probe() -> Int {
            let b: Cursor<Bool> = Cursor { value: true };
            let t: Cursor<Text> = Cursor { value: "t" };
            b.report() * 100 + t.report()
        }
    "#;
    let build = |source: &str| {
        let ast = Parser::new(source).parse_module().unwrap();
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("bounded"));
        cg.collect_unit_declarations(&[&ast])?;
        cg.resolve_pending_imports();
        cg.compile_default_methods_with_policy(ItemFailurePolicy::Strict)?;
        cg.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)?;
        cg.finalize_module_from_state()
    };
    let compiled = build(source).expect("unavailable default is omitted for the wide cursor");
    let module = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&compiled).unwrap(),
    ).unwrap();
    // Receiver parameters and explicit method arguments have separate
    // binders. The source and interpreter must agree after serialization.
    use verum_vbc::{Instruction, TypeRef, types::TypeId};
    let selector = module.strings.lookup("dyn:bounded.SizedCursor.count").unwrap();
    let mut targets = verum_common::Set::new();
    for function in &module.functions {
        let start = function.bytecode_offset as usize;
        let instructions = verum_vbc::bytecode::decode_instructions(
            &module.bytecode[start..start + function.bytecode_length as usize],
        ).unwrap();
        for (index, call) in instructions.iter().enumerate() {
            let Instruction::CallM { method_id, args, .. } = call else { continue; };
            if *method_id != selector.0 { continue; }
            let Instruction::BindMethodReceiver { type_ref } = &instructions[index - 1] else {
                panic!("expected the complete applied receiver before count: {instructions:?}");
            };
            assert_eq!(function.source_receiver.as_ref(), Some(type_ref));
            let (target, method_args) = module.try_bound_method(type_ref, selector, args.count)
                .unwrap().expect("matching count");
            assert!(method_args.is_empty());
            assert_eq!(module.get_function(target).unwrap().source_receiver.as_ref(), Some(type_ref));
            targets.insert(target);
            let unsupported = TypeRef::instantiated(type_ref.base_type_id().unwrap(), [TypeRef::Concrete(TypeId::INT)]);
            assert!(module.try_bound_method(&unsupported, selector, args.count).is_err());
            // A corrupted body is still a hard error. Show the caller as
            // well as the unavailable protocol member in native diagnostics.
            let mut corrupted = module.clone();
            let mut body = instructions.clone();
            body[index - 1] = Instruction::BindMethodReceiver { type_ref: unsupported };
            corrupted.get_function_mut(function.id).unwrap().instructions = Some(body);
            let error = verum_vbc::mono::module_instantiations(&corrupted)
                .err().expect("invalid receiver must fail discovery").to_string();
            assert!(error.contains(module.get_string(function.name).unwrap()), "{error}");
            assert!(error.contains(&format!("instruction {}", index - 1)), "{error}");
            assert!(error.contains("bounded.SizedCursor.count"), "{error}");
        }
    }
    assert_eq!(targets.len(), 2);
    verum_vbc::mono::module_instantiations(&module).expect("native discovery must select the same receivers");
    let entry = module.find_function_by_name("bounded.probe").unwrap();
    let result = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry).unwrap();
    assert_eq!(result.try_as_i64(), Some(1731));
    assert!(build(&format!("{source} fn denied(c: Cursor<Int>) -> Int {{ c.report() }}")).is_err());

    let blanket = source.replace(
        "implement SizedCursor for Cursor<Bool> { fn count(&self) -> Int { 17 } }",
        "type Mark is protocol {}; implement Mark for Cursor<Bool> {} \
         implement<C: Mark> SizedCursor for C { fn count(&self) -> Int { 17 } }",
    ).replace("implement Walking for Cursor<Int> {}", "");
    let module = build(&blanket).expect("a blanket declaration can supply the missing sibling");
    let entry = module.find_function_by_name("bounded.probe").unwrap();
    let result = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry).unwrap();
    assert_eq!(result.try_as_i64(), Some(1731));
}

#[test]
fn projected_static_calls_execute_the_implemented_identity_after_serialization() {
    let source = r#"
        module projected;
        type Seed is protocol { fn seed() -> Self; };
        type Family is protocol {
            type Element;
            fn starting_value(&self) -> Self.Element where Self.Element: Seed { Self.Element.seed() }
        };
        type Offset is { bits: Int }; type Meter is { bits: Int };
        implement Seed for Offset { fn seed() -> Self { Offset { bits: 17 } } }
        implement Seed for Meter { fn seed() -> Self { Meter { bits: 31 } } }
        type Cursor<A> is { value: A };
        implement<A> Family for Cursor<A> { type Element = A; }
        fn probe() -> Int {
            let a: Cursor<Offset> = Cursor { value: Offset {bits: 0} };
            let b: Cursor<Meter> = Cursor { value: Meter {bits: 0} };
            let first: Offset = a.starting_value();
            let second: Meter = b.starting_value();
            first.bits * 100 + second.bits
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("projected"));
    codegen.collect_unit_declarations(&[&ast]).unwrap();
    codegen.resolve_pending_imports();
    codegen.compile_default_methods_with_policy(ItemFailurePolicy::Strict).unwrap();
    codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap();
    let compiled = codegen.finalize_module_from_state().unwrap();
    let mut module = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&compiled).unwrap(),
    ).unwrap();
    assert!(module.resolve_external_bands().is_empty());
    verum_vbc::validate::validate_module(&module).unwrap();
    let entry = module.find_function_by_name("projected.probe").unwrap();
    let value = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry).unwrap();
    assert_eq!(value.try_as_i64(), Some(1731));
}

#[test]
fn a_projected_initializer_types_a_sibling_callback_in_a_generic_method() {
    let ast = Parser::new(r#"
        module siblings;
        type Seed is protocol { fn seed() -> Self; };
        type Offset is { value: Int };
        implement Seed for Offset { fn seed() -> Self { Offset { value: 17 } } }
        type Accumulate is protocol { fn combine(self, rhs: Self) -> Self; };
        implement Accumulate for Offset { fn combine(self, rhs: Offset) -> Offset {
            Offset { value: self.value + rhs.value - 10 }
        } }
        type Family is protocol {
            type Item;
            fn item(&self) -> Self.Item;
            fn with_seed<T,F:fn(T,Self.Item)->T>(&self, initial:T, combine:F) -> T {
                combine(initial, self.item())
            }
            fn accumulated(&self) -> Self.Item where Self.Item: Seed + Accumulate {
                self.with_seed(Self.Item.seed(), |a, b| a.combine(b))
            }
        };
        type Cursor is {};
        implement Family for Cursor {
            type Item = Offset;
            fn item(&self) -> Offset { Offset { value: 20 } }
        }
        fn probe() -> Int { let value: Offset = Cursor {}.accumulated(); value.value }
    "#).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("siblings"));
    codegen.collect_unit_declarations(&[&ast]).unwrap();
    codegen.resolve_pending_imports();
    codegen.compile_default_methods_with_policy(ItemFailurePolicy::Strict).unwrap();
    codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap();
    let compiled = codegen.finalize_module_from_state().unwrap();
    let mut module = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&compiled).unwrap(),
    ).unwrap();
    assert!(module.resolve_external_bands().is_empty());
    verum_vbc::validate::validate_module(&module).unwrap();
    let entry = module.find_function_by_name("siblings.probe").unwrap();
    let value = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry).unwrap();
    assert_eq!(value.try_as_i64(), Some(27));
}

#[test]
fn impl_scoped_associated_binding_excludes_contradicted_default_and_keeps_compatible_one() {
    let ast = Parser::new(r#"
        module impl_scope_defaults;
        type Bundle<T> is { item: T };
        type Source is protocol {
            type Item;
            fn next_item(&self) -> Self.Item;
            fn ref_only<U>(&self) -> Bool where Self.Item = &U { true }
            fn bundle_only<U>(&self) -> Bool where Self.Item = Bundle<U> { true }
            fn always_ok(&self) -> Bool { true }
        };
        type Window<I> is { inner: I };
        implement<T, I: Source<Item = T>> Source for Window<I> {
            type Item = Bundle<T>;
            fn next_item(&self) -> Bundle<T> { Bundle { item: self.inner.next_item() } }
        }
        type UnitSrc is { v: Int };
        implement Source for UnitSrc {
            type Item = Int;
            fn next_item(&self) -> Int { self.v }
        }
        fn main() -> Int {
            let w = Window { inner: UnitSrc { v: 7 } };
            if w.bundle_only<Int>() && w.always_ok() { 42 } else { 0 }
        }
    "#).parse_module().unwrap();
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("impl_scope_defaults"));
    codegen.collect_unit_declarations(&[&ast]).unwrap();
    codegen.resolve_pending_imports();
    codegen.compile_default_methods_with_policy(ItemFailurePolicy::Strict).unwrap();
    codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap();
    let module = codegen.finalize_module_from_state().unwrap();
    let present = |ty: &str, method: &str| {
        let name = format!("{ty}.{method}");
        module.functions.iter().any(|f| {
            module
                .get_string(f.name)
                .is_some_and(|key| key == name || key.ends_with(&format!(".{name}")))
        })
    };
    assert!(!present("Window", "ref_only"), "Bundle<T> contradicts &U so ref_only must be skipped");
    assert!(present("Window", "bundle_only"), "Bundle<T> is compatible with Bundle<U> so bundle_only must be kept");
    assert!(present("Window", "always_ok"));
    let entry = module.find_function_by_name("impl_scope_defaults.main").unwrap();
    let value = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry)
        .unwrap();
    assert_eq!(value.try_as_i64(), Some(42));
}

#[test]
fn cross_module_blanket_default_preserves_impl_module_associated_bounds() {
    // Module `proto_mod` defines `Base` and blanket `BaseExt.run` (which calls `self.step()`).
    // `Stream` is NOT in scope in `proto_mod`; it is only declared in `impl_mod`.
    // Materializing `BaseExt.run` for `implement<A, S: Stream<Item = A>, C: Sink<A>> Base for Collector<S, C>`
    // must resolve `S: Stream<Item = A>` in `impl_mod`'s lexical scope so `self.step()` infers `A`.
    let proto_mod = Parser::new(r#"
        module proto_mod;
        public type Base is protocol {
            type Output;
            fn step(&mut self) -> Self.Output;
        };
        public type BaseExt is protocol extends Base {
            fn run(mut self) -> Self.Output {
                self.step()
            }
        };
        implement<F: Base> BaseExt for F {}
    "#).parse_module().unwrap();
    let impl_mod = Parser::new(r#"
        module impl_mod;
        mount proto_mod.{Base, BaseExt};
        public type Stream is protocol {
            type Item;
            fn next_item(&mut self) -> Self.Item;
        };
        public type Sink<A> is protocol {
            fn accept(self, item: A) -> Self;
        };
        public type Collector<S: Stream, C> is {
            stream: S,
            sink: C,
        };
        fn drive<A, S: Stream<Item = A>, C: Sink<A>>(s: &mut S, c: C) -> C {
            let item: A = s.next_item();
            c.accept(item)
        }
        implement<A, S: Stream<Item = A>, C: Sink<A>> Base for Collector<S, C> {
            type Output = C;
            fn step(&mut self) -> C {
                drive<A, S, C>(&mut self.stream, self.sink)
            }
        }
        public type ConstStream is { v: Int };
        implement Stream for ConstStream {
            type Item = Int;
            fn next_item(&mut self) -> Int { self.v }
        }
        public type Acc is { total: Int };
        implement Sink<Int> for Acc {
            fn accept(self, item: Int) -> Acc { Acc { total: self.total + item } }
        }
        public fn probe() -> Int {
            let c = Collector { stream: ConstStream { v: 30 }, sink: Acc { total: 12 } };
            c.run().total
        }
    "#).parse_module().unwrap();
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("cross_unit"));
    cg.collect_owned_unit_declarations(&[("proto_mod", &proto_mod), ("impl_mod", &impl_mod)]).unwrap();
    cg.resolve_pending_imports();
    cg.compile_default_methods_with_policy(ItemFailurePolicy::Strict).unwrap();
    cg.compile_owned_unit_items(&[("proto_mod", &proto_mod), ("impl_mod", &impl_mod)], ItemFailurePolicy::Strict).unwrap();
    let module = cg.finalize_module_from_state().unwrap();
    let entry = module.find_function_by_name("impl_mod.probe").unwrap();
    let value = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry)
        .unwrap();
    assert_eq!(value.try_as_i64(), Some(42));
}

#[test]
fn conditional_defaults_require_the_declared_associated_protocol() {
    let source = r#"
        module applicability;
        type Combine<Rhs = Self> is protocol {
            type Output;
            fn combine(self, other: Rhs) -> Self.Output;
        };
        type Seed is protocol { fn seed() -> Self; };
        type Family is protocol {
            type Item;
            fn ordinary(&self) -> Int { 11 }
            fn allowed(&self) -> Int where Self.Item: Combine<Output = Self.Item> + Seed { 73 }
            fn generic<T>(&self) -> Int where Self.Item: Combine<T> { 19 }
        };
        type Value is { n: Int };
        type Other is { n: Int };
        type Wrong is { n: Int };
        type MissingSeed is { n: Int };
        type Ready is { n: Int };
        type Unavailable is { n: Int };
        type Mismatch is { n: Int };
        type Partial is { n: Int };
        type Group<A> is { value: A };
        type Paired is { n: Int };
        implement Family for Ready { type Item = Value; }
        implement Family for Unavailable { type Item = Other; }
        implement Family for Mismatch { type Item = Wrong; }
        implement Family for Partial { type Item = MissingSeed; }
        implement Family for Paired { type Item = (Value, Value); }
        implement<A> Family for Group<A> { type Item = A; }
        implement Combine for Value {
            type Output = Value;
            fn combine(self, other: Value) -> Value { self }
        }
        implement Seed for Value { fn seed() -> Value { Value { n: 0 } } }
        implement Combine for Wrong {
            type Output = Value;
            fn combine(self, other: Wrong) -> Value { Value { n: 0 } }
        }
        implement Seed for Wrong { fn seed() -> Wrong { Wrong { n: 0 } } }
        implement Combine for MissingSeed {
            type Output = MissingSeed;
            fn combine(self, other: MissingSeed) -> MissingSeed { self }
        }
        fn probe() -> Int {
            let good = Ready { n: 0 };
            let bad = Unavailable { n: 0 };
            good.allowed() + bad.ordinary()
        }
    "#;
    let build = |source: &str| {
        let ast = Parser::new(source).parse_module().unwrap();
        let mut cg = VbcCodegen::with_config(CodegenConfig::new("applicability"));
        cg.collect_unit_declarations(&[&ast])?;
        cg.resolve_pending_imports();
        cg.compile_default_methods_with_policy(ItemFailurePolicy::Strict)?;
        cg.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)?;
        cg.finalize_module_from_state()
    };
    let module = build(source).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    )
    .unwrap();
    let has = |owner: &str, member: &str| {
        let key = format!("applicability.{owner}.{member}");
        module.find_function_by_name(&key).is_some()
    };
    for ty in ["Unavailable", "Partial", "Mismatch", "Paired"] {
        assert!(has(ty, "ordinary"), "{ty}");
        assert!(!has(ty, "allowed"), "{ty} cannot prove the closed bound");
    }
    assert!(has("Ready", "allowed"));
    assert!(
        has("Group", "allowed"),
        "the associated subject is still open"
    );
    assert!(
        has("Unavailable", "generic"),
        "the protocol argument is still open"
    );
    let entry = module.find_function_by_name("applicability.probe").unwrap();
    let result = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry)
        .unwrap();
    assert_eq!(result.try_as_i64(), Some(84));
    assert!(
        build(&format!(
            "{source} fn denied(x: Unavailable) -> Int {{ x.allowed() }}"
        ))
        .is_err()
    );
}
