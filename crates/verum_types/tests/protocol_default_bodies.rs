use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_types::TypeChecker;

fn module(source: &str) -> verum_ast::Module {
    FastParser::new()
        .parse_module_str(source, FileId::new(0))
        .expect("actual grammar")
}
fn checker() -> TypeChecker {
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_current_cog("fixture");
    checker.set_current_module_path("fixture.main");
    checker
}
fn check(checker: &mut TypeChecker, source: &str) -> List<Text> {
    let diagnostic_start = checker.diagnostics().len();
    let ast = module(source);
    let mut errors: List<Text> = checker
        .prepare_module_declarations(&ast)
        .into_iter()
        .map(|e| format!("{e:?}").into())
        .collect();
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
            .skip(diagnostic_start)
            .filter(|e| e.is_error())
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors
}
fn accepted(source: &str) {
    let errors = check(&mut checker(), source);
    assert!(errors.is_empty(), "{source}\n{errors:?}");
}
fn rejected(source: &str) {
    let errors = check(&mut checker(), source);
    assert!(!errors.is_empty(), "invalid body admitted: {source}");
}
#[test]
fn ordinary_and_protocol_results_use_the_same_judgement() {
    rejected("fn wrong()->Bool{42}");
    rejected("type Rule is protocol { fn wrong()->Bool{42} };");
    accepted("type Rule is protocol { fn right()->Bool{true} };");
    accepted("type Rule is protocol { fn required()->Bool; };");
}
#[test]
fn protocol_body_statements_are_checked() {
    rejected("type Rule is protocol { fn wrong()->Bool{let bad: Bool = 42; true} };");
    rejected("type Rule is protocol { fn wrong()->Bool{@const{let bad: Bool=42; bad}} };");
}
#[test]
fn self_is_rigid_and_keeps_the_exact_protocol_contract() {
    accepted("type Rule is protocol { fn identity(self)->Self{self} };");
    rejected("type Rule is protocol { fn invent()->Self{42} };");
    accepted(
        "type Rule is protocol { fn required(&self)->Bool; fn derived(&self)->Bool{self.required()} };",
    );
    rejected(
        "type Rule is protocol { fn required(&self)->Int; fn derived(&self)->Bool{self.required()} };",
    );
}
#[test]
fn owner_parameters_remain_universal_in_each_default_body() {
    accepted("type Rule<T> is protocol { fn identity(value:T)->T{value} };");
    rejected("type Rule<T> is protocol { fn invent()->T{42} };");
    rejected("type Rule<T> is protocol { fn narrow(value:T)->Int{value} };");
}
#[test]
fn method_parameters_and_owner_shadowing_remain_independent() {
    accepted("type Rule<T> is protocol { fn identity<T>(value:T)->T{value} };");
    accepted("type Rule<T> is protocol { fn identity<U>(value:U)->U{value} };");
    rejected("type Rule<T> is protocol { fn wrong<U>(value:U)->T{value} };");
}
#[test]
fn method_bounds_authorize_only_the_declared_operations() {
    accepted(
        "type Read is protocol {fn read(&self)->Bool;} type Rule is protocol {fn value<U: Read>(value:U)->Bool{value.read()}};",
    );
    rejected(
        "type Read is protocol {fn read(&self)->Bool;} type Rule is protocol {fn value<U>(value:U)->Bool{value.read()}};",
    );
}
#[test]
fn associated_receiver_types_are_available_after_the_complete_header() {
    accepted("type Rule is protocol {fn identity(value:Self.Item)->Self.Item{value} type Item;};");
    rejected("type Rule is protocol {fn wrong(value:Self.Item)->Bool{value} type Item;};");
}

#[test]
fn a_default_method_projects_through_its_own_protocol_on_a_concrete_receiver() {
    let definitions = "
        type Source is protocol {
            type Item;
            fn next(&mut self) -> Self.Item;
            fn first(&mut self) -> Self.Item { self.next() }
        };
        type Other is protocol {
            type Item;
            fn flag(&self) -> Self.Item;
        };
        type Cursor is { value: Int };
        implement Source for Cursor {
            type Item = Int;
            fn next(&mut self) -> Int { self.value }
        }
        implement Other for Cursor {
            type Item = Bool;
            fn flag(&self) -> Bool { true }
        }";
    accepted(&format!("{definitions} fn read(mut c: Cursor) -> Int {{ c.first() }}"));
    accepted(&format!("{definitions} fn read(c: Cursor) -> Bool {{ c.flag() }}"));
    rejected(&format!("{definitions} fn wrong(mut c: Cursor) -> Bool {{ c.first() }}"));
    rejected(&format!("{definitions} fn wrong(c: Cursor) -> Int {{ c.flag() }}"));
    rejected(&format!("{definitions} fn ambiguous<T: Source + Other>(c: T) -> T.Item {{ c.flag() }}"));
}
#[test]
fn associated_result_bounds_use_the_sibling_declared_on_the_source_owner() {
    let declarations = "
        type Reading is protocol { type Element; };
        type Source is protocol {
            type Element;
            type Reader: Reading<Element = Self.Element>;
            fn open(self) -> Self.Reader;
            fn reader(self) -> Self.Reader { self.open() }
        };
        type Cell<T> is { value: T };
        type Cursor<T> is { value: T };
        implement<T> Reading for Cursor<T> { type Element = T; }
        type Unrelated is protocol { type Element; };
        implement<T> Unrelated for Cell<T> { type Element = Bool; }";
    let implementation = "
        implement<T> Source for Cell<T> {
            type Element = T;
            type Reader = Cursor<T>;
            fn open(self) -> Cursor<T> { Cursor { value: self.value } }
        }
        fn nested(input: Cell<Cell<Int>>) -> Cursor<Cell<Int>> { input.reader() }";
    accepted(&format!("{declarations} {implementation}"));
    rejected(&format!("{declarations} {}", implementation.replace("type Element = T;", "type Element = Bool;")));
}

#[test]
fn failed_body_does_not_publish_locals_or_owner_parameters() {
    let mut checker = checker();
    assert!(
        !check(
            &mut checker,
            "type Rule<T> is protocol {fn wrong(value:T)->Bool{let local_value=42; value}};"
        )
        .is_empty()
    );
    assert!(check(&mut checker, "fn identity<T>(value:T)->T{value}").is_empty());
    assert!(!check(&mut checker, "fn probe()->Int{local_value}").is_empty());
}

#[test]
fn ordinary_generic_literals_need_construction_evidence() {
    rejected("type Rule is protocol {}; fn invent<T:Rule>()->T{42}");
    rejected("type Rule is protocol {}; fn invent<T:Rule>()->T{-1}");
    accepted("type Rule is protocol {}; fn construct<T:Rule>(make:fn(Int)->T)->T{make(42)}");
    accepted("fn ordinary()->Int{42}");
    accepted(
        "type Construct is protocol {fn make(value:Int)->Self;} fn construct<T:Construct>()->T{T.make(42)}",
    );
}
#[test]
fn unresolved_method_calls_need_actual_declaration_evidence() {
    rejected(
        "type Read is protocol {fn read(&self)->Bool;} fn value<U>(value:U)->Bool{value.read()}",
    );
    rejected("fn value<U>(value:U)->Bool{value.not_a_declared_method()}");
    accepted(
        "type Read is protocol {fn read(&self)->Bool;} fn value<U:Read>(value:U)->Bool{value.read()}",
    );
    accepted(
        "type Read is protocol {fn read(&self)->Bool;} fn value<U:Read>(value:U)->Bool{let input=value; input.read()}",
    );
}
#[test]
fn owner_bounds_authorize_default_body_operations() {
    accepted(
        "type Read is protocol {fn read(&self)->Bool;} type Rule<T:Read> is protocol {fn value(value:T)->Bool{value.read()}};",
    );
    rejected(
        "type Read is protocol {fn read(&self)->Bool;} type Rule<T> is protocol {fn value(value:T)->Bool{value.read()}};",
    );
}

fn imported_errors(consumer: &str, providers: &[(&str, &str)]) -> List<Text> {
    use verum_modules::{
        ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
    };
    let mut checker = checker();
    let mut registry = ModuleRegistry::new();
    for (index, (owner, source)) in providers
        .iter()
        .chain(std::iter::once(&("fixture.main", consumer)))
        .enumerate()
    {
        let id = ModuleId::new(index as u32);
        let file = FileId::new(index as u32);
        let ast = FastParser::new()
            .parse_module_str(source, file)
            .expect("provider grammar");
        let path = ModulePath::from_str(owner);
        let mut info = ModuleInfo::new(id, path.clone(), ast.clone(), file, (*source).into());
        info.exports = extract_exports_from_module(&ast, id, &path).expect("source exports");
        registry.register(info);
    }
    checker.set_module_registry_direct(registry.clone());
    let ast = module(consumer);
    let mut errors = List::new();
    for item in &ast.items {
        if let verum_ast::ItemKind::Mount(import) = &item.kind {
            if let Err(error) = checker.process_import(import, "fixture.main", &registry) {
                errors.push(format!("{error:?}").into());
            }
        }
    }
    errors.extend(check(&mut checker, consumer));
    errors
}
#[test]
fn default_body_checks_actual_imported_field_permissions() {
    for public in [true, false] {
        let provider = format!(
            "public type Secret is {{ {} value: Int }};",
            if public { "public" } else { "private" }
        );
        let errors = imported_errors(
            "mount fixture.secret.{Secret}; type Rule is protocol {fn value(input: Secret)->Int{input.value}};",
            &[("fixture.secret", &provider)],
        );
        assert_eq!(errors.is_empty(), public, "{provider}\n{errors:?}");
    }
}
#[test]
fn default_self_uses_its_exact_same_named_parent() {
    let providers = [
        (
            "fixture.left",
            "public type Read is protocol {fn read(&self)->Bool;};",
        ),
        (
            "fixture.right",
            "public type Read is protocol {fn read(&self)->Int;};",
        ),
    ];
    for (owner, accepted) in [("left", true), ("right", false)] {
        let source = format!(
            "mount fixture.{owner}.{{Read}}; type Rule is protocol extends Read {{fn value(&self)->Bool{{self.read()}}}};"
        );
        let errors = imported_errors(&source, &providers);
        assert_eq!(errors.is_empty(), accepted, "{source}\n{errors:?}");
    }
}

#[test]
fn error_restores_outer_alias_and_function_contract() {
    let mut checker = checker();
    assert!(check(&mut checker, "type T is Bool; fn shared()->Bool{true}").is_empty());
    assert!(
        !check(
            &mut checker,
            "type Rule<T> is protocol {fn shared(value:T)->Bool{value}};"
        )
        .is_empty()
    );
    let errors = check(&mut checker, "fn after()->T{shared()}");
    assert!(errors.is_empty(), "{errors:?}");
}
#[test]
fn required_contexts_are_checked_in_default_bodies() {
    accepted(
        "context Service {fn read()->Bool;} type Rule is protocol {fn derived()->Bool using [Service]{Service.read()}};",
    );
    rejected(
        "context Service {fn read()->Bool;} type Rule is protocol {fn derived()->Bool{Service.read()}};",
    );
}

#[test]
fn ordinary_body_parameters_shadow_module_aliases_lexically() {
    rejected("type T is Bool; fn wrong<T>(value:T)->Bool{value}");
    accepted("type T is Bool; fn identity<T>(value:T)->T{value} fn outer()->T{true}");
}

#[test]
fn inferred_locals_can_retain_the_enclosing_receivers_associated_type() {
    let declarations = "
        type Slot<T> is Missing | Found(T);
        type Feed is protocol {
            type Element;
            fn pull(&mut self) -> Slot<Self.Element>;
            fn final_item(&mut self) -> Slot<Self.Element> {
                let mut saved = Slot.Missing;
                while let Slot.Found(x) = self.pull() { saved = Slot.Found(x); }
                saved
            }
        };
    ";
    let errors = check(&mut checker(), declarations);
    assert!(errors.is_empty(), "{errors:?}");

    let unconstrained = "type Slot<T> is Missing | Found(T); type Probe is protocol { fn f(&self) -> Int { let loose = Slot.Missing; 0 } };";
    let errors = check(&mut checker(), unconstrained);
    assert!(errors.iter().any(|error| error.contains("E404")), "{errors:?}");
}

#[test]
fn consuming_a_producer_cannot_return_an_item_borrowed_from_its_storage() {
    let declarations = "
        type Slot<T> is Missing | Found(T);
        type Feed is protocol {
            type Element;
            fn pull(&mut self) -> Slot<Self.Element>;
            fn final_item(mut self) -> Slot<Self.Element> {
                let mut saved = Slot.Missing;
                while let Slot.Found(x) = self.pull() { saved = Slot.Found(x); }
                saved
            }
        };
        type Pocket is { value: Int, has_value: Bool };
        implement Feed for Pocket {
            type Element = &Int;
            fn pull(&mut self) -> Slot<&Int> {
                if !self.has_value { return Slot.Missing; }
                self.has_value = false;
                Slot.Found(&self.value)
            }
        }
        fn read() -> Slot<&Int> {
            let item = Pocket { value: 29, has_value: true };
            item.final_item()
        }";
    let errors = check(&mut checker(), declarations);
    assert!(
        errors.iter().any(|error| error.contains("DanglingReference") && error.contains("\"self\"")),
        "{errors:?}"
    );
}

#[test]
fn a_consuming_default_can_return_an_element_owned_outside_its_producer() {
    let api = r#"
        type Packet<T> is Empty | Value(T);
        type Readings is protocol {
            type Sample;
            fn read(&mut self) -> Packet<Self.Sample>;
            fn finish(mut self) -> Packet<Self.Sample> {
                let mut saved: Packet<Self.Sample> = Packet.Empty;
                while let Packet.Value(item) = self.read() {
                    saved = Packet.Value(item);
                }
                saved
            }
        };
        type Meter is { value: &Int, remaining: Int };
        implement Readings for Meter {
            type Sample = &Int;
            fn read(&mut self) -> Packet<&Int> {
                if self.remaining == 0 { return Packet.Empty; }
                self.remaining -= 1;
                Packet.Value(self.value)
            }
        }
        fn finish_sample<R:Readings>(source:R)->Packet<R.Sample> {source.finish()}
    "#;
    accepted(&format!(
        "{api} fn retained(number:&Int)->Packet<&Int> {{
            finish_sample(Meter {{value:number,remaining:2}})
        }}"
    ));
    let errors = check(
        &mut checker(),
        &format!(
            "{api} fn expired()->Packet<&Int> {{
                let local=17;
                finish_sample(Meter {{value:&local,remaining:2}})
            }}"
        ),
    );
    assert!(
        errors.iter().any(|e| e.contains("DanglingReference") && e.contains("local")),
        "{errors:?}"
    );
}

#[test]
fn a_consuming_default_retains_only_the_external_backing_of_an_indexed_item() {
    let api = r#"
        type Packet<T> is Empty | Value(T);
        type Samples is protocol {
            type Item;
            fn take_one(&mut self) -> Packet<Self.Item>;
            fn final_item(mut self) -> Packet<Self.Item> {
                let mut selected: Packet<Self.Item> = Packet.Empty;
                while let Packet.Value(item) = self.take_one() { selected = Packet.Value(item); }
                selected
            }
        };
        fn finish<S:Samples>(source:S) -> Packet<S.Item> { source.final_item() }
    "#;
    let cursor = |storage: &str, item: &str| format!(r#"
        type Window is {{ data: {storage}, remaining: Int }};
        implement Samples for Window {{
            type Item = {item};
            fn take_one(&mut self) -> Packet<{item}> {{
                if self.remaining == 0 {{ return Packet.Empty; }}
                self.remaining -= 1;
                Packet.Value(&self.data[self.remaining])
            }}
        }}"#);

    let shared = cursor("&[Int]", "&Int");
    accepted(&format!("{api}{shared} fn read(data:&[Int])->Packet<&Int> {{
        finish(Window {{data:data, remaining:1}})
    }}"));
    for (model, caller) in [
        (shared, "fn expired()->Packet<&Int> { let local=[13, 17];
            finish(Window {data:&local[..], remaining:2}) }"),
        (cursor("[Int; 2]", "&Int"), "fn expired()->Packet<&Int> {
            finish(Window {data:[13,17], remaining:2}) }"),
        (cursor("&[&Int]", "&&Int"), "fn expired()->Packet<&&Int> {
            let local=13; let cells=[&local]; finish(Window {data:&cells[..], remaining:1}) }"),
    ] {
        let errors = check(&mut checker(), &format!("{api}{model}{caller}"));
        assert!(errors.iter().any(|e| e.contains("DanglingReference") || e.contains("E312")), "{errors:?}");
    }
}

#[test]
fn static_self_members_follow_applied_protocol_bounds() {
    accepted("type Seed is protocol { fn seed()->Int; fn value(self)->Int { Self.seed() } };");
    let parents = "type Origin<T> is protocol { fn initial(input:T)->T; };
        type Left<T> is protocol extends Origin<T> {}; type Right<T> is protocol extends Origin<T> {};";
    accepted(&format!("{parents} type Combined is protocol extends Left<Bool> + Right<Bool> {{
        fn value(self)->Bool {{ Self.initial(true) }} }};"));
    for wrong in ["fn value(self)->Bool { Self.initial(19) }", "fn value(self)->Int { Self.initial(true) }", "fn value(self)->Bool { Self.initial() }"] {
        rejected(&format!("{parents} type Combined is protocol extends Left<Bool> {{ {wrong} }};"));
    }
    rejected("type Unrelated is protocol { fn seed()->Int; }; type Rule is protocol { fn value(self)->Int { Self.seed() } };");
    rejected("type Rule is protocol { fn seed(&self)->Int; fn value(self)->Int { Self.seed() } };");
    rejected("type A is protocol { fn seed()->Int; }; type B is protocol { fn seed()->Int; };
        type Rule is protocol extends A + B { fn value(self)->Int { Self.seed() } };");
}

#[test]
fn static_self_calls_require_their_declared_context_and_async_scope() {
    let service = "context Clock { fn number()->Int; }";
    accepted(&format!("{service} type Fetch is protocol {{ fn obtain()->Int using [Clock];
        fn read(self)->Int using [Clock] {{ Self.obtain() }} }};"));
    rejected(&format!("{service} type Fetch is protocol {{ fn obtain()->Int using [Clock];
        fn read(self)->Int {{ Self.obtain() }} }};"));
    accepted("type Fetch is protocol { async fn obtain()->Int; async fn read(self)->Int { Self.obtain().await } };");
    rejected("type Fetch is protocol { async fn obtain()->Int; fn read(self)->Int { Self.obtain().await } };");
}

#[test]
fn associated_static_members_require_the_bound_on_that_projection() {
    let declarations = "type Origin is protocol { fn origin() -> Self; };";
    accepted(&format!("{declarations} type Family is protocol {{
        type Element;
        fn seed(self) -> Self.Element where Self.Element: Origin {{ Self.Element.origin() }}
    }};"));
    for body in [
        "fn seed(self) -> Self.Element { Self.Element.origin() }",
        "fn seed(self) -> Self.Element where Self.Second: Origin { Self.Element.origin() }",
        "fn seed(self) -> Self.Element where Self.Element: Origin { Self.Element.origin(true) }",
    ] {
        rejected(&format!("{declarations} type Family is protocol {{ type Element; type Second; {body} }};"));
    }
    rejected("type Source is protocol { fn consume(self) -> Self; };
        type Family is protocol { type Element;
            fn consume(self) -> Self.Element where Self.Element: Source { Self.Element.consume() }
        };");
    rejected("type Left is protocol { fn seed() -> Self; }; type Right is protocol { fn seed() -> Self; };
        type Family is protocol { type Element;
            fn make(self) -> Self.Element where Self.Element: Left + Right { Self.Element.seed() }
        };");
}

#[test]
fn a_bounded_identity_uses_the_callers_rigid_associated_member() {
    let declarations = r#"
        type Mark is protocol { fn mark(&self)->Int; };
        type Other is protocol { type Item; };
        type Bucket<T> is { stored:T };
        implement<T> Other for Bucket<T> { type Item=T; }
        fn identity<T:Mark>(value:T)->T {value}
    "#;
    for call in ["identity(value)", "identity<Self.Item>(value)"] {
        accepted(&format!("{declarations} type Stream is protocol {{ type Item;
            fn emit(self,value:Self.Item)->Self.Item where Self.Item:Mark {{{call}}}
        }};"));
        rejected(&format!("{declarations} type Stream is protocol {{ type Item;
            fn emit(self,value:Self.Item)->Self.Item {{{call}}}
        }};"));
        rejected(&format!("{declarations} type Stream is protocol {{ type Item; type Entry;
            fn emit(self,value:Self.Item)->Self.Item where Self.Entry:Mark {{{call}}}
        }};"));
    }
}

#[test]
fn structural_conditions_survive_free_function_registration_and_body_checking() {
    let api = r#"
        type Seed is protocol { fn seed() -> Self; };
        type Producer is protocol { type Item; };
        type Payload is { value: Int }; type Foreign is { value: Int };
        type First is {}; type Second is {};
        implement Seed for Payload { fn seed() -> Self { Payload { value: 17 } } }
        implement Producer for First { type Item = Payload; }
        implement Producer for Second { type Item = Foreign; }
        fn obtain<T: Producer>(_: T) -> T.Item where T.Item: Seed { T.Item.seed() }
    "#;
    accepted(&format!("{api} fn valid(v: First) -> Payload {{ obtain(v) }}"));
    rejected(&format!("{api} fn invalid(v: Second) -> Foreign {{ obtain(v) }}"));
}
