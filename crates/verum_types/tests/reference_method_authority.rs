//! A reference does not manufacture methods or override its referent's declaration.
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::VerumParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::TypeChecker;

fn errors(source: &str, providers: &[(&str, &str)]) -> List<Text> {
    errors_in("cog", source, providers)
}

fn errors_in(client: &str, source: &str, providers: &[(&str, &str)]) -> List<Text> {
    let mut registry = ModuleRegistry::new();
    for (owner, body) in providers.iter().chain(std::iter::once(&(client, source))) {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let ast = VerumParser::new().parse_module_str(body, file).expect("grammar");
        let path = ModulePath::from_str(owner);
        let exports = extract_exports_from_module(&ast, id, &path).expect("exports");
        let mut info = ModuleInfo::new(id, path, ast, file, (*body).into());
        info.exports = exports;
        registry.register(info);
    }
    let module = registry.get_by_path(client).unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.register_primitives();
    checker.set_module_registry_direct(registry.clone());
    checker.set_current_module_path(client);
    let mut errors: List<Text> = checker.prepare_module_declarations(&module.ast)
        .into_iter().map(|error| format!("{error:?}").into()).collect();
    for item in &module.ast.items {
        if let Err(error) = checker.check_item(item) { errors.push(format!("{error:?}").into()); }
    }
    errors.extend(checker.take_deferred_errors().into_iter().map(|error| Text::from(format!("{error:?}"))));
    errors.extend(checker.diagnostic_sources().iter().map(|error| Text::from(format!("{error:?}"))));
    errors
}

#[test]
fn a_missing_method_names_the_parameter_that_requires_its_declaration() {
    let bounds = r#"
        public type Shape is protocol { fn shape(&self) -> Int; };
        public type Duplicate is protocol { fn copy_value(&self) -> Self; };
    "#;
    let accepted = errors(r#"
        mount geometry.{Shape, Duplicate};
        fn dimensions<Input: Shape>(x: &Input) -> Int { x.shape() }
        fn duplicate<Key: Duplicate>(x: &Key) -> Key { x.copy_value() }
    "#, &[("geometry", bounds)]);
    assert!(accepted.is_empty(), "{accepted:?}");

    for (source, parameter, method) in [
        ("fn probe<Input>(x: &Input) -> Int { x.shape() }", "Input", "shape"),
        ("fn probe<Key, Other>(x: Key, spare: Other) -> Key { x.clone() }", "Key", "clone"),
        ("mount geometry.Duplicate; fn probe<Key, Other: Duplicate>(x: Key, spare: Other) -> Key { x.copy_value() }", "Key", "copy_value"),
        ("type Sample<Model> is { item: Model }; implement<Model> Sample<Model> { fn probe(&self) -> Int { self.item.shape() } }", "Model", "shape"),
    ] {
        let refused = errors(source, &[("geometry", bounds)]);
        assert!(refused.iter().any(|error| error.contains("MethodNotFound")
            && error.contains(&format!("ty: Text {{ inner: \"{parameter}\" }}"))
            && error.contains(&format!("method: Text {{ inner: \"{method}\" }}"))), "{refused:?}");
    }
}

#[test]
fn qualified_static_methods_keep_their_source_owner_and_requirements() {
    let providers = [
        ("lib.alpha", r#"
            public type Measure is protocol { fn read(&self) -> Int; };
            public type Builder is { value: Int };
            implement Builder {
                public fn new() -> Builder { Builder { value: 73 } }
                public fn measured<T: Measure>(value: &T) -> Int { value.read() }
                public fn get(&self) -> Int { self.value }
                fn hidden() -> Int { 10 }
            }
        "#),
        ("lib.beta", r#"
            public type Builder is { flag: Bool };
            implement Builder { public fn new() -> Builder { Builder { flag: true } }
                public fn get(&self) -> Bool { self.flag } public fn foreign() -> Int { 7 } }
        "#),
    ];
    let good = r#"
        fn number() -> Int { let builder = lib.alpha.Builder.new(); builder.get() }
        fn flag() -> Bool { lib.beta.Builder.new().get() }
        fn factory() -> fn() -> lib.alpha.Builder { lib.alpha.Builder.new }
        fn read<T: lib.alpha.Measure>(value: &T) -> Int { lib.alpha.Builder.measured<T>(value) }
    "#;
    let accepted = errors(good, &providers);
    assert!(accepted.is_empty(), "{accepted:?}");
    for source in [
        "fn bad() -> Bool { lib.alpha.Builder.new().get() }",
        "fn bad() -> Int { lib.alpha.Builder.foreign() }",
        "mount lib.beta.Builder; fn bad() -> Int { let n = Builder.foreign(); lib.alpha.Builder.foreign() }",
        "mount lib.beta.Builder; fn bad() -> Int { let n = Builder.foreign(); lib.unknown.Builder.foreign() }",
        "fn bad() -> Int { lib.alpha.Builder.hidden() }",
        "fn bad<T>(value: &T) -> Int { lib.alpha.Builder.measured<T>(value) }",
        "fn bad() -> Int { lib.alpha.Builder.measured<Int, Bool>(&4) }",
        "fn bad() -> Int { lib.unknown.Builder.new().get() }",
    ] {
        assert!(!errors(source, &providers).is_empty(), "{source}");
    }
}

#[test]
fn declared_inherent_metadata_names_keep_their_result_and_receiver() {
    for name in ["capabilities", "generation", "epoch", "stored_generation", "epoch_caps", "is_valid", "can_read", "can_write", "raw_ptr", "header_size", "allocation_generation", "to_checked", "to_unsafe", "as_ref", "is_null"] {
        for reference in ["&", "&checked ", "&unsafe "] {
            let source = format!("type Report is {{flag:Bool}}; type Item is {{value:Int}}; implement Item {{ public fn {name}(&self)->Report {{Report{{flag:true}}}} }} fn probe(value:{reference}Item)->Report {{value.{name}()}}");
            let found = errors(&source, &[]);
            assert!(found.is_empty(), "{source}: {found:?}");
        }
    }
}

#[test]
fn dynamic_and_bound_protocol_metadata_names_use_the_declared_result() {
    for parameter in ["value:&dyn Inspect", "value:&T"] {
        let generics = if parameter.contains("&T") { "<T:Inspect>" } else { "" };
        let source = format!("type Report is {{flag:Bool}}; type Inspect is protocol {{fn capabilities(&self)->Report;}}; fn probe{generics}({parameter})->Report {{value.capabilities()}}");
        let found = errors(&source, &[]);
        assert!(found.is_empty(), "{source}: {found:?}");
    }
}

#[test]
fn unknown_reference_metadata_names_are_not_invented() {
    for name in ["capabilities", "stored_generation", "epoch_caps", "raw_ptr", "header_size", "allocation_generation", "is_valid"] {
        let source = format!("fn probe(value:&Int) {{value.{name}();}}");
        let found = errors(&source, &[]);
        assert!(found.iter().any(|e| e.contains("MethodNotFound")), "{source}: {found:?}");
    }
}

#[test]
fn a_smart_pointer_homonym_does_not_acquire_reference_metadata_methods() {
    let found = errors("type Heap<T> is {value:T}; fn probe(value:Heap<Int>)->Int {value.capabilities()}", &[]);
    assert!(found.iter().any(|e| e.contains("MethodNotFound")), "{found:?}");
}

#[test]
fn a_metadata_spelling_does_not_bypass_method_arity() {
    let found = errors("type Item is {value:Int}; implement Item {public fn capabilities(&self, flag:Bool)->Int {self.value}} fn probe(value:&Item)->Int {value.capabilities()}", &[]);
    assert!(found.iter().any(|e| e.contains("WrongArgCount") && e.contains("expected: 1, actual: 0")), "{found:?}");
}

#[test]
fn a_metadata_spelling_does_not_turn_a_mutating_method_into_a_read() {
    let found = errors("type Item is {value:Int}; implement Item {public fn capabilities(&mut self)->Int {self.value=73;self.value}} fn probe(value:&Item)->Int {value.capabilities()}", &[]);
    assert!(found.iter().any(|e| e.contains("SharedReferenceWrite")), "{found:?}");
}

#[test]
fn renamed_method_owner_is_preserved_and_private_methods_stay_private() {
    let providers = [("provider", "public type Item is {public value:Int}; public type Report is {public flag:Bool}; implement Item {public fn capabilities(&self)->Report {Report{flag:true}} fn generation(&self)->Int {self.value}}")];
    let good = errors("mount provider.{Item as Selected,Report}; fn probe(value:&Selected)->Report {value.capabilities()}", &providers);
    assert!(good.is_empty(), "{good:?}");
    let private = errors("mount provider.Item as Selected; fn probe(value:&Selected)->Int {value.generation()}", &providers);
    assert!(private.iter().any(|e| e.contains("MethodNotFound") && e.contains("generation")), "{private:?}");
}

#[test]
fn a_foreign_metadata_method_does_not_satisfy_an_unrelated_receiver() {
    let providers = [("provider", "public type Item is {public value:Int}; implement Item {public fn capabilities(&self)->Int {self.value}}")];
    let found = errors("mount provider.Item as Other; type Item is {value:Int}; fn probe(value:&Item)->Int {value.capabilities()}", &providers);
    assert!(found.iter().any(|e| e.contains("MethodNotFound")), "{found:?}");
}

#[test]
fn structural_reference_conversions_cannot_upgrade_a_shared_outer_borrow() {
    for source in [
        "fn probe(value:&&mut Int)->&checked mut Int {value.to_checked_mut()}",
        "fn probe(value:&&checked mut Int)->&mut Int {value.to_managed_mut()}",
    ] {
        let found = errors(source, &[]);
        assert!(found.iter().any(|e| e.contains("SharedReferenceWrite") || e.contains("ImmutableToMutable")), "{source}: {found:?}");
    }
    let found = errors("fn probe(value:&mut Int)->&checked mut Int {value.to_checked_mut()}", &[]);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn raw_pointer_arithmetic_preserves_the_containing_records_loans() {
    let records = "type Entry<T> is { value:T };
        type Table<T> is { entries:*mut Entry<T>, held:&Int };";
    for receiver in ["&Table<T>", "&mut Table<T>"] {
        for shift in ["offset", "add", "byte_offset", "sub"] {
            let source = format!("{records}
                fn held<T>(table:{receiver}, index:Int)->&Int {{
                    let address = unsafe {{ table.entries.{shift}(index) }};
                    let _ = address;
                    table.held
                }}");
            let observed = errors(&source, &[]);
            assert!(observed.is_empty(), "{source}: {observed:?}");
        }
    }
    let user_method = "type Table is { held:&Int };
        implement Table { fn offset(&mut self, next:&Int) { self.held = next; } }
        fn changed(outer:&Int)->&Int {
            let mut table = Table { held:outer };
            let short = 4;
            table.offset(&short);
            table.held
        }";
    let observed = errors(user_method, &[]);
    assert!(observed.iter().any(|error| error.contains("short")), "{observed:?}");

    let raw_store = "type Entry is { held:&Int };
        fn changed(outer:&Int)->&Int {
            let short = 4;
            let mut row = Entry { held:outer };
            let ptr = unsafe { (&mut row) as *mut Entry };
            unsafe { (*ptr.offset(0)).held = &short; };
            row.held
        }";
    let observed = errors(raw_store, &[]);
    assert!(observed.iter().any(|error| error.contains("UnknownRecordOrigin")
        || error.contains("short")), "{observed:?}");
}

#[test]
fn declared_protocol_receiver_permissions_are_not_erased_by_a_metadata_spelling() {
    for (generics, parameter) in [("", "&dyn Inspect"), ("<T:Inspect>", "&T")] {
        let source = format!("type Inspect is protocol {{fn capabilities(&mut self)->Int;}}; fn probe{generics}(value:{parameter})->Int {{value.capabilities()}}");
        let found=errors(&source, &[]);
        assert!(found.iter().any(|e| e.contains("SharedReferenceWrite")), "{source}: {found:?}");
    }
}

#[test]
fn clone_creates_a_value_while_copying_into_storage_requires_a_declared_method() {
    let source = include_str!("../../../core/base/protocols.vr");
    let module = VerumParser::new().parse_module_str(source, FileId::new(0)).unwrap();
    let item = module.items.iter().find(|item| {
        matches!(&item.kind, verum_ast::ItemKind::Type(decl) if decl.name.as_str() == "Clone")
    }).unwrap();
    let declaration = &source[item.span.start as usize..item.span.end as usize];
    let check = |caller: &str| errors(&format!("{declaration}\n{caller}"), &[]);
    let positive = check(
        "fn duplicate<T:Clone>(source:&T)->T {source.clone()}
         type Sample is { x:Int }; implement Clone for Sample { fn clone(&self)->Self {Sample{x:self.x}} }
         fn copy_sample(value:&Sample)->Sample {duplicate(value)}",
    );
    assert!(positive.is_empty(), "{positive:?}");
    let negative = check(
        "fn overwrite<T:Clone>(target:&mut T, source:&T) {target.clone_from(source);}",
    );
    assert!(negative.iter().any(|e| e.contains("MethodNotFound") && e.contains("clone_from")), "{negative:?}");
}

#[test]
fn formatter_radix_helper_is_visible_only_inside_core() {
    let providers = [
        ("core.prelude", "public mount core.collections.list.List;"),
        ("core.collections.list", include_str!("../../../core/collections/list.vr")),
        ("core.base.maybe", include_str!("../../../core/base/maybe.vr")),
        ("core.base.result", include_str!("../../../core/base/result.vr")),
        ("core.base.ordering", include_str!("../../../core/base/ordering.vr")),
        ("core.base.protocols", include_str!("../../../core/base/protocols.vr")),
    ];
    let client = "mount core.base.protocols.TextFormatter; fn render(out: &mut TextFormatter) {";
    let public = errors(&format!("{client} let _ = out.write_int(31); }}"), &providers);
    assert!(public.is_empty(), "{public:?}");
    let radix = format!("{client} let _ = out.write_int_base(31, 16, false); }}");
    let internal = errors_in("core.format_client", &radix, &providers);
    assert!(internal.is_empty(), "{internal:?}");
    let restricted = errors(&radix, &providers);
    assert!(restricted.iter().any(|error| error.contains("MethodNotFound") && error.contains("write_int_base")), "{restricted:?}");
}

#[test]
fn the_selected_receiver_controls_borrow_exclusivity_for_every_method_name() {
    let declarations = "type Rack is {count:Int}; implement Rack {
        fn drain(&self)->Int {self.count}
        fn calibrate(&mut self) {self.count=self.count+1;}
    }";
    let shared = errors(&format!("{declarations} fn observed(mut rack:Rack)->Int {{
        let live=&rack; let n=rack.drain(); n+live.count }}"), &[]);
    assert!(shared.is_empty(), "{shared:?}");
    let conflicting = errors(&format!("{declarations} fn changed(mut rack:Rack)->Int {{
        let live=&rack; rack.calibrate(); live.count }}"), &[]);
    assert!(conflicting.iter().any(|error| error.contains("BorrowConflict")), "{conflicting:?}");
}

#[test]
fn concrete_inherited_calls_keep_the_unique_implementation_and_its_receiver_loan() {
    let api = r#"
        public type Project is protocol { fn read(&mut self) -> &Int; };
        public type Left is protocol extends Project {};
        public type Right is protocol extends Project {};
        public type Table<T> is { external: &Int, marker: T, stored: Int };
    "#;
    let client = "mount widgets.{Table, Project, Left, Right};
        fn result(mut table: Table<Int>) -> &Int { table.read() }";
    for (body, can_escape) in [("self.external", true), ("&self.stored", false)] {
        let provider = format!("{api}
            implement<T> Project for Table<T> {{ fn read(&mut self) -> &Int {{ {body} }} }}
            implement<T> Left for Table<T> {{}}
            implement<T> Right for Table<T> {{}}");
        let found = errors(client, &[("widgets", &provider)]);
        if can_escape {
            assert!(found.is_empty(), "{body}: {found:?}");
        } else {
            assert!(found.iter().any(|error| error.contains("DanglingReference")), "{body}: {found:?}");
        }
    }

    let providers = format!("{api}
        public type Other is protocol {{ fn read(&mut self) -> &Int; }};
        implement<T> Project for Table<T> {{ fn read(&mut self) -> &Int {{ self.external }} }}
        implement<T> Other for Table<T> {{ fn read(&mut self) -> &Int {{ &self.stored }} }}
        implement<T> Left for Table<T> {{}}
        implement<T> Right for Table<T> {{}}");
    let invalid = "mount widgets.{Table, Other};
        fn from_other(value: &mut dyn Other) -> &Int { value.read() }
        fn result(mut table: Table<Int>) -> &Int { from_other(&mut table) }";
    let found = errors(invalid, &[("widgets", &providers)]);
    assert!(found.iter().any(|error| error.contains("DanglingReference")), "{found:?}");
}

#[test]
fn a_conditional_method_uses_the_caller_bounds_before_deref() {
    let protocols = r#"
        public type Deref is protocol { type Target; fn deref(&self) -> &Self.Target; };
        public type Duplicate is protocol { fn duplicate(&self) -> Self; };
    "#;
    let carrier = r#"
        mount core.base.protocols.{Deref, Duplicate};
        public type Stored<T> is { public item: T };
        implement<T> Deref for Stored<T> {
            type Target = T;
            fn deref(&self) -> &T { &self.item }
        }
        implement<T: Duplicate> Duplicate for Stored<T> {
            fn duplicate(&self) -> Stored<T> { Stored { item: self.item.duplicate() } }
        }
    "#;
    let providers = [("core.base.protocols", protocols), ("store", carrier)];
    let imports = "mount store.Stored; mount core.base.protocols.Duplicate;";
    for (function, accepted) in [
        ("fn copy<T: Duplicate>(s: &Stored<T>) -> Stored<T> { s.duplicate() }", true),
        ("fn copy<T: Duplicate>(s: &Stored<T>) -> T { s.duplicate() }", false),
        ("fn copy<T>(s: &Stored<T>) -> Stored<T> { s.duplicate() }", false),
        ("type Item is { value: Int }; implement Item { public fn count(&self) -> Int { self.value } }\n\
          fn read(s: &Stored<Item>) -> Int { s.count() }", true),
    ] {
        let found = errors(&format!("{imports} {function}"), &providers);
        assert_eq!(found.is_empty(), accepted, "{function}: {found:?}");
    }
}
