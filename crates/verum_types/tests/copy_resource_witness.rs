//! A canonical Copy declaration is evidence about the storage it duplicates.
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::TypeChecker;

fn errors(source: &str) -> List<Text> {
    application(source, "")
}

fn application(source: &str, library: &str) -> List<Text> {
    let mut registry = ModuleRegistry::new();
    let protocols = "public type Clone is protocol { fn clone(&self) -> Self; }; public type Copy is protocol extends Clone {}; public type Drop is protocol { fn drop(&mut self); };";
    for (owner, text) in [
        ("core.base.protocols", protocols),
        ("library", library),
        ("application", source),
    ] {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let ast = FastParser::new().parse_module_str(text, file).unwrap();
        let path = ModulePath::from_str(owner);
        let exports = extract_exports_from_module(&ast, id, &path).unwrap();
        let mut info = ModuleInfo::new(id, path, ast, file, text.into());
        info.exports = exports;
        registry.register(info);
    }
    let application = registry.get_by_path("application").unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("application");
    checker.set_module_registry_direct(registry);
    let mut errors = checker.prepare_module_declarations(&application.ast);
    for item in &application.ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|e| format!("{:?} {}", e.to_diagnostic().code(), e).into())
        .collect()
}

const MOUNTS: &str = "mount core.base.protocols.{Copy, Clone, Drop};";
const CLONE: &str = "implement Clone for Word { fn clone(&self) -> Word { Word { n: self.n } } }";
const COPY: &str = "implement Copy for Word {}";
const DROP: &str = "implement Drop for Word { fn drop(&mut self) {} }";
const WRAPPER: &str = "type Wrapper<T> is { value:T }; implement<T:Clone> Clone for Wrapper<T> { fn clone(&self)->Wrapper<T> { Wrapper{value:self.value.clone()} } }";

fn accepts(source: &str) {
    let errors = errors(source);
    assert!(errors.is_empty(), "{source}\n{errors:#?}");
}

fn refuses(source: &str, at: &str) {
    let errors = errors(source);
    assert!(
        errors.iter().any(|e| e.contains("E405") && e.contains(at)),
        "{source}\n{errors:#?}"
    );
}

#[test]
fn ordinary_storage_and_shared_borrows_can_be_copied() {
    accepts(&format!(
        "{MOUNTS} type Word is {{ n:Int }}; {CLONE} {COPY}"
    ));
    accepts(&format!(
        "{MOUNTS} type Borrowed is {{ r:&Int }}; implement Clone for Borrowed {{fn clone(&self)->Borrowed{{Borrowed{{r:self.r}}}}}} implement Copy for Borrowed {{}}"
    ));
    accepts(&format!(
        "{MOUNTS} {WRAPPER} implement<T:Copy> Copy for Wrapper<T> {{}}"
    ));
}

#[test]
fn repeatable_captures_preserve_the_payload_of_a_copy_parameter() {
    let replay = "fn repeat<T:Copy>(value:T)->fn()->T { move || -> T { value } }";
    let borrowed = r#"
        type Borrowed is { ptr:&Int };
        implement Clone for Borrowed { fn clone(&self)->Borrowed { Borrowed { ptr:self.ptr } } }
        implement Copy for Borrowed {}
    "#;
    accepts(&format!(
        "{MOUNTS} {replay} {borrowed}
         fn retain(value:&Int)->fn()->Borrowed {{ repeat(Borrowed {{ ptr:value }}) }}"
    ));
    let escaping = format!(
        "{MOUNTS} {replay} {borrowed}
         fn escape()->fn()->Borrowed {{ let local=7; repeat(Borrowed {{ ptr:&local }}) }}"
    );
    assert!(errors(&escaping).iter().any(|e| e.contains("E312") && e.contains("local")));
}

#[test]
fn copying_a_capture_does_not_authorize_lending_its_storage() {
    let lending_clone = r#"
        type Tracked is { value:Int, ptr:&Int };
        implement Clone for Tracked {
            fn clone(&self)->Tracked { Tracked { value:self.value, ptr:&self.value } }
        }
        implement Copy for Tracked {}
        fn replay(value:Tracked)->fn()->Tracked { move || -> Tracked { value.clone() } }
    "#;
    let foreign = "type Copy is protocol {}; fn replay<T:Copy>(value:T)->fn()->T { move || -> T { value } }";
    for source in [
        format!("{MOUNTS} {lending_clone}"),
        format!("{MOUNTS} fn replay<T:Copy>(value:T)->fn()->T {{ move || -> T {{ value.clone() }} }}"),
        format!("{MOUNTS} fn replay<T:Copy>(value:T)->fn()->&T {{ move || -> &T {{ &value }} }}"),
        "fn replay(value:&mut Int)->fn()->&mut Int { move || -> &mut Int { value } }".into(),
        foreign.into(),
    ] {
        let errors = errors(&source);
        assert!(errors.iter().any(|e| e.contains("E312") && e.contains("value")), "{source}: {errors:#?}");
    }
}

#[test]
fn shared_names_do_not_confer_resource_authority() {
    accepts(&format!(
        "mount core.base.protocols.Clone; type Copy is protocol {{}}; type linear Word is {{n:Int}}; {CLONE} {COPY}"
    ));
    accepts(&format!(
        "mount core.base.protocols.{{Copy, Clone}}; type Drop is protocol {{fn retire(&self);}}; type Word is {{n:Int}}; {CLONE} implement Drop for Word {{fn retire(&self){{}}}} {COPY}"
    ));
}

#[test]
fn affine_and_linear_fields_refuse_canonical_copy_at_the_declaration() {
    for qualifier in ["affine", "linear"] {
        let word = format!("type {qualifier} Word is {{n:Int}}; {CLONE}");
        accepts(&format!("{MOUNTS} {word}"));
        refuses(&format!("{MOUNTS} {word} {COPY}"), "cannot implement Copy");
        refuses(
            &format!(
                "{MOUNTS} {word} type Outer is {{ field:Word }}; implement Clone for Outer {{fn clone(&self)->Outer{{Outer{{field:self.field.clone()}}}}}} implement Copy for Outer {{}}"
            ),
            "cannot implement Copy",
        );
    }
    refuses(
        &format!("{MOUNTS} {WRAPPER} implement<T:Clone> Copy for Wrapper<T> {{}}"),
        "cannot implement Copy",
    );
    refuses(
        &format!(
            "{MOUNTS} type Unique is {{ r:&mut Int }}; implement Clone for Unique {{fn clone(&self)->Unique{{panic(\"unique\");}}}} implement Copy for Unique {{}}"
        ),
        "cannot implement Copy",
    );
}

#[test]
fn a_cleanup_inside_the_value_excludes_trivial_duplication_in_either_order() {
    let word = format!("{MOUNTS} type Word is {{n:Int}}; {CLONE}");
    let outer = "type Outer is {field:Word}; implement Clone for Outer {fn clone(&self)->Outer{Outer{field:self.field.clone()}}} implement Copy for Outer {}";
    for declaration in [COPY, outer] {
        refuses(
            &format!("{word} {DROP} {declaration}"),
            "cannot implement Copy",
        );
        refuses(
            &format!("{word} {declaration} {DROP}"),
            "cannot implement Copy",
        );
    }
}

#[test]
fn a_cleanup_specialization_can_only_overlap_copy_on_eligible_arguments() {
    let normal = format!("{MOUNTS} public type Word is {{ n:Int }}; {CLONE} {COPY}");
    let dropped =
        "type DropToken is { n:Int }; implement Drop for DropToken { fn drop(&mut self) {} }";
    let wrapper = format!("{WRAPPER} implement<T:Copy> Copy for Wrapper<T> {{}}");
    let overlap = "implement Drop for Wrapper<Word> { fn drop(&mut self) {} }";
    let separate = "implement Drop for Wrapper<DropToken> { fn drop(&mut self) {} }";
    for (first, last) in [(&wrapper[..], overlap), (overlap, &wrapper[..])] {
        let source = format!("{normal} {first} {last}");
        let errors = errors(&source);
        assert!(
            errors
                .iter()
                .any(|e| e.contains("E405") && e.contains("Wrapper")),
            "{errors:#?}"
        );
    }
    accepts(&format!("{normal} {dropped} {wrapper} {separate}"));
}

#[test]
fn clients_require_the_storage_authority_of_the_imported_declaration() {
    let client = format!(
        "{MOUNTS} mount library.Word; fn needs<T:Copy>(x:T){{}} fn use_word(v:Word){{needs(v);}}"
    );
    let valid = format!("{MOUNTS} public type Word is {{n:Int}}; {CLONE} {COPY}");
    assert!(application(&client, &valid).is_empty());
    for library in [
        valid.replace("public type Word", "public type affine Word"),
        format!("{valid} {DROP}"),
    ] {
        let errors = application(&client, &library);
        assert!(
            errors
                .iter()
                .any(|e| e.contains("E405") && e.contains("cannot implement Copy")),
            "{errors:#?}"
        );
    }
}

#[test]
fn unrelated_positive_requirements_do_not_make_two_cleanup_domains_disjoint() {
    let library = format!(
        "{MOUNTS} public type Flag is protocol {{}}; public type Word is {{n:Int}}; {CLONE} {COPY} implement Flag for Word {{}} {} implement<T:Copy> Copy for Wrapper<T> {{}} implement<T:Flag> Drop for Wrapper<T> {{fn drop(&mut self){{}}}}",
        WRAPPER.replacen("type Wrapper", "public type Wrapper", 1)
    );
    let client = format!(
        "{MOUNTS} mount library.{{Word,Wrapper}}; fn needs<T:Copy>(x:T){{}} fn probe(v:Wrapper<Word>){{needs(v);}}"
    );
    let errors = application(&client, &library);
    assert!(
        errors
            .iter()
            .any(|e| e.contains("E405") && e.contains("cannot implement Copy")),
        "{errors:#?}"
    );
}

#[test]
fn imported_sum_ownership_follows_its_payloads() {
    let library = r#"
        public type affine Handle<T> is { number:Int };
        public type Tree is Empty | Next(child:Handle<Tree>);
        public type Tag is NoTag | Number(value:Int);
        public type Borrowed is Absent | Ref(child:&Handle<Tree>);
    "#;
    for (name, owns_handle) in [("Tree", true), ("Tag", false), ("Borrowed", false)] {
        let client = format!(
            "mount library.{name};
             fn take(item: {name}) -> Int {{ 1 }}
             fn reuse(item: {name}) -> Int {{ take(item); take(item) }}"
        );
        let diagnostics = application(&client, library);
        if owns_handle {
            assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
            assert!(diagnostics[0].contains("E310") && diagnostics[0].contains("item"), "{diagnostics:?}");
        } else {
            assert!(diagnostics.is_empty(), "{name}: {diagnostics:?}");
        }
    }
    let duplicate = "mount library.Tree; fn pair(item: Tree) -> (Tree, Tree) { (item, item) }";
    let diagnostics = application(duplicate, library);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(diagnostics[0].contains("E310") && diagnostics[0].contains("item"), "{diagnostics:?}");
}

#[test]
fn applying_a_function_path_requires_a_repeatable_argument() {
    let pointwise = r#"
        type Path<A>(a: A, b: A) is @builtin_path;
        fn pointwise<A: Copy, B>(
            f: fn(A) -> B, g: fn(A) -> B, p: Path<fn(A) -> B>(f, g), value: A,
        ) -> Path<B>(f(value), g(value)) {
            @builtin_ap(move |h: fn(A) -> B| h(value), p)
        }
    "#;
    accepts(&format!("{MOUNTS} {pointwise}"));
    for source in [
        pointwise.replace("A: Copy", "A"),
        format!("type Copy is protocol {{}}; {pointwise}"),
        "fn bad(value: &mut Int) -> &mut Int {
            @builtin_ap(move |h: fn(&mut Int) -> &mut Int| h(value), @builtin_refl(move |x: &mut Int| x))
        }".into(),
        format!("{MOUNTS} fn bad<A: Copy>(value: A) -> &A {{
            @builtin_ap(move |h: fn(&A) -> &A| h(&value), @builtin_refl(move |x: &A| x))
        }}"),
    ] {
        let found = errors(&source);
        assert!(
            found.iter().any(|e| e.contains("E312") && e.contains("value")),
            "{source}: {found:?}"
        );
    }
}
