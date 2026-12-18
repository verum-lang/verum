//! The selected declaration determines whether the operand is retained.
use verum_ast::{FileId, Span};
use verum_common::List;
use verum_fast_parser::FastParser;
use verum_modules::{
    ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
};
use verum_types::{Type, TypeChecker, TypeError};

const ENVELOPE: &str = "type Envelope is Wrap(&mut Int) | Empty;";
const LOCAL: &str = "let mut n=1; let a=&mut n;";
const CELL: &str = "type Cell is { value:Int };";

fn inspect(source: &str, check: impl FnOnce(&TypeChecker, &[&TypeError])) {
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("sample");
    let mut registry = ModuleRegistry::new();
    let public = format!("public {ENVELOPE}");
    for (id, owner, text) in [(0, "core.carriers", public.as_str()), (1, "sample", source)] {
        let file = FileId::new(id);
        let ast = FastParser::new()
            .parse_module_str(text, file)
            .expect("valid source");
        let path = ModulePath::from_str(owner);
        let id = ModuleId::new(id);
        let exports = extract_exports_from_module(&ast, id, &path).unwrap();
        let mut module = ModuleInfo::new(id, path, ast, file, text.into());
        module.exports = exports;
        registry.register(module);
    }
    let module = registry.get_by_path("sample").unwrap();
    checker.set_module_registry_direct(registry);
    let mut body = List::new();
    let mut errors = checker.with_prepared_module(&module.ast, |checker| {
        body = checker.check_prepared_module_bodies(&module.ast);
    });
    errors.extend(body);
    errors.extend(checker.take_deferred_errors());
    let errors: List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
    check(&checker, errors.as_slice());
}

fn accepted(source: &str) {
    inspect(source, |_, errors| {
        assert!(errors.is_empty(), "{source}: {errors:?}")
    });
}

fn moved(source: &str, holder: &str, first: &str, second: &str) {
    inspect(source, |_, errors| {
        let [
            TypeError::MovedValueUsed {
                name,
                moved_at,
                used_at,
            },
        ] = errors
        else {
            panic!("{source}: {errors:?}")
        };
        assert_eq!(name.as_str(), holder);
        let begin = source.find(first).unwrap() + first.rfind(holder).unwrap();
        let end = source.rfind(second).unwrap() + second.rfind(holder).unwrap();
        assert_eq!(
            *moved_at,
            Span::new(begin as u32, (begin + holder.len()) as u32, FileId::new(1)),
            "{source}"
        );
        assert_eq!(
            *used_at,
            Span::new(end as u32, (end + holder.len()) as u32, FileId::new(1)),
            "{source}"
        );
    });
}

#[test]
fn the_body_keeps_the_declared_receiver_tier_and_mutability() {
    for (tier, expected, mutable) in [
        ("&", "&", false),
        ("&mut", "&", true),
        ("&checked", "&checked", false),
        ("&checked mut", "&checked", true),
        ("&unsafe", "&unsafe", false),
        ("&unsafe mut", "&unsafe", true),
    ] {
        let source =
            format!("{CELL} implement Cell {{ fn probe({tier} self) {{ let current=self; }} }}");
        inspect(&source, |checker, errors| {
            assert!(errors.is_empty(), "{source}: {errors:?}");
            let start = source.rfind("self").unwrap() as u32;
            let ty = checker
                .type_registry
                .lookup_expr(Span::new(start, start + 4, FileId::new(1)))
                .expect("body receiver");
            let (kind, permission) = match ty {
                Type::Reference { mutable, .. } => ("&", *mutable),
                Type::CheckedReference { mutable, .. } => ("&checked", *mutable),
                Type::UnsafeReference { mutable, .. } => ("&unsafe", *mutable),
                _ => panic!("{source}: {ty:?}"),
            };
            assert_eq!((kind, permission), (expected, mutable), "{source}");
        });
    }
}

#[test]
fn a_receiver_can_be_reborrowed_repeatedly_then_stored_once() {
    for tier in ["&mut", "&checked mut"] {
        let head = format!(
            "{CELL} type Holder is {{ pair:{tier} Cell }};
            fn touch(x:{tier} Cell) {{x.value=1;}}
            implement Cell {{ fn probe({tier} self) {{
                touch(self); touch(self); let h=Holder {{ pair:self }};"
        );
        accepted(&format!("{head} }} }}"));
        moved(
            &format!("{head} let g=Holder {{ pair:self }}; }} }}"),
            "self",
            "pair:self",
            "pair:self",
        );
        moved(
            &format!("{head} touch(self); }} }}"),
            "self",
            "pair:self",
            "touch(self)",
        );
        let head = format!(
            "{CELL} type Message is Take({tier} Cell) | Absent;
            implement Cell {{ fn probe({tier} self) {{ let item=Take(self);"
        );
        accepted(&format!("{head} }} }}"));
        moved(
            &format!("{head} let next=Take(self); }} }}"),
            "self",
            "Take(self)",
            "Take(self)",
        );
    }
}

#[test]
fn a_selected_constructor_takes_a_local_or_parameter_once() {
    for (decl, call) in [
        (ENVELOPE, "Wrap"),
        (ENVELOPE, "Envelope.Wrap"),
        ("type Envelope<T> is Wrap(T) | Empty;", "Wrap"),
        ("type Envelope<T> is Wrap(T) | Empty;", "Envelope.Wrap"),
        ("mount core.carriers.Envelope;", "Envelope.Wrap"),
    ] {
        for (param, init) in [("", LOCAL), ("a:&mut Int", "")] {
            let head = format!("{decl} fn probe({param}) {{ {init} let item={call}(a);");
            accepted(&format!("{head} }}"));
            moved(&format!("{head} *a; }}"), "a", "Wrap(a)", "*a");
        }
    }
    let source = format!(
        "{ENVELOPE} fn probe() {{ {LOCAL} let item=Wrap(a);
        match item {{ Wrap(r) => {{ *r; }}, Empty => {{}}, }}; }}"
    );
    accepted(&source);
    accepted(&source.replace("&mut", "&checked mut"));
    accepted(
        &source
            .replace("&mut", "&")
            .replace("match item", "*a; match item"),
    );
}

#[test]
fn the_operand_position_and_the_selected_callable_both_matter() {
    let head = "type Message is Pair(&mut Int, &mut Int) | Absent;";
    let head = format!("{head} fn probe(a:&mut Int,b:&mut Int) {{");
    accepted(&format!("{head} let item=Pair(a,b); }}"));
    moved(
        &format!("{head} let item=Pair(a,a); }}"),
        "a",
        "Pair(a",
        "a)",
    );
    moved(
        &format!("{head} let item=Pair(b,a); *a; }}"),
        "a",
        "b,a",
        "*a",
    );
    accepted(&format!(
        "{ENVELOPE} fn touch(x:&mut Int) {{ *x=2; }}
        fn probe() {{ {LOCAL} let Wrap=touch; Wrap(a); Wrap(a); *a; }}"
    ));
}

#[test]
fn the_transferred_loan_still_conflicts_and_cannot_escape() {
    let head = format!("{ENVELOPE} fn probe() {{ {LOCAL} let item=Wrap(a);");
    let source = format!("{head} let alias=&mut n; }}");
    inspect(&source, |_, errors| {
        let [
            TypeError::BorrowConflict {
                var,
                existing_borrow_span,
                existing_is_mut: true,
                new_borrow_span,
                new_is_mut: true,
            },
        ] = errors
        else {
            panic!("{source}: {errors:?}")
        };
        assert_eq!(var.as_str(), "n");
        assert_eq!(
            existing_borrow_span.start as usize,
            source.find("&mut n").unwrap()
        );
        assert!(new_borrow_span.start as usize >= source.rfind("&mut n").unwrap());
    });
    let source = format!("{ENVELOPE} fn probe()->Envelope {{ {LOCAL} let item=Wrap(a); item }}");
    inspect(&source, |_, errors| {
        let [TypeError::DanglingReference { var, ref_span, .. }] = errors else {
            panic!("{source}: {errors:?}")
        };
        assert_eq!(var.as_str(), "n");
        assert_eq!(ref_span.start as usize, source.rfind("item").unwrap());
    });
}

#[test]
fn a_live_reborrow_excludes_a_transfer_on_either_constructor_path() {
    for call in ["Wrap", "Envelope.Wrap"] {
        let source =
            format!("{ENVELOPE} fn probe(a:&mut Int) {{ let b=&mut *a; let item={call}(a); *b; }}");
        inspect(&source, |_, errors| {
            let [
                TypeError::MoveWhileBorrowed {
                    var,
                    move_span,
                    borrow_span,
                },
            ] = errors
            else {
                panic!("{source}: {errors:?}");
            };
            assert_eq!(var.as_str(), "a");
            let start = source.find("&mut *a").unwrap();
            let at = source.find("Wrap(a)").unwrap() + "Wrap(".len();
            assert_eq!(
                (borrow_span.start as usize, borrow_span.end as usize),
                (start, start + 7)
            );
            assert_eq!(
                (move_span.start as usize, move_span.end as usize),
                (at, at + 1)
            );
        });
    }
}

fn conflict(source: &str, address: &str, second: &str, write: bool) {
    inspect(source, |_, errors| {
        let begin = source.find(address).expect("stored address") as u32;
        let later = source.rfind(second).expect("second access") as u32;
        let first = Span::new(begin, begin + address.len() as u32, FileId::new(1));
        assert!(errors.iter().any(|error| matches!(error,
            TypeError::BorrowConflict {
                existing_borrow_span, existing_is_mut:true, new_borrow_span, new_is_mut, ..
            } if *existing_borrow_span == first && *new_is_mut == write
                && new_borrow_span.start >= later && new_borrow_span.end <= later+second.len() as u32
        )), "{source}: {errors:?}");
    });
}

#[test]
fn direct_exclusive_addresses_keep_their_mode_and_acquisition_site() {
    for (decl, call) in [
        (ENVELOPE, "Wrap"),
        (ENVELOPE, "Envelope.Wrap"),
        ("type Envelope<T> is Wrap(T) | Empty;", "Wrap"),
        ("mount core.carriers.Envelope;", "Envelope.Wrap"),
    ] {
        let head = format!("{decl} fn probe() {{let mut n=1; let item={call}(&mut n);");
        accepted(&format!("{head} }}"));
        for (access, write) in [("&n", false), ("&mut n", true)] {
            conflict(
                &format!("{head} let other={access}; }}"),
                "&mut n",
                access,
                write,
            );
        }
    }
    for tier in ["&mut", "&checked mut"] {
        let head = format!(
            "type Envelope is Wrap({tier} Int) | Empty;
            fn probe() {{ let mut n=1; let item=Wrap(({tier} n));"
        );
        let consume = "match item { Wrap(slot) => { *slot=2; }, Empty => {}, };";
        accepted(&format!("{head} {consume} }}"));
        conflict(
            &format!("{head} let other=&n; {consume} *other; }}"),
            &format!("{tier} n"),
            "&n",
            false,
        );
        conflict(
            &format!("{head} let other=&mut n; {consume} }}"),
            &format!("{tier} n"),
            "&mut n",
            true,
        );
    }
}

#[test]
fn a_projection_excludes_its_parent_during_the_next_operand_and_after_construction() {
    let head = format!(
        "{ENVELOPE} type Pair is {{left:Int, right:Int}};
        fn probe() {{let mut p=Pair{{left:1,right:2}}; let item=Wrap(&mut p.left);"
    );
    accepted(&format!("{head} let sibling=&mut p.right; *sibling=2; }}"));
    for access in ["&p", "&p.left", "&mut p", "&mut p.left"] {
        conflict(
            &format!("{head} let alias={access}; }}"),
            "&mut p.left",
            access,
            access.starts_with("&mut"),
        );
    }
    let head = "type Pair is Both(&mut Int,Int) | Empty;
        fn replace(x:&mut Int)->Int { *x=2; 3 }
        fn probe() { let mut n=1; let mut m=2; let item=Both(&mut n,";
    accepted(&format!("{head} replace(&mut m)); }}"));
    conflict(
        &format!("{head} replace(&mut n)); }}"),
        "&mut n",
        "&mut n",
        true,
    );
}

#[test]
fn assignment_and_immediate_matching_retain_the_original_loan() {
    let head = format!("{ENVELOPE} fn probe() {{ let mut n=1;");
    let store = "let mut item:Envelope=Empty; item=Wrap(&mut n);";
    let consume = "match item { Wrap(slot) => { *slot=2; }, Empty => {}, };";
    accepted(&format!("{head} {store} {consume} }}"));
    conflict(
        &format!("{head} {store} let alias=&n; {consume} }}"),
        "&mut n",
        "&n",
        false,
    );
    let arm = format!("{head} match Wrap(&mut n) {{ Wrap(slot) => {{");
    let tail = "*slot=3; }, Empty=>{}, }; let after=&n; *after; }";
    accepted(&format!("{arm} {tail}"));
    conflict(
        &format!("{arm} let alias=&n; *slot=3; }}, Empty=>{{}}, }}; }}"),
        "&mut n",
        "&n",
        false,
    );
}

#[test]
fn a_scalar_result_releases_argument_temporaries_but_a_stored_owner_keeps_them() {
    let pre = format!(
        "{ENVELOPE} fn consume(x:Envelope)->Int {{1}}
        fn touch(x:&mut Int) {{ *x=3; }} fn probe() {{ let mut n=1;"
    );
    for use_site in [
        "consume(Wrap(&mut n));",
        "let x=consume(Envelope.Wrap(&mut n));",
        "let Wrap=touch; Wrap(&mut n); Wrap(&mut n);",
        "{ let item=Wrap(&mut n); };",
    ] {
        accepted(&format!("{pre} {use_site} let after=&n; *after; }}"));
    }
    accepted(
        "type Envelope is Wrap(&Int) | Empty;
        fn probe(){ let mut n=1; let item=Wrap(&n); let other=&n; *other; }",
    );
    let source =
        format!("{ENVELOPE} fn probe()->Envelope {{ let mut n=1; let item=Wrap(&mut n); item }}");
    inspect(&source, |_, errors| {
        let [TypeError::DanglingReference { var, ref_span, .. }] = errors else {
            panic!("{source}: {errors:?}")
        };
        assert_eq!(var.as_str(), "n");
        assert_eq!(ref_span.start as usize, source.rfind("item").unwrap());
    });
}
