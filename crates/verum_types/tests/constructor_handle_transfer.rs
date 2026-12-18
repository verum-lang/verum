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

#[test]
fn reference_aliases_are_consumed_only_at_storage_boundaries() {
    for tier in ["&mut", "&checked mut"] {
        for alias in ["Slot", "Link<Int>"] {
            let setup = format!(
                "type Slot is {tier} Int; type Link<T> is {tier} T;
                type Envelope is Wrap({alias}) | Empty;
                fn take(x:{alias}) {{}} fn both(x:{alias}, y:{alias}) {{}}
                fn probe(a:{tier} Int) {{"
            );
            accepted(&format!("{setup} take(a); take(a); *a=4; }}"));
            for path in ["Wrap", "Envelope.Wrap"] {
                let head = format!("{setup} take(a); let item={path}(a);");
                accepted(&format!("{head} }}"));
                moved(&format!("{head} *a; }}"), "a", &format!("{path}(a)"), "*a");
            }
            let source = format!("{setup} both(a,a); }}");
            inspect(&source, |_, errors| {
                let [
                    TypeError::BorrowConflict {
                        var,
                        existing_borrow_span,
                        existing_is_mut: true,
                        new_borrow_span,
                        new_is_mut: true,
                        ..
                    },
                ] = errors
                else {
                    panic!("{source}: {errors:?}")
                };
                assert_eq!(var.as_str(), "a");
                let at = source.rfind("a,a").unwrap() as u32;
                assert_eq!(*existing_borrow_span, Span::new(at, at + 1, FileId::new(1)));
                assert_eq!(*new_borrow_span, Span::new(at + 2, at + 3, FileId::new(1)));
            });
        }
    }
}

#[test]
fn immutable_constructor_aliases_keep_the_owner_and_consume_the_named_handle_once() {
    for (decl, binding) in [
        (ENVELOPE, "let create=Wrap;"),
        (ENVELOPE, "let create=Envelope.Wrap;"),
        (ENVELOPE, "let first=(Envelope.Wrap); let create=(first);"),
        (ENVELOPE, "let create:fn(&mut Int)->Envelope=Wrap;"),
        (ENVELOPE, "let create:fn(&mut Int)->Envelope=Envelope.Wrap;"),
        (
            ENVELOPE,
            "let first=Envelope.Wrap; let create:fn(&mut Int)->Envelope=first;",
        ),
        (
            "mount core.carriers.Envelope;",
            "let first=Envelope.Wrap; let create=first;",
        ),
        (
            "type Envelope<T> is Wrap(T) | Empty;",
            "let create=Envelope.Wrap;",
        ),
        (
            "type Envelope<T> is Wrap(T) | Empty;",
            "let create:fn(&mut Int)->Envelope<&mut Int> = Envelope.Wrap;",
        ),
    ] {
        for (param, init) in [("", LOCAL), ("a:&mut Int", "")] {
            let head = format!("{decl} fn probe({param}) {{ {init} {binding} let item=create(a);");
            accepted(&format!("{head} }}"));
            moved(&format!("{head} *a; }}"), "a", "create(a)", "*a");
            moved(
                &format!("{head} let other=create(a); }}"),
                "a",
                "create(a)",
                "create(a)",
            );
        }
    }
}

#[test]
fn constructor_aliases_preserve_each_instantiated_operand_mode() {
    let head = "type Message<T> is Put(Int,T) | Absent;
        fn probe(a:&mut Int) { let first=Message.Put; let create=first;
        let simple=create(0,1); let item=create(1,a);";
    accepted(&format!("{head} }}"));
    moved(&format!("{head} *a; }}"), "a", "create(1,a)", "*a");
    let head = "type Message is Put(&checked mut Int, &checked mut Int) | Absent;
        fn probe(a:&checked mut Int, b:&checked mut Int) { let create=Put;";
    accepted(&format!("{head} let item=create(a,b); }}"));
    moved(
        &format!("{head} let item=create(a,a); }}"),
        "a",
        "create(a",
        "a)",
    );
    accepted("type Envelope is Wrap(&Int) | Empty;
        fn probe(a:&Int) { let create=Envelope.Wrap; let first=create(a); let second=create(a); *a; }");
}

#[test]
fn both_named_and_direct_addresses_are_retained_by_the_aliased_constructor() {
    for (init, operand) in [(LOCAL, "a"), ("let mut n=1;", "&mut n")] {
        let setup = format!(
            "{init} let first=Envelope.Wrap; let create=first; let item=create({operand});"
        );
        let head = format!("{ENVELOPE} fn probe() {{ {setup}");
        accepted(&format!(
            "{head} match item {{ Wrap(r)=>{{*r=3;}}, Empty=>{{}}, }}; }}"
        ));
        for (other, write) in [("&n", false), ("&mut n", true)] {
            conflict(
                &format!("{head} let other={other}; }}"),
                "&mut n",
                other,
                write,
            );
        }
        let source = format!("{ENVELOPE} fn probe()->Envelope {{ {setup} item }}");
        inspect(&source, |_, errors| {
            let [TypeError::DanglingReference { var, ref_span, .. }] = errors else {
                panic!("{source}: {errors:?}")
            };
            assert_eq!(var.as_str(), "n");
            let start = source.rfind("item").unwrap() as u32;
            assert_eq!(*ref_span, Span::new(start, start + 4, FileId::new(1)));
        });
    }
}

#[test]
fn the_same_callable_shape_and_leaf_cannot_grant_constructor_authority() {
    let setup = format!("{ENVELOPE} fn touch(x:&mut Int)->Envelope {{Empty}}");
    for (params, init) in [
        ("", "let Wrap=touch; let create=Wrap;"),
        ("", "let Wrap=touch; let create:fn(&mut Int)->Envelope=Wrap;"),
        ("", "let mut create=Wrap; create=touch;"),
        (", f:fn(&mut Int)->Envelope", "let create=f;"),
        (
            ", flag:Bool",
            "let create:fn(&mut Int)->Envelope=if flag {Wrap} else {touch};",
        ),
        (", actions:Actions", "let create=actions.Wrap;"),
        (
            ", actions:Actions",
            "let create:fn(&mut Int)->Envelope=actions.Wrap;",
        ),
    ] {
        accepted(&format!(
            "{setup} type Actions is {{Wrap:fn(&mut Int)->Envelope}};
            fn probe(a:&mut Int{params}) {{ {init} create(a); create(a); *a; }}"
        ));
    }
    let head = format!(
        "{setup} fn probe(a:&mut Int) {{ let create=Envelope.Wrap;
        {{ let create=touch; create(a); create(a); *a; }}; let item=create(a);"
    );
    accepted(&format!("{head} }}"));
    moved(&format!("{head} *a; }}"), "a", "item=create(a)", "*a");
}

#[test]
fn a_scalar_destination_checks_the_borrow_before_any_use() {
    for body in [
        "let n:UInt32=x;",
        "let mut n:UInt32=0; n=x;",
        "let item=Slot{value:x};",
        "let item=Choice.Value(x);",
        "let mut n:Int=31; read(&mut n);",
    ] {
        let source = format!(
            "type Slot is {{ value:UInt32 }};
             type Choice is Value(UInt32) | Empty;
             fn read(n:UInt32) {{}}
             fn probe(x:&mut Int) {{ {body} }}"
        );
        inspect(&source, |_, errors| {
            let span = match errors {
                [TypeError::Mismatch { span, .. }] => span,
                [TypeError::OtherWithCodeSpanned { code, span, .. }]
                    if body.contains("Slot") && code.as_str() == "E400" =>
                {
                    span
                }
                _ => panic!("{source}: {errors:?}"),
            };
            let expected = if body.contains("&mut n") {
                "&mut n"
            } else {
                "x"
            };
            assert_eq!(
                &source[span.start as usize..span.end as usize],
                expected,
                "{source}"
            );
        });
    }
}

#[test]
fn value_parameters_copy_pointees_without_consuming_the_reference() {
    for reference in ["&mut Int", "&checked mut Int", "Cursor<Int>"] {
        let head = format!(
            "type Cursor<T> is &mut T; type Number is Int;
            fn read(value:Number) {{}} fn both(a:Int,b:Int) {{}}
            fn probe(x:{reference}) {{"
        );
        accepted(&format!("{head} read(x); read((x)); both(x,x); *x=3; }}"));
    }
    accepted(
        "type Cell is { number:Int }; fn read(value:Cell) {}
        fn probe(x:&mut Cell){ read(x); read(x); x.number=5; }",
    );
    accepted(
        "fn read(value:Int) {} fn probe(x:&mut Int, flag:Bool) {
        while flag {read(x);} *x=3; }",
    );
    accepted(
        "fn read(value:Int) {} fn probe(x:&mut Int) {
        let shared=&*x; read(x); *shared; }",
    );
}

#[test]
fn a_lossless_word_read_keeps_the_exclusive_handle_live() {
    for input in ["Int32", "UInt32"] {
        for tier in ["&mut", "&checked mut"] {
            accepted(&format!(
                "type Output is Value(Int) | Empty;
                 fn read(n:Int) {{}}
                 fn probe(x:{tier} {input}) {{
                   read((x)); let first=Output.Value(x); read(x); *x=42;
                 }}"
            ));
        }
    }
    conflict(
        "fn read(n:Int) {} fn probe(x:&mut UInt32) {
           let live=&mut *x; read(x); *live=1; }",
        "&mut *x",
        "read(x)",
        false,
    );
    moved(
        "fn read(n:Int) {} fn probe(x:&mut UInt32) { let held=x; read(x); }",
        "x",
        "held=x",
        "read(x)",
    );
}

#[test]
fn incompatible_borrowed_words_fail_at_the_first_operand() {
    for (source, target) in [
        ("Int", "UInt32"),
        ("UInt64", "Int"),
        ("Bool", "Int"),
        ("Int128", "Int"),
        ("UInt128", "Int"),
        ("Int", "Int128"),
        ("UInt32", "UInt128"),
    ] {
        for tier in ["&", "&mut"] {
            let input =
                format!("fn read(n:{target}) {{}} fn probe(x:{tier} {source}) {{ read(x); }}");
            inspect(&input, |_, errors| {
                let [TypeError::Mismatch { span, .. }] = errors else {
                    panic!("{input}: {errors:?}")
                };
                let at = input.rfind("x)").unwrap() as u32;
                assert_eq!(*span, Span::new(at, at + 1, FileId::new(1)), "{input}");
            });
        }
    }
}

#[test]
fn a_contextual_literal_does_not_narrow_a_borrowed_integer() {
    let head = "fn read(n:UInt32) {}";
    accepted(&format!(
        "{head} fn probe() {{ read(0); read(4294967295); }}"
    ));
    let overflow = format!("{head} fn probe() {{ read(4294967296); }}");
    inspect(&overflow, |_, errors| {
        let [TypeError::OtherWithCodeSpanned { code, span, .. }] = errors else {
            panic!("{overflow}: {errors:?}")
        };
        assert_eq!(code.as_str(), "E410");
        assert_eq!(
            &overflow[span.start as usize..span.end as usize],
            "4294967296"
        );
    });
    let local = format!("{head} fn probe() {{ let mut n:Int=31; let x=&mut n; read(x); }}");
    inspect(&local, |_, errors| {
        let [TypeError::Mismatch { span, .. }] = errors else {
            panic!("{local}: {errors:?}")
        };
        assert_eq!(&local[span.start as usize..span.end as usize], "x");
    });
}

#[test]
fn a_matched_mutable_payload_can_supply_multiple_scalar_constructors() {
    let head = "type Input is Pair(Int,Int) | End; type Output is Value(Int) | Missing;
        fn probe(mut item:Input, enabled:Bool) { while enabled { match &mut item {
            Input.Pair(first,count) => {";
    for operand in ["count", "*count"] {
        accepted(&format!(
            "{head}
            if true && count < 0 {{ let bad=Output.Value({operand}); }}
            let make=Output.Value; let good=make({operand}); *count=1;
            }}, Input.End=>{{}}, }}; }} }}"
        ));
    }
}

#[test]
fn an_implicit_read_still_requires_a_live_reference_and_copyable_payload() {
    let decl = "type Holder is Stored(&mut Int) | Empty; fn read(value:Int) {}";
    let source = format!(
        "{decl} fn probe(x:&mut Int) {{
        read(x); let item=Holder.Stored(x); read(x); }}"
    );
    moved(&source, "x", "Stored(x)", "read(x)");
    let source = "type affine Ticket is Full(Int) | Absent;
        fn take(t:Ticket){} fn probe(x:Ticket) {take(x); take(x);}";
    moved(source, "x", "take(x)", "take(x)");
    let source = "type affine Ticket is Full(Int) | Absent;
        fn take(t:Ticket){} fn probe(x:&mut Ticket) {take(x);}";
    inspect(source, |_, errors| {
        let [TypeError::OtherWithCodeSpanned { code, msg, span }] = errors else {
            panic!("{source}: {errors:?}")
        };
        assert_eq!(code.as_str(), "E310");
        assert!(msg.contains("out of borrowed storage"));
        let start = source.rfind("x)").unwrap() as u32;
        assert_eq!(*span, Span::new(start, start + 1, FileId::new(1)));
    });
    conflict(
        "fn read(value:Int) {} fn probe(x:&mut Int) {
        let active=&mut *x; read(x); *active; }",
        "&mut *x",
        "read(x)",
        false,
    );
}

#[test]
fn simultaneous_value_reads_still_conflict_with_exclusive_arguments() {
    for (first, second, is_mut) in [("Int", "&mut Int", false), ("&mut Int", "Int", true)] {
        let source =
            format!("fn pair(a:{first}, b:{second}){{}} fn probe(x:&mut Int){{pair(x,x);}}");
        inspect(&source, |_, errors| {
            let [
                TypeError::BorrowConflict {
                    var,
                    existing_borrow_span,
                    existing_is_mut,
                    new_borrow_span,
                    new_is_mut,
                },
            ] = errors
            else {
                panic!("{source}: {errors:?}")
            };
            let start = source.rfind("x,x").unwrap() as u32;
            assert_eq!(var.as_str(), "x");
            assert_eq!((*existing_is_mut, *new_is_mut), (is_mut, !is_mut));
            assert_eq!(
                *existing_borrow_span,
                Span::new(start, start + 1, FileId::new(1))
            );
            assert_eq!(
                *new_borrow_span,
                Span::new(start + 2, start + 3, FileId::new(1))
            );
        });
    }
}

#[test]
fn a_projection_or_pointer_argument_is_not_a_named_pointee_read() {
    let head = "type Cell is {inner:&mut Int}; type Holder is Full(&mut Int)|Empty;
        fn read(value:Int){} fn probe(c:Cell) {";
    accepted(&format!(
        "{head} read(c.inner); read(c.inner); *c.inner=3; }}"
    ));
    let source =
        format!("{head} let first=Holder.Full(c.inner); let other=Holder.Full(c.inner); }}");
    inspect(&source, |_, errors| {
        let [
            TypeError::PartiallyMovedValue {
                name,
                moved_field,
                moved_at,
                used_at,
            },
        ] = errors
        else {
            panic!("{source}: {errors:?}")
        };
        assert_eq!((name.as_str(), moved_field.as_str()), ("c", "inner"));
        assert_eq!(moved_at.start as usize, source.find("c.inner").unwrap());
        assert_eq!(used_at.start as usize, source.rfind("c.inner").unwrap());
    });
    let source = "fn put(p:*mut UInt32){} fn rounds(ptr:&mut UInt32, enabled:Bool) {
        while enabled {put(ptr);} *ptr=9; }";
    inspect(source, |_, errors| {
        let [TypeError::AffineValueInLoop { name, use_span, .. }] = errors else {
            panic!("{source}: {errors:?}")
        };
        assert_eq!(name.as_str(), "ptr");
        let start = source.find("ptr)").unwrap() as u32;
        assert_eq!(*use_span, Span::new(start, start + 3, FileId::new(1)));
    });
    accepted(&source.replace("put(ptr)", "put(&mut *ptr)"));
}

#[test]
fn nested_reads_obey_the_existing_type_substitution_budget() {
    let source = |depth| {
        format!(
            "fn read(value:Int){{}} fn probe(x:{}Int){{read(x);read(x);}}",
            "&mut ".repeat(depth)
        )
    };
    accepted(&source(28));
    let excessive = source(29);
    inspect(&excessive, |_, errors| {
        assert!(
            errors.iter().any(
                |error| matches!(error,TypeError::UniverseBinding {message,..}
            if message.contains("substitution exceeds its structural depth budget"))
            ),
            "{excessive}: {errors:?}"
        );
    });
}

fn rejected_callable(source: &str, initializer: &str) {
    inspect(source, |_, errors| {
        let [TypeError::Mismatch { span, .. }] = errors else {
            panic!("{source}: {errors:?}")
        };
        let start = source.rfind(initializer).unwrap() as u32;
        assert_eq!(
            *span,
            Span::new(start, start + initializer.len() as u32, FileId::new(1)),
            "{source}",
        );
    });
}

#[test]
fn references_flow_into_parameters_and_out_of_results() {
    for permission in ["", "mut "] {
        for original in ["", "checked ", "unsafe "] {
            for required in ["", "checked ", "unsafe "] {
                let declared = format!("&{original}{permission}Int");
                let offered = format!("&{required}{permission}Int");
                let input_ok =
                    original == required || (original.is_empty() && required == "checked ");
                let result_ok =
                    original == required || (original == "checked " && required.is_empty());
                let binding =
                    format!("fn probe(g:fn({declared})->Int) {{ let f:fn({offered})->Int=g; }}");
                let output = format!("fn probe(g:fn()->{declared}) {{ let f:fn()->{offered}=g; }}");
                if input_ok {
                    accepted(&binding);
                } else {
                    rejected_callable(&binding, "g");
                }
                if result_ok {
                    accepted(&output);
                } else {
                    rejected_callable(&output, "g");
                }
                for path in ["Wrap", "Envelope.Wrap"] {
                    let source = format!(
                        "type Envelope is Wrap({declared}) | Empty;
                        fn probe() {{ let f:fn({offered})->Envelope={path}; }}"
                    );
                    if input_ok {
                        accepted(&source);
                    } else {
                        rejected_callable(&source, path);
                    }
                }
            }
        }
    }
}

#[test]
fn callable_annotations_cannot_forge_reference_authority() {
    rejected_callable(
        "fn take(x:&checked mut Int)->Int { *x }
         fn probe(a:&mut Int) { let n=take(a); }",
        "a",
    );
    for (source, name) in [
        (
            "fn take(x:&checked mut Int)->Int { *x }
          fn probe() { let f:fn(&mut Int)->Int=take; }",
            "take",
        ),
        (
            "fn take<T>(x:&checked mut T)->Int { 1 }
          fn probe() { let f:fn(&mut Int)->Int=take; }",
            "take",
        ),
        (
            "fn probe(g:fn(&mut Int)->Int) { let f:fn(&Int)->Int=g; }",
            "g",
        ),
        ("fn probe(g:fn()->&Int) { let f:fn()->&mut Int=g; }", "g"),
        (
            "type Managed is &mut Int; type StaticRef is &checked mut Int;
          fn probe(g:fn(StaticRef)->Int) { let f:fn(Managed)->Int=g; }",
            "g",
        ),
        (
            "fn probe(g:fn(fn(&mut Int)->Int)->Int) {
            let f:fn(fn(&checked mut Int)->Int)->Int=g; }",
            "g",
        ),
        (
            "fn first<T>(x:T)->T { x }
          fn probe() { let f:fn(&mut Int)->&checked mut Int=first; }",
            "first",
        ),
        (
            "fn first<T>(x:T)->T { x }
          fn probe() { let f:fn(&mut Int)->&unsafe mut Int=first; }",
            "first",
        ),
        (
            "fn first<T>(x:T)->T { x }
          fn probe() { let f:fn(&unsafe mut Int)->&checked mut Int=first; }",
            "first",
        ),
    ] {
        rejected_callable(source, name);
    }
    accepted(
        "type Managed is &mut Int; type StaticRef is &checked mut Int;
        fn probe(g:fn(Managed)->Int) { let f:fn(StaticRef)->Int=g; }",
    );
    accepted(
        "fn probe(g:fn(fn(&checked mut Int)->Int)->Int) {
        let f:fn(fn(&mut Int)->Int)->Int=g; }",
    );
    accepted(
        "fn take(x:&mut Int)->Int { *x }
        fn probe(a:&checked mut Int) {
            take(a); take(a);
            let f:fn(&checked mut Int)->Int=take; f(a); f(a); *a;
        }",
    );
    accepted(
        "fn take<T>(x:&mut T)->Int { 1 }
        fn probe() { let f:fn(&checked mut Int)->Int=take; }",
    );
}

#[test]
fn checked_operands_of_managed_constructor_aliases_are_still_stored() {
    for (decl, result, path) in [
        (ENVELOPE, "Envelope", "Wrap"),
        (ENVELOPE, "Envelope", "Envelope.Wrap"),
        (
            "type Envelope<T> is Wrap(&mut T) | Empty;",
            "Envelope<Int>",
            "Envelope.Wrap",
        ),
    ] {
        let init =
            format!("let create:fn(&checked mut Int)->{result} = {path}; let item=create(a);");
        let head = format!("{decl} fn probe(a:&checked mut Int) {{ {init}");
        accepted(&format!("{head} }}"));
        moved(&format!("{head} *a; }}"), "a", "create(a)", "*a");
        moved(
            &format!("{head} let other=create(a); }}"),
            "a",
            "create(a)",
            "create(a)",
        );
        let local = format!("let mut n=1; let a=&checked mut n; {init}");
        accepted(&format!("{decl} fn probe() {{ {local} }}"));
        let source = format!("{decl} fn probe()->{result} {{ {local} item }}");
        inspect(&source, |_, errors| {
            let [TypeError::DanglingReference { var, ref_span, .. }] = errors else {
                panic!("{source}: {errors:?}")
            };
            assert_eq!(var.as_str(), "n");
            assert_eq!(ref_span.start as usize, source.rfind("item").unwrap());
        });
    }
}

#[test]
fn callable_slots_neither_add_nor_remove_a_reference() {
    for reference in [
        "&Int",
        "&mut Int",
        "&checked Int",
        "&checked mut Int",
        "&unsafe Int",
        "&unsafe mut Int",
    ] {
        for (from, to) in [(reference, "Int"), ("Int", reference)] {
            rejected_callable(
                &format!("fn probe(g:fn({from})->Int) {{ let f:fn({to})->Int=g; }}"),
                "g",
            );
            rejected_callable(
                &format!("fn probe(g:fn()->{from}) {{ let f:fn()->{to}=g; }}"),
                "g",
            );
            for path in ["Wrap", "Envelope.Wrap"] {
                rejected_callable(
                    &format!(
                        "type Envelope is Wrap({from}) | Empty;
                    fn probe() {{ let f:fn({to})->Envelope={path}; }}"
                    ),
                    path,
                );
            }
        }
    }
    accepted(
        "fn first<T>(x:T)->T { x }
        fn probe() { let f:fn(&checked mut Int)->&mut Int=first; }",
    );
    accepted(
        "fn read(x:Int)->Int { x }
        fn probe(x:&mut Int) { read(x); read(x); *x=3; }",
    );
}

#[test]
fn mutable_outer_reference_keeps_the_inner_tier_invariant() {
    for (from, to) in [
        ("&mut &Int", "&mut &checked Int"),
        ("&mut &checked Int", "&mut &Int"),
    ] {
        rejected_callable(
            &format!("fn probe(g:fn({from})->Int) {{ let f:fn({to})->Int=g; }}"),
            "g",
        );
        rejected_callable(
            &format!("fn probe(g:fn()->{from}) {{ let f:fn()->{to}=g; }}"),
            "g",
        );
        for path in ["Wrap", "Envelope.Wrap"] {
            rejected_callable(
                &format!(
                    "type Envelope is Wrap({from}) | Empty;
                fn probe() {{ let f:fn({to})->Envelope={path}; }}"
                ),
                path,
            );
            accepted(&format!(
                "type Envelope is Wrap({from}) | Empty;
                fn probe() {{ let f:fn({from})->Envelope={path}; }}"
            ));
        }
    }
}

#[test]
fn transparent_reference_names_preserve_constructor_storage() {
    for declared in ["Storage", "&mut Int"] {
        for required in ["Loan", "&checked mut Int"] {
            let prefix = format!(
                "type Storage is &mut Int; type Loan is &checked mut Int;
                type Envelope is Wrap({declared}) | Empty;"
            );
            for path in ["Wrap", "Envelope.Wrap"] {
                let head = format!(
                    "{prefix} fn probe(a:{required}) {{
                    let create:fn({required})->Envelope={path}; let item=create(a);"
                );
                accepted(&format!("{head} }}"));
                moved(&format!("{head} *a; }}"), "a", "create(a)", "*a");
                let invalid = format!(
                    "type Storage is &mut Int; type Loan is &checked mut Int;
                    type Envelope is Wrap({required}) | Empty;
                    fn probe() {{ let create:fn({declared})->Envelope={path}; }}"
                );
                rejected_callable(&invalid, path);
            }
        }
    }
}

#[test]
fn bulk_byte_addresses_reborrow_only_the_declared_operation_slots() {
    for op in ["memcpy", "memmove"] {
        accepted(&format!(
            r#"@intrinsic("{op}") fn transfer(a:Int,b:Int,n:Int)->Int {{ a }}
               unsafe fn probe(dst:&unsafe mut Byte,src:&unsafe Byte)->Int {{
                   transfer(dst,src,1);
                   transfer((dst),src,2);
                   transfer(dst as Int,src as Int,3)
               }}"#
        ));
    }
    accepted(
        r#"@intrinsic("memcmp") fn compare(a:Int,b:Int,n:Int)->Int { 0 }
           unsafe fn probe(p:&unsafe Byte)->Int { compare(p,p,3) }"#,
    );
    accepted(
        r#"@intrinsic("memset") fn fill(a:Int,b:Int,n:Int)->Int { a }
           unsafe fn probe(p:&unsafe mut Byte)->Int { fill(p,0,3) }"#,
    );
    inspect(
        r#"@intrinsic("memcpy") fn transfer(a:Int,b:Int,n:Int)->Int { a }
           unsafe fn probe(p:&unsafe mut Byte)->Int { transfer(p,p,3) }"#,
        |_, errors| {
            assert!(
                matches!(errors,[TypeError::BorrowConflict { var,existing_is_mut:true,new_is_mut:false,.. }] if var.as_str()=="p"),
                "{errors:?}"
            );
        },
    );
}

#[test]
fn a_wrong_access_tier_or_scalar_slot_rejects_the_operand_itself() {
    for (attribute, signature, operands) in [
        ("", "p:&unsafe mut Byte", "p,0,1"),
        ("memcpy", "p:&unsafe Byte", "p,0,1"),
        ("memmove", "p:&unsafe mut UInt32", "p,0,1"),
        ("memset", "p:&mut Byte", "p,0,1"),
        ("memcpy", "p:&unsafe Byte", "0,0,p"),
        ("memset", "p:&unsafe Byte", "0,p,1"),
    ] {
        let annotation = if attribute.is_empty() {
            "".to_owned()
        } else {
            format!(r#"@intrinsic("{attribute}")"#)
        };
        let source = format!(
            "{annotation} fn memcpy_addr(a:Int,b:Int,n:Int)->Int {{ a }}
             unsafe fn probe({signature})->Int {{ memcpy_addr({operands}) }}"
        );
        inspect(&source, |_, errors| {
            let [TypeError::Mismatch { span, .. }] = errors else {
                panic!("{source}: {errors:?}")
            };
            assert_eq!(
                &source[span.start as usize..span.end as usize],
                "p",
                "{source}"
            );
        });
    }
}
