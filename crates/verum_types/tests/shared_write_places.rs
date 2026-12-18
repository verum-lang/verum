//! A caller can retain dependent evidence across a helper taking a shared
//! reference. The helper's own body must enforce the same write permission.
use verum_ast::FileId;
use verum_fast_parser::FastParser;
use verum_types::TypeChecker;

#[test]
fn standalone_pattern_tests_observe_places_and_keep_moves_inside_computations() {
    let declarations = "type affine Ticket is Ready(Int) | Spent; fn take(t:Ticket)->Ticket { t }";
    for (body, valid) in [
        ("fn f(t:Ticket)->Ticket { let seen = t is Ticket.Ready(_); t }", true),
        ("fn f(t:Ticket)->Bool { let used=take(t); t is Ticket.Spent }", false),
        ("fn f(t:Ticket)->Ticket { let seen=take(t) is Ticket.Spent; t }", false),
    ] {
        let diagnostics = errors(&format!("{declarations} {body}"));
        if valid {
            assert!(diagnostics.is_empty(), "{body}: {diagnostics:?}");
        } else {
            assert!(diagnostics.iter().any(|error| error.contains("moved") || error.contains("after move")),
                "{body}: {diagnostics:?}");
        }
    }
}

fn errors(source: &str) -> Vec<String> {
    let source = format!("public type Boxed is {{ public value: Int }};\n{source}");
    let module = FastParser::new()
        .parse_module_str(&source, FileId::new(1))
        .unwrap();
    let mut checker = TypeChecker::new();
    checker.set_current_module_path("sample");
    checker.register_primitives();
    let mut errors = checker.prepare_module_declarations(&module);
    for item in &module.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    let mut messages: Vec<_> = errors.iter().map(ToString::to_string).collect();
    messages.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|d| d.is_error())
            .map(|d| d.message().to_string()),
    );
    messages
}

#[test]
fn range_views_reborrow_the_original_storage_with_exact_reference_depth() {
    let valid = errors(r#"
        fn take(xs: &[Int]) -> Int { xs[0] }
        fn relay(xs: &[Int]) -> &[Int] { xs[1..] }
        fn slice(xs: &[Int]) -> Int {
            let a = xs[1..=2];
            let b = &xs[1..3];
            let slot: &&[Int] = &a;
            take(a) + take(b) + take(*slot)
        }
        fn change(xs: &mut [Int]) { let piece = &mut xs[1..]; piece[0] = 7; }
    "#);
    assert!(valid.is_empty(), "{valid:?}");
    for (source, message) in [
        ("fn bad(xs: &[Int]) { let part = &mut xs[1..]; part[0] = 7; }", "shared reference"),
        ("fn bad() -> &[Int] { let xs = [1,2]; xs[..] }", "does not live long enough"),
        ("fn bad() -> &[Int] { let xs = [1,2]; let part = xs[..]; part }", "does not live long enough"),
        ("fn bad(xs: &[Bool]) -> &[Int] { xs[..] }", "mismatch"),
        ("type Bag is { data:Int }; fn bad(xs: Bag) -> &[Int] { xs[..] }", "range index"),
    ] {
        let result = errors(source);
        assert!(result.iter().any(|error| error.to_lowercase().contains(message)), "{source}: {result:?}");
    }
}

#[test]
fn a_selected_protocol_method_preserves_its_receiver_permission_on_a_field() {
    let definitions = r#"
        type Cell<T> is { value:T };
        type Report is { cell:Cell<Int> };
        type Access is protocol { fn inspect(&self)->Int; fn update(&mut self)->Int; };
        implement<T> Cell<T> { fn inspect(&self)->Int { 1 } fn update(&mut self)->Int { 2 } }
        implement<T> Access for Cell<T> { fn inspect(&self)->Int { 1 } fn update(&mut self)->Int { 2 } }
    "#;
    let valid = errors(&format!("{definitions} fn read(r:&Report)->Int {{ r.cell.inspect() }} fn write(r:&mut Report)->Int {{ r.cell.update() }}"));
    assert!(valid.is_empty(), "{valid:?}");
    let invalid = errors(&format!("{definitions} fn invalid(r:&Report)->Int {{ r.cell.update() }}"));
    assert!(invalid.iter().any(|message| message.contains("cannot write through a shared reference")), "{invalid:?}");
}

#[test]
fn self_dispatch_keeps_the_receiver_declared_by_the_selected_method() {
    let methods = r#"
        type Access is protocol { fn read(&self) -> Int; fn write(&mut self) -> Int; };
        implement Access for Boxed {
            fn read(&self) -> Int { self.value }
            fn write(&mut self) -> Int { self.value += 1; self.value }
        }
    "#;
    for (body, valid) in [
        ("fn inspect(&self) -> Int { self.read() }", true),
        ("fn increment(&mut self) -> Int { self.write() }", true),
        ("fn increment(&self) -> Int { self.write() }", false),
    ] {
        let diagnostics = errors(&format!("{methods} implement Boxed {{ {body} }}"));
        if valid {
            assert!(diagnostics.is_empty(), "{body}: {diagnostics:?}");
        } else {
            assert!(diagnostics.iter().any(|error| error.contains("cannot write through a shared reference")), "{body}: {diagnostics:?}");
        }
    }
}

#[test]
fn self_value_and_self_type_select_different_members_of_the_same_name() {
    let source = r#"
        type Factory is protocol { fn sample() -> Bool; };
        implement Factory for Boxed { fn sample() -> Bool { true } }
        implement Boxed {
            fn sample(&self) -> Int { self.value }
            fn inspect(&self) -> Int { self.sample() }
            fn make() -> Bool { Self.sample() }
        }
    "#;
    let diagnostics = errors(source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
}

#[test]
fn helpers_cannot_write_or_reborrow_shared_referents() {
    for body in [
        "fn change(p: &Boxed, y: Boxed) { *p = y; }",
        "fn change<T>(p: &T, y: T) { *p = y; }",
        "fn change(p: &Boxed) { p.value = 1; }",
        "fn change(p: &Boxed) { p.value += 1; }",
        "fn change(p: &Boxed) -> &mut Boxed { &mut *p }",
        "fn change(p: &Boxed) -> &mut Int { &mut p.value }",
        "type Alias is &Boxed; fn change(p: Alias) { p.value = 1; }",
        "fn change(p: &mut &Boxed) { p.value = 1; }",
        "type Outer is { public inner: &Boxed }; fn change(p: &mut Outer) { p.inner.value += 2; }",
        "fn borrow(p: &Boxed) -> &Boxed { p } fn change(p: &Boxed) { borrow(p).value = 1; }",
    ] {
        let messages = errors(body);
        assert!(
            messages
                .iter()
                .any(|m| m.contains("cannot write through a shared reference")),
            "{body}: {messages:?}"
        );
    }
}

#[test]
fn byte_literals_keep_shared_permission_through_bindings_and_calls() {
    for body in [
        r#"fn inspect(bytes: &[Byte]) -> Byte { bytes[0] } fn f() -> Byte { inspect(b"a") }"#,
        r#"fn f() -> Byte { let mut bytes = b"a"; bytes = b"b"; bytes[0] }"#,
        r#"fn f() -> &[Byte] { let bytes = b"a"; bytes }"#,
        r#"fn take<T>(value: &mut T) {} fn f() { let mut bytes = b"a"; take(&mut bytes); }"#,
        "fn write(bytes: &mut [Byte]) { bytes[0] = 7_u8; }",
    ] {
        let messages = errors(body);
        assert!(messages.is_empty(), "{body}: {messages:?}");
    }
    for body in [
        r#"fn f() { let mut bytes = b"a"; bytes[0] = 7_u8; }"#,
        r#"fn write(bytes: &mut [Byte]) {} fn f() { write(&mut b"a"); }"#,
        r#"fn borrow() -> &[Byte] { b"a" } fn f() { borrow()[0] = 7_u8; }"#,
    ] {
        let messages = errors(body);
        assert!(!messages.is_empty(), "{body} accepted a write to literal storage");
    }
}

#[test]
fn exclusive_references_allow_writes_and_shared_references_can_be_rebound() {
    for body in [
        "fn change(p: &mut Boxed, y: Boxed) { *p = y; }",
        "fn change(p: &mut Boxed) { p.value += 1; }",
        "fn change(p: &mut &Boxed, y: &Boxed) { *p = y; }",
        "fn change(mut p: &Boxed, y: &Boxed) { p = y; }",
        "fn read(p: &Boxed) -> Int { p.value }",
        "type Alias is &mut Boxed; fn change(p: Alias) { p.value = 1; }",
        "type Alias is &Boxed; fn read(p: Alias) -> Int { p.value }",
        "type Outer is { public inner: Boxed }; fn change(p: &mut Outer) { p.inner.value += 2; }",
        "type affine Handle is { id: Int }; fn take(h: Handle) -> Boxed { Boxed { value: h.id } } fn change() { let h = Handle { id: 2 }; take(h).value = 1; }",
        "fn borrow(p: &mut Boxed) -> &mut Boxed { p } fn change(p: &mut Boxed) { borrow(p).value = 1; }",
    ] {
        assert!(errors(body).is_empty(), "{body}: {:?}", errors(body));
    }
}

#[test]
fn a_live_shared_alias_blocks_method_activation_and_compound_writes() {
    let declarations = "
        type Witness<A> is { value: A };
        type Pack is { carrier: Type, witness: Witness<carrier> };
        implement Pack {
            fn swap_in(&mut self, y: &mut Pack) { @intrinsic(\"swap\", self, y); }
            fn inspect(&self) -> Int { 1 }
        }";
    for mutation in ["x.swap_in(&mut y);", "x.inspect(); x.swap_in(&mut y);"] {
        let body = format!(
            "{declarations}
            fn stale(x: Pack, mut y: Pack) -> Pack {{ let r = &x; let w = r.witness;
                {mutation} Pack {{ carrier: r.carrier, witness: w }}
            }}"
        );
        let messages = errors(&body);
        assert!(
            messages.iter().any(|m| m.contains("dependent type index")),
            "{body}: {messages:?}"
        );
    }
    for body in [
        "implement Boxed { fn inspect(&self) {} fn reset(&mut self) { self.value = 0; } } fn f(x: Boxed) -> Int { let r = &x; x.inspect(); x.reset(); r.value }",
        "fn f(mut x: Int) -> Int { let r = &x; x += 1; *r }",
        "fn f(x: Boxed) -> Int { let r = &x; x.value += 1; r.value }",
        "fn f(mut x: Int) -> Int { let r = &x; let w = &mut (x); *r }",
    ] {
        let messages = errors(body);
        assert!(
            messages.iter().any(|m| m.contains("borrow")),
            "{body}: {messages:?}"
        );
    }
    for body in [
        "fn f(x: Pack) -> Pack { let r = &x; let w = r.witness; x.inspect(); Pack { carrier: r.carrier, witness: w } }",
        "fn f(x: Pack, mut y: Pack) { { let r = &x; r.inspect(); } x.swap_in(&mut y); }",
        "fn f(mut n: Int) -> Int { let w = &mut n; *w += 1; *w }",
    ] {
        let messages = errors(&format!("{declarations}\n{body}"));
        assert!(messages.is_empty(), "{body}: {messages:?}");
    }
}

#[test]
fn writes_respect_overlapping_field_and_element_loans() {
    let declarations = "type Table is { row: [Int; 2], spare: Int };";
    for (write, reject) in [
        ("t.row[0] += 1;", true),
        ("t.row[i] += 1;", true),
        ("let w = &mut t.row;", true),
        ("{ let also = &t.row[0]; } t.row[0] += 1;", true),
        ("t.row[1] += 1;", false),
        ("t.spare += 1;", false),
    ] {
        let source = format!(
            "{declarations} fn probe(t: Table, i: Int) -> Int {{
            let r = &t.row[0]; {write} *r
        }}"
        );
        let messages = errors(&source);
        if reject {
            assert!(
                messages.iter().any(|m| m.contains("borrow")),
                "{write}: {messages:?}"
            );
        } else {
            assert!(messages.is_empty(), "{write}: {messages:?}");
        }
    }
}

#[test]
fn fixed_array_loans_and_writes_share_the_checked_element() {
    let declarations = "const FIRST:Int=0; const SECOND:Int=1;
        type Table is { row:[Int;2], spare:Int };";
    for address in ["&", "&checked ", "&mut ", "&checked mut "] {
        for (key, write, valid) in [
            ("0", "t.row[1]=4;", true),
            ("0", "let w=&mut t.row[1];", true),
            ("(0)", "t.row[0x1]+=1;", true),
            ("FIRST", "t.row[SECOND]+=1;", true),
            ("0+0", "t.row[1]+=1;", true),
            ("i", "t.spare+=1;", true),
            ("0", "t.row[0]=4;", false),
            ("0", "let w=&mut t.row[0];", false),
            ("0", "t.row[(0)]+=1;", false),
            ("0", "t.row[0x0]+=1;", false),
            ("0", "t.row[0_i64]+=1;", false),
            ("0", "t.row[(0 as Int)]+=1;", false),
            ("0", "t.row[1-1]+=1;", false),
            ("0", "t.row[FIRST]+=1;", false),
            ("0", "t.row[i]+=1;", false),
            ("i", "t.row[1]+=1;", false),
            ("0", "t.row=[1,2];", false),
        ] {
            let source = format!(
                "{declarations} fn probe(mut t:Table, i:Int)->Int {{
                let r={address}t.row[{key}]; {write} *r }}"
            );
            let messages = errors(&source);
            if valid {
                assert!(messages.is_empty(), "{source}: {messages:?}");
            } else {
                assert!(
                    messages.iter().any(|m| m.contains("borrow")),
                    "{source}: {messages:?}"
                );
            }
        }
    }
}

#[test]
fn array_projection_evidence_survives_a_shared_copy_but_never_a_dynamic_key() {
    for (source, valid) in [
        (
            "fn probe(mut xs:[Int;2])->Int { let r=&xs[0]; let alias=r; xs[1]+=1; *alias }",
            true,
        ),
        (
            "fn probe(mut xs:[Int;2])->Int { let r=&xs[0]; let alias=r; xs[0]+=1; *alias }",
            false,
        ),
        (
            "const FIRST:Int=0; fn probe(mut xs:[Int;2], FIRST:Int)->Int { let r=&xs[FIRST]; xs[1]+=1; *r }",
            false,
        ),
        (
            "fn probe(mut xs:&mut [Int])->Int { let r=&xs[0]; xs[1]+=1; *r }",
            false,
        ),
    ] {
        let messages = errors(source);
        if valid {
            assert!(messages.is_empty(), "{source}: {messages:?}");
        } else {
            assert!(
                messages.iter().any(|m| m.contains("borrow")),
                "{source}: {messages:?}"
            );
        }
    }
    let head = "type affine Ticket is First | Second; fn next(t:Ticket)->Int { 0 }
        fn probe(xs:[Int;2],ticket:Ticket)->Int { let r=&xs[next(ticket)];";
    let ok = errors(&format!("{head} *r }}"));
    assert!(ok.is_empty(), "{ok:?}");
    let twice = errors(&format!("{head} next(ticket); *r }}"));
    assert!(twice.iter().any(|m| m.contains("moved")), "{twice:?}");
}

#[test]
fn distinct_keys_do_not_establish_distinct_user_index_places() {
    let declarations = "type Index<K> is protocol {
            type Output; fn index(&self,key:K)->&Self.Output;
        };
        type IndexMut<K> is protocol extends Index<K> {
            fn index_mut(&mut self,key:K)->&mut Self.Output;
        };
        type Slots is { n:Int };
        implement Index<Int> for Slots {
            type Output=Int; fn index(&self,key:Int)->&Int { &self.n }
        }
        implement IndexMut<Int> for Slots {
            fn index_mut(&mut self,key:Int)->&mut Int { &mut self.n }
        }";
    let ok = errors(&format!(
        "{declarations} fn probe(mut xs:Slots)->Int {{ xs[1]+=1; xs[0] }}"
    ));
    assert!(ok.is_empty(), "{ok:?}");
    for key in [0, 1] {
        let source = format!(
            "{declarations} fn probe(mut xs:Slots)->Int {{
            let r=&xs[0]; xs[{key}]+=1; *r }}"
        );
        let messages = errors(&source);
        assert!(
            messages.iter().any(|m| m.contains("borrow")),
            "{source}: {messages:?}"
        );
    }
}

#[test]
fn a_scalar_dereference_can_end_only_its_last_non_escaping_use() {
    for source in [
        "fn change(mut x: Int) -> Int { let r = &x; let a = *r; x = 2; *r }",
        "fn change(mut x: Int) -> Int { let r = &x; let a = *r; x = 2; let b = *r; b }",
        "fn change(mut x: Int) -> Int { let r = &x; let keep = r; let a = *r; x = 2; *keep }",
        "fn change(mut x: Int) -> Int { let r = &x; let keep = &*r; let a = *r; x = 2; *keep }",
        "fn change(mut x: Int) -> Int { let r = &x; { let a = *r; x = 2; } *r }",
        "fn change(mut x: Int) -> Int { let r = &x; let a = *r; let b = { x = 2; *r }; b }",
    ] {
        let messages = errors(source);
        assert!(
            messages.iter().any(|m| m.contains("borrow")),
            "{source}: {messages:?}"
        );
    }
    for source in [
        "fn change(mut x: Int) -> Int { let r = &x; let a = *r; x = 2; a }",
        "fn change(mut x: Int) -> Int { let r = &x; let a = *r; let b = *r; x = 2; a + b }",
        "fn test_mut(mut x: Int) -> Int { let r = &mut x; *r = 2; let s = &x; *s }",
        "fn test_field(x: Boxed) -> Int { let r = &x.value; let v = *r; x.value = 2; v }",
        "fn check(b: Bool) {} fn change(mut x: Int) { let r = &x; check(*r == 1); x = 2; }",
    ] {
        let messages = errors(source);
        assert!(messages.is_empty(), "{source}: {messages:?}");
    }
}

#[test]
fn entering_a_for_loop_does_not_cancel_a_live_loan() {
    let source = "fn change(mut x: [Int; 2]) -> Int {
        let r = &x; for item in &mut x {} r[0]
    }";
    let messages = errors(source);
    assert!(
        messages.iter().any(|m| m.contains("borrow")),
        "{messages:?}"
    );
}

#[test]
fn argument_loans_survive_nested_calls_until_the_outer_invocation() {
    let declarations = "
        fn borrow<T>(p: &T) -> &T { p }
        fn choose(c: Bool, a: &Boxed, b: &Boxed) -> &Boxed { if c { a } else { b } }
        fn take(a: &Boxed, b: &mut Boxed) {}
        fn reverse(a: &mut Boxed, b: &Boxed) {}
        fn read(p: &Boxed) -> Int { p.value }
        fn number(a: Int, b: &mut Boxed) {}
        type Pair is { left: Boxed, right: Boxed };
        implement Boxed {
            fn update(&mut self, other: &Boxed) { self.value = other.value; }
            fn view(&self) -> &Boxed { self }
            fn copy_box(&self) -> Boxed { Boxed { value: self.value } }
        }";
    for (body, reject) in [
        ("take(borrow(borrow(&x)), &mut x);", true),
        ("reverse(&mut x, borrow(&x));", true),
        ("take(choose(c, &x, &y), &mut y);", true),
        ("take(if c { &x } else { &y }, &mut x);", true),
        ("take({ let r = borrow(&x); r }, &mut x);", true),
        ("x.update(borrow(&x));", true),
        ("x.update(y.view());", false),
        ("x.update(x.view());", true),
        ("x.copy_box().update(&x);", false),
        ("take(borrow(&p.left), &mut p.right);", false),
        ("number(read(&x), &mut x);", false),
        ("take(borrow(&x), &mut y);", false),
    ] {
        let source = format!(
            "{declarations} fn probe(c: Bool, mut x: Boxed, mut y: Boxed, mut p: Pair) {{ {body} }}"
        );
        let diagnostics = errors(&source);
        if reject {
            assert!(
                diagnostics.iter().any(|m| m.contains("borrow")),
                "{body}: {diagnostics:?}"
            );
        } else {
            assert!(diagnostics.is_empty(), "{body}: {diagnostics:?}");
        }
    }
}

#[test]
fn implicit_clone_borrows_only_duplicable_layouts() {
    for source in [
        "type Role is | Up | Down; type Entry is { role: Role }; fn read(e: &Entry) -> Role { e.role.clone() }",
        "type Digest is (Text); fn read(p: &Digest) -> Digest { p.clone() }",
        "implement Int { fn doubled(self) -> Int { self + self } } fn read(b: &Boxed) -> Int { b.value.doubled() }",
        "type Pair is { x: Int, y: Text }; fn read(p: &Pair) -> Pair { p.clone() }",
        "type Wrap<T> is { item: T }; fn read(p: &Wrap<Int>) -> Wrap<Int> { p.clone() }",
        "type Outer is { inner: Boxed }; fn mutate(p: &Outer) -> Int { let mut replica = p.clone(); replica.inner.value = 13; p.inner.value }",
        "type Code is (Text); type Box is { code: Code }; fn duplicate(t: &Box) -> Box { t.clone() }",
    ] {
        let messages = errors(source);
        assert!(messages.is_empty(), "{source}: {messages:?}");
    }
    for source in [
        "type affine Status is | Idle | Busy; fn duplicate(t: &Status) -> Status { t.clone() }",
        "type affine Status is | Idle | Busy; type Box is { status: Status }; fn duplicate(t: &Box) -> Box { t.clone() }",
        "type affine Ticket is { id: Int }; fn duplicate(t: &Ticket) -> Ticket { t.clone() }",
        "type affine Ticket is { id: Int }; type Box is { ticket: Ticket }; fn duplicate(t: &Box) -> Box { t.clone() }",
        "type Access is { ptr: &mut Int }; fn duplicate(a: &Access) -> Access { a.clone() }",
        "type Wrap<T> is { item: T }; type Pair is { a: Wrap<Int>, b: Wrap<&mut Int> }; fn duplicate(p: &Pair) -> Pair { p.clone() }",
        "type Wrap<T> is { item: T }; fn duplicate<T>(p: &Wrap<T>) -> Wrap<T> { p.clone() }",
        "type Wrap<T> is { item: T }; type Inner is { action: fn()->Int }; fn duplicate(p: &Wrap<Inner>) -> Wrap<Inner> { p.clone() }",
        "type Wrap<T> is { item: T }; type Inner is { ptr: &unsafe Int }; fn duplicate(p: &Wrap<Inner>) -> Wrap<Inner> { p.clone() }",
    ] {
        let messages = errors(source);
        assert!(messages.iter().any(|m| m.contains("implicit clone")), "{source}: {messages:?}");
    }
    let messages = errors("implement Boxed { fn clone(&mut self) -> Boxed { self.value += 1; Boxed { value: self.value } } } fn duplicate(p: &Boxed) -> Boxed { p.clone() }");
    assert!(messages.iter().any(|m| m.contains("shared reference")), "{messages:?}");
}

#[test]
fn structural_copy_bounds_nominal_expansion_on_the_ordinary_stack() {
    for (depth, accepted) in [(20, true), (80, false)] {
        let mut source = "type Level0 is { value:Int };".to_owned();
        for level in 1..=depth {
            source.push_str(&format!("type Level{level} is {{ value:Level{} }};", level - 1));
        }
        source.push_str(&format!("fn duplicate(p:&Level{depth})->Level{depth} {{ p.clone() }}"));
        let messages = errors(&source);
        if accepted {
            assert!(messages.is_empty(), "{messages:?}");
        } else {
            assert!(messages.iter().any(|message| message.contains("finite declaration boundary")), "{messages:?}");
        }
    }
}

#[test]
fn nested_structural_copy_does_not_extend_a_borrowed_payload_lifetime() {
    let messages = errors(r#"
        type Payload is { reference:&Int };
        type Wrapped is { payload:Payload };
        fn escape()->Wrapped {
            let local=73;
            let original=Wrapped { payload:Payload { reference:&local } };
            original.clone()
        }
    "#);
    assert!(messages.iter().any(|message| message.contains("reference outlives referent")), "{messages:?}");
}

#[test]
fn declaration_owned_variant_receivers_are_values_not_field_places() {
    let declarations = "type State is Closed | Open; implement State { fn code(self)->Int { match self { Closed=>73, Open=>0 } } fn replace(&mut self)->Int { *self=State.Open; 73 } }";
    for body in [
        "fn probe()->Int { State.Closed.code() }",
        "fn probe()->Int { (State.Closed).code() }",
        "type Alias is State; fn probe()->Int { Alias.Closed.code() }",
        "fn probe()->Int { State.Closed.replace() }",
    ] {
        let found = errors(&format!("{declarations} {body}"));
        assert!(found.is_empty(), "{body}: {found:?}");
    }
}

#[test]
fn type_spelling_does_not_hide_a_real_shared_field_receiver() {
    let declarations = "type State is Closed | Open; type Holder is { Closed:Boxed }; implement Boxed { fn replace(&mut self) { self.value=73; } }";
    for body in [
        "fn reject(State:&Holder) { State.Closed.replace(); }",
        "fn reject(State:&Holder) { (State.Closed).replace(); }",
    ] {
        let found = errors(&format!("{declarations} {body}"));
        assert!(found.iter().any(|e| e.contains("cannot write through a shared reference")), "{body}: {found:?}");
    }
}

#[test]
fn a_variant_constructor_cannot_be_assigned_as_a_storage_field() {
    let found = errors("type State is Closed | Open; fn reject() { State.Closed=State.Open; }");
    assert!(!found.is_empty(), "a constructor is not an assignable place");
}

#[test]
fn inline_fields_can_reborrow_caller_storage_exclusively() {
    let definitions = "type Owner is { inner: Boxed };
        type Evidence<T> is { value: T };
        type Package is { carrier: Type, witness: Evidence<carrier> };";
    let valid = errors(&format!(r#"{definitions}
        implement Owner {{
            fn shared(&self) -> &Boxed {{ &self.inner }}
            fn exclusive(&mut self) -> &mut Boxed {{ &mut self.inner }}
        }}
        fn project(owner: &mut Owner) -> &mut Int {{ &mut owner.inner.value }}
    "#));
    assert!(valid.is_empty(), "{valid:?}");

    for invalid in [
        "fn local() -> &mut Int { let mut owner = Owner { inner: Boxed { value: 1 } }; &mut owner.inner.value }",
        "fn owned(mut owner: Owner) -> &mut Int { &mut owner.inner.value }",
        "fn via_alias() -> &mut Int { let mut owner = Owner { inner: Boxed { value: 1 } }; let alias = &mut owner; &mut alias.inner.value }",
        "implement Owner { fn owned(mut self) -> &mut Int { &mut self.inner.value } }",
    ] {
        let rejected = errors(&format!("{definitions} {invalid}"));
        assert!(rejected.iter().any(|message| message.contains("does not live long enough")), "{invalid}: {rejected:?}");
    }
}
