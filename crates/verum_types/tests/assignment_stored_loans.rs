//! Assignments retain only loans stored in the destination's checked value.
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_types::TypeChecker;

fn errors(source: &str) -> List<Text> {
    let source = format!("type Cursor is {{first:Int64, second:Int64, done:Bool}};\n{source}");
    let ast = FastParser::new()
        .parse_module_str(&source, FileId::new(1))
        .expect("grammar");
    let mut checker = TypeChecker::new();
    checker.set_current_module_path("sample");
    checker.register_primitives();
    let mut errors = checker.prepare_module_declarations(&ast);
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    let mut messages: List<Text> = errors
        .iter()
        .map(|error| format!("{error:?}").into())
        .collect();
    messages.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|d| d.is_error())
            .map(|d| d.message().into()),
    );
    messages
}

#[test]
fn scalar_copy_from_reference_does_not_borrow_the_write_receiver() {
    for source in [
        "implement Cursor { fn update(&mut self, p:&Int64) { let mut first:Int64=0_i64; let mut second:Int64=1_i64; first=p; second=p; self.first=first; self.second=second; self.done=first<second; }}",
        "type Number is Value(Int64) | Missing; implement Cursor { fn update(&mut self, p:&Number) { let mut first:Int64=0_i64; match p { Value(x)=>{ first=x; } Missing=>{} } self.first=first; self.second=first; self.done=true; }}",
        "fn update(p:&mut Cursor, n:&Int64) { let mut value:Int64=0_i64; value=n; p.first=value; p.second=value; }",
        "implement Cursor { fn update(&mut self, p:&Int64) { self.first=p; self.second=p; self.done=true; }}",
    ] {
        let errors = errors(source);
        assert!(errors.is_empty(), "{source}\n{errors:?}");
    }
}

#[test]
fn live_shared_alias_still_blocks_projected_writes() {
    for source in [
        "implement Cursor { fn update(&mut self, value:Int64)->Int64 { let keep=&*self; self.first=value; keep.first }}",
        "fn update(p:&mut Cursor,value:Int64)->Int64 { let keep=&*p; p.second=value; keep.second }",
        "fn update(p:&mut Cursor,value:Int64)->Int64 { let keep=&p.first; p.first=value; *keep }",
    ] {
        let errors = errors(source);
        assert!(
            errors
                .iter()
                .any(|message| message.contains("BorrowConflict") || message.contains("borrow")),
            "{source}\n{errors:?}"
        );
    }
}

#[test]
fn reference_bearing_assignment_keeps_its_real_referent_alive() {
    for source in [
        "fn keep(mut x:Int)->Int { let mut saved:(&Int,Int)=(&x,1); saved=(&x,2); x=3; *saved.0 }",
        "type Int64 is { value:&Int }; fn keep(mut x:Int)->Int { let mut saved=Int64 {value:&x}; saved=Int64 {value:&x}; x=2; *saved.value }",
    ] {
        let errors = errors(source);
        assert!(
            errors
                .iter()
                .any(|message| message.contains("BorrowConflict") || message.contains("borrow")),
            "{source}\n{errors:?}"
        );
    }
}

#[test]
fn exclusive_methods_borrow_their_selected_inline_field() {
    let declarations = r#"
        type Counter is { value: Int };
        implement Counter { fn bump(&mut self) { self.value += 1; } }
        type Pair is { left: Counter, right: Counter };
    "#;
    for (field, allowed) in [("right", true), ("left", false)] {
        let source = format!("{declarations}
            fn update(pair: &mut Pair) -> Int {{
                let saved = &pair.left.value;
                pair.{field}.bump();
                *saved
            }}");
        let messages = errors(&source);
        if allowed {
            assert!(messages.is_empty(), "{messages:?}");
        } else {
            assert!(messages.iter().any(|message| message.contains("borrow") || message.contains("BorrowConflict")), "{messages:?}");
        }
    }
}

#[test]
fn a_protocol_deref_does_not_make_its_referent_local_to_the_guard() {
    let declarations = r#"
        type Payload is { loan: &Int };
        type Proxy is { target: &mut Payload };
        type Deref is protocol { type Target; fn deref(&self) -> &Self.Target; };
        type DerefMut is protocol { type Target; fn deref_mut(&mut self) -> &mut Self.Target; };
        implement Deref for Proxy { type Target = Payload; fn deref(&self) -> &Payload { &*self.target } }
        implement DerefMut for Proxy { type Target = Payload; fn deref_mut(&mut self) -> &mut Payload { &mut *self.target } }
    "#;
    let declaration_errors = errors(declarations);
    assert!(declaration_errors.is_empty(), "{declaration_errors:?}");
    for store in [
        "*held = Payload { loan: &local }",
        "held.loan = &local",
        "(*held).loan = &local",
    ] {
        let source = format!(
            "{declarations} fn escape(storage: &mut Payload) {{ let local = 17; let mut held = Proxy {{ target: storage }}; {store}; }}"
        );
        let rejected = errors(&source);
        assert!(
            rejected
                .iter()
                .any(|e| e.contains("cannot establish the original carrier")
                    || e.contains("DanglingReference")
                    || e.contains("does not live long enough")),
            "{store}: {rejected:?}"
        );
    }
    let accepted = errors(&format!(
        "{declarations} fn local_store(original: &Int) {{ let local = 17; let mut record = Payload {{ loan: original }}; record.loan = &local; }}"
    ));
    assert!(accepted.is_empty(), "{accepted:?}");
}

#[test]
fn a_directly_projected_guard_field_keeps_its_own_storage_lifetime() {
    let source = r#"
        type Payload is { loan: &Int };
        type Inline is { slot: Payload };
        type Deref is protocol { type Target; fn deref(&self)->&Self.Target; };
        type DerefMut is protocol { type Target; fn deref_mut(&mut self)->&mut Self.Target; };
        implement Deref for Inline { type Target=Payload; fn deref(&self)->&Payload { &self.slot } }
        implement DerefMut for Inline { type Target=Payload; fn deref_mut(&mut self)->&mut Payload { &mut self.slot } }
    "#;
    for store in [
        "*held=Payload { loan: &local }",
        "held.loan=&local",
        "(*held).loan=&local",
    ] {
        let local = format!(
            "{source} fn valid(original: &Int) {{ let local=17; let mut held=Inline {{ slot:Payload {{loan:original}} }}; {store}; }}"
        );
        let checked = errors(&local);
        assert!(checked.is_empty(), "{store}: {checked:?}");
    }
    let escaped = errors(&format!(
        "{source} fn leak(original: &Int)->Payload {{ let local=17; let mut held=Inline {{ slot: Payload {{ loan: original }} }}; *held=Payload {{loan:&local}}; held.slot }}"
    ));
    assert!(
        escaped
            .iter()
            .any(|e| e.contains("DanglingReference") || e.contains("does not live long enough")),
        "{escaped:?}"
    );
}

#[test]
fn a_guard_can_replace_an_inline_reference_slot_without_following_it() {
    let source = r#"
        type BorrowedInt is &Int;
        type Cell is { inner: BorrowedInt };
        type Deref is protocol { type Target; fn deref(&self)->&Self.Target; };
        type DerefMut is protocol { type Target; fn deref_mut(&mut self)->&mut Self.Target; };
        implement Deref for Cell { type Target=BorrowedInt; fn deref(&self)->&BorrowedInt { &self.inner } }
        implement DerefMut for Cell { type Target=BorrowedInt; fn deref_mut(&mut self)->&mut BorrowedInt { &mut self.inner } }
        fn valid(original:&Int) { let local=17; let mut held=Cell {inner: original}; *held=&local; }
    "#;
    let checked = errors(source);
    assert!(checked.is_empty(), "{checked:?}");
    let escaped = errors(&format!(
        "{source} fn leak(original:&Int)->&Int {{ let local=17; let mut held=Cell {{inner: original}}; *held=&local; held.inner }}"
    ));
    assert!(
        escaped
            .iter()
            .any(|e| e.contains("DanglingReference") || e.contains("does not live long enough")),
        "{escaped:?}"
    );
}
