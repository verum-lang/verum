use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_types::TypeChecker;

const SHAPES: &str = "
    type Slot<T> is Empty | Ready(T) | Pair(Int, T);
    type Checkout<T> is { slot: Slot<T>, owner: &Int, count: Int };
";

fn diagnostics(declarations: &str, caller: &str) -> List<Text> {
    let source = format!("{SHAPES} {declarations} {caller}");
    check_module(&source, None)
}

fn check_module(source: &str, prelude: Option<&str>) -> List<Text> {
    let module = FastParser::new()
        .parse_module_str(source, FileId::new(1))
        .expect("valid test source");
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("probe");
    if let Some(source) = prelude {
        use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
        let file = FileId::new(2);
        let ast = FastParser::new().parse_module_str(source, file).unwrap();
        let mut registry = ModuleRegistry::new();
        let id = registry.allocate_id();
        let path = ModulePath::from_str("core.prelude");
        let exports = extract_exports_from_module(&ast, id, &path).unwrap();
        let mut info = ModuleInfo::new(id, path, ast, file, source.into());
        info.exports = exports;
        registry.register(info);
        checker.set_module_registry_direct(registry);
    }
    let mut errors = checker.prepare_module_declarations(&module);
    checker.with_module_declarations(&module, |checker| {
        for item in &module.items {
            if let Err(error) = checker.check_item(item) {
                errors.push(error);
            }
        }
    });
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| error.to_string().into())
        .collect()
}

fn method(empty: &str) -> Text {
    format!(
        "implement<T> Checkout<T> {{
        fn project(&mut self, candidate: &Int) -> &mut T {{
            match &mut self.slot {{
                Slot.Ready(item) => item,
                Slot.Pair(_, second) => second,
                Slot.Empty => {empty},
            }}
        }}
    }}"
    )
    .into()
}

const CURSOR_PROTOCOL: &str = "
    public type MaybeItem<T> is Absent | Present(T);
    public type Cursor is protocol {
        type Item;
        fn poll(&mut self) -> MaybeItem<Self.Item>;
        fn finish(mut self) -> MaybeItem<Self.Item> { self.poll() }
    };
    public fn finish_public<I: Cursor>(cursor: I) -> MaybeItem<I.Item> { cursor.finish() }
";

const CURSOR_IMPLEMENTATIONS: &str = "
    mount core.prelude.{Cursor, MaybeItem, finish_public};
    type Stored is { item: &Int };
    implement Cursor for Stored {
        type Item = &Int;
        fn poll(&mut self) -> MaybeItem<&Int> { MaybeItem.Present(self.item) }
    }
    type Inline is { item: Int };
    implement Cursor for Inline {
        type Item = &Int;
        fn poll(&mut self) -> MaybeItem<&Int> { MaybeItem.Present(&self.item) }
    }
    type Override is { item: Int };
    implement Cursor for Override {
        type Item = &Int;
        fn poll(&mut self) -> MaybeItem<&Int> { MaybeItem.Present(&self.item) }
        fn finish(self) -> MaybeItem<&Int> { MaybeItem.Absent }
    }
    fn finish_cursor<I: Cursor>(cursor: I) -> MaybeItem<I.Item> { cursor.finish() }
    fn finish_via<I: Cursor>(cursor: I) -> MaybeItem<I.Item> { finish_cursor(cursor) }
";

fn assert_cursor_result(consumer: &str, expected: Option<&str>) {
    let source = format!("{CURSOR_IMPLEMENTATIONS} {consumer}");
    let errors = check_module(&source, Some(CURSOR_PROTOCOL));
    match expected {
        None => assert!(errors.is_empty(), "{consumer}: {errors:?}"),
        Some(binding) => assert!(
            errors.iter().any(|error| error.contains(binding) && error.contains("long enough")),
            "{consumer}: {errors:?}",
        ),
    }
}

#[test]
fn consuming_default_checks_the_selected_borrowing_method_in_its_declaring_module() {
    for (consumer, expected) in [
        ("fn keep(input: &Int) -> MaybeItem<&Int> { Stored { item: input }.finish() }", None),
        ("fn read_live(input: &mut Inline) -> MaybeItem<&Int> { input.poll() }", None),
        ("fn explicit(input: Override) -> MaybeItem<&Int> { input.finish() }", None),
        ("fn discard_owner(input: Inline) -> MaybeItem<&Int> { input.finish() }", Some("self")),
        ("fn short_input() -> MaybeItem<&Int> { let small=13; Stored { item: &small }.finish() }", Some("small")),
    ] {
        assert_cursor_result(consumer, expected);
    }
}

#[test]
fn generic_result_obligation_follows_selected_functions_and_stored_values() {
    for (consumer, expected) in [
        ("fn through(input: &Int) -> MaybeItem<&Int> { finish_via(Stored { item: input }) }", None),
        ("fn imported(input: &Int) -> MaybeItem<&Int> { finish_public(Stored { item: input }) }", None),
        ("fn explicit(input: Override) -> MaybeItem<&Int> { finish_via(input) }", None),
        ("fn discard_via(input: Inline) -> MaybeItem<&Int> { finish_via(input) }", Some("self")),
        ("fn discard_bound(input: Inline) -> MaybeItem<&Int> { let apply = finish_via; apply(input) }", Some("self")),
        ("fn discard_imported(input: Inline) -> MaybeItem<&Int> { finish_public(input) }", Some("self")),
    ] {
        assert_cursor_result(consumer, expected);
    }
}

const READ_AFTER: &str = "
    fn keep_checkout(owner: &Int) -> Checkout<Int> {
        let mut checkout: Checkout<Int> = Checkout { slot: Slot.Ready(5), owner: owner, count: 0 };
        { let short = 2; let value = *checkout.project(&short); }
        checkout
    }
";

fn assert_unknown_write(declarations: &str) {
    let errors = diagnostics(declarations, "");
    assert!(errors.is_empty(), "invalid declaration: {errors:?}");
    let errors = diagnostics(declarations, READ_AFTER);
    assert!(
        errors
            .iter()
            .any(|error| error.contains("cannot establish the lifetime")
                || error.contains("does not live long enough")),
        "expected a conservative mutable call in {declarations}: {errors:?}"
    );
}

#[test]
fn returning_each_borrowed_binder_preserves_the_checkout() {
    let errors = diagnostics(&method("panic(\"empty\")"), READ_AFTER);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn consuming_a_wrapper_retains_the_extracted_exclusive_loan() {
    let declarations = "
        type Number is { value: Int };
        type Parcel<T> is Full(T) | Empty;
        implement<T> Parcel<T> {
            fn extract(self) -> T {
                match self { Parcel.Full(item) => item, Parcel.Empty => panic(\"empty\") }
            }
        }
        fn lend(n: &mut Number) -> Parcel<&mut Int> { Parcel.Full(&mut n.value) }
    ";
    let separate = diagnostics(declarations, "
        fn inspect(mut a: Number, mut b: Number) -> Int {
            let first = lend(&mut a).extract();
            let second = lend(&mut b).extract();
            *first + *second
        }
    ");
    assert!(separate.is_empty(), "{separate:?}");
    let overlap = diagnostics(declarations, "
        fn inspect(mut n: Number) -> Int {
            let first = lend(&mut n).extract();
            let second = lend(&mut n).extract();
            *first + *second
        }
    ");
    assert!(
        overlap.iter().any(|error| error.contains("cannot borrow `n`")
            && (error.contains("conflicting borrows") || error.contains("already borrowed as mutable"))),
        "{overlap:?}",
    );
}

#[test]
fn returned_shared_references_keep_read_permission_at_each_tier() {
    for (tier, body) in [
        ("checked", "&checked self.value"),
        ("unsafe", "unsafe { &unsafe self.value }"),
    ] {
        let declaration = format!(
            "type Sample is {{ value: Int }};
             implement Sample {{ fn observe(&self) -> &{tier} Int {{ {body} }} }}"
        );
        for caller in [
            "fn read(owner: Sample) -> Int {
                let first = owner.observe(); let second = owner.observe();
                unsafe { *first + *second }
            }",
            "fn read(owner: Sample, inputs: &[Int]) {
                let _ = [unsafe { *first + *second } for item in inputs
                         let first = owner.observe() let second = owner.observe()];
            }",
        ] {
            let errors = check_module(&format!("{declaration} {caller}"), None);
            assert!(errors.is_empty(), "{tier}: {errors:?}");
        }
        let write = "fn write(mut owner: Sample) -> Int {
            let loan = owner.observe(); owner.value = 9; unsafe { *loan }
        }";
        let errors = check_module(&format!("{declaration} {write}"), None);
        assert!(errors.iter().any(|error| error.contains("borrow") && error.contains("owner")),
            "{tier}: {errors:?}");
        let escape = format!(
            "fn escape() -> &{tier} Int {{ let local = Sample {{ value: 1 }}; local.observe() }}"
        );
        let errors = check_module(&format!("{declaration} {escape}"), None);
        assert!(errors.iter().any(|error| error.contains("local") && error.contains("long enough")),
            "{tier}: {errors:?}");
    }
}

#[test]
fn exhaustive_returns_from_different_payload_positions_work_with_a_source_prelude() {
    let shapes = SHAPES.replace("Empty | ", "");
    let declaration = method("panic(\"empty\")").replace("Slot.Empty => panic(\"empty\"),", "");
    let errors = check_module(
        &format!("{shapes} {declaration} {READ_AFTER}"),
        Some("public fn panic(message: Text) -> ! { unreachable() }"),
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_raw_declaration_cannot_borrow_the_callers_builtin_over_its_own_prelude() {
    let source = format!("{SHAPES} {} {READ_AFTER}", method("panic(\"empty\")"));
    let errors = check_module(
        &source,
        Some("public fn panic(message: Text) -> ! { unreachable() }"),
    );
    assert!(
        errors
            .iter()
            .any(|error| error.contains("cannot establish the lifetime")),
        "{errors:?}"
    );
}

#[test]
fn returning_the_borrow_still_requires_the_checkout_to_live() {
    let errors = diagnostics(
        &method("panic(\"empty\")"),
        "
        fn escape(owner: &Int) -> &mut Int {
            let mut checkout = Checkout { slot: Slot.Ready(1), owner: owner, count: 0 };
            checkout.project(owner)
        }
    ",
    );
    assert!(
        errors
            .iter()
            .any(|error| error.contains("checkout") && error.contains("does not live long enough")),
        "{errors:?}"
    );
}

#[test]
fn terminal_spelling_does_not_authorize_user_code_or_argument_evaluation() {
    assert_unknown_write(&format!(
        "fn panic(message: Text) -> ! {{ unreachable() }} {}",
        method("panic(\"empty\")")
    ));
    assert_unknown_write(&format!(
        "fn message() -> Text {{ \"empty\" }} {}",
        method("panic(message())")
    ));
    assert_unknown_write(&method("panic({ self.count = 1; \"empty\" })"));
    assert_unknown_write(&method("{ self.count = 1; panic(\"empty\") }"));
}

#[test]
fn a_guard_and_an_active_destructor_keep_the_mutable_call_conservative() {
    let guarded = method("panic(\"empty\")").replace(
        "Slot.Empty =>",
        "Slot.Empty if { self.count = 1; true } => panic(\"guarded\"), Slot.Empty =>",
    );
    assert_unknown_write(&guarded);

    let cleanup = "static mut OBSERVED: Int = 0;
        type Drop is protocol { fn drop(&mut self); };
        type affine Pending is { count: Int };
        implement Drop for Pending { fn drop(&mut self) { OBSERVED = self.count; } }";
    let body = method("{ let pending = Pending { count: 1 }; panic(\"empty\") }");
    assert_unknown_write(&format!("{cleanup} {body}"));
}

#[test]
fn consuming_match_preserves_actual_returned_inputs() {
    let methods = |absent: &str| format!(r#"
        type Packet is Absent | Stored(&Text);
        fn relay(value: &Text) -> &Text {{ value }}
        implement Packet {{
            fn select(self, reason: &Text) -> &Text {{
                match self {{ Packet.Stored(value) => value, Packet.Absent => {absent}, }}
            }}
        }}
    "#);
    let caller = r#"fn select(packet: Packet) -> &Text {
        let short: Text = "reason";
        packet.select(&short)
    }"#;
    let positive = diagnostics(&methods("panic(reason)"), caller);
    assert!(positive.is_empty(), "{positive:?}");
    for arm in ["reason", "relay(reason)", "panic({ return reason; })"] {
        let errors = diagnostics(&methods(arm), caller);
        assert!(errors.iter().any(|message| message.contains("short")
            && message.contains("does not live long enough")), "{arm}: {errors:?}");
    }
    let local = diagnostics(&methods("panic(reason)"), r#"
        fn escape() -> &Text {
            let local: Text = "expires";
            Packet.Stored(&local).select("reason")
        }
    "#);
    assert!(local.iter().any(|message| message.contains("local")
        && message.contains("does not live long enough")), "{local:?}");
}

#[test]
fn concrete_protocol_member_preserves_the_declaring_sum() {
    let declarations = "
        type Other<T> is Empty | Ready(T) | Pair(Int, T);
        type Payload is protocol {
            fn poll(&mut self)->Slot<&Int>;
            fn wrap(source:&Int)->Slot<&Int>;
            fn decode(input:Slot<&Int>)->Int;
        };
        type Source is { value:&Int };
        implement Payload for Source {
            fn poll(&mut self)->Slot<&Int> { Slot.Ready(self.value) }
            fn wrap(source:&Int)->Slot<&Int> { Slot.Ready(source) }
            fn decode(input:Slot<&Int>)->Int {
                match input { Slot.Empty=>0, Slot.Ready(v)=>*v, Slot.Pair(_,v)=>*v, }
            }
        }
    ";
    let valid = diagnostics(declarations, "
        fn extract(mut source:Source)->Slot<&Int> { source.poll() }
        fn value(n:&Int)->Int { Source.decode(Source.wrap(n)) }
    ");
    assert!(valid.is_empty(), "{valid:?}");
    for (consumer, expected) in [
        ("fn local()->Slot<&Int> { let short=73; Source.wrap(&short) }", "short"),
        ("fn wrong(mut s:Source)->Other<&Int> { s.poll() }", "mismatch"),
        ("fn wrong(v:Other<&Int>)->Int { Source.decode(v) }", "mismatch"),
    ] {
        let errors = diagnostics(declarations, consumer);
        assert!(errors.iter().any(|message| message.contains(expected)), "{consumer}: {errors:?}");
    }
}

#[test]
fn returned_slice_elements_and_ranges_follow_the_borrowed_backing_storage() {
    let record = "type Window is { data: &[Int], step: Int };";
    for caller in [
        "fn read(w: Window, i: Int) -> &Int { &w.data[i] }",
        "fn read(w: Window) -> &[Int] { &w.data[1..3] }",
        "fn read(xs: &[Int]) -> &Int { let w = Window { data: xs, step: 0 }; &w.data[0] }",
        "fn read(w: &Window) -> &Int { &w.data[0] }",
    ] {
        let errors = check_module(&format!("{record} {caller}"), None);
        assert!(errors.is_empty(), "{caller}: {errors:?}");
    }

    for caller in [
        "fn leak() -> &Int { let short = [2,3]; let w = Window { data: &short[..], step: 0 }; &w.data[0] }",
        "fn leak(w: Window) -> &&[Int] { &w.data }",
        "fn leak(xs: &[Int]) -> &Int { let short = [2,3]; let mut w = Window { data: xs, step: 0 }; w.data = &short[..]; &w.data[0] }",
        "fn leak(xs: &[Int], change: fn(&mut Window, &[Int])) -> &Int { let short = [2,3]; let mut w = Window { data: xs, step: 0 }; change(&mut w, &short[..]); &w.data[0] }",
        "fn bad() -> Int { let mut buf = [1,2]; let w = Window { data: &buf[..], step: 0 }; let held = &w.data[0]; buf[0] = 9; *held }",
    ] {
        let errors = check_module(&format!("{record} {caller}"), None);
        assert!(errors.iter().any(|e| e.contains("long enough") || e.contains("conflicting borrows") || e.contains("lifetime")), "{caller}: {errors:?}");
    }
}

#[test]
fn cursor_results_keep_every_returning_branch_and_source_place() {
    let declarations = "type Event<T> is End | Value(T);
        type Cursor is { data: &[Int], step: Int };
        type Advance is protocol { fn advance(&mut self) -> Event<&Int>; };";
    let read = "fn read(mut c: Cursor) -> Event<&Int> { c.advance() }";
    for (body, accepted) in [
        ("if self.step == 1 { return Event.End; } if self.step == 2 { return Event.Value(&self.data[1]); }
          self.step += 1; Event.Value(&self.data[0])", true),
        ("if self.step == 1 { return Event.Value(&self.step); } self.step += 1; Event.Value(&self.data[0])", false),
        ("if self.step == 1 { return Event.Value(&self.data[0]); } self.step += 1; Event.Value(&self.step)", false),
    ] {
        let source = format!("{declarations} implement Advance for Cursor {{ fn advance(&mut self) -> Event<&Int> {{ {body} }} }} {read}");
        let errors = check_module(&source, None);
        if accepted {
            assert!(errors.is_empty(), "{body}: {errors:?}");
        } else {
            assert!(errors.iter().any(|e| e.contains("long enough")), "{body}: {errors:?}");
        }
    }
}

#[test]
fn forwarding_a_selected_cursor_method_preserves_the_source_of_its_item() {
    let declarations = "
        type Event<T> is End | Value(T);
        type Cursor is { input: &Int, marker: Int };
        type Wrapper is { cursor: Cursor };
        type Advance is protocol { fn advance(&mut self) -> Event<&Int>; };
        implement Advance for Wrapper {
            fn advance(&mut self) -> Event<&Int> { self.cursor.advance() }
        }";
    let from_input = "
        fn read(input: &Int) -> Event<&Int> {
            let mut cursor = Wrapper { cursor: Cursor { input, marker: 0 } };
            cursor.advance()
        }";
    let from_local = "
        fn read() -> Event<&Int> {
            let input = 9;
            let mut cursor = Wrapper { cursor: Cursor { input: &input, marker: 0 } };
            cursor.advance()
        }";
    let stored = "if self.marker > 0 { return Event.End; }
                  self.marker += 1; Event.Value(self.input)";
    let cases = [
        (stored, from_input, None),
        (stored, from_local, Some("input")),
        ("Event.Value(&self.marker)", from_input, Some("cursor")),
        ("if self.marker == 0 { Event.Value(self.input) } else { Event.Value(&self.marker) }",
         from_input, Some("cursor")),
    ];
    for (body, caller, rejected_binding) in cases {
        let source = format!("{declarations} implement Advance for Cursor {{
            fn advance(&mut self) -> Event<&Int> {{ {body} }}
        }} {caller}");
        let errors = check_module(&source, None);
        match rejected_binding {
            None => assert!(errors.is_empty(), "{body}: {errors:?}"),
            Some(binding) => assert!(
                errors.iter().any(|e| e.contains(binding) && e.contains("long enough")),
                "{body}: {errors:?}"
            ),
        }
    }
}

#[test]
fn a_command_keeps_the_captures_of_its_selected_callback() {
    let declaring = "
        type Job is Idle | Run(fn() -> Int);
        type Producer is protocol { fn command(&self) -> Job; };
        type Model is { n:Int, prior:&Int };
        fn chosen() -> Int { 73 }
    ";
    let escape = "fn run(input:&Int) -> Job { let local=Model {n:31, prior:input}; local.command() }";
    for (body, allowed) in [
        ("Job.Run(chosen)", true),
        ("Job.Run(|| 73)", true),
        ("let n=self.n; Job.Run(move || n)", true),
        ("let saved=self.prior; Job.Run(move || *saved)", true),
        ("let n=self.n; let saved=self.prior; Job.Run(move || n+*saved)", true),
        ("let held=&self.n; Job.Run(move || *held)", false),
        ("let n=self.n; let held=&self.n; Job.Run(move || n+*held)", false),
        ("let held=&self.n; let chosen:fn()->Int=move || *held; Job.Run(chosen)", false),
    ] {
        let source = format!("{declaring} implement Producer for Model {{ fn command(&self) -> Job {{ {body} }} }} {escape}");
        let errors = check_module(&source, None);
        if allowed {
            assert!(errors.is_empty(), "{body}: {errors:?}");
        } else {
            assert!(errors.iter().any(|e| e.contains("local") && e.contains("long enough")), "{body}: {errors:?}");
        }
    }
}

#[test]
fn a_command_holding_a_field_keeps_its_shared_borrow_live() {
    let source = "
        type Job is Idle | Run(fn() -> Int);
        type Model is { n:Int };
        implement Model {
            fn command(&self) -> Job { let n=&self.n; Job.Run(move || *n) }
        }
        fn overlap() -> Int {
            let mut model=Model {n:73};
            let job=model.command();
            model.n=42;
            match job { Job.Run(callback) => callback(), _ => 0 }
        }";
    let errors = check_module(source, None);
    assert!(errors.iter().any(|e| e.contains("borrow") && e.contains("model")), "{errors:?}");
}

#[test]
fn selecting_a_module_function_preserves_the_payloads_callable_contract() {
    let source = "
        type Job is Idle | Run(fn() -> Int);
        type Model is { n:Int };
        async fn work() -> Int { 73 }
        implement Model { fn command(&self) -> Job { Job.Run(work) } }
        fn run() -> Job { let local=Model {n:31}; local.command() }";
    let errors = check_module(source, None);
    assert!(errors.iter().any(|e| e.contains("Async") && e.contains("mismatch")), "{errors:?}");
}
