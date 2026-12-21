//! T1805: an owning aggregate receives the source obligation before cleanup.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;
use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
};

const DECLARATIONS: &str = r#"
mount core.base.protocols.Drop;
type Count is { value: Int };
type affine Handle is { counter: &mut Count, digit: Int };
implement Drop for Handle {
    fn drop(&mut self) { self.counter.value = self.counter.value * 10 + self.digit; }
}
type Holder is { handle: Handle };
type Stream is Plain(Handle) | Empty;
implement Drop for Stream {
    fn drop(&mut self) {
        match &mut self { Stream.Plain(value) => value.drop(), Stream.Empty => {} }
    }
}
type Named is Held { handle: Handle } | Empty;
implement Drop for Named {
    fn drop(&mut self) {
        match &mut self { Named.Held { handle } => handle.drop(), Named.Empty => {} }
    }
}
"#;

fn try_compile(body: &str, bootstrap: bool) -> Result<VbcModule, verum_vbc::codegen::CodegenError> {
    let ast = Parser::new(&format!("{DECLARATIONS}\n{body}"))
        .parse_module()
        .expect("source grammar");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("aggregate_transfer"));
    canonical_drop::initialize(&mut codegen);
    if bootstrap {
        codegen.collect_unit_declarations(&[&ast])?;
        codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)?;
        codegen.finalize_module_from_state()
    } else {
        codegen.compile_additional_module(&ast)
    }
}
fn compile(body: &str, bootstrap: bool) -> VbcModule {
    try_compile(body, bootstrap).unwrap()
}
fn run(body: &str, bootstrap: bool) -> i64 {
    let mut module = compile(body, bootstrap);
    // Ownership must survive transport and removal of optional observations.
    for function in &mut module.functions {
        function.value_uses = None;
    }
    let module = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    let probe = module
        .find_function_by_name("aggregate_transfer.probe")
        .unwrap();
    Interpreter::new(Arc::new(module))
        .execute_function(probe)
        .unwrap()
        .as_i64()
}

#[test]
fn record_destructuring_retires_each_owner_once() {
    let source = include_str!("fixtures/affine_record_destructure.vr");
    for bootstrap in [false, true] {
        let module = compile(source, bootstrap);
        let bytes = serialize_module(&module).unwrap();
        let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        for (kind, image) in [("source", module), ("wire", wire)] {
            let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
            vm.run_global_ctors().unwrap();
            for name in [
                "probe_omitted_sibling",
                "probe_named",
                "probe_borrowed",
                "probe_fresh",
                "probe_unwind",
                "probe_nested_transfer",
                "probe_mixed_nested_borrow",
                "probe_borrowed_subtree",
                "probe_sibling_subtrees",
                "probe_nested_unwind",
            ] {
                let entry = vm
                    .module()
                    .find_function_by_name(&format!("aggregate_transfer.{name}"))
                    .unwrap();
                let result = vm.execute_function(entry).unwrap();
                assert_eq!(result.try_as_i64(), Some(1), "{kind} {name} bootstrap={bootstrap}");
            }
        }
    }
}

#[test]
fn returned_aggregate_keeps_socket_like_resource_alive_until_owner_cleanup() {
    for (ty, constructor) in [
        ("Holder", "Holder { handle }"),
        ("Holder", "Holder { handle: (handle) }"),
        ("Holder", "Holder(handle)"),
        ("Stream", "Stream.Plain(handle)"),
        ("Stream", "Plain(handle)"),
        ("Named", "Named.Held { handle }"),
        ("Named", "Named.Held { handle: (handle) }"),
    ] {
        for annotation in ["", ": Handle"] {
            let source = format!(
                r#"
fn open(counter: &mut Count) -> {ty} {{
    let handle{annotation} = Handle {{ counter, digit: 7 }};
    let owner: {ty} = {constructor};
    owner
}}
fn probe() -> Int {{
    let mut counter = Count {{ value: 0 }};
    {{ let owner: {ty} = open(&mut counter); if counter.value != 0 {{ return 99; }} }}
    counter.value
}}
"#
            );
            for bootstrap in [false, true] {
                assert_eq!(
                    run(&source, bootstrap),
                    7,
                    "{ty}, {constructor}, {annotation}, bootstrap={bootstrap}"
                );
            }
        }
    }
}

#[test]
fn replacing_an_affine_referent_retires_each_owner_exactly_once() {
    let source = include_str!("fixtures/referent_replacement.vr");
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 733, "bootstrap={bootstrap}");
    }
}

#[test]
fn generic_exchange_installs_an_owner_independent_of_the_callee_frame() {
    let source = r#"
        fn exchange<T>(slot: &mut T, value: T) -> T { @intrinsic("replace", slot, value) }
        fn probe() -> Int {
            let mut first = Count { value: 0 };
            let mut second = Count { value: 0 };
            {
                let mut current = Handle { counter: &mut first, digit: 7 };
                let next = Handle { counter: &mut second, digit: 3 };
                let old = exchange(&mut current, next);
                if old.digit != 7 || current.digit != 3 { return 0; }
                if first.value != 0 || second.value != 0 { return 0; }
            }
            first.value * 10 + second.value
        }
    "#;
    for bootstrap in [false, true] { assert_eq!(run(source, bootstrap), 73); }
}

#[test]
fn aggregate_transfer_clears_only_the_executed_branch() {
    for flag in ["true", "false"] {
        let source = format!(
            r#"
fn probe() -> Int {{
    let mut counter = Count {{ value: 0 }};
    {{
        let handle: Handle = Handle {{ counter: &mut counter, digit: 3 }};
        if {flag} {{ let owner: Holder = Holder {{ handle }}; }}
    }}
    counter.value
}}
"#
        );
        for bootstrap in [false, true] {
            assert_eq!(run(&source, bootstrap), 3);
        }
    }
}

#[test]
fn explicit_return_can_transfer_into_a_fresh_aggregate() {
    for (ty, constructor) in [
        ("Holder", "Holder { handle }"),
        ("Stream", "Stream.Plain(handle)"),
    ] {
        let source = format!(
            r#"
fn open(counter: &mut Count) -> {ty} {{
    let before: Handle = Handle {{ counter, digit: 1 }};
    let handle: Handle = Handle {{ counter, digit: 5 }};
    let after: Handle = Handle {{ counter, digit: 2 }};
    return {constructor};
}}
fn probe() -> Int {{
    let mut counter = Count {{ value: 0 }};
    {{ let owner: {ty} = open(&mut counter); if counter.value != 21 {{ return 99; }} }}
    counter.value
}}
"#
        );
        for bootstrap in [false, true] {
            assert_eq!(run(&source, bootstrap), 215);
        }
    }
}

#[test]
fn borrowed_fields_never_acquire_the_referents_cleanup() {
    let source = r#"
type Borrower is { handle: &Handle };
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let handle: Handle = Handle { counter: &mut counter, digit: 6 };
        { let borrower = Borrower { handle: &handle }; }
        if counter.value != 0 { return 99; }
    }
    counter.value
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 6);
    }
}

#[test]
fn each_variant_argument_transfers_once() {
    let source = r#"
type Pair is Both(Handle, Handle);
implement Drop for Pair {
    fn drop(&mut self) {
        match &mut self { Pair.Both(left, right) => { left.drop(); right.drop(); } }
    }
}
fn open(counter: &mut Count) -> Pair {
    let first = Handle { counter, digit: 1 };
    let second = Handle { counter, digit: 2 };
    Pair.Both(first, second)
}
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    { let pair: Pair = open(&mut counter); if counter.value != 0 { return 99; } }
    counter.value
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 12);
    }
}

#[test]
fn ordinary_record_fields_still_copy_the_source_value() {
    let source = r#"
type Ordinary is { counter: &mut Count };
implement Drop for Ordinary { fn drop(&mut self) { self.counter.value += 1; } }
type PlainOwner is { handle: Ordinary };
fn probe() -> Int {
    let mut counter = Count { value: 0 };
    {
        let handle = Ordinary { counter: &mut counter };
        { let owner = PlainOwner { handle }; }
        if counter.value != 1 { return 99; }
    }
    counter.value
}
"#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 2);
    }
}

#[test]
fn nested_temporary_fields_transfer_separately_and_drop_the_remaining_sibling() {
    let source = r#"
        type Slot<T> is Full(T) | Empty;
        type Packet<T> is Pair((Slot<T>, Slot<T>));
        fn packet<T>(one: T, two: T) -> Packet<T> {
            Packet.Pair((Slot.Full(one), Slot.Full(two)))
        }
        fn dispose<T>(value: T) {}
        fn consume<T>(one: T, two: T) {
            match packet(one, two) {
                Packet.Pair((Slot.Full(first), _)) => { dispose(first); },
                _ => {},
            }
        }
        fn probe() -> Int {
            let mut first = Count { value: 0 };
            let mut second = Count { value: 0 };
            let a = Handle { counter: &mut first, digit: 1 };
            let b = Handle { counter: &mut second, digit: 2 };
            consume(a, b);
            first.value * 10 + second.value
        }
    "#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 12);
    }
}

#[test]
fn returning_a_fresh_local_sum_hands_off_one_field_and_retires_its_sibling() {
    let source = r#"
        type Packet is Full(Handle, Handle) | Empty;
        fn produce(first: Handle, second: Handle) -> (Packet, Bool) {
            (Packet.Full(first, second), true)
        }
        fn select(first: Handle, second: Handle) -> Holder {
            let (packet, _) = produce(first, second);
            match packet {
                Packet.Full(chosen, _) => Holder { handle: chosen },
                Packet.Empty => panic("empty packet"),
            }
        }
        fn probe() -> Int {
            let mut first = Count { value: 0 };
            let mut second = Count { value: 0 };
            {
                let kept = select(Handle {counter: &mut first, digit: 7}, Handle {counter: &mut second, digit: 3});
                if first.value != 0 || second.value != 3 || kept.handle.digit != 7 { return -1; }
            }
            first.value * 10 + second.value
        }
    "#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 73);
    }
}

#[test]
fn a_loan_of_a_local_sum_prevents_its_payload_from_being_detached() {
    let source = r#"
        type Packet is Full(Handle) | Empty;
        fn produce(value: Handle) -> Packet { Packet.Full(value) }
        fn select(value: Handle) -> Holder {
            let packet = produce(value);
            let alias = &packet;
            match packet {
                Packet.Full(chosen) => Holder { handle: chosen },
                Packet.Empty => panic("empty packet"),
            }
        }
    "#;
    for bootstrap in [false, true] {
        let error = try_compile(source, bootstrap).expect_err("an observed owner cannot be detached");
        assert!(error.to_string().contains("exclusive value still owned by the scrutinee"), "{error}");
    }
}

#[test]
fn destructuring_an_applied_record_keeps_its_borrowed_owner_alive() {
    for (pattern, binding) in [("target", "target"), ("target: borrowed", "borrowed")] {
        let source = format!(r#"
            type Owner<T> is {{ value: T }};
            type affine Ticket<T> is {{ target: &Owner<T>, serial: Int }};
            implement<T> Ticket<T> {{
                fn consume(self) -> Int {{
                    let Ticket {{ {pattern}, serial }} = self;
                    {binding}.value;
                    serial
                }}
            }}
            fn probe() -> Int {{
                let original = Owner {{ value: 70 }};
                let ticket = Ticket {{ target: &original, serial: 3 }};
                let serial = ticket.consume();
                original.value + serial
            }}
        "#);
        for bootstrap in [false, true] {
            assert_eq!(run(&source, bootstrap), 73);
        }
    }
}

#[test]
fn an_owned_await_output_transfers_the_selected_field_and_drops_its_sibling() {
    let source = r#"
        type Packet is Full((Handle, Handle)) | Empty;
        async fn accept(first: Handle, second: Handle) -> Packet {
            Packet.Full((first, second))
        }
        fn receive(value: Handle) {}
        async fn probe() -> Int {
            let mut first = Count { value: 0 };
            let mut second = Count { value: 0 };
            let a = Handle { counter: &mut first, digit: 1 };
            let b = Handle { counter: &mut second, digit: 2 };
            match accept(a, b).await {
                Packet.Full((handle, _)) => receive(handle),
                Packet.Empty => {},
            }
            first.value * 10 + second.value
        }
    "#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 12);
    }
}

#[test]
fn a_borrowed_await_output_keeps_its_exclusive_field() {
    let source = r#"
        type Packet is Full(Handle) | Empty;
        async fn inspect(packet: &Packet) -> &Packet { packet }
        fn receive(handle: Handle) {}
        async fn consume(packet: &Packet) {
            match inspect(packet).await {
                Packet.Full(handle) => receive(*handle),
                Packet.Empty => {},
            }
        }
    "#;
    for bootstrap in [false, true] {
        let error = try_compile(source, bootstrap).expect_err("borrowed field cannot transfer");
        assert!(error.to_string().contains("exclusive"), "{error}");
    }
}

#[test]
fn a_spawned_owner_survives_its_match_and_drops_once_after_observation() {
    let source = r#"
        type Packet is Full((Handle, Handle)) | Empty;
        fn packet(one: Handle, two: Handle) -> Packet { Packet.Full((one, two)) }
        async fn probe() -> Int {
            let mut first = Count { value: 0 };
            let mut second = Count { value: 0 };
            let a = Handle { counter: &mut first, digit: 7 };
            let b = Handle { counter: &mut second, digit: 3 };
            let task = match packet(a, b) {
                Packet.Full((selected, _)) => spawn { selected.digit },
                Packet.Empty => spawn { 0 },
            };
            if first.value != 0 || second.value != 3 { return -1; }
            let digit = task.await;
            if digit != 7 { return -2; }
            first.value * 10 + second.value
        }
    "#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 73);
    }
}

#[test]
fn a_spawned_reference_observes_the_referent_until_its_owner_drops_it() {
    let source = r#"
        async fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let owner = Handle { counter: &mut count, digit: 7 };
                let borrowed = &owner;
                let task = spawn { borrowed.digit };
                let digit = task.await;
                if digit != 7 || count.value != 0 { return -1; }
            }
            count.value
        }
    "#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 7);
    }
}

#[test]
fn a_direct_spawn_moves_an_owned_argument_and_observes_a_borrowed_one() {
    let source = r#"
        fn observe(handle: &Handle) -> Int { handle.digit }
        fn consume(handle: Handle) -> Int { handle.digit }
        async fn probe() -> Int {
            let mut count = Count { value: 0 };
            let handle = Handle { counter: &mut count, digit: 7 };
            let borrowed = spawn observe(&handle);
            if borrowed.await != 7 || count.value != 0 { return -1; }
            let owned = spawn consume(handle);
            if count.value != 0 { return -2; }
            let digit = owned.await;
            count.value * 10 + digit
        }
    "#;
    for bootstrap in [false, true] {
        assert_eq!(run(source, bootstrap), 77);
    }
}

#[test]
fn destructuring_the_only_affine_field_moves_cleanup_to_the_returned_owner() {
    let body = r#"
        type Wrapped<T> is { item: T };
        implement<T> Wrapped<T> {
            fn unwrap(self) -> T { let Wrapped { item } = self; item }
        }
        fn probe() -> Int {
            let mut counter = Count { value: 0 };
            {
                let held: Wrapped<Handle> = Wrapped { item: Handle { counter: &mut counter, digit: 7 } };
                let moved: Handle = held.unwrap();
                if counter.value != 0 { return 99; }
            }
            counter.value
        }"#;
    let source = compile(body, true);
    let wire = verum_vbc::deserialize::deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let probe = module.find_function_by_name("aggregate_transfer.probe").unwrap();
        let value = Interpreter::try_new_validated(Arc::new(module)).unwrap().execute_function(probe).unwrap();
        assert_eq!(value.try_as_i64(), Some(7));
    }
}

#[test]
fn named_owned_affine_tuple_transfers_each_constituent_once() {
    let body = r#"
        type PairAlias<T> is T;
        fn make_pair(a: &mut Count, b: &mut Count) -> (Handle, Handle) {
            (Handle { counter: a, digit: 7 }, Handle { counter: b, digit: 3 })
        }
        fn take_param(entry: (Handle, Handle)) -> Int {
            let (first, second) = entry;
            first.digit * 10 + second.digit
        }
        fn explode_tuple(entry: (Handle, Handle)) {
            let (kept, _) = entry;
            if kept.digit == 7 { @intrinsic("panic_impl", "tuple unwind", "tuples", 1, 0); }
        }
        fn probe_named() -> Int {
            let mut a = Count { value: 0 };
            let mut b = Count { value: 0 };
            {
                let entry = make_pair(&mut a, &mut b);
                {
                    let (key, value) = entry;
                    if key.digit != 7 || value.digit != 3 || a.value != 0 || b.value != 0 { return -1; }
                }
                if a.value != 7 || b.value != 3 { return -2; }
            }
            if a.value == 7 && b.value == 3 { 73 } else { -3 }
        }
        fn probe_alias_and_fresh() -> Int {
            let mut a = Count { value: 0 };
            let mut b = Count { value: 0 };
            {
                let entry: PairAlias<(Handle, Handle)> = make_pair(&mut a, &mut b);
                let (key, value): (Handle, Handle) = entry;
                if key.digit != 7 || value.digit != 3 || a.value != 0 || b.value != 0 { return -1; }
            }
            if a.value != 7 || b.value != 3 { return -2; }
            let mut c = Count { value: 0 };
            let mut d = Count { value: 0 };
            {
                let (k, v) = make_pair(&mut c, &mut d);
                if k.digit != 7 || v.digit != 3 || c.value != 0 || d.value != 0 { return -3; }
            }
            if c.value == 7 && d.value == 3 { 73 } else { -4 }
        }
        fn probe_param_and_mixed() -> Int {
            let mut a = Count { value: 0 };
            let mut b = Count { value: 0 };
            let digits = take_param(make_pair(&mut a, &mut b));
            if digits != 73 || a.value != 7 || b.value != 3 { return -1; }
            let mut c = Count { value: 0 };
            {
                let mixed: (Int, Handle) = (70, Handle { counter: &mut c, digit: 3 });
                let (n, h) = mixed;
                if n != 70 || h.digit != 3 || c.value != 0 { return -2; }
            }
            if c.value != 3 { return -3; }
            let mut d = Count { value: 0 };
            {
                let labeled: (Text, Handle) = ("key", Handle { counter: &mut d, digit: 9 });
                let (label, h) = labeled;
                if label != "key" || h.digit != 9 || d.value != 0 { return -4; }
            }
            if d.value == 9 { 73 } else { -5 }
        }
        fn probe_partial_branch_shadow_and_unwind() -> Int {
            let mut a = Count { value: 0 };
            let mut b = Count { value: 0 };
            {
                let entry = make_pair(&mut a, &mut b);
                {
                    let (kept, _) = entry;
                    if kept.digit != 7 || a.value != 0 || b.value != 0 { return -1; }
                }
                if a.value != 7 || b.value != 0 { return -2; }
            }
            if a.value != 7 || b.value != 3 { return -3; }

            let mut c = Count { value: 0 };
            let mut d = Count { value: 0 };
            {
                let entry = make_pair(&mut c, &mut d);
                if false {
                    let (x, y) = entry;
                    if x.digit == y.digit { return -4; }
                }
                if c.value != 0 || d.value != 0 { return -5; }
            }
            if c.value != 7 || d.value != 3 { return -6; }

            let mut e = Count { value: 0 };
            let mut f = Count { value: 0 };
            {
                let entry = make_pair(&mut e, &mut f);
                let (entry, second) = entry;
                if entry.digit != 7 || second.digit != 3 || e.value != 0 || f.value != 0 { return -7; }
            }
            if e.value != 7 || f.value != 3 { return -8; }

            let mut g = Count { value: 0 };
            let mut h = Count { value: 0 };
            let caught = try { explode_tuple(make_pair(&mut g, &mut h)); false } recover |_| { true };
            if !caught || g.value != 7 || h.value != 3 { return -9; }

            let copy_pair = (70, 3);
            let (p, q) = copy_pair;
            let (r, s) = copy_pair;
            if p + q == 73 && r + s == 73 { 73 } else { -10 }
        }
    "#;
    for bootstrap in [false, true] {
        let source = compile(body, bootstrap);
        let wire = verum_vbc::deserialize::deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
        for (stage, image) in [("source", source), ("wire", wire)] {
            let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
            vm.run_global_ctors().unwrap();
            for name in [
                "probe_named",
                "probe_alias_and_fresh",
                "probe_param_and_mixed",
                "probe_partial_branch_shadow_and_unwind",
            ] {
                let entry = vm
                    .module()
                    .find_function_by_name(&format!("aggregate_transfer.{name}"))
                    .unwrap();
                let value = vm.execute_function(entry).unwrap_or_else(|e| {
                    panic!("{stage} {name} bootstrap={bootstrap}: {e:?}")
                });
                assert_eq!(value.try_as_i64(), Some(73), "{stage} {name} bootstrap={bootstrap}");
            }
        }
    }
}

#[test]
fn borrowed_field_and_deref_affine_tuple_destructuring_remain_rejected() {
    let cases = [
        (
            "deref_shared_borrow",
            r#"
            fn probe() -> Int {
                let mut a = Count { value: 0 };
                let mut b = Count { value: 0 };
                let entry = (Handle { counter: &mut a, digit: 7 }, Handle { counter: &mut b, digit: 3 });
                let borrowed = &entry;
                let (x, y) = *borrowed;
                x.digit + y.digit
            }
            "#,
        ),
        (
            "field_move",
            r#"
            type BoxedPair is { pair: (Handle, Handle) };
            fn probe() -> Int {
                let mut a = Count { value: 0 };
                let mut b = Count { value: 0 };
                let box_pair = BoxedPair {
                    pair: (Handle { counter: &mut a, digit: 7 }, Handle { counter: &mut b, digit: 3 }),
                };
                let (x, y) = box_pair.pair;
                x.digit + y.digit
            }
            "#,
        ),
    ];
    for (name, body) in cases {
        for bootstrap in [false, true] {
            let result = try_compile(body, bootstrap);
            match result {
                Err(_) => {}
                Ok(module) => {
                    let wire = verum_vbc::deserialize::deserialize_module_validated(
                        &serialize_module(&module).unwrap(),
                    )
                    .unwrap();
                    let probe = wire.find_function_by_name("aggregate_transfer.probe").unwrap();
                    let err = Interpreter::try_new_validated(Arc::new(wire))
                        .unwrap()
                        .execute_function(probe)
                        .expect_err(&format!("{name} bootstrap={bootstrap} must fail"));
                    assert!(
                        format!("{err:?}").contains("InvalidOperand") || format!("{err}").contains("clone") || format!("{err}").contains("exclusive"),
                        "{name}: unexpected error {err:?}"
                    );
                }
            }
        }
    }
}
