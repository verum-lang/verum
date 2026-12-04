//! Source copies preserve owned children across mutation and lexical cleanup.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn run(source: &str) {
    for unit in [false, true] {
        let ast = Parser::new(source).parse_module().expect("source grammar");
        let mut compiler = VbcCodegen::with_config(CodegenConfig::new("nested"));
        canonical_drop::initialize(&mut compiler);
        let module = if unit {
            compiler.collect_unit_declarations(&[&ast]).unwrap();
            compiler.compile_unit_items(&[&ast], ItemFailurePolicy::Strict).unwrap();
            compiler.finalize_module_from_state().unwrap()
        } else {
            compiler.compile_additional_module(&ast).unwrap()
        };
        let decoded = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        for (route, module) in [("source", module), ("wire", decoded)] {
            let entry = module.find_function_by_name("nested.probe").unwrap();
            let mut interpreter = Interpreter::try_new_validated(module.into()).unwrap();
            interpreter.run_global_ctors().expect("program initialization");
            let value = interpreter.execute_function(entry).unwrap();
            assert_eq!(value.try_as_i64(), Some(73), "unit={unit}, route={route}");
        }
    }
}

#[test]
fn a_nested_sum_payload_survives_destruction_of_its_original() {
    run(r#"
        mount core.base.protocols.Drop;
        type Leaf is { value: Int };
        type Branch is { leaf: Leaf };
        implement Drop for Branch { fn drop(&mut self) { self.leaf.value = 0; } }
        type Choice<T> is Empty | Value(T);
        fn produce() -> Choice<Branch> {
            let original = Branch { leaf: Leaf { value: 73 } };
            Choice.Value(original)
        }
        fn probe() -> Int {
            match produce() { Choice.Value(branch) => branch.leaf.value, _ => 0 }
        }
    "#);
}

#[test]
fn text_payload_copies_survive_the_original_parameter_cleanup() {
    for forward in [
        "Choice.Value(text)",
        "{ let saved = text; Choice.Value(saved) }",
        "{ let record = Message { payload: text }; Choice.Value(record.payload) }",
        "Choice.Value(identity(text))",
    ] {
        run(&format!(r#"
            type Message is {{ payload: Text }};
            type Choice is Empty | Value(Text);
            fn identity(value: Text) -> Text {{ value }}
            fn forward(value: Choice) -> Choice {{
                match value {{ Choice.Value(text) => {forward}, _ => Choice.Empty }}
            }}
            fn probe() -> Int {{
                let original = Choice.Value("independent owned payload");
                let result = forward(original);
                let retained = match original {{
                    Choice.Value(text) => text == "independent owned payload", _ => false
                }};
                match result {{
                    Choice.Value(text) => if retained && text == "independent owned payload" {{73}} else {{0}},
                    _ => 0,
                }}
            }}
        "#));
    }
}

#[test]
fn a_sum_destructor_observes_its_original_field_after_matching_a_temporary() {
    run(r#"
        mount core.base.protocols.Drop;
        type Packet is Empty | Data(Text);
        implement Drop for Packet {
            fn drop(&mut self) {
                match self {
                    Packet.Data(text) => assert(text.len() == 12),
                    _ => {},
                }
            }
        }
        fn packet() -> Packet { Packet.Data("payload text") }
        fn extract() -> Text {
            match packet() { Packet.Data(text) => text, _ => "" }
        }
        fn probe() -> Int {
            let text = extract();
            if text == "payload text" { 73 } else { 0 }
        }
    "#);
}

#[test]
fn forwarding_a_field_from_a_named_sum_preserves_both_values() {
    run(r#"
        type Packet is Empty | Data(Text);
        fn probe() -> Int {
            let owner = Packet.Data("payload text");
            let result = match owner { Packet.Data(text) => text, _ => "" };
            match owner {
                Packet.Data(original) => if original == result && result == "payload text" { 73 } else { 0 },
                _ => 0,
            }
        }
    "#);
}

#[test]
fn returning_an_owned_generic_sum_transfers_only_the_selected_field() {
    run(include_str!("fixtures/return_sum_parameter.vr"));
}

#[test]
fn a_destructor_borrowing_the_match_parameter_observes_the_original_payload() {
    run(r#"
        mount core.base.protocols.Drop;
        type Packet is Empty | Data(Text);
        fn intact(input: &Packet) -> Bool {
            match input { Packet.Data(text) => text == "payload text", _ => false }
        }
        type Witness is { owner: &Packet };
        implement Drop for Witness {
            fn drop(&mut self) { assert(intact(self.owner)); }
        }
        fn extract(input: Packet) -> Text {
            let witness = Witness { owner: &input };
            match input { Packet.Data(text) => text, _ => "" }
        }
        fn probe() -> Int {
            if extract(Packet.Data("payload text")) == "payload text" { 73 } else { 0 }
        }
    "#);
}

#[test]
fn a_guard_that_publishes_a_payload_loan_preserves_its_owner_on_fallthrough() {
    let source = r#"
        type affine Ticket is { value: Int };
        type Packet is Empty | Data(Ticket);
        type Shelf is Empty | Loan(&Ticket);
        fn remember(slot: &mut Shelf, value: &Ticket) -> Bool {
            *slot = Shelf.Loan(value);
            false
        }
        fn extract(input: Packet, slot: &mut Shelf) -> Ticket {
            match input {
                Packet.Data(ticket) if remember(slot, &ticket) => Ticket { value: 0 },
                Packet.Data(ticket) => ticket,
                _ => Ticket { value: 0 },
            }
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let error = VbcCodegen::new().compile_module(&ast).expect_err("an observed owner remains live");
    assert!(error.to_string().contains("still owned by the scrutinee"), "{error}");
}

#[test]
fn a_consuming_call_takes_only_its_selected_temporary_field_on_that_edge() {
    run(r#"
        mount core.base.protocols.Drop;
        static mut dropped: Int = 0;
        type affine Ticket is { weight:Int };
        implement Drop for Ticket { fn drop(&mut self) { dropped = dropped + self.weight; } }
        type Batch is Empty | Pair(Ticket, Ticket);
        fn fresh()->Batch { Batch.Pair(Ticket {weight:7}, Ticket {weight:66}) }
        fn finish(value:Ticket) { assert_eq(value.weight,7); }
        fn route(take:Bool) {
            match fresh() {
                Batch.Pair(ticket, _) => {
                    if take { finish(ticket); assert_eq(dropped,7); }
                    else { assert_eq(ticket.weight,7); assert_eq(dropped,0); }
                },
                Batch.Empty => panic("expected pair"),
            };
        }
        fn probe()->Int {
            route(true);
            assert_eq(dropped,73);
            dropped=0;
            route(false);
            dropped
        }
    "#);
}

#[test]
fn an_early_return_hands_off_one_temporary_field_and_drops_its_sibling() {
    run(r#"
        mount core.base.protocols.Drop;
        static mut dropped: Int = 0;
        type affine Ticket is { weight: Int };
        implement Drop for Ticket { fn drop(&mut self) { dropped = dropped + self.weight; } }
        type Batch<T> is Pair(T, T) | Closed;
        type Choice<T> is Value(T) | Empty;
        fn next(open: Bool) -> Batch<Ticket> {
            if open { Batch.Pair(Ticket { weight: 7 }, Ticket { weight: 66 }) }
            else { Batch.Closed }
        }
        fn select_one(open: Bool) -> Choice<Ticket> {
            match next(open) {
                Batch.Pair(chosen, sibling) => {
                    assert_eq(sibling.weight, 66);
                    return Choice.Value(chosen);
                },
                Batch.Closed => {},
            };
            Choice.Empty
        }
        fn probe() -> Int {
            dropped = 0;
            assert(select_one(false) is Choice.Empty);
            assert_eq(dropped, 0);
            {
                let selected: Choice<Ticket> = select_one(true);
                assert_eq(dropped, 66);
                match &selected {
                    Choice.Value(ticket) => assert_eq(ticket.weight, 7),
                    _ => panic("missing selection"),
                };
            }
            dropped
        }
    "#);
}

#[test]
fn an_early_return_cannot_repackage_a_borrowed_variant_field() {
    let source = r#"
        type affine Ticket is { weight: Int };
        type Batch is Pair(Ticket, Ticket) | Closed;
        fn first(input: &Batch) -> Batch {
            match *input {
                Batch.Pair(a, b) => return Batch.Pair(b, a),
                _ => {},
            };
            Batch.Closed
        }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let error = VbcCodegen::new().compile_module(&ast).expect_err("the borrowed shell owns both fields");
    assert!(error.to_string().contains("owned") || error.to_string().contains("affine return"), "{error}");
}

#[test]
fn nested_named_variant_fields_transfer_by_declaration_and_only_on_the_selected_edge() {
    run(r#"
        mount core.base.protocols.Drop;
        type affine Ticket is { weight: Int };
        static mut dropped: Int = 0;
        implement Drop for Ticket { fn drop(&mut self) { dropped = dropped + self.weight; } }
        type Command is Stop | Send { left: Ticket, right: Ticket };
        type Delivery<T> is Closed | Item(T);
        fn receive() -> Delivery<Command> {
            Delivery.Item(Command.Send { left: Ticket { weight: 7 }, right: Ticket { weight: 66 } })
        }
        fn finish(ticket: Ticket) -> Int { ticket.weight }
        fn route(right_side: Bool) -> Int {
            match receive() {
                Delivery.Item(Command.Send { right, .. }) if right_side => finish(right),
                Delivery.Item(Send { left: selected, .. }) => finish(selected),
                _ => 0,
            }
        }
        fn probe() -> Int {
            assert_eq(route(true), 66);
            assert_eq(dropped, 73);
            dropped = 0;
            assert_eq(route(false), 7);
            dropped
        }
    "#);
}

#[test]
fn a_named_variant_cannot_transfer_an_exclusive_field_from_a_surviving_owner() {
    for (parameter, subject) in [("Command", "input"), ("&Command", "*input")] {
        let source = format!(r#"
            type affine Ticket is {{ weight: Int }};
            type Command is Stop | Send {{ left: Ticket, right: Ticket }};
            fn finish(ticket: Ticket) {{}}
            fn dispatch(input: {parameter}) {{
                match {subject} {{ Command.Send {{ right, .. }} => finish(right), _ => {{}} }};
                match {subject} {{ Command.Send {{ left, .. }} => assert_eq(left.weight, 7), _ => {{}} }};
            }}
        "#);
        let ast = Parser::new(&source).parse_module().unwrap();
        let mut compiler = VbcCodegen::new();
        canonical_drop::initialize(&mut compiler);
        let error = compiler.compile_additional_module(&ast).expect_err("outstanding command owner");
        assert!(error.to_string().contains("still owned by the scrutinee"), "{error}");
    }
}

#[test]
fn consuming_an_arm_field_requires_an_unborrowed_retiring_shell() {
    for (subject, extra, guard) in [
        ("input", "", ""),
        ("fresh()", "implement Drop for Batch { fn drop(&mut self) {} }", ""),
        ("fresh()", "", "Batch.Pair(ticket) if remember(saved,&ticket) => {},"),
    ] {
        let source = format!(r#"
            mount core.base.protocols.Drop;
            type affine Ticket is {{weight:Int}};
            type Batch is Empty | Pair(Ticket);
            type Saved is Absent | Loan(&Ticket);
            fn fresh()->Batch {{ Batch.Pair(Ticket {{weight:73}}) }}
            fn remember(saved:&mut Saved, ticket:&Ticket)->Bool {{ *saved=Saved.Loan(ticket); false }}
            fn finish(value:Ticket) {{}}
            {extra}
            fn route(input:Batch, saved:&mut Saved) {{
                match {subject} {{ {guard} Batch.Pair(ticket) => finish(ticket), _ => {{}}, }};
            }}
        "#);
        let ast = Parser::new(&source).parse_module().unwrap();
        let mut compiler = VbcCodegen::new();
        canonical_drop::initialize(&mut compiler);
        let error = compiler.compile_additional_module(&ast).expect_err("outstanding ownership");
        assert!(error.to_string().contains("still owned by the scrutinee"), "{subject}: {error}");
    }
}

#[test]
fn assignment_preserves_nested_ownership() {
    run(r#"
        type Leaf is { value: Int };
        type Branch is { leaf: Leaf };
        fn probe() -> Int {
            let mut original = Branch { leaf: Leaf { value: 73 } };
            let mut copied = Branch { leaf: Leaf { value: 1 } };
            copied = original;
            original.leaf.value = 0;
            copied.leaf.value
        }
    "#);
}

#[test]
fn shorthand_fields_copy_their_declared_nested_value() {
    run(r#"
        type Leaf is { value: Int };
        type Branch is { leaf: Leaf };
        type Envelope is { branch: Branch };
        fn probe() -> Int {
            let mut branch = Branch { leaf: Leaf { value: 73 } };
            let envelope = Envelope { branch };
            branch.leaf.value = 0;
            envelope.branch.leaf.value
        }
    "#);
}

#[test]
fn explicit_dereference_keeps_the_owned_child_independent() {
    run(r#"
        type Leaf is { value: Int };
        type Branch is { leaf: Leaf };
        fn probe() -> Int {
            let mut original = Branch { leaf: Leaf { value: 73 } };
            let copied = *(&original);
            original.leaf.value = 0;
            copied.leaf.value
        }
    "#);
}

#[test]
fn mutable_value_parameter_preserves_the_callers_nested_value() {
    run(r#"
        type Leaf is { value: Int };
        type Branch is { leaf: Leaf };
        fn alter(mut value: Branch) { value.leaf.value = 0; }
        fn probe() -> Int {
            let original = Branch { leaf: Leaf { value: 73 } };
            alter(original);
            original.leaf.value
        }
    "#);
}

#[test]
fn record_variant_fields_follow_the_same_nested_copy_rule() {
    run(r#"
        type Leaf is { value: Int };
        type Branch is { leaf: Leaf };
        type Message is Empty | Ready { branch: Branch };
        fn probe() -> Int {
            let mut branch = Branch { leaf: Leaf { value: 73 } };
            let message = Message.Ready { branch };
            branch.leaf.value = 0;
            match message { Message.Ready { branch } => branch.leaf.value, _ => 0 }
        }
    "#);
}
