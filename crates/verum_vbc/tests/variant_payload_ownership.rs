//! Sum payloads share the ordinary value-copy and affine-transfer boundary.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, CodegenResult, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

#[test]
fn a_retiring_record_transfers_an_ordinary_variant_payload() {
    run(concat!(
        "mount core.base.protocols.Drop;\n",
        include_str!("fixtures/retiring_record_subject.vr"),
    ));
}

#[test]
fn a_discarded_match_releases_every_field_of_its_temporary_record() {
    run(r#"
        mount core.base.protocols.Drop;
        type Ticket is { number: Int };
        type Packet is { payload: Ticket, sibling: Ticket };
        fn count(delta: Int) -> Int { static mut DROPS: Int = 0; DROPS += delta; DROPS }
        implement Drop for Ticket { fn drop(&mut self) { let _ = count(self.number); } }
        fn packet() -> Packet { Packet { payload: Ticket { number: 9 }, sibling: Ticket { number: 28 } } }
        fn probe() -> Int {
            match packet() { Packet { payload, sibling: _ } => payload, };
            match (Packet { payload: Ticket { number: 4 }, sibling: Ticket { number: 32 } }) {
                Packet { payload, sibling: _ } => payload,
            };
            count(0)
        }
    "#);
}

#[test]
fn a_surviving_record_keeps_its_child_when_the_payload_is_copied() {
    run(r#"
        mount core.base.protocols.Drop;
        type Ticket is { number: Int };
        type Boxed is Full(Ticket) | Empty;
        type Envelope is { cargo: Boxed, other: Ticket };
        fn total(delta: Int) -> Int { static mut DROPS: Int = 0; DROPS += delta; DROPS }
        implement Drop for Ticket { fn drop(&mut self) { let _ = total(self.number); } }
        fn duplicate(input: &Envelope) -> Ticket {
            match input { Envelope { cargo: Boxed.Full(ticket), other: _ } => ticket, _ => panic("missing") }
        }
        fn weight(input: &Envelope) -> Int {
            match input { Envelope { cargo: Boxed.Full(ticket), other: _ } => ticket.number, _ => 0 }
        }
        fn probe() -> Int {
            {
                let original = Envelope { cargo: Boxed.Full(Ticket { number: 9 }), other: Ticket { number: 55 } };
                { let copy = duplicate(&original); assert_eq(copy.number, 9); }
                assert_eq(total(0), 9);
                assert_eq(weight(&original), 9);
            }
            total(0)
        }
    "#);
}

#[test]
fn a_borrowed_observed_or_drop_bearing_record_keeps_its_exclusive_payload() {
    let declarations = r#"
        mount core.base.protocols.Drop;
        type affine Ticket is { number: Int };
        type Boxed is Full(Ticket) | Empty;
        type Envelope is { cargo: Boxed };
        fn inspect(ticket: &Ticket) -> Bool { ticket.number > 0 }
    "#;
    for (argument, guard, destructor) in [
        ("&Envelope", "", ""),
        ("Envelope", " if inspect(&ticket)", ""),
        ("Envelope", "", "implement Drop for Envelope { fn drop(&mut self) {} }"),
        ("Envelope", "", "implement Drop for Boxed { fn drop(&mut self) {} }"),
    ] {
        let source = format!(r#"
            {declarations} {destructor}
            fn extract(input: {argument}) -> Ticket {{
                match input {{
                    Envelope {{ cargo: Boxed.Full(ticket) }}{guard} => ticket,
                    _ => panic("missing ticket"),
                }}
            }}
        "#);
        for unit in [false, true] {
            let error = compile(&source, unit).expect_err("the existing owner retains the payload");
            let message = error.to_string();
            assert!(message.contains("owned") || message.contains("borrow"), "{message}");
        }
    }
}

#[test]
fn a_retiring_variant_transfers_its_nested_record_field() {
    run(concat!(
        "mount core.base.protocols.Drop;\n",
        include_str!("fixtures/nested_record_field.vr")
    ));
}

#[test]
fn observed_records_and_records_with_destructors_keep_their_affine_field() {
    let declarations = r#"
        mount core.base.protocols.Drop;
        type affine Ticket is { number: Int };
        type Slot is { held: Ticket };
        type Message is Present(Slot) | Absent;
        fn inspect(ticket: &Ticket) -> Bool { ticket.number > 0 }
    "#;
    for (argument, guard, destructor) in [
        ("&Message", "", ""),
        ("Message", " if inspect(&ticket)", ""),
        ("Message", "", "implement Drop for Slot { fn drop(&mut self) {} }"),
        ("Message", "", "implement Drop for Message { fn drop(&mut self) {} }"),
    ] {
        let source = format!(r#"
            {declarations} {destructor}
            fn extract(input: {argument}) -> Ticket {{
                match input {{
                    Message.Present(Slot {{ held: ticket }}){guard} => ticket,
                    _ => panic("missing ticket"),
                }}
            }}
        "#);
        for unit in [false, true] {
            let error = compile(&source, unit).expect_err("the observed or Drop-bearing parent retains the field");
            let message = error.to_string();
            assert!(message.contains("owned") || message.contains("borrow"), "{message}");
        }
    }
}

fn compile(source: &str, unit: bool) -> CodegenResult<VbcModule> {
    let ast = Parser::new(source).parse_module().expect("source grammar");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("payload"));
    canonical_drop::initialize(&mut codegen);
    if unit {
        codegen.collect_unit_declarations(&[&ast])?;
        codegen.compile_unit_items(&[&ast], ItemFailurePolicy::Strict)?;
        codegen.finalize_module_from_state()
    } else {
        codegen.compile_additional_module(&ast)
    }
}

fn run(source: &str) {
    for unit in [false, true] {
        let module = compile(source, unit).expect("payload compilation");
        let wire = verum_vbc::serialize::serialize_module(&module).expect("wire encode");
        let decoded = verum_vbc::deserialize::deserialize_module(&wire).expect("wire decode");
        for (route, module) in [("source", module), ("wire", decoded)] {
            verum_vbc::validate::validate_module(&module).expect("declaration validation");
            let entry = module.find_function_by_name("payload.probe").unwrap();
            let mut interpreter = Interpreter::new(module.into());
            interpreter.run_global_ctors().expect("program initialization");
            let result = interpreter.execute_function(entry);
            assert_eq!(result.unwrap().try_as_i64(), Some(73), "unit={unit}, {route}");
        }
    }
}

#[test]
fn a_borrowed_field_supplies_the_value_declared_by_the_new_variant() {
    run(r#"
        type Number is Absent | Value(Int);
        fn rebuild(input: &Number) -> Number {
            match input { Number.Value(n) => Number.Value(n), Number.Absent => Number.Absent }
        }
        fn probe() -> Int {
            let mut original = Number.Value(73);
            let copy = rebuild(&original);
            match &mut original { Number.Value(ref mut n) => *n = 19, Number.Absent => {} }
            match copy { Number.Value(n) => n, Number.Absent => 0 }
        }
    "#);
}

#[test]
fn generic_and_named_payloads_select_their_declared_value_slots() {
    run(r#"
        type Sample<T> is Absent | Value(T);
        type Row is Empty | Named { value: Int };
        fn copy_sample<T>(input: &Sample<T>) -> Sample<T> {
            match input { Sample.Value(n) => Sample.Value(n), Sample.Absent => Sample.Absent }
        }
        fn copy_row(input: &Row) -> Row {
            match input { Row.Named { value } => Row.Named { value }, Row.Empty => Row.Empty }
        }
        fn probe() -> Int {
            let mut original = Sample.Value(30);
            let a = copy_sample<Int>(&original);
            match &mut original { Sample.Value(ref mut n) => *n = 0, Sample.Absent => {} }
            let mut row = Row.Named { value: 43 };
            let b = copy_row(&row);
            match &mut row { Row.Named {value: ref mut n} => *n = 0, Row.Empty => {} }
            let x = match a { Sample.Value(n) => n, Sample.Absent => 0 };
            x + match b { Row.Named {value} => value, Row.Empty => 0 }
        }
    "#);
}

#[test]
fn a_reference_variant_field_keeps_the_selected_referent() {
    run(r#"
        type Incoming is Empty | Value(Int);
        type Observation is Empty | Loan(&Int);
        fn select(input: &Incoming) -> Observation {
            match input { Incoming.Value(n) => Observation.Loan(n), Incoming.Empty => Observation.Empty }
        }
        fn probe() -> Int {
            let original = Incoming.Value(73);
            match select(&original) { Observation.Loan(reference) => *reference, Observation.Empty => 0 }
        }
    "#);
}

#[test]
fn a_concrete_affine_field_cannot_receive_its_borrowed_owner() {
    let source = r#"
        type affine Ticket is { number: Int };
        type Boxed is Empty | Item(Ticket);
        fn duplicate(input: &Ticket) -> Boxed { Boxed.Item(input) }
    "#;
    for unit in [false, true] {
        let error = compile(source, unit).expect_err("copying an exclusive owner");
        assert!(error.to_string().contains("exclusive borrowed owner"), "{error}");
    }
}

#[test]
fn named_payload_copies_the_place_before_later_mutation() {
    run(r#"
        type Cell is { value: Int };
        type Choice<T> is Empty | Value(T);
        fn probe() -> Int {
            let mut source = Cell { value: 73 };
            let result = Choice.Value(source);
            source.value = 0;
            match result { Choice.Value(value) => value.value, _ => 0 }
        }
    "#);
}

#[test]
fn a_returned_nested_payload_survives_its_original_local_cleanup() {
    run(r#"
        mount core.base.protocols.Drop;
        type Cell is { value: Int };
        implement Drop for Cell { fn drop(&mut self) { self.value = 0; } }
        type Choice<T> is Empty | Value(T);
        fn produce() -> Choice<Choice<Cell>> {
            let source = Cell { value: 73 };
            Choice.Value(Choice.Value(source))
        }
        fn probe() -> Int {
            match produce() {
                Choice.Value(Choice.Value(value)) => value.value,
                _ => 0,
            }
        }
    "#);
}

#[test]
fn explicit_dereference_payload_uses_its_declared_copy_discipline() {
    run(r#"
        type Cell is { value: Int };
        type Choice<T> is Empty | Value(T);
        fn probe() -> Int {
            let mut source = Cell { value: 73 };
            let result = {
                let borrowed = &source;
                Choice.Value(*borrowed)
            };
            source.value = 0;
            match result { Choice.Value(value) => value.value, _ => 0 }
        }
    "#);
}

#[test]
fn reference_payload_keeps_the_original_referent() {
    let source = r#"
        type Cell is { value: Int };
        type Choice<T> is Empty | Value(T);
        fn probe() -> Int {
            let source = Cell { value: 73 };
            let borrowed = &source;
            let result: Choice<&Cell> = Choice.Value(borrowed);
            match result { Choice.Value(value) => value.value, _ => 0 }
        }
    "#;
    run(source);
    for unit in [false, true] {
        let module = compile(source, unit).unwrap();
        let entry = module.find_function_by_name("payload.probe").unwrap();
        let function = module.get_function(entry).unwrap();
        let start = function.bytecode_offset as usize;
        let body = verum_vbc::bytecode::decode_instructions(
            &module.bytecode[start..start + function.bytecode_length as usize],
        ).unwrap();
        assert!(!body.iter().any(|instruction| matches!(instruction,
            verum_vbc::Instruction::Clone { .. })), "reference cannot copy its referent: {body:?}");
    }
}

#[test]
fn borrowed_affine_payload_cannot_be_copied_into_a_sum() {
    let source = r#"
        type affine Cell is { value: Int };
        type Choice<T> is Empty | Value(T);
        fn copy(source: &Cell) -> Choice<Cell> { Choice.Value(*source) }
    "#;
    for unit in [false, true] {
        let error = match compile(source, unit) {
            Err(error) => error,
            Ok(_) => panic!("borrow cannot acquire payload ownership, unit={unit}"),
        };
        assert!(error.to_string().contains("exclusive borrowed owner"), "{error}");
    }
}

#[test]
fn an_inferred_conditional_sum_preserves_its_payload_declaration() {
    run(r#"
        type Signal<T> is NoSignal | Finished | Sample(T);
        fn sample(value: Int) -> Signal<Int> {
            let selected = if value < 0 {
                if value < -8 { Signal.Finished } else { Signal.NoSignal }
            } else if value < 10 {
                Signal.Sample(value)
            } else {
                Signal.NoSignal
            };
            match selected {
                Signal.Sample(item) => Signal.Sample(item),
                Signal.Finished => Signal.Finished,
                _ => Signal.NoSignal,
            }
        }
        fn probe() -> Int {
            let valid = match sample(3) { Signal.Sample(item) => item, _ => 0 };
            let empty = match sample(15) { Signal.NoSignal => 30, _ => 0 };
            let finished = match sample(-9) { Signal.Finished => 40, _ => 0 };
            valid + empty + finished
        }
    "#);
}

#[test]
fn an_inferred_conditional_sum_retains_its_borrowed_affine_payload() {
    let source = r#"
        type affine Ticket is { number: Int };
        type Signal<T> is NoSignal | Sample(T);
        fn duplicate(input: &Ticket, choose: Bool) -> Signal<Ticket> {
            let selected = if choose { Signal.NoSignal } else { Signal.Sample(input) };
            match selected {
                Signal.Sample(borrowed) => Signal.Sample(*borrowed),
                Signal.NoSignal => Signal.NoSignal,
            }
        }
    "#;
    for unit in [false, true] {
        let error = compile(source, unit).expect_err("the selected payload is still borrowed");
        assert!(error.to_string().contains("exclusive borrowed owner"), "{error}");
    }
}

#[test]
fn a_nullary_variant_of_another_sum_cannot_supply_ownership_evidence() {
    let source = r#"
        type Signal<T> is Empty | Sample(T);
        type Different<T> is Empty | Other(T);
        type Container<T> is One(T);
        fn mixed(choose: Bool) -> Container<Signal<Int>> {
            let selected = if choose { Different.Empty } else { Signal.Sample(73) };
            Container.One(selected)
        }
    "#;
    for unit in [false, true] {
        let error = compile(source, unit).expect_err("the empty variant belongs to a different sum");
        assert!(error.to_string().contains("retained source declaration"), "{error}");
    }
}

#[test]
fn a_nested_associated_result_keeps_the_payload_under_its_selected_protocol() {
    run(r#"
        type Envelope<T> is Empty | Wrapped(T);
        type Reader is protocol {
            type Value;
            fn read(&mut self) -> Envelope<Self.Value>;
        };
        type Source is {};
        implement Reader for Source {
            type Value = Envelope<Int>;
            fn read(&mut self) -> Envelope<Envelope<Int>> {
                Envelope.Wrapped(Envelope.Wrapped(73))
            }
        }
        fn keep<T>(value: T) -> T { value }
        fn extract<T, R: Reader<Value = Envelope<T>>>(mut source: R, fallback: T) -> T {
            match source.read() {
                Envelope.Wrapped(item) => match item {
                    Envelope.Wrapped(payload) => keep(payload),
                    Envelope.Empty => fallback,
                },
                Envelope.Empty => fallback,
            }
        }
        fn probe() -> Int { extract<Int, Source>(Source {}, 0) }
    "#);
}

#[test]
fn an_unrelated_nested_sum_cannot_supply_the_protocol_payload() {
    let source = r#"
        type Envelope<T> is Empty | Wrapped(T);
        type Other<T> is Absent | Value(T);
        type Reader is protocol { type Value; fn read(&self) -> Envelope<Self.Value>; };
        fn reject<T, R: Reader<Value = Other<T>>>(source: R, fallback: T) -> T {
            match source.read() {
                Envelope.Wrapped(item) => match item {
                    Envelope.Wrapped(payload) => payload,
                    _ => fallback,
                },
                _ => fallback,
            }
        }
    "#;
    for unit in [false, true] {
        let error = compile(source, unit).err().expect("foreign variant must be refused");
        assert!(error.to_string().contains("variant"), "{error}");
    }
}

#[test]
fn an_or_pattern_binds_only_the_selected_payload_path() {
    run(r#"
        type Inner is Empty | Number(Int);
        type Choice is Short(Int) | Long(Int, Inner) | Flag(Bool);
        fn pick(choice: &Choice) -> Int {
            match choice {
                Choice.Short(n) | Choice.Long(_, Inner.Number(n)) => *n,
                Choice.Long(_, Inner.Empty) | Choice.Flag(true) => 8,
                _ => 0,
            }
        }
        fn probe() -> Int {
            pick(&Choice.Short(17)) + pick(&Choice.Long(200, Inner.Number(48))) + pick(&Choice.Flag(true))
        }
    "#);
}

#[test]
fn mutable_or_pattern_bindings_retain_the_selected_field() {
    run(r#"
        type Pair is Left(Int, Int) | Right(Int, Int);
        fn set(pair: &mut Pair) {
            match pair { Pair.Left(ref mut n, _) | Pair.Right(_, ref mut n) => *n = 41 }
        }
        fn probe() -> Int {
            let mut pair = Pair.Right(32, 8);
            set(&mut pair);
            match pair { Pair.Right(first, second) => first + second, _ => 0 }
        }
    "#);
}

#[test]
fn or_pattern_choices_reject_incompatible_binding_names_and_types() {
    for (pattern, diagnostic) in [
        ("Choice.Left(x) | Choice.Right(y)", "different names"),
        ("Choice.Left(x) | Choice.Flag(x)", "incompatible or-pattern binding"),
        ("Choice.Left(ref x) | Choice.Right(x)", "incompatible or-pattern binding"),
    ] {
        let source = format!("type Choice is Left(Int) | Right(Int) | Flag(Bool); fn probe(value: Choice) -> Int {{ match value {{ {pattern} => 73, _ => 0 }} }}");
        for unit in [false, true] {
            let error = compile(&source, unit).expect_err("incompatible bindings");
            assert!(error.to_string().contains(diagnostic), "{error}");
        }
    }
}

#[test]
fn an_or_pattern_tests_each_guard_once_and_keeps_leftmost_precedence() {
    run(r#"
        type Pair is Both(Int, Int);
        fn count(step: Int) -> Int {
            static mut CALLS: Int = 0;
            CALLS += step;
            CALLS
        }
        fn choose(pair: &Pair, first: Bool) -> Int {
            match pair {
                (Pair.Both(x, _) if count(1) > 0 && first) | Pair.Both(_, x) => *x,
                _ => 0,
            }
        }
        fn probe() -> Int {
            let pair = Pair.Both(20, 51);
            choose(&pair, true) + choose(&pair, false) + count(0)
        }
    "#);
}

#[test]
fn conditional_sums_retire_selected_and_rejected_owners_once() {
    run(r#"
        mount core.base.protocols.Drop;
        type affine Ticket is { value: Int };
        type Choice is Accepted(Ticket) | Rejected(Ticket);
        fn count(delta: Int) -> Int {
            static mut TOTAL: Int = 0;
            TOTAL += delta;
            TOTAL
        }
        implement Drop for Ticket {
            fn drop(&mut self) { let _ = count(self.value); }
        }
        fn choice(value: Int, accept: Bool) -> Choice {
            if accept { Choice.Accepted(Ticket { value }) } else { Choice.Rejected(Ticket { value }) }
        }
        fn consume(value: Ticket) {}
        fn early() -> Int {
            if let Choice.Accepted(value) = choice(2, true) { return 7; }
            0
        }
        fn probe() -> Int {
            if let Choice.Accepted(value) = choice(1, true) {
                consume(value);
                if count(0) != 1 { return -1; }
            }
            if early() != 7 || count(0) != 3 { return -2; }
            if let Choice.Accepted(a) = choice(4, true) && let Choice.Accepted(b) = choice(8, false) {
                return -3;
            } else if count(0) != 15 { return -4; }
            if false && let Choice.Accepted(unused) = choice(64, true) { return -5; }
            let mut round = 0;
            while let Choice.Accepted(next) = choice(16, true) {
                round += 1;
                if round == 1 { continue; }
                break;
            }
            if count(0) != 47 { return -6; }
            while let Choice.Accepted(unused) = choice(26, false) { return -7; }
            count(0)
        }
    "#);
}

#[test]
fn a_condition_cannot_transfer_a_field_of_an_existing_subject() {
    let source = r#"
        type affine Ticket is { value: Int };
        type Choice is Accepted(Ticket) | Rejected;
        fn consume(value: Ticket) {}
        fn reject(subject: Choice) {
            if let Choice.Accepted(value) = subject { consume(value); }
        }
    "#;
    for unit in [false, true] {
        let error = compile(source, unit).expect_err("the named sum still owns its field");
        assert!(error.to_string().contains("still owned by the scrutinee"), "{error}");
    }
}

#[test]
fn a_condition_transfers_a_producer_owned_generic_field() {
    run(r#"
        mount core.base.protocols.Drop;
        type affine Ticket is { number: Int };
        type Slot<T> is Empty | Filled(T);
        fn count(delta: Int) -> Int {
            static mut DROPS: Int = 0;
            DROPS += delta;
            DROPS
        }
        implement Drop for Ticket { fn drop(&mut self) { let _ = count(self.number); } }
        fn wrap<T>(item: T) -> Slot<T> { Slot.Filled(item) }
        fn consume<T>(item: T) {}
        fn pass<T>(item: T) {
            if let Slot.Filled(received) = wrap(item) { consume(received); }
        }
        fn probe() -> Int { pass<Ticket>(Ticket { number: 73 }); count(0) }
    "#);
}

#[test]
fn an_owned_record_returned_by_a_conditional_pattern_survives_its_shell() {
    run(r#"
        mount core.base.protocols.Drop;
        type Record is { number: Int };
        type Slot is Filled(Record) | Empty;
        fn count(delta: Int) -> Int {
            static mut DROPS: Int = 0;
            DROPS += delta;
            DROPS
        }
        implement Drop for Record {
            fn drop(&mut self) { let _ = count(self.number); }
        }
        fn wrap(n: Int) -> Slot { Slot.Filled(Record { number: n }) }
        fn positive(item: &Record) -> Bool { item.number > 0 }
        fn direct(n: Int) -> Record {
            if let Slot.Filled(item) = wrap(n) { return item; }
            panic("missing direct field")
        }
        fn guarded(n: Int) -> Record {
            if let Slot.Filled(item) = wrap(n) && positive(&item) { return item; }
            panic("missing guarded field")
        }
        fn tail(n: Int) -> Record {
            if let Slot.Filled(item) = wrap(n) { item } else { panic("missing tail field") }
        }
        fn probe() -> Int {
            {
                let out = direct(7);
                if count(0) != 0 || out.number != 7 { return -1; }
            }
            if count(0) != 7 { return -2; }
            {
                let out = guarded(11);
                if count(0) != 18 || out.number != 11 { return -3; }
            }
            if count(0) != 29 { return -4; }
            let out = tail(44);
            out.number + 29
        }
    "#);
}

#[test]
fn returning_an_observed_exclusive_pattern_field_requires_its_owner() {
    for guard in [" && positive(&item)", ""] {
        let shell_drop = if guard.is_empty() {
            "implement Drop for Slot { fn drop(&mut self) {} }"
        } else {
            ""
        };
        let source = format!(r#"
            mount core.base.protocols.Drop;
            type affine Ticket is {{ number: Int }};
            type Slot is Filled(Ticket) | Empty;
            {shell_drop}
            fn wrap() -> Slot {{ Slot.Filled(Ticket {{ number: 1 }}) }}
            fn positive(item: &Ticket) -> Bool {{ item.number > 0 }}
            fn take() -> Ticket {{
                if let Slot.Filled(item) = wrap(){guard} {{ return item; }}
                panic("empty")
            }}
        "#);
        for unit in [false, true] {
            let error = compile(&source, unit).expect_err("the sum still owns this ticket");
            assert!(error.to_string().contains("still owned by the scrutinee"), "{error}");
        }
    }
}

#[test]
fn a_condition_preserves_a_field_observed_by_its_guard_or_subject_destructor() {
    let prefix = r#"
        mount core.base.protocols.Drop;
        type affine Ticket is { number: Int };
        type Slot is Filled(Ticket) | Empty;
        fn wrap() -> Slot { Slot.Filled(Ticket { number: 73 }) }
        fn accept(value: &Ticket) -> Bool { value.number == 73 }
        fn consume(value: Ticket) {}
    "#;
    for code in [
        "fn bad() { if let Slot.Filled(item) = wrap() && accept(&item) { consume(item); } }",
        "implement Drop for Slot { fn drop(&mut self) {} } fn bad() { if let Slot.Filled(item) = wrap() { consume(item); } }",
    ] {
        for unit in [false, true] {
            let error = compile(&format!("{prefix}{code}"), unit).expect_err("the shell retains its field");
            assert!(error.to_string().contains("still owned by the scrutinee"), "{error}");
        }
    }
}

#[test]
fn a_retiring_generic_sum_transfers_its_field_to_a_constructor_or_value_parameter() {
    run(concat!("mount core.base.protocols.Drop;\n", include_str!("fixtures/forward_owned_variant.vr")));
}

#[test]
fn a_forwarding_arm_cannot_consume_a_field_observed_by_its_guard() {
    let source = r#"
        type affine Token is { value: Int };
        type Message<T> is Present(T) | Absent;
        fn allows(item:&Token) -> Bool { item.value > 0 }
        fn forward(input:Message<Token>) -> Message<Token> {
            match input {
                Message.Present(item) if allows(&item) => Message.Present(item),
                _ => Message.Absent,
            }
        }
    "#;
    for unit in [false, true] {
        let error = compile(source, unit).expect_err("the guard observed this owned field");
        assert!(error.to_string().contains("still owned by the scrutinee"), "{error}");
    }
}

#[test]
fn earlier_generic_argument_does_not_observe_an_independent_match_subject() {
    use verum_vbc::{
        Instruction as I,
        types::{TypeId, TypeRef},
    };

    for observed in [false, true] {
        let prior_read = if observed {
            "match second { Choice.Left(_) => 0, Choice.Right(_) => 1 };"
        } else {
            ""
        };
        let source = format!(
            r#"
            type Choice<A, B> is Left(A) | Right(B);
            fn echo<T>(item: T) -> T {{ item }}
            fn pick() -> Text {{
                let first: Choice<Int, Text> = Choice.Left(42);
                let second: Choice<Int, Text> = Choice.Right("hello");
                match first {{ Choice.Left(n) => echo(n), Choice.Right(_) => 0 }};
                {prior_read}
                match second {{ Choice.Left(_) => "", Choice.Right(word) => echo(word) }}
            }}
            fn probe() -> Int {{ if pick() == "hello" {{ 73 }} else {{ 0 }} }}
        "#
        );
        for unit in [false, true] {
            let module = compile(&source, unit).unwrap();
            let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
            let decoded = verum_vbc::deserialize::deserialize_module(&wire).unwrap();
            let pick = module.find_function_by_name("payload.pick").unwrap();
            assert_eq!(
                module.get_function(pick).unwrap().value_uses,
                decoded.get_function(pick).unwrap().value_uses
            );
            for module in [module, decoded] {
                verum_vbc::validate::validate_module(&module).unwrap();
                let function = module.get_function(pick).unwrap();
                let start = function.bytecode_offset as usize;
                let end = start + function.bytecode_length as usize;
                let body =
                    verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end]).unwrap();
                let mut calls = body.iter().filter_map(|op| match op {
                    I::CallG { type_args, .. } => Some(type_args.as_slice()),
                    _ => None,
                });
                assert_eq!(calls.next().unwrap(), &[TypeRef::Concrete(TypeId::INT)]);
                assert_eq!(calls.next().unwrap(), &[TypeRef::Concrete(TypeId::TEXT)]);
                let (index, owner) = body
                    .iter()
                    .enumerate()
                    .rev()
                    .find_map(|(index, op)| match op {
                        I::GetVariantData {
                            variant, field: 0, ..
                        } => Some((index, *variant)),
                        _ => None,
                    })
                    .unwrap();
                let tail = &body[index + 1..];
                let cleared = tail.windows(2).any(|ops| {
                    matches!(ops, [
                    I::LoadUnit { dst },
                    I::SetVariantData { variant, field: 0, value },
                ] if dst == value && *variant == owner)
                });
                let copied = tail.iter().any(|op| {
                    matches!(
                        op,
                        I::CloneTyped {
                            type_ref: TypeRef::Concrete(TypeId::TEXT),
                            ..
                        }
                    )
                });
                assert_eq!((cleared, copied), (!observed, observed), "{body:?}");
                let entry = module.find_function_by_name("payload.probe").unwrap();
                let mut vm = Interpreter::new(module.into());
                vm.run_global_ctors().unwrap();
                assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
            }
        }
    }
}
