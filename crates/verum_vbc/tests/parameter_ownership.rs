//! By-value calls establish an owner before parameter cleanup can run.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;

use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, CodegenResult, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

const DECLARATIONS: &str = r#"
mount core.base.protocols.Drop;
type Count is { value: Int };
type affine Ticket is { counter: &mut Count };
implement Drop for Ticket {
    fn drop(&mut self) { self.counter.value = self.counter.value + 1; }
}
type Copyable is { counter: &mut Count, value: Int };
implement Drop for Copyable {
    fn drop(&mut self) { self.counter.value = self.counter.value + 1; self.value = 0; }
}
"#;

fn compile(source: &str, unit: bool) -> CodegenResult<VbcModule> {
    let text = format!("{DECLARATIONS}\n{source}");
    let ast = Parser::new(&text).parse_module().expect("parameter source grammar");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("parameter_ownership"));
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
        let original = compile(source, unit).expect("declared call compilation");
        let wire = verum_vbc::deserialize::deserialize_module(
            &verum_vbc::serialize::serialize_module(&original).expect("wire"),
        ).expect("wire decode");
        for (route, module) in [("source", original), ("wire", wire)] {
            verum_vbc::validate::validate_module(&module).expect("valid archive");
            let entry = module.find_function_by_name("parameter_ownership.probe").unwrap();
            let result = Interpreter::new(module.into()).execute_function(entry);
            assert_eq!(result.unwrap().try_as_i64(), Some(73), "unit={unit}, {route}");
        }
    }
}

#[test]
fn discarded_parameters_keep_independent_owners_and_no_source_name() {
    run(r#"
        fn consume(_: Ticket, (_): Ticket, ((_arg0)): Int) -> Int { _arg0 }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            let result = consume(Ticket { counter: &mut count }, Ticket { counter: &mut count }, 73);
            if count.value == 2 { result } else { 0 }
        }
    "#);
}

#[test]
fn discarded_parameter_predicates_still_check_each_input() {
    for unit in [false, true] {
        let module = compile(
            "fn probe(_: Int{it > 0}, (_): Int{it < 0}) -> Int { 73 }", unit,
        ).expect("two discarded parameters");
        let entry = module.find_function_by_name("parameter_ownership.probe").unwrap();
        for (a, b, valid) in [(1, -1, true), (0, -1, false), (1, 0, false)] {
            let mut vm = Interpreter::new(module.clone().into());
            let result = vm.execute_function_with_args(entry, &[
                verum_vbc::Value::from_i64(a), verum_vbc::Value::from_i64(b),
            ]);
            if valid {
                assert_eq!(result.unwrap().try_as_i64(), Some(73));
            } else {
                assert!(matches!(result, Err(verum_vbc::interpreter::InterpreterError::AssertionFailed { .. })),
                    "unit={unit}, a={a}, b={b}: {result:?}");
            }
        }
    }
}

#[test]
fn a_named_tuple_parameter_supports_an_explicit_destructuring_let() {
    run(r#"
        fn take(pair: (Int, Int)) -> Int { let (left, right) = pair; left + right }
        fn probe() -> Int { take((31, 42)) }
    "#);
}

#[test]
fn unsupported_parameter_bindings_fail_before_the_body_or_inventory_receipt() {
    for (declaration, hint) in [
        ("fn take((left, right): (Ticket, Int)) -> Int { left.counter.value + right }", "explicit `let`"),
        ("fn take((_, (left, right)): (Int, (Ticket, Int))) {}", "explicit `let`"),
        ("fn take(left: Ticket, left: Ticket) {}", "distinct name"),
    ] {
        for unit in [false, true] {
            let error = compile(declaration, unit).expect_err("the parameter inventory must be complete");
            let message = error.to_string();
            assert!(message.contains("complete declaration and binding inventory") && message.contains(hint),
                "unit={unit}: {declaration}: {error}");
        }
    }
}

#[test]
fn unused_temporary_parameter_is_cleaned_at_normal_return() {
    run(r#"
        fn take(value: Ticket) {}
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            take(Ticket { counter: &mut count });
            if count.value == 1 { 73 } else { count.value }
        }
    "#);
}

#[test]
fn generic_temporary_parameter_uses_the_instantiated_drop_witness() {
    run(r#"
        fn take<T>(value: T) {}
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            take(Ticket { counter: &mut count });
            if count.value == 1 { 73 } else { count.value }
        }
    "#);
}

#[test]
fn static_protocol_calls_borrow_then_transfer_the_owned_argument() {
    run(r#"
        type Consumer is protocol {
            fn inspect(ticket: &Ticket) -> Int;
            fn consume(ticket: Ticket);
        };
        type Sink is ();
        implement Consumer for Sink {
            fn inspect(ticket: &Ticket) -> Int { ticket.counter.value }
            fn consume(ticket: Ticket) {}
        }
        fn dispatch<S: Consumer>(ticket: Ticket) -> Int {
            let initial = S.inspect(&ticket);
            S.consume(ticket);
            initial
        }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            let initial = dispatch<Sink>(Ticket { counter: &mut count });
            if initial == 0 && count.value == 1 { 73 } else { 0 }
        }
    "#);
}

#[test]
fn refined_parameter_drops_its_declared_base_without_publishing_an_erased_domain() {
    let source = r#"
        fn take(value: Ticket{true}) {}
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            take(Ticket { counter: &mut count });
            if count.value == 1 { 73 } else { count.value }
        }
    "#;
    let module = compile(source, true).expect("refined resource parameter");
    let take = module.find_function_by_name("parameter_ownership.take").unwrap();
    let function = module.get_function(take).unwrap();
    assert!(function.owned_value_parameters);
    assert_eq!(function.semantic_parameter_types(), Some([None].as_slice()));
    let signature = function.source_signature.as_ref().unwrap();
    assert!(matches!(&signature.params[0].kind,
        verum_ast::FunctionParamKind::Regular { ty, .. }
        if matches!(ty.kind, verum_ast::TypeKind::Refined { .. })));
    run(source);
}

#[test]
fn refined_place_copies_keep_the_entry_predicate_and_exact_payload() {
    let source = r#"
        type Report is Empty | Value { value: Int };
        type Slot is { value: Int };
        fn record(value: Int{it > 0}) -> Int {
            let mut slot = Slot { value };
            slot.value = value;
            let saved = value;
            let report = Report.Value { value: value };
            match report {
                Report.Value { value: measured } => slot.value + saved + measured,
                Report.Empty => 0,
            }
        }
    "#;
    for unit in [false, true] {
        let compiled = compile(source, unit).expect("refined value in record and variant");
        let module = verum_vbc::deserialize::deserialize_module(
            &verum_vbc::serialize::serialize_module(&compiled).unwrap(),
        ).unwrap();
        verum_vbc::validate::validate_module(&module).unwrap();
        let entry = module.find_function_by_name("parameter_ownership.record").unwrap();
        assert_eq!(module.get_function(entry).unwrap().semantic_parameter_types(), Some([None].as_slice()));
        let mut vm = Interpreter::new(module.into());
        for input in [7, 0, -1] {
            let result = vm.execute_function_with_args(entry, &[verum_vbc::Value::from_i64(input)]);
            if input > 0 {
                assert_eq!(result.unwrap().try_as_i64(), Some(3 * input));
            } else {
                assert!(matches!(result, Err(verum_vbc::interpreter::InterpreterError::AssertionFailed { .. })), "{result:?}");
            }
        }
    }
}

#[test]
fn forwarding_a_refined_affine_parameter_transfers_its_single_owner() {
    run(r#"
        fn release(value: Ticket) {}
        fn forward(value: Ticket{true}) { release(value); }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            forward(Ticket { counter: &mut count });
            if count.value == 1 { 73 } else { count.value }
        }
    "#);
}

#[test]
fn forwarding_a_refined_copyable_parameter_keeps_the_original_live() {
    run(r#"
        fn release(value: Copyable) {}
        fn forward(value: Copyable{true}) -> Int {
            release(value);
            value.value
        }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            let saved = forward(Copyable { counter: &mut count, value: 73 });
            if count.value == 2 { saved } else { count.value }
        }
    "#);
}

#[test]
fn a_refined_mutable_reference_updates_the_callers_original_place() {
    run(r#"
        fn increment(target: (&mut Count){true}) { target.value = target.value + 1; }
        fn probe() -> Int {
            let mut count = Count { value: 72 };
            increment(&mut count);
            count.value
        }
    "#);
}

#[test]
fn a_named_copyable_argument_keeps_its_caller_owner() {
    run(r#"
        fn take(value: Copyable) {}
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let source = Copyable { counter: &mut count, value: 73 };
                take(source);
                if count.value != 1 { return 10 + count.value; }
                if source.value != 73 { return 20; }
            }
            if count.value == 2 { 73 } else { 30 + count.value }
        }
    "#);
}

#[test]
fn a_mutable_parameter_needs_only_the_call_boundary_copy() {
    run(r#"
        fn take(mut value: Copyable) { value.value = 9; }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let source = Copyable { counter: &mut count, value: 73 };
                take(source);
                if count.value != 1 { return 10 + count.value; }
                if source.value != 73 { return 20; }
            }
            if count.value == 2 { 73 } else { 30 + count.value }
        }
    "#);
}

#[test]
fn ordinary_function_values_obey_the_same_argument_boundary() {
    run(r#"
        fn take(value: Ticket) {}
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            let selected: fn(Ticket) = take;
            selected(Ticket { counter: &mut count });
            if count.value == 1 { 73 } else { count.value }
        }
    "#);
}

#[test]
fn closure_parameters_obey_the_same_argument_boundary() {
    run(r#"
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            let selected: fn(Ticket) = |value: Ticket| {};
            selected(Ticket { counter: &mut count });
            if count.value == 1 { 73 } else { count.value }
        }
    "#);
}

#[test]
fn consuming_method_receivers_are_cleaned_at_return() {
    run(r#"
        implement Ticket { fn finish(self) {} }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            Ticket { counter: &mut count }.finish();
            if count.value == 1 { 73 } else { count.value }
        }
    "#);
}

#[test]
fn receiver_handoffs_preserve_the_exact_owner_until_the_destination_drops() {
    for (declarations, projection) in [
        ("type Envelope is { ticket: Ticket }; implement Ticket { fn forward(self) -> Envelope { Envelope { ticket: (self) } } }", "result.ticket.counter.value"),
        ("type Envelope is Present { ticket: Ticket }; implement Ticket { fn forward(self) -> Envelope { Envelope.Present { ticket: self } } }", "match result { Envelope.Present { ticket } => ticket.counter.value }"),
        ("type Envelope<T> is Present(T); implement Ticket { fn forward(self) -> Envelope<Ticket> { Envelope.Present(self) } }", "match result { Envelope.Present(ticket) => ticket.counter.value }"),
        ("implement Ticket { fn forward(self) -> Ticket { let value = self; value } }", "result.counter.value"),
        ("fn receive<T>(value: T) -> T { value } implement Ticket { fn forward(self) -> Ticket { receive(self) } }", "result.counter.value"),
    ] {
        run(&format!(r#"
            {declarations}
            fn probe() -> Int {{
                let mut count = Count {{ value: 0 }};
                {{
                    let result = Ticket {{ counter: &mut count }}.forward();
                    if count.value != 0 {{ return 11; }}
                    if ({projection}) != 0 {{ return 12; }}
                }}
                if count.value == 1 {{ 73 }} else {{ 20 + count.value }}
            }}
        "#));
    }
}

#[test]
fn a_borrowed_receiver_stored_in_a_record_does_not_transfer_its_referent() {
    run(r#"
        type Borrowed is { ticket: &Ticket };
        implement Ticket { fn borrow(&self) -> Borrowed { Borrowed { ticket: self } } }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let ticket = Ticket { counter: &mut count };
                { let borrowed = ticket.borrow(); if borrowed.ticket.counter.value != 0 { return 11; } }
                if count.value != 0 { return 12; }
            }
            if count.value == 1 { 73 } else { 20 + count.value }
        }
    "#);
}

#[test]
fn dynamic_method_arguments_use_the_declared_parameter_contract() {
    run(r#"
        type Sink is protocol { fn accept(&self, value: Ticket); };
        type Receiver is ();
        implement Sink for Receiver { fn accept(&self, value: Ticket) {} }
        fn invoke(sink: &dyn Sink, value: Ticket) { sink.accept(value); }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            let receiver = Receiver();
            invoke(&receiver, Ticket { counter: &mut count });
            if count.value == 1 { 73 } else { count.value }
        }
    "#);
}

#[test]
fn early_return_cleans_only_the_owned_parameter_on_the_taken_edge() {
    run(r#"
        fn take(value: Ticket, early: Bool) { if early { return; } }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            take(Ticket { counter: &mut count }, true);
            take(Ticket { counter: &mut count }, false);
            if count.value == 2 { 73 } else { count.value }
        }
    "#);
}

#[test]
fn returning_a_scalar_borrow_still_drops_the_other_owned_parameter_once() {
    run(r#"
        fn read(value: Int, owner: Ticket, early: Bool) -> &Int {
            if early { return &value; }
            &value
        }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            let first: &Int = read(37, Ticket { counter: &mut count }, true);
            let second: &Int = read(36, Ticket { counter: &mut count }, false);
            if count.value == 2 { (*first) + (*second) } else { 0 }
        }
    "#);
}

#[test]
fn a_returned_parameter_retains_its_obligation_until_the_caller_scope_ends() {
    run(r#"
        fn identity<T>(value: T) -> T { value }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let value = identity(Ticket { counter: &mut count });
                if count.value != 0 { return 10 + count.value; }
            }
            if count.value == 1 { 73 } else { count.value }
        }
    "#);
}

const UNIT_FORWARD: &str = r#"
    type affine Action is { run: async fn(Int) -> Int };
    type Gate is ();
    implement Gate {
        async fn forward(&self, action: Action) -> Int { (action.run)(4).await }
    }
    async fn probe() -> Int {
        let n = 69;
        let action = Action { run: async move |i: Int| -> Int { i + n } };
        Gate.forward(action).await
    }
"#;

#[test]
fn unit_instance_await_transfers_a_captured_async_action() {
    run(UNIT_FORWARD);
    for binding in ["let gate = Gate;", "let gate: Gate = Gate;"] {
        run(&UNIT_FORWARD.replace("Gate.forward(action)", &format!("{binding} gate.forward(action)")));
    }
}

#[test]
fn unit_instance_await_borrows_then_consumes_once_even_when_skipping_the_action() {
    run(r#"
        type Sink is protocol {
            async fn accept(&self, code: Int, ticket: Ticket) -> Int;
        };
        type Observe is ();
        implement Observe {
            async fn accept(&self, code: Int, ticket: &Ticket) -> Int { code + ticket.counter.value }
        }
        type Reject is ();
        implement Sink for Reject {
            async fn accept(&self, code: Int, ticket: Ticket) -> Int { code + 1 }
        }
        async fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let ticket = Ticket { counter: &mut count };
                let code = Observe.accept(72, &ticket).await;
                let reply = Reject.accept(code, ticket).await;
                if reply != 73 || count.value != 1 { return 11; }
            }
            if count.value == 1 { 73 } else { 23 }
        }
    "#);
}

#[test]
fn unit_instance_await_rejects_a_substituted_result() {
    let source = UNIT_FORWARD.replace("probe() -> Int", "probe() -> Bool");
    for unit in [false, true] {
        let error = compile(&source, unit).err().expect("claimed Bool for an awaited Int");
        assert!(error.to_string().contains("awaited call output conflicts with its contextual declaration"),
            "unit={unit}: {error}");
    }
}

#[test]
fn unit_instance_await_rejects_a_layout_identical_drop_owner() {
    use verum_vbc::{Instruction, bytecode::{decode_instructions, encode_instructions}};
    let source = format!(r#"{UNIT_FORWARD}
        type affine Other is {{ run: async fn(Int) -> Int }};
        fn other_action(other: Other) {{}}
    "#);
    let compiled = compile(&source, true).unwrap();
    let mut module = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(&compiled).unwrap(),
    ).unwrap();
    verum_vbc::validate::validate_module(&module).unwrap();
    let probe = module.find_function_by_name("parameter_ownership.probe").unwrap();
    let other = module.find_function_by_name("parameter_ownership.other_action").unwrap();
    let substitute = module.get_function(other).unwrap().semantic_parameter_types().unwrap()[0].clone().unwrap();
    let forward = module.find_function_by_name("parameter_ownership.Gate.forward").unwrap();
    let method = module.get_function(forward).unwrap();
    let action = method.semantic_parameter_types().unwrap()[1].clone().unwrap();
    assert_ne!(action, substitute);
    let start = method.bytecode_offset as usize;
    let end = start + method.bytecode_length as usize;
    let mut body = decode_instructions(&module.bytecode[start..end]).unwrap();
    let operand = body.iter_mut().find_map(|op| match op {
        Instruction::DropTyped { type_ref, .. } if *type_ref == action => Some(type_ref),
        _ => None,
    }).expect("the selected method must destroy its Action");
    *operand = substitute;
    let offset = module.bytecode.len();
    let length = encode_instructions(&body, &mut module.bytecode);
    let method = module.get_function_mut(forward).unwrap();
    method.instructions = None;
    method.bytecode_offset = offset as u32;
    method.bytecode_length = length as u32;
    let error = Interpreter::new(module.into()).execute_function(probe).unwrap_err();
    assert!(error.to_string().contains("typed destruction nominal owner mismatch"), "{error:?}");
}

#[test]
fn eager_async_calls_clean_temporary_and_preserve_named_owners() {
    run(r#"
        async fn consume(value: Ticket) {}
        async fn inspect(mut value: Copyable) { value.value = 0; }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            consume(Ticket { counter: &mut count });
            if count.value != 1 { return 10 + count.value; }
            {
                let value = Copyable { counter: &mut count, value: 73 };
                inspect(value);
                if value.value != 73 { return 21; }
                if count.value != 2 { return 30 + count.value; }
            }
            if count.value == 3 { 73 } else { 40 + count.value }
        }
    "#);
}

#[test]
fn eager_async_generic_result_transfers_its_cleanup_to_the_caller() {
    run(r#"
        async fn identity<T>(value: T) -> T { value }
        async fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let value = identity(Ticket { counter: &mut count });
                if count.value != 0 { return 10 + count.value; }
            }
            if count.value == 1 { 73 } else { 20 + count.value }
        }
    "#);
}

#[test]
fn async_callable_bounds_share_the_selected_parameters_lifecycle() {
    for callback in [
        "consume",
        "consume_async",
        "async |value: Ticket| -> () { () }",
    ] {
        run(&format!(r#"
            fn consume(value: Ticket) {{}}
            async fn consume_async(value: Ticket) {{}}
            async fn invoke<F: async fn(Ticket)>(callback: F, value: Ticket) {{
                callback(value);
            }}
            fn probe() -> Int {{
                let mut count = Count {{ value: 0 }};
                invoke({callback}, Ticket {{ counter: &mut count }});
                if count.value == 1 {{ 73 }} else {{ 10 + count.value }}
            }}
        "#));
    }
}

#[test]
fn eager_async_borrows_never_receive_the_referents_cleanup() {
    run(r#"
        async fn observe(value: &Ticket) -> Int { value.counter.value }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let value = Ticket { counter: &mut count };
                if observe(&value) != 0 { return 11; }
                if count.value != 0 { return 21; }
            }
            if count.value == 1 { 73 } else { 30 + count.value }
        }
    "#);
}

#[test]
fn borrowed_and_raw_parameters_never_receive_the_referent_obligation() {
    run(r#"
        fn borrow(value: &Ticket) -> Int { value.counter.value }
        unsafe fn raw(value: *const Int) -> Int { *value }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let ticket = Ticket { counter: &mut count };
                if borrow(&ticket) != 0 { return 11; }
                if unsafe { raw(&count.value as *const Int) } != 0 { return 12; }
                if count.value != 0 { return 13; }
            }
            if count.value == 1 { 73 } else { count.value }
        }
    "#);
}

#[test]
fn a_borrowed_affine_place_cannot_supply_an_owned_parameter() {
    for source in [
        "fn take(value: Ticket) {} fn invalid(value: &Ticket) { take(*value); }",
        "fn take(value: Ticket) {} fn invalid(value: &Ticket) { take(value); }",
        "fn invalid(value: &Ticket) -> Ticket { value }",
    ] {
        for unit in [false, true] {
            assert!(compile(source, unit).is_err_and(|error| error.to_string().contains("exclusive borrowed owner")),
                "expected borrowed-owner rejection for {source}, unit={unit}");
        }
    }
}

#[test]
fn borrowed_indices_reach_value_parameters_and_returns_as_integers() {
    run(r#"
        type Branch is Target(Int) | Stop;
        fn at(index: Int) -> Int { let slots = [17, 73]; slots[index] }
        fn direct(source: &Branch) -> Int {
            match source { Branch.Target(index) => at(index), Branch.Stop => 0 }
        }
        fn selected(source: &Branch) -> Int {
            match source { Branch.Target(index) => index, Branch.Stop => 0 }
        }
        fn probe() -> Int {
            let branch = Branch.Target(1);
            if direct(&branch) != 73 || at(selected(&Branch.Stop)) != 17 { return 3; }
            at(selected(&branch))
        }
    "#);
}

#[test]
fn value_parameters_read_the_operand_once_and_reference_parameters_preserve_its_place() {
    run(r#"
        fn at(index: Int) -> Int { let slots = [17, 73]; slots[index] }
        fn traced(index: &mut Int) -> &mut Int { *index = *index + 1; index }
        fn forward<T>(source: T) -> T { source }
        fn nested(source: &(&Int)) -> Int { return source; }
        fn through(call: fn(Int) -> Int, index: &Int) -> Int { call(index) }
        fn probe() -> Int {
            let mut index = 0;
            if at(traced(&mut index)) != 73 || index != 1 { return 1; }
            let same = forward<&mut Int>(&mut index);
            *same = 0;
            if index != 0 || at(nested(&(&index))) != 17 { return 2; }
            if through(at, &index) != 17 || at(forward<Int>(&index)) != 17 { return 4; }
            73
        }
    "#);
}

#[test]
fn borrowed_values_supply_distinct_parameter_and_result_owners() {
    run(r#"
        fn receive(mut value: Copyable) { value.value = 0; }
        fn read(source: &Copyable) -> Copyable { source }
        fn probe() -> Int {
            let mut drops = Count { value: 0 };
            {
                let source = Copyable { counter: &mut drops, value: 73 };
                receive(&source);
                if drops.value != 1 || source.value != 73 { return 1; }
                { let mut result = read(&source); result.value = 0; }
                if drops.value != 2 || source.value != 73 { return 2; }
            }
            if drops.value == 3 { 73 } else { 3 }
        }
    "#);
}

#[test]
fn arguments_read_borrows_before_the_producing_scope_retires() {
    run(r#"
        fn at(index: Int) -> Int { let slots = [17, 73]; slots[index] }
        fn choose(flag: Bool) -> Int {
            at(if flag { let i = 1; &i } else { let j = 0; &j })
        }
        fn from_loop() -> Int { loop { let i = 1; break &i; } }
        fn probe() -> Int {
            if at({ let i = 1; let p = &i; p }) != 73 { return 1; }
            if choose(true) != 73 || choose(false) != 17 { return 2; }
            if at(loop { let i = 0; break &i; }) != 17 || at(from_loop()) != 73 { return 3; }
            at(match true { true => { let i = 1; &i }, false => { let j = 0; &j } })
        }
    "#);
}

#[test]
fn a_named_affine_argument_is_transferred_before_parameter_cleanup() {
    run(r#"
        fn take<T>(value: T) {}
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let ticket = Ticket { counter: &mut count };
                take(ticket);
                if count.value != 1 { return 11; }
            }
            if count.value == 1 { 73 } else { 12 }
        }
    "#);
}

#[test]
fn a_named_affine_replacement_retires_only_the_replaced_owner() {
    run(r#"
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let mut selected = Ticket { counter: &mut count };
                let incoming = Ticket { counter: &mut count };
                selected = incoming;
                if count.value != 1 { return 11; }
            }
            if count.value == 2 { 73 } else { 12 }
        }
    "#);
}

#[test]
fn a_generic_replacement_uses_the_actual_copy_or_transfer_discipline() {
    run(r#"
        fn replace<T>(first: T, second: T) {
            let mut selected = first;
            selected = second;
        }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let first = Ticket { counter: &mut count };
                let second = Ticket { counter: &mut count };
                replace(first, second);
                if count.value != 2 { return 11; }
            }
            if count.value == 2 { 73 } else { 12 }
        }
    "#);
}

#[test]
fn destructuring_borrowed_products_preserves_nested_owners_and_place_identity() {
    run(r#"
        fn read(pair: &((Ticket, Int), Int)) -> Int {
            let ((ticket, first), last) = pair;
            ticket.counter.value + *first + *last
        }
        fn change(pair: &mut ((Ticket, Int), Int)) {
            let ((_, first), last) = pair;
            *first = *first + 1;
            *last = *last + 2;
        }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let mut pair = ((Ticket { counter: &mut count }, 30), 40);
                if read(&pair) != 70 { return 1; }
                change(&mut pair);
                if read(&pair) != 73 || count.value != 0 { return 2; }
            }
            if count.value == 1 { 73 } else { 3 }
        }
    "#);
}

#[test]
fn a_tuple_takes_a_named_affine_element_once() {
    run(r#"
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let ticket = Ticket { counter: &mut count };
                let pair = (ticket, 73);
                if pair.1 != 73 || count.value != 0 { return 11; }
            }
            if count.value == 1 { 73 } else { 12 }
        }
    "#);
}

#[test]
fn generic_callable_bounds_keep_the_argument_contract() {
    run(r#"
        fn invoke<F: fn(Ticket)>(selected: F, value: Ticket) { selected(value); }
        fn take(value: Ticket) {}
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            invoke(take, Ticket { counter: &mut count });
            if count.value == 1 { 73 } else { count.value }
        }
    "#);
}

#[test]
fn returned_parameters_survive_normal_and_early_exit_without_double_drop() {
    run(r#"
        fn identity<T>(value: T, early: Bool) -> T {
            if early { return value; }
            value
        }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let first = identity(Ticket { counter: &mut count }, true);
                let second = identity(Ticket { counter: &mut count }, false);
                if count.value != 0 { return 11; }
            }
            if count.value == 2 { 73 } else { count.value }
        }
    "#);
}

#[test]
fn nested_owned_parameter_copy_preserves_the_callers_component() {
    run(r#"
        type Envelope is { payload: Copyable };
        fn take(value: Envelope) {}
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let source = Envelope { payload: Copyable { counter: &mut count, value: 73 } };
                take(source);
                if count.value != 1 { return 10 + count.value; }
                if source.payload.value != 73 { return 20; }
            }
            if count.value == 2 { 73 } else { 30 + count.value }
        }
    "#);
}

#[test]
fn projected_argument_cannot_destroy_its_enclosing_owner() {
    run(r#"
        type Envelope is { payload: Copyable };
        fn take(value: Copyable) {}
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let source = Envelope { payload: Copyable { counter: &mut count, value: 73 } };
                take(source.payload);
                if count.value != 1 { return 10 + count.value; }
                if source.payload.value != 73 { return 20; }
            }
            if count.value == 2 { 73 } else { 30 + count.value }
        }
    "#);
}

#[test]
fn a_parameter_projected_result_must_survive_parameter_cleanup() {
    run(r#"
        type Envelope is { payload: Copyable };
        fn extract(value: Envelope) -> Copyable { value.payload }
        fn probe() -> Int {
            let mut count = Count { value: 0 };
            {
                let result = extract(Envelope { payload: Copyable { counter: &mut count, value: 73 } });
                if result.value != 73 { return 20; }
            }
            if count.value == 2 { 73 } else { 30 + count.value }
        }
    "#);
}

#[test]
fn refined_return_call_storage_supports_primitive_arithmetic_and_assignment() {
    let source = r#"
        fn abs_val(x: Float) -> Float{it >= 0.0 || it != it} {
            if x < 0.0 { -x } else { x }
        }
        fn probe() -> Int {
            let mut err = 0.0;
            let e = abs_val(-6.0);
            let scale = 2.0 * (if abs_val(-1.5) > 1.0 { abs_val(-1.5) } else { 1.0 });
            let e_scaled = e / scale;
            if e_scaled > err {
                err = e_scaled;
            }
            let direct = abs_val(-71.0);
            let mut acc = 0.0;
            acc = direct;
            if err == 2.0 && acc == 71.0 { 73 } else { 0 }
        }
    "#;
    run(source);

    // Negative control: refined return storage must never leak into generic
    // argument inference as an unrefined declared type.
    let bad = r#"
        fn abs_val(x: Float) -> Float{it >= 0.0 || it != it} {
            if x < 0.0 { -x } else { x }
        }
        fn generic_id<T>(value: T) -> T { value }
        fn probe() -> Int {
            let e = abs_val(-3.0);
            let _ = generic_id(e);
            73
        }
    "#;
    for unit in [false, true] {
        compile(bad, unit).expect_err("refined call result must not bind unconstrained generic T");
    }
}
