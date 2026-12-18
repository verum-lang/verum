//! Exception ownership must survive recovery, propagation and value handoff.
#![cfg(feature = "codegen")]
#[path = "fixtures/canonical_drop.rs"]
mod canonical_drop;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn check(source: &str) {
    let ast = Parser::new(source).parse_module().expect("source grammar");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("exception_ownership"));
    canonical_drop::initialize(&mut codegen);
    let module = codegen.compile_additional_module(&ast).expect("source VBC");
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for (route, module) in [("source", module), ("wire", wire)] {
        let entry = module
            .find_function_by_name("exception_ownership.probe")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(
            vm.execute_function(entry).expect(route).try_as_i64(),
            Some(73)
        );
        assert_eq!(
            vm.state.heap.stats().total_frees,
            vm.state.heap.stats().total_allocs,
            "all exception payload owners must be retired, {route}"
        );
    }
}

#[test]
fn ignored_panic_payload_is_released_at_the_recovery_boundary() {
    check("fn probe()->Int { try { assert(false); 0 } recover |_| { 73 } }");
}

#[test]
fn named_unused_panic_payload_is_released_at_the_recovery_boundary() {
    check("fn probe()->Int { try { assert(false); 0 } recover |error| { 73 } }");
}

#[test]
fn propagated_panic_payload_is_released_only_by_its_final_handler() {
    check(
        r#"
        fn probe()->Int {
            try { try { assert(false); 0 } recover |error| { throw error } }
            recover |_| { 73 }
        }
    "#,
    );
}

#[test]
fn a_shadowed_recovery_binding_does_not_publish_the_panic() {
    check("fn probe()->Int { try { assert(false); 0 } recover |error| { let error = 73; error } }");
}

#[test]
fn observing_a_thrown_value_preserves_the_selected_value_and_handler_work() {
    check(
        r#"
        fn probe()->Int {
            let mut count = 0;
            let forwarded = try {
                try { throw 10 } recover |error| { count = count + 1; throw error + 2 }
            } recover |error| { error };
            let replaced = try { try { throw 37 } recover |error| { throw 60 } }
                recover |error| { error };
            count + forwarded + replaced
        }
    "#,
    );
}

fn wire_body(body: &[verum_vbc::Instruction]) -> verum_common::List<u8> {
    wire_body_with_registers(body, 2)
}

fn wire_body_with_registers(body: &[verum_vbc::Instruction], registers: u16) -> verum_common::List<u8> {
    use verum_vbc::{
        VbcModule, bytecode::encode_instructions_with_fixup, module::FunctionDescriptor,
    };
    let mut module = VbcModule::new("exception_wire".into());
    let mut function = FunctionDescriptor::new(module.intern_string("probe"));
    function.register_count = registers;
    function.bytecode_length = encode_instructions_with_fixup(body, &mut module.bytecode) as u32;
    module.add_function(function);
    serialize_module(&module).unwrap().into()
}

#[test]
fn nursery_unwind_preserves_the_original_panic_ticket_and_scope() {
    use verum_vbc::{FunctionId, Instruction as I, Reg, interpreter::InterpreterError};
    let body = [
        I::NurseryInit { dst: Reg(0) },
        I::NurseryEnter { nursery: Reg(0) },
        I::TryBegin { handler_offset: 2 },
        I::Unreachable,
        I::NurseryAwaitAll { nursery: Reg(0), success: Reg(1) },
        I::NurseryExit { nursery: Reg(0) },
        I::RethrowException,
    ];
    let mut bytes = wire_body(&body);
    let image = deserialize_module_validated(&bytes).unwrap();
    let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
    let error = vm.execute_function(FunctionId(0)).unwrap_err();
    assert!(matches!(error, InterpreterError::Unreachable { pc: 9 }), "{error}");
    let stats = vm.state.heap.stats();
    assert_eq!((stats.total_allocs, stats.total_frees), (2, 2));
    bytes.as_mut_slice()[6..8].copy_from_slice(&111_u16.to_le_bytes());
    let error = deserialize_module_validated(&bytes).unwrap_err();
    assert!(error.to_string().contains("nursery unwind cleanup requires VBC minor 112"), "{error}");

    let mut mismatched = body.clone();
    mismatched[5] = I::NurseryExit { nursery: Reg(1) };
    assert!(deserialize_module_validated(&wire_body(&mismatched)).is_err());
    let mut overwritten = body;
    overwritten[4] = I::NurseryAwaitAll { nursery: Reg(0), success: Reg(0) };
    assert!(deserialize_module_validated(&wire_body(&overwritten)).is_err());
}

#[test]
fn an_exceptional_join_rejects_another_live_scope_before_touching_it() {
    use verum_vbc::{FunctionId, Instruction as I, Reg, interpreter::InterpreterError};
    let bytes = wire_body_with_registers(&[
        I::NurseryInit { dst: Reg(0) },
        I::NurseryEnter { nursery: Reg(0) },
        I::NurseryInit { dst: Reg(1) },
        I::NurseryEnter { nursery: Reg(1) },
        I::TryBegin { handler_offset: 2 },
        I::Unreachable,
        I::NurseryAwaitAll { nursery: Reg(0), success: Reg(2) },
        I::NurseryExit { nursery: Reg(0) },
        I::RethrowException,
    ], 3);
    let image = deserialize_module_validated(&bytes).unwrap();
    let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
    let error = vm.execute_function(FunctionId(0)).unwrap_err();
    assert!(matches!(error, InterpreterError::InvalidBytecode { ref message, .. }
        if message.contains("must join the nursery entered by this frame")), "{error}");
    let fresh = vm.state.nurseries.create();
    let active = vm.state.nurseries.get(fresh).unwrap().status;
    assert_eq!(vm.state.nurseries.get(0).unwrap().status, active);
    assert_eq!(vm.state.nurseries.get(1).unwrap().status, active);
}

#[test]
fn cleanup_before_rethrow_allows_only_its_original_exceptional_entry() {
    use verum_vbc::{Instruction as I, Reg, TypeId, TypeRef};
    let drop = I::DropTyped { src: Reg(0), type_ref: TypeRef::Concrete(TypeId::TEXT) };
    let body = [I::TryBegin { handler_offset: 3 }, I::Unreachable, I::RetV,
        drop.clone(), drop, I::RethrowException];
    let mut prior = wire_body(&body);
    deserialize_module_validated(&prior).expect("typed cleanup from its handler");
    prior.as_mut_slice()[6..8].copy_from_slice(&80u16.to_le_bytes());
    let error = deserialize_module_validated(&prior).unwrap_err();
    assert!(error.to_string().contains("typed unwind cleanup requires VBC minor 81"), "{error}");
    for offset in [2, 3, 4] {
        let mut forged = body.clone();
        forged[1] = I::Jmp { offset };
        let error = deserialize_module_validated(&wire_body(&forged)).unwrap_err();
        assert!(error.to_string().contains("ordinary control flow"), "{error}");
    }
    let mut secondary = body;
    secondary[1] = I::TryBegin { handler_offset: 3 };
    assert!(deserialize_module_validated(&wire_body(&secondary)).is_err());
}

#[test]
fn dispositions_require_the_new_wire_version_a_handler_edge_and_valid_registers() {
    use verum_vbc::{Instruction as I, instruction::Reg};
    for disposition in [I::DiscardException { dst: Reg(0) }, I::RethrowException] {
        let valid = wire_body(&[
            I::TryBegin { handler_offset: 2 },
            I::Unreachable,
            disposition.clone(),
            I::RetV,
        ]);
        deserialize_module_validated(&valid).expect("dedicated handler entry");
        let mut old = valid;
        old.as_mut_slice()[6..8].copy_from_slice(&80u16.to_le_bytes());
        deserialize_module_validated(&old).expect("bare handler from before typed cleanup");
        old.as_mut_slice()[6..8].copy_from_slice(&64u16.to_le_bytes());
        let error = deserialize_module_validated(&old).unwrap_err().to_string();
        assert!(error.contains("requires VBC minor 65"), "{error}");
        for (body, wanted) in [
            (
                vec![I::RetV, disposition.clone()],
                "requires a handler entry",
            ),
            (
                vec![I::TryBegin { handler_offset: 1 }, disposition.clone()],
                "exclusively exceptional",
            ),
            (
                vec![
                    I::TryBegin { handler_offset: 3 },
                    I::Jmp { offset: 2 },
                    I::Unreachable,
                    disposition.clone(),
                ],
                "ordinary control flow",
            ),
        ] {
            let error = deserialize_module_validated(&wire_body(&body))
                .unwrap_err()
                .to_string();
            assert!(error.contains(wanted), "{error}");
        }
    }
    let invalid = wire_body(&[
        I::TryBegin { handler_offset: 2 },
        I::Unreachable,
        I::DiscardException { dst: Reg(2) },
        I::RetV,
    ]);
    let error = deserialize_module_validated(&invalid)
        .unwrap_err()
        .to_string();
    assert!(error.contains("register r2 out of bounds"), "{error}");

    let mut legacy = wire_body(&[
        I::LoadI {
            dst: Reg(0),
            value: 73,
        },
        I::TryBegin { handler_offset: 2 },
        I::Throw { error: Reg(0) },
        I::GetException { dst: Reg(1) },
        I::Ret { value: Reg(1) },
    ]);
    legacy.as_mut_slice()[6..8].copy_from_slice(&64u16.to_le_bytes());
    let decoded = deserialize_module_validated(&legacy).unwrap();
    let mut vm = Interpreter::try_new_validated(decoded.into()).unwrap();
    assert_eq!(
        vm.execute_function(verum_vbc::FunctionId(0))
            .unwrap()
            .try_as_i64(),
        Some(73)
    );
}

#[test]
fn a_raw_throw_cannot_issue_ownership_for_a_matching_caller_owned_record() {
    use verum_vbc::{FunctionId, Instruction as I, TypeId, Value, instruction::Reg};
    for final_handler in [
        I::DiscardException { dst: Reg(1) },
        I::GetException { dst: Reg(1) },
    ] {
        let wire = wire_body(&[
            I::TryBegin { handler_offset: 4 },
            I::TryBegin { handler_offset: 2 },
            I::Throw { error: Reg(0) },
            I::RethrowException,
            final_handler.clone(),
            I::Ret { value: Reg(1) },
        ]);
        let mut vm =
            Interpreter::try_new_validated(deserialize_module_validated(&wire).unwrap().into())
                .unwrap();
        let record = vm
            .state
            .heap
            .alloc(TypeId::TUPLE, std::mem::size_of::<Value>())
            .unwrap();
        // SAFETY: this test owns the full, live one-slot allocation.
        unsafe { record.data_ptr().cast::<Value>().write(Value::from_i64(73)) };
        let foreign = Value::from_ptr(record.as_ptr());
        let value = vm
            .execute_function_with_args(FunctionId(0), &[foreign])
            .unwrap();
        assert_eq!(
            value,
            if matches!(final_handler, I::GetException { .. }) {
                foreign
            } else {
                Value::unit()
            }
        );
        assert!(vm.state.heap.contains(record.as_ptr()));
        assert_eq!(vm.state.heap.stats().total_frees, 0);
        // SAFETY: the caller retained its original allocation throughout both handlers.
        unsafe { vm.state.heap.free(record) };
    }
}

#[test]
fn uncaught_rethrow_keeps_the_original_instruction_error_and_retires_the_pending_owner() {
    use verum_vbc::{FunctionId, Instruction as I, interpreter::InterpreterError};
    let wire = wire_body(&[
        I::TryBegin { handler_offset: 2 },
        I::Unreachable,
        I::RethrowException,
    ]);
    let module = deserialize_module_validated(&wire).unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    let error = vm.execute_function(FunctionId(0)).unwrap_err();
    assert!(
        matches!(error, InterpreterError::Unreachable { pc: 3 }),
        "{error}"
    );
    let stats = vm.state.heap.stats();
    assert_eq!((stats.total_allocs, stats.total_frees), (2, 2));
}

#[test]
fn a_recovered_owned_value_can_escape_the_handler() {
    check(
        r#"
        mount core.base.protocols.Drop;
        type Count is { value: Int };
        type Payload is { count: &mut Count, value: Int };
        implement Drop for Payload {
            fn drop(&mut self) { self.count.value = self.count.value + 1; }
        }
        fn probe()->Int {
            let mut count = Count { value: 0 };
            {
                let recovered: Payload = try {
                    throw Payload { count: &mut count, value: 73 }
                } recover |payload| { payload };
                if count.value != 0 { return 1; }
                if recovered.value != 73 { return 2; }
            }
            if count.value == 1 { 73 } else { 3 }
        }
    "#,
    );
}

#[test]
fn nested_recovery_blocks_transfer_the_whole_selected_binding() {
    check(
        r#"
        fn probe() -> Int {
            let first = try { throw 31 } recover |payload| { { (payload) } };
            let second = try { throw 42 } recover { payload => { payload } };
            first + second
        }
    "#,
    );
}

#[test]
fn copied_results_join_the_protected_body_and_every_returning_handler() {
    check(r#"
        fn select_value(fail: Bool) -> Int {
            let selected = try {
                if fail { throw 7; }
                29
            } recover {
                7 => 44,
                _ => 0,
            } finally { () };
            let copied = selected;
            copied
        }
        fn probe() -> Int { select_value(false) + select_value(true) }
    "#);
    check("fn probe()->Int { let selected=try {throw 5} recover |_| {73}; let copied=selected; copied }");
    check("fn probe()->Int { let selected=try {73} finally {19;}; let copied=selected; copied }");
    check(r#"
        type Cell is { value: Int };
        fn probe()->Int {
            let selected = try { Cell { value: 73 } } recover |_| { Cell { value: 0 } };
            let mut copied = selected;
            copied.value = 9;
            selected.value
        }
    "#);
}

#[test]
fn a_conflicting_or_unknown_recovery_value_cannot_authorize_a_copy() {
    for handler in ["|_| {\"text\"}", "|error| {error}", "{ 1 => 73, _ => false }"] {
        let source = format!(
            "fn probe(flag:Bool)->Int {{let selected=try {{73}} recover {handler}; if flag {{selected}} else {{0}}}}"
        );
        let ast = Parser::new(&source).parse_module().unwrap();
        let error = VbcCodegen::new().compile_module(&ast).unwrap_err();
        assert!(error.to_string().contains("retained source declaration"), "{error}");
    }
}

#[test]
fn unhandled_recovery_formats_a_record_message_and_a_real_variant_by_layout() {
    for (source, text) in [
        ("fn cleanup() -> Int { 1 } fn probe() -> Int { try { assert(false); 0 } recover |error| { let _ = cleanup(); throw error } }", "assertion failed"),
        ("type Failure is Code(Int) | Empty; fn probe() -> Int { throw Failure.Code(42) }", "Code(42)"),
    ] {
        let ast = Parser::new(source).parse_module().unwrap();
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new("exception_layout"));
        canonical_drop::initialize(&mut codegen);
        let image = codegen.compile_additional_module(&ast).unwrap();
        let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
        for module in [image, wire] {
            let entry = module.find_function_by_name("exception_layout.probe").unwrap();
            let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
            let error = vm.execute_function(entry).unwrap_err().to_string();
            assert!(error.contains("unhandled exception:") && error.contains(text), "{error}");
            assert!(!error.contains("invalid variant"), "{error}");
        }
    }
}
