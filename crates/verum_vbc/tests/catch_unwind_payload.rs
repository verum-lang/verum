//! T1536: catch errors use the callee's nominal descriptor in both tiers.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::codegen::VbcCodegen;
use verum_vbc::interpreter::{self as heap, Interpreter};
use verum_vbc::module::VbcModule;
use verum_vbc::value::Value;

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

fn source(owner: &str, error: &str, invocation: &str) -> String {
    format!(
        r#"
module {owner};
type Location is {{ file: Text, line: Int, column: Int }};
type {error} is {{ message: Text, location: Maybe<Location> }};
@intrinsic("catch_unwind")
fn fence<T>(f: fn() -> T) -> Result<T, {error}> {{ @intrinsic("catch_unwind", f) }}
fn victim() -> Int {{ panic("payload-seven"); 0 }}
fn probe() -> Result<Int, {error}> {{ {invocation} }}
"#
    )
}

fn compile(source: &str) -> Result<VbcModule, String> {
    let ast = Parser::new(source).parse_module().expect("valid source");
    VbcCodegen::new()
        .compile_module(&ast)
        .map_err(|e| format!("{e:?}"))
}

fn probe_entry(module: &VbcModule) -> verum_vbc::module::FunctionId {
    module
        .functions
        .iter()
        .find(|fd| {
            module
                .get_string(fd.name)
                .is_some_and(|name| name == "probe" || name.ends_with(".probe"))
        })
        .expect("probe")
        .id
}

fn run(module: VbcModule) -> (Interpreter, Value) {
    let id = probe_entry(&module);
    let mut interpreter = Interpreter::new(Arc::new(module));
    let result = interpreter
        .execute_function(id)
        .expect("catch must return normally");
    assert_eq!(interpreter.state.call_stack.depth(), 0);
    assert!(interpreter.state.exception_handlers.is_empty());
    (interpreter, result)
}

fn caught_error(value: Value) -> Value {
    assert!(value.is_ptr() && !value.is_nil());
    // SAFETY: a compiled catch returns a freshly allocated Result variant.
    unsafe {
        assert_eq!(heap::variant_tag(value.as_ptr()), 1);
        *(value.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE + 8) as *const Value)
    }
}

#[test]
fn both_declared_public_error_shapes_keep_nominal_identity_message_and_none() {
    for (owner, error) in [
        ("core.base.panic", "PanicInfo"),
        ("core.intrinsics.control", "IntrinsicPanicInfo"),
    ] {
        let module = compile(&source(owner, error, "fence(|| victim())")).expect("compile");
        let type_id = module
            .types
            .iter()
            .find(|td| module.get_string(td.name) == Some(error))
            .expect("error type")
            .id;
        let (_interpreter, result) = run(module);
        let error = caught_error(result);
        // SAFETY: the result payload is the two-field catch error record.
        unsafe {
            assert_eq!(
                heap::ObjectHeader::ref_or_stub(error.as_ptr()).type_id,
                type_id
            );
            let fields = error.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE) as *const Value;
            let message = *fields;
            let location = *fields.add(1);
            assert_eq!(heap::variant_tag(location.as_ptr()), 0);
            // The interpreter's text heap stores UTF-8 behind its text header.
            let (bytes, len) =
                heap::text_record_payload(message.as_ptr::<u8>()).expect("Text payload");
            assert_eq!(std::slice::from_raw_parts(bytes, len), b"payload-seven");
        }
    }
}

#[test]
fn raw_intrinsic_uses_canonical_origin_not_enclosing_return_type() {
    let text = source(
        "core.intrinsics.control",
        "IntrinsicPanicInfo",
        "@intrinsic(\"catch_unwind\", || victim())",
    ) + "\nfn integer_caller() -> Int { let result = @intrinsic(\"catch_unwind\", || 7); 7 }\n";
    let module = compile(&text).expect("canonical raw intrinsic in an Int caller");
    let (_interpreter, result) = run(module);
    let _ = caught_error(result);
}

#[test]
fn raw_intrinsic_rejects_same_leaf_from_foreign_module() {
    let text = source(
        "foreign.control",
        "IntrinsicPanicInfo",
        "@intrinsic(\"catch_unwind\", || victim())",
    );
    let error = compile(&text).expect_err("a foreign leaf is not canonical authority");
    assert!(
        error.contains("core.intrinsics.control.IntrinsicPanicInfo"),
        "{error}"
    );
}

#[test]
fn invalid_declared_payload_shape_is_rejected() {
    let text = source("core.base.panic", "PanicInfo", "fence(|| victim())")
        .replace("message: Text", "message: Int");
    let error = compile(&text).expect_err("message must be Text");
    assert!(error.contains("error descriptor must declare"), "{error}");
}

#[test]
fn inline_catch_passes_success_and_survives_nested_panics() {
    let text = source(
        "core.base.panic",
        "PanicInfo",
        "fence(|| { let inner = fence(|| victim()); 37 })",
    );
    let (_interpreter, result) = run(compile(&text).expect("compile"));
    // SAFETY: Result.Ok contains one integer payload.
    unsafe {
        assert_eq!(heap::variant_tag(result.as_ptr()), 0);
        assert_eq!(
            (*(result.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE + 8) as *const Value)).as_i64(),
            37
        );
    }
}

#[test]
fn inline_handler_does_not_catch_nonpanic_runtime_faults() {
    let mut module = compile(&source(
        "core.base.panic",
        "PanicInfo",
        "fence(|| victim())",
    ))
    .expect("compile");
    let victim = module
        .functions
        .iter_mut()
        .find(|fd| {
            module
                .strings
                .get(fd.name)
                .is_some_and(|name| name == "victim" || name.ends_with(".victim"))
        })
        .expect("victim");
    // An invalid opcode is an interpreter fault, never a language panic.
    module.bytecode[victim.bytecode_offset as usize] = 0xff;
    let id = module
        .functions
        .iter()
        .find(|fd| {
            module
                .get_string(fd.name)
                .is_some_and(|name| name == "probe" || name.ends_with(".probe"))
        })
        .unwrap()
        .id;
    let error = Interpreter::new(Arc::new(module))
        .execute_function(id)
        .expect_err("fault must propagate");
    assert!(!matches!(
        error,
        verum_vbc::interpreter::InterpreterError::Panic { .. }
    ));
}

#[test]
fn inner_catch_does_not_replace_the_later_outer_panic_message() {
    let module = public_panic::program(r#"
        module app.nested;
        mount core.base.panic.{PanicInfo, catch_unwind};
        fn probe() -> Result<Int, PanicInfo> {
            catch_unwind(|| {
                let inner = catch_unwind(|| { panic("inner message"); 0 });
                panic("outer message"); 0
            })
        }
    "#);
    let (_interpreter, result) = run(module);
    let error = caught_error(result);
    // SAFETY: the caught error is a two-field record and field zero is Text.
    unsafe {
        let message = *(error.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE) as *const Value);
        let (bytes, len) = heap::text_record_payload(message.as_ptr()).expect("Text");
        assert_eq!(std::slice::from_raw_parts(bytes, len), b"outer message");
    }
}

#[test]
fn an_unlinked_destructor_declaration_cannot_be_caught_as_a_user_panic() {
    let text = source(
        "core.base.panic",
        "PanicInfo",
        r#"fence(|| {
        let inner = fence(|| { panic("inner message"); 0 });
        panic("outer message"); 0
    })"#,
    );
    let module = compile(&text).expect("standalone module omits the Result definition");
    let entry = probe_entry(&module);
    assert!(module.get_type(verum_vbc::TypeId::RESULT).is_none());
    let error = Interpreter::new(module.into()).execute_function(entry).unwrap_err();
    assert!(matches!(error, heap::InterpreterError::InvalidOperand { ref message }
        if message.contains("typed destruction has no descriptor") && message.contains("Result")), "{error:?}");
}

#[test]
fn panic_unwind_removes_contexts_and_registers_owned_by_departing_frames() {
    use verum_vbc::instruction::{Instruction, Reg};
    let mut module = compile(&source(
        "core.base.panic",
        "PanicInfo",
        "fence(|| victim())",
    ))
    .expect("compile");
    let message_id = module.intern_string("context panic");
    let start = module.bytecode.len();
    for instruction in [
        Instruction::LoadSmallI {
            dst: Reg(0),
            value: 7,
        },
        Instruction::CtxProvide {
            ctx_type: 98765,
            value: Reg(0),
            body_offset: 0,
        },
        Instruction::Panic {
            message_id: message_id.0,
        },
    ] {
        verum_vbc::bytecode::encode_instruction(&instruction, &mut module.bytecode);
    }
    let descriptor = module
        .functions
        .iter_mut()
        .find(|fd| {
            module
                .strings
                .get(fd.name)
                .is_some_and(|name| name.ends_with(".victim"))
        })
        .expect("victim");
    descriptor.bytecode_offset = start as u32;
    descriptor.bytecode_length = (module.bytecode.len() - start) as u32;
    let (interpreter, result) = run(module);
    let _ = caught_error(result);
    assert!(interpreter.state.context_stack.get(98765).is_none());
    assert_eq!(interpreter.state.registers.top(), 0);
}

#[test]
fn runtime_panic_text_crosses_calls_and_keeps_its_utf8_bytes() {
    for (message, body) in [
        ("short", r#"@intrinsic("panic", message)"#),
        ("два разных сообщения", "panic(message)"),
    ] {
        let mut program = source("core.intrinsics.control", "IntrinsicPanicInfo", "fence(|| victim())");
        program = program.replace(
            r#"fn victim() -> Int { panic("payload-seven"); 0 }"#,
            &format!("fn fail(message:Text) -> Never {{ {body} }}\nfn victim()->Int {{ fail(\"{message}\"); 0 }}"),
        );
        let module = compile(&program).expect("compile the runtime operand");
        let module = verum_vbc::deserialize::deserialize_module(
            &verum_vbc::serialize::serialize_module(&module).expect("serialize"),
        ).expect("read the panic operand");
        verum_vbc::validate::validate_module(&module).expect("valid runtime panic register");
        let victim = module.find_function_by_name("core.intrinsics.control.victim").unwrap();
        let (mut vm, result) = run(module);
        let error = caught_error(result);
        // SAFETY: catch returns its declared two-field error record whose first member is Text.
        let received = unsafe {
            let value = *(error.as_ptr::<u8>().add(heap::OBJECT_HEADER_SIZE) as *const Value);
            if value.is_small_string() {
                value.as_small_string().as_bytes().to_vec()
            } else {
                let (pointer, length) = heap::text_record_payload(value.as_ptr::<u8>()).expect("panic text");
                std::slice::from_raw_parts(pointer, length).to_vec()
            }
        };
        assert_eq!(received, message.as_bytes());
        assert!(matches!(
            vm.execute_function(victim),
            Err(heap::InterpreterError::Panic { message: actual }) if actual == message
        ));
    }
}

#[test]
fn qualified_user_functions_do_not_receive_the_panic_primitive() {
    let source = include_str!("fixtures/panic_homonyms.vr");
    let original = compile(source).expect("source image");
    let bytes = verum_vbc::serialize::serialize_module(&original).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [original, wire] {
        let entry = image.find_function_by_name("application.main").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn located_panic_preserves_owned_fields_and_rethrows_nonpanic_issuers() {
    let original = compile(include_str!("fixtures/located_panic.vr")).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&original).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [original, wire] {
        let mut vm = Interpreter::try_new_validated(module.clone().into()).unwrap();
        for (name, expected) in [("main", 73), ("pass_throw", 39)] {
            let entry = module.find_function_by_name(&format!("core.intrinsics.control.{name}")).unwrap();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(expected), "{name}");
        }
        let fatal = module.find_function_by_name("core.intrinsics.control.fatal").unwrap();
        assert!(matches!(vm.execute_function(fatal), Err(heap::InterpreterError::ProcessExit(37))));
    }
}

#[test]
fn typed_lexical_recovery_distinguishes_issued_and_explicit_values() {
    let cases = r#"
        fn lexical_site() -> Int {
            try { raise_site("сообщение с местом", "исходник.vr", 719, 23); 0 }
            recover |info: IntrinsicPanicInfo| { verify(&info) }
        }
        fn lexical_throw() -> Int {
            try { throw IntrinsicPanicInfo { message: "ordinary", location: Maybe.None } }
            recover |info: IntrinsicPanicInfo| {
                if info.message == "ordinary" && info.location is Maybe.None { 47 } else { 2 }
            }
        }
        fn throw_number() -> Int { throw 39; }
        fn pass_other() -> Int {
            try {
                try { throw_number() } recover |_info: IntrinsicPanicInfo| { 2 }
            } recover |actual| { actual }
        }
    "#;
    let declarations = include_str!("fixtures/located_panic.vr");
    let compiled = compile(&format!("{declarations}\n{cases}")).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&compiled).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [compiled, wire] {
        let mut vm = Interpreter::try_new_validated(module.clone().into()).unwrap();
        for (case, expected) in [("lexical_site", 73), ("lexical_throw", 47), ("pass_other", 39)] {
            let entry = module.find_function_by_name(&format!("core.intrinsics.control.{case}")).unwrap();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(expected), "{case}");
        }
    }

    let unrelated = format!("{declarations}\n{cases}").replace(
        "module core.intrinsics.control;", "module unrelated.packet;");
    // The homonym is an ordinary owned record. Even Maybe.None needs its
    // declaring type for destruction of the location field.
    let ordinary_throw = |module: &VbcModule| {
        let entry = module.find_function_by_name("unrelated.packet.lexical_throw").unwrap();
        let function = module.get_function(entry).unwrap();
        let start = function.bytecode_offset as usize;
        let end = start + function.bytecode_length as usize;
        let code = verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end]).unwrap();
        assert!(!code.iter().any(|op| matches!(op, verum_vbc::Instruction::TakePanic { .. })));
        entry
    };
    let unlinked = compile(&unrelated).unwrap();
    assert!(unlinked.get_type(verum_vbc::TypeId::MAYBE).is_none());
    let entry = ordinary_throw(&unlinked);
    let mut vm = Interpreter::try_new_validated(unlinked.into()).unwrap();
    let error = vm.execute_function(entry).unwrap_err();
    let missing = format!("typed destruction has no descriptor for {:?}", verum_vbc::TypeId::MAYBE);
    assert!(matches!(error, heap::InterpreterError::InvalidOperand { ref message }
        if message.contains(missing.as_str()) && message.contains("IntrinsicPanicInfo")), "{error:?}");

    let linked = stdlib_client::module("base/maybe.vr Maybe\nbase/result.vr Result", &unrelated);
    let bytes = verum_vbc::serialize::serialize_module(&linked).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [linked, wire] {
        assert!(module.get_type(verum_vbc::TypeId::MAYBE).is_some());
        let entry = ordinary_throw(&module);
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(47));
    }
}

#[test]
fn incompatible_catch_location_and_older_panic_wire_are_rejected() {
    use verum_vbc::{Instruction, instruction::{ExtendedSubOpcode, Reg}};
    let source = include_str!("fixtures/located_panic.vr");
    let invalid = source.replace("column: Int, file: Text", "column: Text, file: Text");
    assert!(compile(&invalid).unwrap_err().contains("invalid catch_unwind location field"));
    let mut image = compile(source).unwrap();
    image.header.version_minor = 75;
    let err = verum_vbc::validate::validate_module(&image).unwrap_err();
    assert!(format!("{err:?}").contains("requires VBC minor 76"));
    let image = compile(source).unwrap();
    let mut invalid = image.clone();
    let f = invalid.functions.iter().find(|function| function.instructions.as_ref()
        .is_some_and(|ops| ops.iter().any(|op| matches!(op, Instruction::TakePanic { .. })))).unwrap();
    let start = f.bytecode_offset as usize;
    let end = start + f.bytecode_length as usize;
    let mut instructions = verum_vbc::bytecode::decode_instructions(&invalid.bytecode[start..end]).unwrap();
    let take = instructions.iter_mut().find(|i| matches!(i, Instruction::TakePanic { .. })).unwrap();
    *take = Instruction::TakePanic { message: Reg(0), file: Reg(0), line: Reg(1), column: Reg(2) };
    let mut encoded = Vec::new();
    verum_vbc::bytecode::encode_instructions(&instructions, &mut encoded);
    assert_eq!(encoded.len(), end - start);
    invalid.bytecode[start..end].copy_from_slice(&encoded);
    assert!(format!("{:?}", verum_vbc::validate::validate_module(&invalid).unwrap_err()).contains("result registers must be distinct"));
    assert_eq!(ExtendedSubOpcode::from_byte(0x16), Some(ExtendedSubOpcode::PanicAt));
    assert_eq!(ExtendedSubOpcode::from_byte(0x17), Some(ExtendedSubOpcode::TakePanic));
    let mut legacy = compile("fn probe()->Int { 71 }").unwrap();
    legacy.header.version_minor = 75;
    let bytes = verum_vbc::serialize::serialize_module(&legacy).unwrap();
    let legacy = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    assert_eq!(run(legacy).1.try_as_i64(), Some(71));
}

#[path = "fixtures/public_panic.rs"]
mod public_panic;

#[test]
fn async_callbacks_keep_their_own_results_and_panic_locations_across_tasks() {
    let source = public_panic::program(include_str!("fixtures/async_panic_boundary.vr"));
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [source, wire] {
        let entry = module.find_function_by_name("app.async_panic_boundary.main").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn public_panic_hook_and_resume_preserve_the_original_owner() {
    let original = public_panic::program(include_str!("fixtures/public_panic.vr"));
    let bytes = verum_vbc::serialize::serialize_module(&original).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [original, wire] {
        for (name, result) in [("default_entry", 74), ("no_site_entry", 75), ("cleared_entry", 76), ("captured_entry", 77), ("main", 73)] {
            let mut vm = Interpreter::try_new_validated(module.clone().into()).unwrap();
            vm.run_global_ctors().unwrap();
            let entry = module.find_function_by_name(&format!("app.panic_probe.{name}")).unwrap();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(result), "{name}");
        }
        let fatal = module.find_function_by_name("app.panic_probe.fatal_entry").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert!(matches!(vm.execute_function(fatal), Err(heap::InterpreterError::ProcessExit(134))));
    }
}
