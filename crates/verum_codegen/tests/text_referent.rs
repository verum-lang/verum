//! A library is lowered before its exported entry points are attached.
//! The same Text exchange accepts a proven local cell or a direct descriptor.
#![cfg(any(target_os = "linux", target_os = "macos"))]

#[path = "support/native_library.rs"]
mod native_library;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use std::{os::unix::process::ExitStatusExt, process::Command};
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{Instruction, bytecode::decode_instructions, interpreter::Interpreter};

const OWNED: &str = include_str!("../../verum_vbc/tests/fixtures/text_referent_replacement.vr");
const FORWARD: &str = "\nfn forward(slot: &mut Text, next: Text) { replace_text(slot, next); }";

fn check_slot(source: &str) {
    let wire = source_image::module(source);
    let id = wire.find_function_by_name("probe").unwrap();
    let caller = wire.get_function(id).unwrap();
    let start = caller.bytecode_offset as usize;
    let body = decode_instructions(&wire.bytecode[start..start + caller.bytecode_length as usize])
        .unwrap();
    assert!(
        body.iter()
            .any(|op| matches!(op, Instruction::RefLocal { .. }))
    );
    let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
    assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(73));
    native_library::with_library(&wire, &[("probe", "invoke_probe")], |library| {
        // SAFETY: the only export wraps a nullary function returning Int.
        let probe =
            unsafe { library.get::<unsafe extern "C" fn() -> i64>(b"invoke_probe") }.unwrap();
        assert_eq!(unsafe { probe() }, 73);
    });
}

#[test]
fn a_local_cell_reaches_the_owned_text_descriptor_after_serialization() {
    check_slot(OWNED);
}

#[test]
fn the_same_exchange_observes_local_and_record_forwarded_text_borrows() {
    check_slot(
        r#"
        type Writer is { output: &mut Text };
        fn writer(output: &mut Text) -> Writer { Writer { output } }
        fn replace_text(slot: &mut Text, next: Text) { *slot = next; }
        fn write_part(target: &mut Writer) -> Int {
            replace_text(target.output, f"{45678}");
            let first = target.output.len();
            replace_text(target.output, f"{90}");
            first
        }
        fn probe() -> Int {
            let mut direct = f"{10}";
            let mut stored = f"{20}";
            replace_text(&mut direct, f"{123}");
            let mut target = writer(&mut stored);
            let first = write_part(&mut target);
            if first == 5 && direct.len() == 3 && stored.len() == 2 { 73 } else { 0 }
        }
    "#,
    );
}

#[test]
fn an_unsealed_writer_source_does_not_authorize_a_descriptor_load() {
    // In a library there may be additional roots after lowering. A second
    // constructor caller can supply a descriptor directly instead of a slot.
    // A constructor's own local cell dies before its result can be read.
    // Inspect that image statically, never execute the dangling reference.
    for (constructor, extra, proved) in [
        ("Writer { output }", "", true),
        (
            "Writer { output }",
            "fn outside(source: &mut Text) -> Writer { writer(source) }",
            false,
        ),
        (r#"let mut retired = "old"; Writer { output: &mut retired }"#, "", false),
    ] {
        let source = format!(
            r#"
            type Writer is {{ output: &mut Text }};
            fn writer(output: &mut Text) -> Writer {{ {constructor} }}
            fn exchange(slot: &mut Text, next: Text) {{ *slot = next; }}
            fn write_part(target: &mut Writer, next: Text) {{
                exchange(target.output, next);
            }}
            fn probe() -> Int {{
                let mut local = "start";
                let mut target = writer(&mut local);
                write_part(&mut target, "end");
                local.len()
            }}
            {extra}
        "#
        );
        let wire = source_image::module(&source);
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("stored_reference_roots").with_debug_info(false),
        );
        lower.lower_module(&wire).unwrap();
        let native = lower.module();
        native.verify().unwrap();
        let ir = native.get_function("exchange").unwrap().print_to_string().to_string();
        assert!(ir.contains("call void @verum_text_exchange("));
        assert_eq!(ir.contains("reference_value_load"), proved, "{ir}");
    }
}

#[test]
fn an_unknown_forwarded_reference_prevents_a_speculative_slot_load() {
    for unknown in [true, false] {
        let mut source = verum_common::Text::from(OWNED);
        if unknown {
            source.push_str(FORWARD);
        }
        let wire = source_image::module(source.as_str());
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("reference_roots").with_debug_info(false),
        );
        lower.lower_module(&wire).unwrap();
        let native = lower.module();
        native.verify().unwrap();
        let body = |name| {
            native
                .get_function(name)
                .unwrap()
                .print_to_string()
                .to_string()
        };
        assert!(body("probe").contains("call void @replace_text("));
        if unknown {
            assert!(body("forward").contains("call void @replace_text("));
        }
        let selected = body("replace_text");
        assert!(selected.contains("call void @verum_text_exchange("));
        assert_eq!(
            selected.contains("reference_value_load"),
            !unknown,
            "{selected}"
        );
    }
}

// This executable harness links the Darwin system ABI.
#[cfg(target_os = "macos")]
#[test]
fn a_closed_program_retains_the_reachable_slot_proof() {
    let mut source = verum_common::Text::from(OWNED);
    source.push_str(FORWARD);
    source.push_str("\nfn main() -> Int { probe() }");
    source_image::run_with(source.as_str(), |module| {
        let selected = module
            .get_function("replace_text")
            .unwrap()
            .print_to_string();
        assert!(
            selected.to_string().contains("reference_value_load"),
            "{selected}"
        );
    });
}

#[test]
fn replacing_a_borrowed_payload_does_not_change_the_literal_or_the_source() {
    check_slot(
        r#"
        fn replace_text(slot: &mut Text, next: Text) { *slot = next; }
        fn probe() -> Int {
            let original = f"{123456789}";
            let mut dest = "old";
            replace_text(&mut dest, original);
            let first = dest.len();
            replace_text(&mut dest, "later");
            if first == 9 && original.len() == 9 && dest.len() == 5 && "old".len() == 3 {
                73
            } else { 0 }
        }
    "#,
    );
}

fn direct_exchange(invalid: bool) {
    let wire = source_image::module(
        r#"
        fn pooled() -> Text { "old" }
        fn incoming() -> Text { f"{123456789}" }
        fn replace_text(slot: &mut Text, next: Text) { *slot = next; }
        fn consume(value: Text) -> Int { value.len() }
    "#,
    );
    native_library::with_library(
        &wire,
        &[
            ("pooled", "make_pooled"),
            ("incoming", "make_owned"),
            ("replace_text", "exchange"),
            ("consume", "measure"),
        ],
        |lib| {
            type Make = unsafe extern "C" fn() -> *mut u64;
            type Replace = unsafe extern "C" fn(*mut u64, *mut u64);
            type Measure = unsafe extern "C" fn(*mut u64) -> i64;
            // SAFETY: generated Text parameters and results use the pointer ABI.
            // The image supplies both live descriptors. Only the child corrupts
            // the receipt in the allocated descriptor, never the bytes or pointer.
            unsafe {
                let pooled = lib.get::<Make>(b"make_pooled").unwrap();
                let incoming = lib.get::<Make>(b"make_owned").unwrap();
                let exchange = lib.get::<Replace>(b"exchange").unwrap();
                let measure = lib.get::<Measure>(b"measure").unwrap();
                let target = pooled();
                let source = incoming();
                assert!(!target.is_null() && !source.is_null());
                if invalid {
                    target
                        .cast::<u8>()
                        .add(verum_common::layout::TEXT_SIZE as usize)
                        .cast::<u64>()
                        .write(u64::MAX);
                }
                exchange(target, source);
                assert!(!invalid, "an invalid receipt reached publication");
                assert_eq!(measure(target), 9);
                assert_eq!(measure(pooled()), 3);
            }
        },
    );
}

#[test]
fn a_direct_descriptor_needs_no_extra_load_and_still_checks_its_receipt() {
    const CHILD: &str = "VERUM_TEST_INVALID_TEXT_REFERENT";
    if std::env::var_os(CHILD).is_some() {
        direct_exchange(true);
        return;
    }
    direct_exchange(false);
    let mut command = Command::new(std::env::current_exe().unwrap());
    // We already isolate this test. A second libtest process would hide
    // the actual signal behind a generic test failure.
    #[cfg(panic = "abort")]
    command.args(["-Z", "unstable-options", "--force-run-in-process"]);
    let child = command
        .arg("a_direct_descriptor_needs_no_extra_load_and_still_checks_its_receipt")
        .env(CHILD, "1")
        .output()
        .unwrap();
    // llvm.trap is SIGILL or SIGTRAP. A native access fault is a test failure.
    assert!(matches!(child.status.signal(), Some(4 | 5)), "{child:?}");
}
