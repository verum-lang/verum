#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

use std::io::Write;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_common::Text;
use verum_llvm::context::Context;

const WATCH: &str = "sys/darwin/libsystem.vr KEvent DarwinTimespec kqueue kevent receive_kevent kevent_zeroed close EV_ADD EV_ONESHOT EVFILT_READ EVFILT_TIMER";

#[test]
fn actual_kqueue_writes_readable_bytes_timer_filter_and_opaque_cookie() {
    let image = stdlib_client::module(WATCH, include_str!("fixtures/darwin_kevent_exchange.vr"));
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let (reader, mut writer) = std::io::pipe().unwrap();
    writer.write_all(b"pipe").unwrap();
    let result = source_image::execute_with_command(
        wire,
        |native| {
            let kqueue = native.get_function("kqueue").unwrap().get_type();
            let kevent = native.get_function("kevent").unwrap().get_type();
            assert_eq!(kqueue.count_param_types(), 0);
            assert_eq!(kevent.count_param_types(), 6);
            for function in [kqueue, kevent] {
                assert_eq!(
                    function
                        .get_return_type()
                        .unwrap()
                        .into_int_type()
                        .get_bit_width(),
                    32
                );
            }
            let params = kevent.get_param_types();
            for n in [0, 2, 4] {
                assert_eq!(params[n].into_int_type().get_bit_width(), 32);
                assert!(params[n + 1].is_pointer_type());
            }
        },
        |child| {
            child.stdin(reader);
        },
    );
    assert_eq!(
        result.status.code(),
        Some(73),
        "{}",
        Text::from_utf8_lossy(&result.stderr)
    );
}

#[test]
fn unknown_record_storage_cannot_be_packed_as_a_verum_allocation() {
    let image = stdlib_client::module(
        WATCH,
        r#"module unknown_kevent_input;
        mount core.sys.darwin.libsystem.{KEvent, DarwinTimespec, kevent, kevent_zeroed};
        fn observe(change: &KEvent, deadline: &DarwinTimespec) -> Int32 {
            unsafe { kevent(-1, change, 1, 0 as &unsafe KEvent, 0, deadline) }
        }
        fn main() -> Int {
            let change = kevent_zeroed();
            let deadline = DarwinTimespec { tv_sec: 0, tv_nsec: 0 };
            observe(&change, &deadline) as Int
        }
    "#,
    );
    let context = Context::create();
    let mut native = VbcToLlvmLowering::new(&context, LoweringConfig::debug("borrowed_origin"));
    let error = native
        .lower_module(&source_image::specialize(image))
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("kevent argument 1 has no selected record storage"),
        "{error}"
    );
}

#[test]
fn mismatched_foreign_field_names_reject_an_otherwise_matching_record() {
    let mut image =
        stdlib_client::module(WATCH, include_str!("fixtures/darwin_kevent_exchange.vr"));
    let index = image
        .ffi_layouts
        .iter()
        .position(|record| image.get_string(record.name) == Some("KEvent"))
        .unwrap();
    let record = &mut image.ffi_layouts[index];
    let filter = record.fields[1].name;
    record.fields[1].name = record.fields[2].name;
    record.fields[2].name = filter;
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let context = Context::create();
    let mut native = VbcToLlvmLowering::new(&context, LoweringConfig::debug("field_names"));
    let error = native
        .lower_module(&source_image::specialize(wire))
        .unwrap_err()
        .to_string();
    assert!(error.contains("KEvent field 1 does not match"), "{error}");
}
