#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_llvm::{
    attributes::{Attribute, AttributeLoc},
    context::Context,
};

#[cfg(target_os = "macos")]
#[test]
fn the_system_search_calls_the_selected_byte_comparator() {
    source_image::run(include_str!("fixtures/ffi_scalar_callback.vr"));
}

#[test]
fn narrow_callback_values_use_the_target_c_abi() {
    let wire = source_image::specialize(source_image::module(
        r#"module narrow_callbacks;
        extern "C" { fn receive(callback: fn(Int8, Bool) -> Int16); }
        fn choose(value: Int8, take: Bool) -> Int16 { if take { value as Int16 } else { -1 } }
        fn main() -> Int { unsafe { receive(choose); }; 73 }"#,
    ));
    let signext = Attribute::get_named_enum_kind_id("signext");
    let zeroext = Attribute::get_named_enum_kind_id("zeroext");
    for (triple, signed, boolean) in [
        ("aarch64-apple-darwin", true, true),
        ("x86_64-unknown-linux-gnu", true, true),
        ("aarch64-unknown-linux-gnu", false, false),
        ("x86_64-pc-windows-msvc", false, true),
    ] {
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("callback").with_target(triple),
        );
        lower.lower_module(&wire).expect("native lowering");
        let module = lower.module();
        let thunk = module.get_function("verum.ffi.callback").expect(triple);
        assert_eq!(
            thunk
                .get_enum_attribute(AttributeLoc::Return, signext)
                .is_some(),
            signed,
            "{triple}"
        );
        assert_eq!(
            thunk
                .get_enum_attribute(AttributeLoc::Param(0), signext)
                .is_some(),
            signed,
            "{triple}"
        );
        assert_eq!(
            thunk
                .get_enum_attribute(AttributeLoc::Param(1), zeroext)
                .is_some(),
            boolean,
            "{triple}"
        );
        assert_eq!(
            thunk
                .get_nth_param(1)
                .unwrap()
                .into_int_value()
                .get_type()
                .get_bit_width(),
            1
        );
        module.verify().expect("verified callback ABI");
    }
}

#[test]
fn a_legacy_callback_without_its_parameter_declaration_refuses_formation() {
    let mut wire = source_image::specialize(source_image::module(include_str!(
        "fixtures/ffi_scalar_callback.vr"
    )));
    let comparator = wire
        .functions
        .iter()
        .find(|f| {
            wire.get_string(f.name)
                .is_some_and(|s| s.rsplit('.').next() == Some("compare_bytes"))
        })
        .expect("declared comparator")
        .id;
    wire.get_function_mut(comparator).unwrap().semantic_params = None;
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("archived_callback").with_target("aarch64-apple-darwin"),
    );
    lower.lower_module(&wire).expect("archive lowering");
    let module = lower.module();
    assert!(module.get_function("verum.ffi.callback").is_none());
    assert!(
        module
            .print_to_string()
            .to_string()
            .contains("FFI CreateCallback")
    );
    module.verify().expect("verified refusal");
}
