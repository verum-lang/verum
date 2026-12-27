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
fn native_void_calls_retain_the_source_divergence_contract() {
    use verum_llvm::values::AnyValue;

    for (result, diverges) in [("!", true), ("()", false)] {
        let source = format!(
            r#"extern "C" {{ fn signal_done() -> {result}; }}
               fn probe() -> Int {{ unsafe {{ signal_done(); }}; 73 }}"#
        );
        let wire = source_image::specialize(source_image::module(&source));
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("ffi_void").with_debug_info(false),
        );
        lower.lower_module(&wire).unwrap();
        let module = lower.module();
        module.verify().unwrap();
        let external = module.get_function("signal_done").unwrap();
        assert!(external.get_type().get_return_type().is_none());
        let ir = module
            .get_function("probe")
            .unwrap()
            .print_to_string()
            .to_string();
        let (_, continuation) = ir.split_once("call void @signal_done(").expect(&ir);
        assert_eq!(
            continuation.contains("call void @verum_panic"),
            diverges,
            "{ir}"
        );
        if diverges {
            assert!(continuation.contains("unreachable"), "{ir}");
        }
    }
}

#[cfg(target_os = "macos")]
#[test]
fn an_unexpected_native_return_panics_instead_of_reaching_the_next_expression() {
    // The real pthread_testcancel is void(void). Without a pending cancellation
    // it returns, violating the second declaration's source promise.
    for (result, diverges) in [("()", false), ("!", true)] {
        let source = format!(
            r#"@ffi("libSystem.B.dylib") extern "C" {{ fn pthread_testcancel() -> {result}; }}
               fn main() -> Int {{ unsafe {{ pthread_testcancel(); }}; 73 }}"#
        );
        let run = source_image::execute_module(source_image::module(&source), |_| {});
        let stderr = verum_common::Text::from_utf8_lossy(&run.stderr);
        if diverges {
            assert_eq!(run.status.code(), Some(134), "{stderr}");
            assert!(
                stderr.contains("non-returning FFI function")
                    && stderr.contains("pthread_testcancel"),
                "{stderr}"
            );
        } else {
            assert_eq!(run.status.code(), Some(73), "{stderr}");
        }
    }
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
fn a_pointer_callback_requires_matching_result_evidence() {
    use verum_vbc::types::{CbgrTier, Mutability, TypeRef};

    let original = source_image::specialize(source_image::module(
        r#"extern "C" { fn receive(callback: fn(*mut Byte) -> *mut Byte); }
        fn forward(value: *mut Byte) -> *mut Byte { value }
        fn main() -> Int { unsafe { receive(forward); }; 73 }"#,
    ));
    let id = original.find_function_by_name("forward").unwrap();
    for matching in [true, false] {
        let mut wire = original.clone();
        let function = wire.get_function_mut(id).unwrap();
        let Some(TypeRef::Reference {
            tier: CbgrTier::Tier2,
            mutability,
            ..
        }) = function.semantic_return.as_mut()
        else {
            panic!("expected the raw pointer's Tier-2 declaration");
        };
        assert_eq!(*mutability, Mutability::Mutable);
        if !matching {
            // Keep the same runtime PTR and source spelling. A contradictory
            // semantic result must never authorize an integer-to-pointer thunk.
            *mutability = Mutability::Immutable;
        }
        let context = Context::create();
        let mut lower = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("pointer_callback").with_target("aarch64-apple-darwin"),
        );
        lower.lower_module(&wire).expect("callback lowering");
        let module = lower.module();
        let target = module.get_function("forward").unwrap();
        let result = target.get_type().get_return_type().unwrap();
        if matching {
            assert!(result.is_pointer_type());
            let thunk = module.get_function("verum.ffi.callback").unwrap();
            assert_eq!(thunk.get_type().get_return_type(), Some(result));
            assert_eq!(thunk.get_first_param().unwrap().get_type(), result);
        } else {
            assert_eq!(result, context.i64_type().into());
            assert!(module.get_function("verum.ffi.callback").is_none());
            assert!(
                module
                    .print_to_string()
                    .to_string()
                    .contains("FFI CreateCallback")
            );
        }
        module.verify().expect("verified callback or refusal");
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
