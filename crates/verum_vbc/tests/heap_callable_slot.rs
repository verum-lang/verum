#![cfg(feature = "codegen")]

#[path = "fixtures/heap_callable_slot.rs"]
mod fixture;

use verum_vbc::{
    VbcModule, deserialize::deserialize_module_validated, interpreter::Interpreter,
    serialize::serialize_module,
};

fn both(image: VbcModule) -> [VbcModule; 2] {
    let restored = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    [image, restored]
}

#[test]
fn conditional_release_preserves_captures_and_other_owners() {
    for image in both(fixture::module()) {
        let entry = image.find_function_by_name("callable_slot.probe_slot").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn a_different_callable_signature_is_refused_before_release() {
    for image in both(fixture::mismatch_module()) {
        let entry = image.find_function_by_name("callable_slot_mismatch.main").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let error = vm.execute_function(entry).unwrap_err();
        assert!(error.to_string().contains("differs from the allocating constructor"), "{error}");
    }
}

#[test]
fn only_the_live_initialized_slot_of_its_declared_function_can_be_emptied() {
    for image in both(fixture::module()) {
        let id = |suffix: &str| image.find_function_by_name(&format!("callable_slot.{suffix}")).unwrap();
        let (issue, release, wrong, retire) = (id("named_slot"), id("release"), id("release_unary"), id("retire"));
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let pointer = vm.execute_function(issue).unwrap();
        let mismatch = vm.call(wrong, &[pointer]).unwrap_err();
        assert!(mismatch.to_string().contains("differs from the allocating constructor"), "{mismatch}");
        assert!(vm.call(release, &[pointer]).unwrap().as_bool());
        let empty = vm.call(release, &[pointer]).unwrap_err();
        assert!(empty.to_string().contains("already transferred"), "{empty}");
        assert!(vm.call(retire, &[pointer]).unwrap().as_bool());
        let stale = vm.call(release, &[pointer]).unwrap_err();
        assert!(stale.to_string().contains("complete live allocation"), "{stale}");
    }
}

#[test]
fn release_requires_unique_raw_storage_of_a_synchronous_function() {
    use verum_fast_parser::Parser;
    use verum_vbc::codegen::VbcCodegen;

    for (pointee, reason) in [
        ("&unsafe mut Int", "synchronous function"),
        ("&unsafe mut async fn() -> Int", "synchronous function"),
        ("&unsafe fn() -> Int", "mutable raw pointee"),
        ("&mut fn() -> Int", "raw pointee"),
    ] {
        let source = format!(r#"fn probe(p: {pointee}) -> Bool {{ unsafe {{ @intrinsic("heap_slot_try_release_callable", p) }} }}"#);
        let parsed = Parser::new(&source).parse_module().unwrap();
        let error = VbcCodegen::new().compile_module(&parsed).unwrap_err();
        assert!(error.to_string().contains(reason), "{source}: {error}");
    }
}

#[test]
fn the_new_release_is_rejected_by_a_legacy_header() {
    let mut image = fixture::module();
    image.header.version_minor = verum_vbc::format::HEAP_SLOT_CALLABLE_RELEASE_VERSION - 1;
    let error = verum_vbc::validate::validate_module(&image).unwrap_err();
    assert!(error.to_string().contains("requires VBC 2.94"), "{error}");
    let mut legacy_bytes = serialize_module(&image).unwrap();
    legacy_bytes[6..8].copy_from_slice(&image.header.version_minor.to_le_bytes());
    let error = deserialize_module_validated(&legacy_bytes).unwrap_err();
    assert!(error.to_string().contains("requires VBC 2.94"), "{error}");

    let source = r#"fn take(slot: &unsafe mut Int) -> Int { unsafe { @intrinsic("heap_slot_take", slot) } }"#;
    let parsed = verum_fast_parser::Parser::new(source).parse_module().unwrap();
    let mut previous = verum_vbc::codegen::VbcCodegen::new().compile_module(&parsed).unwrap();
    previous.header.version_minor = image.header.version_minor;
    let mut previous_bytes = serialize_module(&previous).unwrap();
    previous_bytes[6..8].copy_from_slice(&previous.header.version_minor.to_le_bytes());
    deserialize_module_validated(&previous_bytes).unwrap();
}

#[test]
fn destroying_the_allocating_element_requires_its_wire_version() {
    let source = r#"fn clear(slot: &unsafe mut Int) { unsafe { @intrinsic("heap_slot_drop", slot); } }"#;
    let ast = verum_fast_parser::Parser::new(source).parse_module().unwrap();
    let mut image = verum_vbc::codegen::VbcCodegen::new().compile_module(&ast).unwrap();
    let mut bytes = serialize_module(&image).unwrap();
    deserialize_module_validated(&bytes).unwrap();
    image.header.version_minor = verum_vbc::format::HEAP_SLOT_DROP_VERSION - 1;
    let reason = "allocated Heap destruction requires VBC 2.113";
    let error = verum_vbc::validate::validate_module(&image).unwrap_err();
    assert!(error.to_string().contains(reason), "{error}");
    bytes[6..8].copy_from_slice(&image.header.version_minor.to_le_bytes());
    let error = deserialize_module_validated(&bytes).unwrap_err();
    assert!(error.to_string().contains(reason), "{error}");
}
