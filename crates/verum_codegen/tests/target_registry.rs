//! Keep this as a separate test executable. LLVM's target registry lives
//! for the process lifetime, so another test could mask eager registration.
use verum_codegen::llvm::target_settings::TargetSettings;
use verum_llvm::targets::{Target, TargetTriple};

#[test]
fn host_queries_leave_cross_backends_cold_until_requested() {
    let host = TargetSettings::resolve(None, None, None).unwrap();
    let other = "wasm32-unknown-unknown";
    let triple = TargetTriple::create(other);
    assert!(Target::from_triple(&triple).is_err());

    let native = host.capabilities().unwrap();
    assert_eq!(native.triple, host.triple);
    assert_eq!(native.layout, host.layout().unwrap());
    assert!(Target::from_triple(&triple).is_err());

    let cross = TargetSettings::resolve(Some(other), None, None).unwrap();
    let wasm = cross.capabilities().unwrap();
    assert_eq!(wasm.triple.as_str(), other);
    assert_eq!(wasm.layout.pointer_bits(), 32);
    assert!(Target::from_triple(&triple).is_ok());

    let again = host.capabilities().unwrap();
    assert_eq!(again.layout, native.layout);
    assert_eq!(again.max_atomic_bits, native.max_atomic_bits);
    assert_eq!(again.features, native.features);
}
