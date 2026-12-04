//! Seeded derivatives on physical tensor values in the source and restored image.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

use verum_vbc::{
    deserialize::deserialize_module_validated, interpreter::Interpreter,
    serialize::serialize_module,
};

#[test]
fn physical_tensor_cotangents_and_invalid_seed() {
    let source = source::module_from_units(
        &source::probe_source("autodiff_tensor_pullbacks.symbols"),
        "math/autodiff.vr",
        &source::probe_source("autodiff_tensor_pullbacks.vr"),
        &[],
    );
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for (tier, image) in [("source", source), ("wire", wire)] {
        let probes = [
            "activation_cotangents",
            "power_cotangents",
            "layer_norm_cotangents",
            "wrong_seed_shape",
        ];
        let entries = probes.map(|probe| {
            image
                .find_function_by_name(&format!("core.math.autodiff.sample_{probe}"))
                .unwrap()
        });
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (probe, function) in probes[..3].iter().zip(entries) {
            let value = vm
                .execute_function(function)
                .unwrap_or_else(|error| panic!("{tier} {probe}: {error}"));
            assert_eq!(value.try_as_i64(), Some(73), "{tier} {probe}");
        }
        let error = vm.execute_function(entries[3]).unwrap_err();
        assert!(
            error.to_string().contains("tensor ranks must match"),
            "{tier}: {error}"
        );
    }
}
