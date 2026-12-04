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

#[test]
fn attention_differentiates_each_input_and_checks_the_geometry() {
    let registry = verum_vbc::intrinsics::registry::IntrinsicRegistry::new();
    assert!(registry.lookup("TENSOR_ATTENTION_BACKWARD").is_none());
    let forward = registry.lookup("TENSOR_FLASH_ATTENTION").unwrap();
    assert_eq!((forward.param_count, forward.return_count), (3, 1));
    let conditions = source::probe_source("autodiff_attention_conditions.vr");
    let module = source::module_with_source_clients(
        &source::probe_source("autodiff_tensor_pullbacks.symbols"),
        &[("math/tensor.vr", &conditions)],
        &[
            (
                "math/autodiff.vr",
                "mount:matmul mount:transpose mount:softmax mount:narrow mount:cat mount:mul_scalar mount:zeros_like require_attention_inputs attention_row_probabilities join_attention_rows memory_efficient_attention memory_efficient_attention_pullback",
            ),
            (
                "math/tensor.vr",
                "narrow slice_storage permute DynTensor<T>.permute tensor_slice_axis mm matmul matmul_batch_index concatenate_batch cat join_tensors softmax mul_scalar transpose transpose_dims",
            ),
            (
                "math/differentiable.vr",
                "AutodiffScalar@Float32.from_float",
            ),
        ],
        &[include_str!(
            "../../../vcs/specs/core/math/autodiff_attention.vr"
        )],
    );
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for (tier, module) in [("source", module), ("wire", wire)] {
        let valid = [
            "autodiff_attention.probe_cross_attention",
            "autodiff_attention.probe_batched_large_logits",
            "core.math.tensor.attention_empty_queries",
            "core.math.tensor.attention_legacy_forward",
        ]
        .map(|name| (name, module.find_function_by_name(name).unwrap()));
        let invalid = [
            (
                "attention_wrong_axes",
                "matching nonzero query and key widths",
            ),
            ("attention_missing_value", "one value per key"),
            (
                "attention_empty_keys",
                "nonempty attention queries require keys",
            ),
            (
                "attention_wrong_seed",
                "cotangent must match the output shape",
            ),
            (
                "attention_different_placement_metadata",
                "inputs require one device",
            ),
        ]
        .map(|(name, message)| {
            (
                module
                    .find_function_by_name(&format!("core.math.tensor.{name}"))
                    .unwrap(),
                message,
            )
        });
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (name, id) in valid {
            let result = vm
                .execute_function(id)
                .unwrap_or_else(|error| panic!("{tier} {name}: {error}"));
            assert_eq!(result.try_as_i64(), Some(73), "{tier} {name}");
        }
        for (id, message) in invalid {
            let error = vm.execute_function(id).unwrap_err();
            assert!(error.to_string().contains(message), "{tier}: {error}");
        }
    }
}
