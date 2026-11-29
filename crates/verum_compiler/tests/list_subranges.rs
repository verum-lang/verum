//! Copy subranges through the declared element Clone, including a derived
//! implementation for the standard library's two-Text Observation.
#[path = "../../verum_vbc/tests/support/selected_stdlib.rs"]
mod selected_stdlib;
#[cfg(target_os = "macos")]
#[path = "../../verum_codegen/tests/support/source_image.rs"]
mod source_image;

use verum_ast::{FileId, ItemKind};
use verum_common::List;
use verum_fast_parser::FastParser;
use verum_vbc::{
    VbcModule,
    codegen::{ItemFailurePolicy, VbcCodegen},
};

fn subrange_program() -> VbcModule {
    let sources = [
        ("mod.vr", ""),
        ("base/mod.vr", "Maybe Result Text From Byte"),
        ("collections/mod.vr", "List"),
        (
            "base/protocols.vr",
            "Clone Clone#clone Drop Drop#drop PartialEq PartialEq#eq Index Index#index",
        ),
        ("base/maybe.vr", "Maybe"),
        ("base/result.vr", "Result"),
        (
            "base/iterator.vr",
            "Iterator Iterator#next IntoIterator IntoIterator#into_iter Range range IntoIterator@Range<Int>.into_iter Iterator@Range<Int>.next",
        ),
        (
            "collections/list.vr",
            "List List<T>.new List<T>.with_capacity List<T>.push List<T>.len List<T>.as_slice Index@List<T>.index Clone@List<T>.clone Drop@List<T>.drop List<T>.clear List<T>.truncate List<T>.free_buffer List<T>.take List<T>.skip List<T>.slice List<T>.get List<T>.grow List<T>.next_cap List<T>.resize_buffer list_max_len",
        ),
        (
            "text/text.vr",
            "Text Text.from Text.as_bytes Text.as_ptr Text.len Clone@Text.clone Drop@Text.drop PartialEq@Text.eq",
        ),
        (
            "intrinsics/runtime/text.vr",
            "text_copy text_as_bytes text_release_storage text_byte_len",
        ),
        (
            "intrinsics/memory.vr",
            "null_ptr_mut list_storage_read list_storage_write list_storage_move list_storage_resize list_storage_stride",
        ),
        ("base/primitives.vr", "Int.checked_mul"),
        ("intrinsics/arithmetic.vr", "checked_mul"),
        (
            "base/coinductive.vr",
            "Observation ObservationTrace observation trace observations_equal PartialEq@Observation.eq ObservationTrace.prefix ObservationTrace.len ObservationTrace.get",
        ),
    ];
    let mut units: List<_> = sources
        .iter()
        .enumerate()
        .map(|(index, (path, symbols))| {
            let mut unit = selected_stdlib::source_unit(path, symbols, index);
            if *path == "base/coinductive.vr" {
                let errors = verum_compiler::pipeline::inject_derived_impls_for_test(&mut unit);
                assert!(errors.is_empty(), "{errors:?}");
            }
            unit
        })
        .collect();
    let parser = FastParser::new();
    let mut client = parser
        .parse_module_str(
            r#"
        module subrange_client;
        mount core.base.coinductive.{ObservationTrace, observation, trace, observations_equal};
        fn main() -> Int {
            regression_prefix_preserves_the_source_and_can_be_chained();
            regression_prefix_owns_labels_and_payloads_after_the_source_exits();
            subranges_clone_each_selected_element_once();
            73
        }
    "#,
            FileId::new(100),
        )
        .unwrap();
    let regression = parser
        .parse_module_str(
            include_str!("../../../core-tests/base/coinductive/regression_test.vr"),
            FileId::new(101),
        )
        .unwrap();
    client
        .items
        .extend(regression.items.into_iter().filter(|item| {
            matches!(
                &item.kind, ItemKind::Function(f) if matches!(f.name.as_str(), "independent_prefix"
                    | "regression_prefix_preserves_the_source_and_can_be_chained"
                    | "regression_prefix_owns_labels_and_payloads_after_the_source_exits")
            )
        }));
    let calls = parser
        .parse_module_str(
            include_str!("../../../core-tests/collections/list/subrange_clone_test.vr"),
            FileId::new(102),
        )
        .unwrap();
    client.items.extend(calls.items);
    units.push(client);
    let inputs: List<_> = units.iter().collect();
    let mut generator = VbcCodegen::new();
    generator.initialize();
    generator.collect_unit_declarations(&inputs).unwrap();
    generator.resolve_pending_imports();
    generator
        .compile_unit_items(&inputs, ItemFailurePolicy::Strict)
        .unwrap();
    let mut module = generator.finalize_module().unwrap();
    module.resolve_protocol_dispatch();
    module
}

#[test]
fn subranges_own_the_selected_clones_in_source_and_serialized_vbc() {
    let source = subrange_program();
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    for module in [
        source,
        verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap(),
    ] {
        let entry = module
            .find_function_by_name("subrange_client.main")
            .unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[cfg(target_os = "macos")]
#[test]
fn native_subranges_own_the_selected_clones() {
    let bytes = verum_vbc::serialize::serialize_module(&subrange_program()).unwrap();
    source_image::run_module(
        verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap(),
        |_| {},
    );
}
