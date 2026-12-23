//! Kernel-issued tensor storage has one owning handle per value copy.
#![cfg(feature = "codegen")]

use verum_ast::ItemKind;
use verum_common::Shared;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    copy_plan::{self, CopyNode},
    deserialize::deserialize_module_validated,
    drop_plan::{self, DropPlan},
    interpreter::Interpreter,
    serialize::serialize_module,
    types::TypeRef,
};

fn test_module() -> VbcModule {
    let source = include_str!("../../../core/math/tensor.vr");
    let mut standard = Parser::new(source).parse_module().unwrap();
    standard.items.retain(|item| match &item.kind {
        ItemKind::Module(_) => true,
        ItemKind::Type(declaration) => declaration.name.name.as_str() == "TensorStorage",
        _ => false,
    });
    let cases = Parser::new(
        r#"
        type Envelope is { buffer: TensorStorage };
        fn made() -> Envelope {
            let buffer: TensorStorage = @vbc(TENSOR_FILL, 4, 7.25, 1);
            Envelope { buffer }
        }
        fn keep() -> Envelope {
            let original = made();
            let retained = original;
            assert(@vbc(TENSOR_GET_SCALAR, original.buffer, 3) == 7.25);
            retained
        }
        fn positive() -> Float {
            let retained = keep();
            let changed: TensorStorage = @vbc(TENSOR_SET_SCALAR, retained.buffer, 2, -3.5);
            assert(@vbc(TENSOR_GET_SCALAR, retained.buffer, 2) == 7.25);
            @vbc(TENSOR_GET_SCALAR, changed, 2)
        }
        type Window is { base: Envelope };
        fn borrowed_window(base: &Envelope) -> Window {
            Window { base: *base }
        }
        fn projected_window(source: &Window) -> Window {
            Window { base: source.base }
        }
        fn kept_window() -> Window {
            let original = made();
            let first = borrowed_window(&original);
            let second = projected_window(&first);
            assert(@vbc(TENSOR_GET_SCALAR, original.buffer, 3) == 7.25);
            assert(@vbc(TENSOR_GET_SCALAR, first.base.buffer, 3) == 7.25);
            second
        }
        fn through_windows() -> Float {
            let retained = kept_window();
            let changed: TensorStorage = @vbc(TENSOR_SET_SCALAR, retained.base.buffer, 2, -3.5);
            assert(@vbc(TENSOR_GET_SCALAR, retained.base.buffer, 2) == 7.25);
            @vbc(TENSOR_GET_SCALAR, changed, 2)
        }
        fn fabricated() {
            let impostor: TensorStorage = TensorStorage {};
            let copied = impostor;
            @vbc(TENSOR_GET_SCALAR, impostor, 0);
        }
        fn invalid_dtype() { @vbc(TENSOR_FILL, 1, 2.0, 257); }
        fn dimensions() -> Int {
            let buffer: TensorStorage = @vbc(TENSOR_EYE, 3, 0);
            let shape = [1 as USize, 9];
            let line: TensorStorage = @vbc(TENSOR_RESHAPE, buffer, &shape[..]);
            assert(@vbc(TENSOR_STORAGE_RANK, line) == 2);
            assert(@vbc(TENSOR_STORAGE_DTYPE, line) == 1);
            assert(@vbc(TENSOR_STORAGE_EXTENT, line, 0) == 1);
            assert(@vbc(TENSOR_STORAGE_EXTENT, line, 1) == 9);
            assert(@vbc(TENSOR_STORAGE_STRIDE, line, 0) == 9);
            assert(@vbc(TENSOR_STORAGE_STRIDE, line, 1) == 1);
            1
        }
        fn invalid_axis() {
            let buffer: TensorStorage = @vbc(TENSOR_FILL, 1, 3.0, 1);
            @vbc(TENSOR_STORAGE_STRIDE, buffer, 1);
        }
        fn foreign_storage() {
            @vbc(TENSOR_STORAGE_RANK, 75);
        }
    "#,
    )
    .parse_module()
    .unwrap();
    standard.items.extend(cases.items);
    let foreign = Parser::new("module independent; type TensorStorage is {};")
        .parse_module()
        .unwrap();
    let roots = [("core.math.tensor", &standard), ("independent", &foreign)];
    let mut generator = VbcCodegen::with_config(CodegenConfig::new("tensor_owners"));
    generator.initialize();
    generator.collect_owned_unit_declarations(&roots).unwrap();
    generator.resolve_pending_imports();
    generator
        .compile_owned_unit_items(&roots, ItemFailurePolicy::Strict)
        .unwrap();
    generator.finalize_module().unwrap()
}

#[test]
fn only_the_standard_storage_owner_gets_the_kernel_lifecycle() {
    let module = test_module();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [&module, &wire] {
        for (owner, special) in [("core.math.tensor", true), ("independent", false)] {
            let entry = image
                .types
                .iter()
                .find(|ty| {
                    ty.origin_module.and_then(|id| image.get_string(id)) == Some(owner)
                        && image
                            .get_string(ty.name)
                            .is_some_and(|name| name.rsplit('.').next() == Some("TensorStorage"))
                })
                .expect("exact nominal declaration");
            let ty = TypeRef::Concrete(entry.id);
            let plan = copy_plan::build(image, &ty).unwrap();
            assert_eq!(
                matches!(plan.nodes.first(), Some(CopyNode::TensorStorage)),
                special,
                "{owner}"
            );
            assert_eq!(
                matches!(
                    drop_plan::build(image, &ty).unwrap(),
                    DropPlan::TensorStorage
                ),
                special,
                "{owner}"
            );
        }
    }
}

#[test]
fn copies_outlive_the_creator_and_refuse_values_without_kernel_storage() {
    let module = test_module();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        let image = Shared::new(image).into_arc();
        for (name, error) in [
            ("positive", None),
            ("through_windows", None),
            ("fabricated", Some("kernel-issued tensor storage")),
            ("invalid_dtype", Some("invalid tensor element dtype")),
        ] {
            let entry = image
                .find_function_by_name(&format!("core.math.tensor.{name}"))
                .unwrap();
            let mut interpreter = Interpreter::try_new_validated(image.clone()).unwrap();
            let result = interpreter.execute_function(entry);
            if let Some(expected) = error {
                let actual = result.unwrap_err().to_string();
                assert!(actual.contains(expected), "{name}: {actual}");
            } else {
                assert_eq!(result.unwrap().try_as_f64(), Some(-3.5));
            }
        }
    }
}

#[test]
fn storage_queries_inspect_the_kernel_layout_and_require_a_live_owner() {
    let source = test_module();
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for image in [source, wire] {
        let image = Shared::new(image).into_arc();
        for (name, error) in [
            ("dimensions", None),
            ("invalid_axis", Some("axis out of bounds")),
            ("foreign_storage", Some("kernel-issued tensor storage")),
        ] {
            let entry = image
                .find_function_by_name(&format!("core.math.tensor.{name}"))
                .unwrap();
            let mut interpreter = Interpreter::try_new_validated(image.clone()).unwrap();
            let result = interpreter.execute_function(entry);
            if let Some(message) = error {
                let actual = result.unwrap_err().to_string();
                assert!(actual.contains(message), "{name}: {actual}");
            } else {
                assert_eq!(result.unwrap().try_as_i64(), Some(1));
            }
        }
    }
}

#[test]
fn geometry_operands_require_a_known_field_and_its_exact_arity() {
    use verum_vbc::{
        bytecode::decode_tensor_geometry_operands, instruction::Reg,
        instruction::TensorGeometryField as Field,
    };
    assert_eq!(
        decode_tensor_geometry_operands(&[1, 0, 2]).unwrap(),
        (Reg(1), Field::Rank, Reg(2), None)
    );
    assert_eq!(
        decode_tensor_geometry_operands(&[1, 2, 2, 3]).unwrap(),
        (Reg(1), Field::Extent, Reg(2), Some(Reg(3)))
    );
    for (code, field) in [(4, Field::Generation), (5, Field::StorageBytes), (6, Field::StorageOwners)] {
        assert_eq!(
            decode_tensor_geometry_operands(&[1, code, 2]).unwrap(),
            (Reg(1), field, Reg(2), None)
        );
        assert!(decode_tensor_geometry_operands(&[1, code, 2, 0]).is_err());
    }
    for malformed in [
        &[1, 0, 2, 3][..],
        &[1, 3, 2],
        &[1, 7, 2],
        &[1, 9, 2],
        &[1, 0],
        &[1, 3, 2, 0x80],
    ] {
        assert!(
            decode_tensor_geometry_operands(malformed).is_err(),
            "{malformed:?}"
        );
    }
}
