//! A machine-dependent answer must survive specialization as a query, not
//! be baked into the portable function as the producer's constant.
#![cfg(feature = "codegen")]

use verum_ast::cfg::TargetConfig;
use verum_common::Heap;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    instruction::LayoutProperty::{Alignment, Bits, Size, Stride},
    interpreter::Interpreter,
    module::{CType, VbcModule},
    serialize::serialize_module,
    target::TargetCapabilities,
    target_layout::TargetLayout,
    type_layout::{foldable_with, query_for_target},
    types::{CbgrTier, Mutability, TypeId, TypeParamId, TypeRef},
};

fn machine(data: (u64, u32), function: (u64, u32)) -> TargetLayout {
    TargetLayout::new(data, function, [1, 2, 2, 2, 2], [2, 2], 1).unwrap()
}

fn run(image: &VbcModule, layout: TargetLayout, probes: &[(&str, i64)]) {
    let mut vm = Interpreter::try_new_validated(image.clone().into()).unwrap();
    vm.state.config.target_capabilities = Some(
        TargetCapabilities {
            triple: "fixture".into(),
            layout,
            max_atomic_bits: 0,
            features: Default::default(),
        }
        .into(),
    );
    for &(name, expected) in probes {
        let entry = image
            .find_function_by_name(name)
            .unwrap_or_else(|| panic!("missing {name}"));
        assert_eq!(
            vm.execute_function(entry).unwrap().try_as_i64(),
            Some(expected),
            "{layout:?} {name}"
        );
    }
}

#[test]
fn one_image_executes_concrete_alias_generic_array_and_reference_queries_on_multiple_abis() {
    let ast = Parser::new(
        r#"
        type Word is USize;
        type Sequence is [Word; 3];
        type Address is &unsafe Byte;
        type Managed is &Byte;
        type Callback is fn(Byte) -> Byte;
        fn measure<T>() -> Int { T.size }
        fn direct_probe() -> Int { USize.size }
        fn alias_probe() -> Int { Word.bits }
        fn generic_probe() -> Int { measure<Word>() }
        fn array_probe() -> Int { Sequence.stride }
        fn reference_probe() -> Int { measure<Address>() }
        fn managed_probe() -> Int { Managed.size }
        fn function_probe() -> Int { measure<Callback>() }
        fn align_probe() -> Int { UInt64.alignment }
    "#,
    )
    .parse_module()
    .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let loaded = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for layout in [
        machine((2, 1), (4, 2)),
        machine((4, 4), (4, 4)),
        TargetLayout::VBC,
    ] {
        let width = i64::from(layout.data_pointer().size());
        let checks = [
            ("direct_probe", width),
            ("alias_probe", 8 * width),
            ("generic_probe", width),
            ("array_probe", width * 3),
            ("reference_probe", width),
            ("managed_probe", 16),
            ("function_probe", i64::from(layout.program_pointer().size())),
            (
                "align_probe",
                i64::from(layout.foreign_scalar(CType::U64).unwrap().1),
            ),
        ];
        for module in [&image, &loaded] {
            run(module, layout, &checks);
        }
    }
}

#[test]
fn distinct_store_size_array_stride_and_slot_extent_are_not_interchangeable() {
    let abi = machine((2, 4), (4, 8));
    let module = VbcModule::default();
    let raw = TypeRef::Concrete(TypeId::PTR);
    let array = TypeRef::Array {
        element: Heap::new(raw.clone()),
        length: 3,
    };
    let slice = TypeRef::Reference {
        inner: Heap::new(TypeRef::Slice(Heap::new(TypeRef::Concrete(TypeId::U8)))),
        tier: CbgrTier::Tier2,
        mutability: Mutability::Immutable,
    };
    let get = |ty, p| query_for_target(&module, ty, p, &abi);
    assert_eq!(get(&raw, Size), Some(2));
    assert_eq!(get(&raw, Bits), Some(16));
    assert_eq!(get(&raw, Alignment), Some(4));
    assert_eq!(get(&raw, Stride), Some(4));
    assert_eq!(get(&array, Size), Some(12));
    assert_eq!(get(&slice, Size), Some(4));
    assert_eq!(abi.foreign_scalar(CType::FnPtr), Some((4, 8)));
    assert_eq!(abi.foreign_scalar(CType::Ptr), Some((2, 4)));
    assert_eq!(abi.foreign_scalar(CType::Size), Some((2, 2)));
    assert_eq!(abi.foreign_scalar(CType::StructValue), None);
    assert_eq!(get(&TypeRef::Generic(TypeParamId(0)), Size), None);
    assert_eq!(
        get(
            &TypeRef::Array {
                element: Heap::new(raw.clone()),
                length: u64::MAX
            },
            Size
        ),
        None
    );
    for p in [Size, Alignment, Stride, Bits] {
        assert_eq!(foldable_with(&raw, p, |_| None), None);
        assert_eq!(foldable_with(&array, p, |_| None), None);
    }
}

#[test]
fn foreign_records_use_the_selected_abi_and_fail_closed_if_its_facts_are_missing() {
    let source = r#"
        @repr(C) type Header is { tag: Byte, data: [USize; 3], tick: UInt64 };
        fn offset_probe() -> Int { offset_of(Header, tick) }
        fn size_probe() -> Int { Header.size }
        fn stride_probe() -> Int { Header.stride }
    "#;
    let ast = Parser::new(source).parse_module().unwrap();
    let config = CodegenConfig::new("").with_target(TargetConfig::for_target("msp430-none-elf"));
    let abi = machine((2, 2), (4, 2));
    for layout in [None, Some(TargetLayout::VBC)] {
        assert!(
            VbcCodegen::with_config(config.clone().with_target_layout(layout))
                .compile_module(&ast)
                .is_err(),
            "missing or contradictory ABI accepted"
        );
    }
    let image = VbcCodegen::with_config(config.with_target_layout(Some(abi)))
        .compile_module(&ast)
        .unwrap();
    let loaded = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    run(
        &loaded,
        abi,
        &[
            ("offset_probe", 8),
            ("size_probe", 16),
            ("stride_probe", 16),
        ],
    );
}

#[test]
fn malformed_layouts_do_not_reach_a_consumer() {
    for (data, program, align) in [
        ((0, 1), (2, 2), 1),
        ((32, 8), (2, 2), 1),
        ((8, 3), (2, 2), 1),
        ((8, 8), (2, 0), 1),
        ((8, 8), (2, 2), 3),
        ((8, 8), (2, 2), 65536),
    ] {
        assert!(TargetLayout::new(data, program, [1, 2, 4, 8, 16], [4, 8], align).is_err());
    }
    assert!(TargetLayout::new((8, 8), (8, 8), [1, 2, 3, 8, 16], [4, 8], 1).is_err());
}
