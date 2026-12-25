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
            vm.execute_function(entry)
                .unwrap_or_else(|error| panic!("{layout:?} {name}: {error:?}"))
                .try_as_i64(),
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
fn pointer_sized_integers_retain_both_signedness_and_layout_across_generic_calls() {
    // One witness must answer both questions. A raw pointer loses the sign,
    // and a numeric Int64/UInt64 witness loses the target width.
    let ast = Parser::new(
        r#"
        type Count is USize;
        type Offset is ISize;
        type Delta is Offset;
        type Window is [Count; 3];
        type Raw is &unsafe Int64;
        type RawDelta is &unsafe Delta;
        type ManagedCount is &Count;

        fn signed_width<T>() -> Int {
            let width = T.bits;
            if T.is_signed { -width } else { width }
        }
        fn forward<U>() -> Int { signed_width<U>() }
        fn extent<T>() -> Int { T.size }
        fn stride<T>() -> Int { T.stride }
        fn alignment<T>() -> Int { T.alignment }

        fn direct_unsigned() -> Int { USize.size }
        fn direct_signed() -> Int { ISize.size }
        fn explicit_unsigned() -> Int { signed_width<USize>() }
        fn explicit_signed() -> Int { signed_width<ISize>() }
        fn nested_unsigned() -> Int { forward<USize>() }
        fn nested_signed() -> Int { forward<ISize>() }
        fn alias_unsigned() -> Int { forward<Count>() }
        fn alias_signed() -> Int { forward<Delta>() }
        fn fixed_unsigned() -> Int { forward<UInt64>() }
        fn fixed_signed() -> Int { forward<Int64>() }
        fn unsigned_alignment() -> Int { alignment<USize>() }
        fn signed_stride() -> Int { stride<Delta>() }
        fn alias_array() -> Int { extent<Window>() }
        fn explicit_array() -> Int { extent<[ISize; 3]>() }
        fn fixed_array() -> Int { extent<[Int64; 3]>() }
        fn raw_reference() -> Int { extent<Raw>() }
        fn raw_signed_reference() -> Int { extent<RawDelta>() }
        fn managed_reference() -> Int { extent<ManagedCount>() }
    "#,
    )
    .parse_module()
    .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let loaded = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    // The second ABI distinguishes a two-byte store from a four-byte array slot.
    for (layout, bytes, alignment, stride) in [
        (machine((2, 1), (4, 2)), 2, 1, 2),
        (machine((2, 4), (4, 8)), 2, 4, 4),
        (machine((4, 4), (4, 4)), 4, 4, 4),
        (TargetLayout::VBC, 8, 8, 8),
    ] {
        let bits = bytes * 8;
        let checks = [
            ("direct_unsigned", bytes),
            ("direct_signed", bytes),
            ("explicit_unsigned", bits),
            ("explicit_signed", -bits),
            ("nested_unsigned", bits),
            ("nested_signed", -bits),
            ("alias_unsigned", bits),
            ("alias_signed", -bits),
            ("fixed_unsigned", 64),
            ("fixed_signed", -64),
            ("unsigned_alignment", alignment),
            ("signed_stride", stride),
            ("alias_array", 3 * stride),
            ("explicit_array", 3 * stride),
            ("fixed_array", 24),
            ("raw_reference", bytes),
            ("raw_signed_reference", bytes),
            ("managed_reference", 16),
        ];
        for module in [&image, &loaded] {
            run(module, layout, &checks);
        }
    }
}

#[test]
fn checked_field_arguments_keep_word_layout_only_in_the_executable_witness() {
    let ast = Parser::new(
        r#"
        type Token is (USize);
        type OffsetRecord is { offset: ISize };
        fn width<T>(left: &T, right: &T) -> Int {
            let bits = T.bits;
            if T.is_signed { -bits } else { bits }
        }
        fn pair(left: &Token, right: &Token) -> Int {
            width<USize>(&left.0, &right.0)
        }
        fn tuple_probe() -> Int {
            let token = Token(2 as USize);
            pair(&token, &token)
        }
        fn record_probe() -> Int {
            let index = OffsetRecord { offset: 7 as ISize };
            width<ISize>(&index.offset, &index.offset)
        }
        fn fixed_probe() -> Int {
            let value = 3 as UInt64;
            width<UInt64>(&value, &value)
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for layout in [
        machine((2, 1), (4, 2)),
        machine((4, 4), (4, 4)),
        TargetLayout::VBC,
    ] {
        let bits = i64::from(layout.pointer_bits());
        let probes = [
            ("tuple_probe", bits),
            ("record_probe", -bits),
            ("fixed_probe", 64),
        ];
        for module in [&image, &wire] {
            run(module, layout, &probes);
        }
    }
}

#[test]
fn inferred_word_array_results_keep_their_owned_mutable_projection() {
    let ast = Parser::new(
        r#"
        fn snapshot<T>(input: &T) -> T {
            let copied = *input;
            copied
        }
        fn probe() -> Int {
            let sizes: [USize; 2] = [13, 21];
            let offsets: [ISize; 2] = [-8, 5];
            let mut a = snapshot<[USize; 2]>(&sizes);
            let mut b = snapshot<[ISize; 2]>(&offsets);
            a[0] = 34;
            b[1] = -1;
            if sizes[0] != 13 || offsets[1] != 5 { return -1; }
            if a[0] != 34 || a[1] != 21 || b[0] != -8 || b[1] != -1 { return -2; }
            73
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for layout in [
        machine((2, 1), (4, 2)),
        machine((4, 4), (4, 4)),
        TargetLayout::VBC,
    ] {
        for module in [&image, &wire] {
            run(module, layout, &[("probe", 73)]);
        }
    }
}

#[test]
fn inferred_word_array_results_do_not_grant_mutation_through_a_shared_borrow() {
    let ast = Parser::new(
        r#"
        fn observe<T>(input: &T) -> &T { input }
        fn invalid(sizes: &[USize; 2]) {
            let mut observed = observe<[USize; 2]>(sizes);
            observed[0] = 34;
        }
    "#,
    )
    .parse_module()
    .unwrap();
    let error = VbcCodegen::new().compile_module(&ast).expect_err("shared array");
    assert!(error.to_string().contains("no declared mutable projection"), "{error}");
}

#[test]
fn passing_word_arguments_still_checks_the_declared_operand_and_sign() {
    for actual in ["UInt32", "ISize", "Bool", "Text"] {
        let source = format!(
            "fn width<T>(left: &T) -> Int {{ T.bits }}
             fn invalid(value: &{actual}) -> Int {{ width<USize>(value) }}"
        );
        let ast = Parser::new(&source).parse_module().unwrap();
        let config = CodegenConfig::new("invalid_word").with_strict_codegen();
        let error = VbcCodegen::with_config(config)
            .compile_module(&ast)
            .expect_err(actual);
        assert!(
            error
                .to_string()
                .contains("conflicting source argument evidence"),
            "{error}"
        );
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
    let get = |ty: &TypeRef, p| query_for_target(&module, ty, p, &abi);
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
    for inner in [
        TypeRef::Generic(TypeParamId(0)),
        TypeRef::Concrete(TypeId(9999)),
    ] {
        let unknown = TypeRef::Reference {
            inner: Heap::new(inner),
            tier: CbgrTier::Tier2,
            mutability: Mutability::Immutable,
        };
        assert_eq!(get(&unknown, Size), None);
    }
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

#[test]
fn portable_layouts_follow_the_declaring_representation_through_the_wire() {
    let ast = Parser::new(
        r#"
        type Slots is { tag: Byte, count: USize };
        type Bucket is Slots;
        type Cell is Bucket;
        type Pair is [Cell; 2];
        type First is USize;
        type Count is First;
        type Managed is &Count;
        @repr(C) type Native is { tag: Byte, count: USize };
        type Handle is Native;
        type Foreign is Handle;
        type Block is [Foreign; 2];
        type Callback is fn(Int) -> Int;
        type Element is UInt64;
        type ElementAlias is Element;
        type Row is [ElementAlias; 3];
        type Table is [Row; 2];
        public const TOTAL: Int = Table.size;
        public const CHAIN: Int = TOTAL + 1;
        fn table_size() -> Int { CHAIN }
        public const FIXED: Int = Cell.size;
        public const NEXT: Int = FIXED + 1;
        public const VARIABLE: Int = Foreign.size;
        public const LATER: Int = VARIABLE + 1;
    "#,
    )
    .parse_module()
    .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    let loaded = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for module in [&image, &loaded] {
        let declared = |name: &str| {
            let descriptor = module
                .types
                .iter()
                .find(|ty| {
                    module
                        .get_string(ty.name)
                        .and_then(|s| s.rsplit('.').next())
                        == Some(name)
                })
                .unwrap_or_else(|| panic!("missing {name}"));
            TypeRef::Concrete(descriptor.id)
        };
        let fold =
            |name, property| foldable_with(&declared(name), property, |id| module.get_type(id));
        // Both records occupy two slots and happen to have equal size on
        // the producer. Only the Verum slot layout is portable.
        for name in ["Slots", "Cell", "Managed"] {
            assert_eq!(fold(name, Size), Some(16), "{name}");
            assert_eq!(fold(name, Bits), Some(128), "{name}");
            assert_eq!(fold(name, Stride), Some(16), "{name}");
        }
        assert_eq!(fold("Pair", Size), Some(32));
        for name in [
            "Native", "Foreign", "Block", "Count", "Callback", "Row", "Table",
        ] {
            for property in [Size, Bits, Alignment, Stride] {
                assert_eq!(fold(name, property), None, "{name} {property:?}");
            }
        }
        for (name, expected) in [
            ("FIXED", Some("__const_val_16")),
            ("NEXT", Some("__const_val_17")),
            ("VARIABLE", None),
            ("LATER", None),
            ("TOTAL", None),
            ("CHAIN", None),
        ] {
            let constant = module
                .functions
                .iter()
                .find(|function| {
                    module
                        .get_string(function.name)
                        .and_then(|s| s.rsplit('.').next())
                        == Some(name)
                })
                .unwrap_or_else(|| panic!("missing {name}"));
            let encoded = constant.intrinsic_name.and_then(|id| module.get_string(id));
            assert_eq!(encoded, expected, "{name}");
        }

        let padded = TargetLayout::new((8, 8), (8, 8), [1, 2, 4, 16, 16], [4, 8], 1).unwrap();
        run(module, padded, &[("table_size", 97)]);
        run(module, TargetLayout::VBC, &[("table_size", 49)]);
        let TypeRef::Concrete(id) = declared("Slots") else {
            unreachable!()
        };
        let mut descriptor = module.get_type(id).unwrap().clone();
        descriptor.source_declaration = None;
        assert_eq!(
            foldable_with(&TypeRef::Concrete(id), Size, |_| Some(&descriptor)),
            None
        );
    }
}

#[test]
fn knowing_a_scalars_width_does_not_prove_the_stride_of_an_array() {
    let number = TypeRef::Concrete(TypeId::U64);
    let array = TypeRef::Array {
        element: Heap::new(number.clone()),
        length: 3,
    };
    assert_eq!(foldable_with(&number, Size, |_| None), Some(8));
    assert_eq!(foldable_with(&number, Bits, |_| None), Some(64));
    for property in [Alignment, Stride] {
        assert_eq!(foldable_with(&number, property, |_| None), None);
    }
    assert_eq!(foldable_with(&array, Size, |_| None), None);
    let padded = TargetLayout::new((8, 8), (8, 8), [1, 2, 4, 16, 16], [4, 8], 1).unwrap();
    let module = VbcModule::default();
    assert_eq!(query_for_target(&module, &array, Size, &padded), Some(48));
    assert_eq!(
        query_for_target(&module, &array, Size, &TargetLayout::VBC),
        Some(24)
    );
}
