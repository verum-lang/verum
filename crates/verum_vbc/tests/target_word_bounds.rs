//! The producer's pointer width must not enter a portable constant body.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::VbcCodegen,
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    module::VbcModule,
    serialize::serialize_module,
    target::TargetCapabilities,
    target_layout::TargetLayout,
    types::{TypeId, TypeRef},
};

fn check(module: &VbcModule, bytes: u64, probes: &[(&str, i64)]) {
    // Different code and data pointers ensure a word uses the data space.
    let layout = TargetLayout::new((bytes, 2), (4, 2), [1, 2, 2, 2, 2], [2, 2], 1).unwrap();
    let mut vm = Interpreter::try_new_validated(module.clone().into()).unwrap();
    vm.state.config.target_capabilities = Some(
        TargetCapabilities {
            triple: "fixture".into(),
            layout,
            max_atomic_bits: 0,
            features: Default::default(),
        }
        .into(),
    );
    vm.run_global_ctors().unwrap();
    for &(name, expected) in probes {
        let entry = module
            .find_function_by_name(name)
            .unwrap_or_else(|| panic!("missing {name}"));
        let actual = vm.execute_function(entry).unwrap();
        assert_eq!(
            actual.try_as_i64(),
            Some(expected),
            "{name}: {bytes}-byte data word"
        );
    }
}

#[test]
fn one_word_fixture_performs_the_same_queries_before_and_after_linking_constants() {
    for declarations in [
        "",
        // A producer can publish the stdlib's literal associated constants.
        // The declaration query must retain the consumer's ABI in either case.
        r#"
            implement ISize {
                public const MIN: ISize = -9223372036854775808;
                public const MAX: ISize = 9223372036854775807;
                public const BITS: Int = 64;
            }
            implement USize {
                public const MAX: USize = 18446744073709551615;
                public const MIN: USize = 0;
                public const BITS: Int = 64;
            }
        "#,
    ] {
        let source = format!(
            "{declarations}\n{}",
            r#"
            type Count is USize;
            type Offset is ISize;
            public const WIDTH: Int = USize.bits;
            public const INDIRECT: Int = WIDTH + 1;
            public const UPPER: Int = ISize.BITS;
            fn width_probe() -> Int { USize.BITS }
            fn const_probe() -> Int { WIDTH }
            fn chain_probe() -> Int { INDIRECT }
            fn upper_probe() -> Int { UPPER }
            fn min_probe() -> ISize { ISize.MIN }
            fn max_probe() -> ISize { ISize.MAX }
            fn unsigned_min() -> USize { USize.MIN }
            fn unsigned_max() -> USize { USize.MAX }
            fn alias_min() -> Offset { Offset.min }
            fn alias_max() -> Count { Count.max }
            fn fixed_width() -> Int { UInt64.BITS }
            fn fixed_max() -> UInt64 { UInt64.MAX }
            fn fixed_min() -> Int64 { Int64.MIN }
        "#
        );
        let ast = Parser::new(&source).parse_module().unwrap();
        let image = VbcCodegen::new().compile_module(&ast).unwrap();
        let wire = serialize_module(&image).unwrap();
        let loaded = deserialize_module_validated(&wire).unwrap();
        for bytes in [2, 4, 8] {
            let bits = (bytes * 8) as i64;
            let signed = i64::MAX >> (64 - bits);
            // Observe the register payload, including u64::MAX's all-ones pattern.
            let unsigned = (u64::MAX >> (64 - bits)) as i64;
            let probes = [
                ("width_probe", bits),
                ("const_probe", bits),
                ("chain_probe", bits + 1),
                ("upper_probe", bits),
                ("min_probe", -signed - 1),
                ("max_probe", signed),
                ("unsigned_min", 0),
                ("unsigned_max", unsigned),
                ("alias_min", -signed - 1),
                ("alias_max", unsigned),
                ("fixed_width", 64),
                ("fixed_max", -1),
                ("fixed_min", i64::MIN),
            ];
            check(&image, bytes, &probes);
            check(&loaded, bytes, &probes);
        }
    }
}

#[test]
fn a_value_receiver_keeps_its_members_and_a_raw_pointer_has_no_integer_bounds() {
    let ast = Parser::new(
        r#"
        type Holder is { MAX: Int, BITS: Int };
        fn local() -> Int { let USize = Holder { MAX: 19, BITS: 3 }; USize.MAX + USize.BITS }
        fn parameter(ISize: Holder) -> Int { ISize.MAX + ISize.BITS }
        fn via_parameter() -> Int { parameter(Holder { MAX: 7, BITS: 2 }) }
    "#,
    )
    .parse_module()
    .unwrap();
    let image = VbcCodegen::new().compile_module(&ast).unwrap();
    check(&image, 2, &[("local", 22), ("via_parameter", 9)]);
    for maximum in [false, true] {
        assert!(
            verum_vbc::type_layout::numeric_bound_for_target_with(
                &TypeRef::Concrete(TypeId::PTR),
                maximum,
                &TargetLayout::VBC,
                |_| None
            )
            .is_none()
        );
    }
}
