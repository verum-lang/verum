//! The caller may lose an Int conversion frame only for a proved implementation.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

use verum_vbc::{Instruction as I, VbcModule, bytecode::decode_instructions};

const CALLER: &str = r#"
    module client.convert;
    fn scalar(n: Int) -> Float { n.to_f64() }
"#;

fn assert_conversion(module: &VbcModule, name: &str, direct: bool) {
    let f = module
        .get_function(module.find_function_by_name(name).unwrap())
        .unwrap();
    let body = &module.bytecode
        [f.bytecode_offset as usize..(f.bytecode_offset + f.bytecode_length) as usize];
    let code = decode_instructions(body).unwrap();
    let conversions = code.iter().filter(|i| matches!(i, I::CvtIF { .. })).count();
    let calls = code
        .iter()
        .filter(|i| matches!(i, I::CallM { .. } | I::Call { .. } | I::CallG { .. }))
        .count();
    assert_eq!(
        (conversions, calls),
        (usize::from(direct), usize::from(!direct)),
        "{name}: {code:?}"
    );
}

#[test]
fn selected_int_wrapper_and_signed_rounding_survive_serialization() {
    let client = format!(
        r#"{CALLER}
        type SignedField is {{ n: Int }};
        fn projected(x: SignedField) -> Float {{ x.n.to_f64() }}
        type Gauge is {{ reading: Float }};
        implement Gauge {{
            public fn to_f64(self) -> Float {{ self.reading }}
        }}
        fn nominal(n: Gauge) -> Float {{ n.to_f64() }}
        fn probe() -> Int {{
            if scalar(-7) != -7.0 {{ return 1; }}
            if scalar(9007199254740993) != 9007199254740992.0 {{ return 2; }}
            if scalar(-9007199254740995) != -9007199254740996.0 {{ return 3; }}
            if nominal(Gauge {{ reading: -13.25 }}) != -13.25 {{ return 4; }}
            if projected(SignedField {{ n: -101 }}) != -101.0 {{ return 5; }}
            73
        }}
    "#
    );
    let module = source::module_with_source_clients(
        "",
        &[],
        &[
            ("base/primitives.vr", "mount:int_to_float Int.to_f64"),
            ("intrinsics/conversion.vr", "int_to_float"),
        ],
        &[&client],
    );
    assert_conversion(&module, "client.convert.scalar", true);
    assert_conversion(&module, "client.convert.nominal", false);
    assert_conversion(&module, "client.convert.projected", true);
    source::check_both_images(module, "client.convert.probe", 73);
}

#[test]
fn changing_either_body_retains_the_selected_call() {
    for (method, operand, expected) in [
        ("101.0", "x", "101.0"),
        ("int_to_float(self)", "42", "42.0"),
    ] {
        let helper = format!(
            r#"
            module core.intrinsics.conversion;
            public fn int_to_float<I, F>(x: I) -> F {{ @intrinsic("sitofp", {operand}) }}
        "#
        );
        let owner = format!(
            r#"
            module core.base.primitives;
            mount core.intrinsics.conversion.int_to_float;
            implement Int {{
                @inline(always)
                public fn to_f64(self) -> Float {{ {method} }}
            }}
        "#
        );
        let client = format!(
            r#"{CALLER}
            fn probe() -> Int {{
                if scalar(-7) != {expected} {{ return 1; }}
                73
            }}
        "#
        );
        let module = source::module_with_source_clients("", &[], &[], &[&helper, &owner, &client]);
        assert_conversion(&module, "client.convert.scalar", false);
        source::check_both_images(module, "client.convert.probe", 73);
    }
}
