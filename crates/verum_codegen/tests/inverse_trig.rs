//! Exercise the public declarations, the serialized VBC operations and their native code.
#[path = "support/linux_elf.rs"]
mod linux_elf;
#[allow(dead_code)]
#[path = "../../verum_vbc/tests/support/selected_stdlib.rs"]
mod selected_stdlib;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use std::sync::Arc;
use verum_ast::FileId;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, target_settings::TargetSettings};
use verum_fast_parser::FastParser;
use verum_llvm::{
    OptimizationLevel, context::Context, module::Linkage, passes::PassBuilderOptions,
};
use verum_vbc::{
    Value, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    instruction::{Instruction, MathSubOpcode},
    interpreter::Interpreter,
    serialize::serialize_module,
};

const SPEC: &str = include_str!("../../../vcs/specs/L2-standard/math/inverse_trig.vr");

fn public_calls(source: &str) -> VbcModule {
    use selected_stdlib::source_unit;
    let maybe = source_unit("base/maybe.vr", "Maybe", 0);
    let constants = source_unit(
        "math/constants.vr",
        "PI FRAC_PI_2 NAN INFINITY NEG_INFINITY MAX_FLOAT",
        1,
    );
    let ieee = source_unit("math/ieee754.vr", "is_nan", 2);
    let raw = source_unit(
        "intrinsics/float.vr",
        "asin_f32 acos_f32 asin_f64 acos_f64",
        3,
    );
    let elementary = source_unit(
        "math/elementary.vr",
        "asin acos asin_safe acos_safe mount:PI mount:is_nan mount:asin_f64 mount:acos_f64",
        4,
    );
    let libm = source_unit("math/libm.vr", "asin acos", 5);
    let client = FastParser::new()
        .parse_module_str(source, FileId::new(7))
        .unwrap();
    let units = [&maybe, &constants, &ieee, &raw, &elementary, &libm, &client];
    let mut generator = VbcCodegen::with_config(CodegenConfig::new(""));
    generator.initialize();
    generator.collect_unit_declarations(&units).unwrap();
    generator.resolve_pending_imports();
    generator
        .compile_unit_items(&units, ItemFailurePolicy::Strict)
        .unwrap();
    let original = generator.finalize_module().unwrap();
    deserialize_module_validated(&serialize_module(&original).unwrap()).unwrap()
}

#[test]
fn public_domain_and_half_angle_boundaries() {
    let wire = public_calls(SPEC);
    let main = wire.find_function_by_name("main").unwrap();
    let mut vm = Interpreter::new(Arc::new(wire.clone()));
    vm.run_global_ctors().unwrap();
    assert_eq!(vm.execute_function(main).unwrap().try_as_i64(), Some(0));
    #[cfg(target_os = "macos")]
    {
        let run = source_image::execute_module(wire, |_| {});
        assert_eq!(
            run.status.code(),
            Some(0),
            "{}",
            verum_common::Text::from_utf8_lossy(&run.stderr)
        );
    }
}

#[test]
fn linux_scalar_program_links_without_libm() {
    let wire = source_image::specialize(public_calls(
        r#"
        mount core.math.libm.{asin, acos};
        fn half_angle(x: Float) -> Bool {
            let s = asin(x);
            let c = acos(x);
            s > 0.5235987755982 && s < 0.5235987755984
                && c > 1.0471975511965 && c < 1.0471975511967
        }
        fn main() -> Int { if half_angle(0.5) { 0 } else { 1 } }
    "#,
    ));
    for arch in ["x86_64", "aarch64"] {
        let context = Context::create();
        let cfg = LoweringConfig::debug("inverse_trig")
            .with_target(format!("{arch}-unknown-linux-gnu"))
            .with_debug_info(false);
        let mut lowering = VbcToLlvmLowering::new(&context, cfg);
        lowering.lower_module(&wire).unwrap();
        linux_elf::check(
            lowering.module(),
            arch,
            "verum_main",
            "inverse-trig",
            0,
            b"",
        );
    }
}

#[test]
fn scalar_calls_agree_across_the_domain() {
    let wire = public_calls(
        r#"
        mount core.math.elementary.{asin, acos};
        mount core.intrinsics.float.{asin_f32, acos_f32};
        fn sine_angle(x: Float) -> Float { asin(x) }
        fn cosine_angle(x: Float) -> Float { acos(x) }
        fn sine_angle32(x: Float) -> Float { asin_f32(x as Float32) as Float }
        fn cosine_angle32(x: Float) -> Float { acos_f32(x as Float32) as Float }
        fn raw_sine(x: Float) -> Float { core.math.libm.asin(x) }
        fn raw_cosine(x: Float) -> Float { core.math.libm.acos(x) }
    "#,
    );
    for (name, op) in [
        ("asin_f32", MathSubOpcode::AsinF32),
        ("acos_f32", MathSubOpcode::AcosF32),
        ("asin_f64", MathSubOpcode::AsinF64),
        ("acos_f64", MathSubOpcode::AcosF64),
    ] {
        let id = wire
            .find_function_by_name(&format!("core.intrinsics.float.{name}"))
            .unwrap();
        let f = wire.get_function(id).unwrap();
        let start = f.bytecode_offset as usize;
        let body =
            decode_instructions(&wire.bytecode[start..start + f.bytecode_length as usize]).unwrap();
        assert!(
            body.iter().any(
                |i| matches!(i, Instruction::MathExtended { sub_op, .. } if *sub_op == op.to_byte())
            ),
            "{name}: {body:?}"
        );
    }
    let entries = [
        "sine_angle",
        "cosine_angle",
        "sine_angle32",
        "cosine_angle32",
        "raw_sine",
        "raw_cosine",
    ];
    let context = Context::create();
    let settings = TargetSettings::resolve(None, None, None).unwrap();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("trig_sweep").with_debug_info(false),
    );
    lowering
        .lower_module(&source_image::specialize(wire.clone()))
        .unwrap();
    let module = lowering.into_module();
    for function in module
        .get_functions()
        .filter(|f| f.count_basic_blocks() > 0)
    {
        let exported = entries.contains(&function.get_name().to_str().unwrap());
        function.set_linkage(if exported {
            Linkage::External
        } else {
            Linkage::Internal
        });
    }
    module
        .run_passes(
            "globaldce",
            &settings.machine().unwrap(),
            PassBuilderOptions::create(),
        )
        .unwrap();
    module.verify().unwrap();
    let engine = module
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap();
    let mut vm = Interpreter::new(Arc::new(wire.clone()));
    for name in entries {
        let single = name.ends_with("32");
        let refined = matches!(name, "sine_angle" | "cosine_angle");
        let sine = matches!(name, "sine_angle" | "sine_angle32" | "raw_sine");
        let id = wire.find_function_by_name(name).unwrap();
        // SAFETY: each test entry accepts one Float and returns one Float.
        let function =
            unsafe { engine.get_function::<unsafe extern "C" fn(f64) -> f64>(name) }.unwrap();
        let edges = [
            0.0,
            -0.0,
            0.5_f64.next_down(),
            0.5_f64.next_up(),
            1.0_f64.next_down(),
            1.0_f64.next_up(),
            f64::from(f32::from_bits(1)),
            f64::from_bits(1),
            f64::INFINITY,
            f64::NAN,
        ];
        let grid = (-2048..=2048).map(|i| f64::from(i) / 2048.0);
        for value in grid.chain(edges.into_iter().flat_map(|x| [x, -x])) {
            let x = if single {
                f64::from(value as f32)
            } else {
                value
            };
            if refined && !(-1.0..=1.0).contains(&x) {
                continue;
            }
            let expected = if sine { x.asin() } else { x.acos() };
            let interpreted = vm
                .execute_function_with_args(id, &[Value::from_f64(value)])
                .unwrap()
                .as_f64();
            // SAFETY: the function has the checked scalar ABI and the engine is live.
            for actual in [unsafe { function.call(value) }, interpreted] {
                if expected.is_nan() {
                    assert!(actual.is_nan(), "{name}({value}) = {actual}");
                } else if expected == 0.0 {
                    assert_eq!(actual.to_bits(), expected.to_bits(), "{name}({value})");
                } else {
                    let tolerance = if single {
                        f64::from(f32::EPSILON)
                    } else {
                        4.0 * f64::EPSILON
                    };
                    assert!(
                        (actual - expected).abs() <= tolerance * expected.abs(),
                        "{name}({value}) = {actual}, expected {expected}"
                    );
                }
            }
        }
    }
}
