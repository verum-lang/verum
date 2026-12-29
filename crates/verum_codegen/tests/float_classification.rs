//! Floating-point operations preserve their wire semantics through native lowering.
use std::sync::Arc;
use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_llvm::{
    OptimizationLevel,
    context::Context,
    memory_buffer::MemoryBuffer,
    targets::{InitializationConfig, Target},
    values::AnyValue,
};
use verum_vbc::{
    bytecode::{
        decode_instructions, encode_instructions_with_fixup, jump_offsets_to_instr_indices,
    },
    codegen::VbcCodegen,
    deserialize::deserialize_module,
    encoding::encode_reg,
    instruction::{Instruction, MathSubOpcode, Reg, UnaryFloatOp},
    interpreter::Interpreter,
    module::{FunctionDescriptor, ParamDescriptor, VbcModule},
    serialize::serialize_module,
    types::{TypeId, TypeRef},
    validate::validate_module,
    value::Value,
};

#[path = "support/native_symbols.rs"]
mod native_symbols;
#[cfg(target_os = "macos")]
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[allow(dead_code)]
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

#[path = "float_classification/polymorphic_abs.rs"]
mod polymorphic_abs;

#[path = "float_classification/variant_payload.rs"]
mod variant_payload;

fn probe(op: MathSubOpcode, wide: bool, preserve: bool) -> VbcModule {
    let (src, dst) = if wide {
        (Reg(257), Reg(270))
    } else {
        (Reg(0), Reg(1))
    };
    let mut operands = List::new().into();
    encode_reg(dst, &mut operands);
    encode_reg(src, &mut operands);
    let mut body = List::new();
    if wide {
        body.push(Instruction::Mov {
            dst: src,
            src: Reg(0),
        });
    }
    body.push(Instruction::MathExtended {
        sub_op: op.to_byte(),
        operands,
    });
    body.push(Instruction::Ret {
        value: if preserve { src } else { dst },
    });
    let result = if preserve {
        TypeId::FLOAT
    } else {
        TypeId::BOOL
    };
    scalar_probe(result, dst.0 + 1, &body)
}

fn scalar_probe(result: TypeId, registers: u16, body: &[Instruction]) -> VbcModule {
    scalar_probe_with_input(TypeRef::Concrete(TypeId::FLOAT), result, registers, body)
}

fn scalar_probe_with_input(
    input: TypeRef,
    result: TypeId,
    registers: u16,
    body: &[Instruction],
) -> VbcModule {
    let mut module = VbcModule::new("float_classification".into());
    let mut function = FunctionDescriptor::new(module.intern_string("probe"));
    function.params.push(ParamDescriptor {
        type_ref: input,
        ..Default::default()
    });
    function.return_type = TypeRef::Concrete(result);
    function.register_count = registers;
    encode_instructions_with_fixup(body, &mut module.bytecode);
    function.bytecode_length = module.bytecode.len() as u32;
    module.add_function(function);
    let mut wire =
        deserialize_module(&serialize_module(&module).expect("serialize")).expect("reload");
    validate_module(&wire).expect("valid VBC carrier and opcode");
    let mut code = decode_instructions(&wire.bytecode).expect("decode");
    jump_offsets_to_instr_indices(&mut code);
    wire.functions[0].instructions = Some(code);
    wire
}

fn values() -> [f64; 27] {
    // Exact ties-to-even midpoint between f32::MAX and 2^128.
    const F32_OVERFLOW_THRESHOLD: f64 = 3.4028235677973366e38;
    [
        0.0,
        -0.0,
        1.0,
        -1.0,
        f64::from(f32::MAX),
        -f64::from(f32::MAX),
        F32_OVERFLOW_THRESHOLD.next_down(),
        F32_OVERFLOW_THRESHOLD,
        F32_OVERFLOW_THRESHOLD.next_up(),
        -F32_OVERFLOW_THRESHOLD.next_down(),
        -F32_OVERFLOW_THRESHOLD,
        -F32_OVERFLOW_THRESHOLD.next_up(),
        f64::from_bits(0x7ff0_0000_0000_0001),
        f64::from_bits(0xfff8_0000_0000_0000),
        1e-50,
        1e300,
        -1e300,
        f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        f64::from_bits(0xfff8_0000_0000_0001),
        f64::MIN_POSITIVE,
        f64::from_bits(1),
        f64::from(f32::MIN_POSITIVE),
        f64::from(f32::from_bits(1)),
        -f64::from(f32::from_bits(1)),
    ]
}

fn scalar_ir<'ctx>(
    context: &'ctx Context,
    module: &VbcModule,
    config: LoweringConfig,
) -> verum_llvm::module::Module<'ctx> {
    let mut lowering = VbcToLlvmLowering::new(context, config);
    lowering.lower_module(module).expect("lower real VBC");
    lowering.module().verify().expect("complete valid IR");
    // These scalar functions have no runtime dependencies. Retain their exact
    // emitted bodies and LLVM intrinsic declarations; no replacement definitions.
    let mut ir = Text::new();
    for line in lowering
        .module()
        .print_to_string()
        .to_str()
        .unwrap()
        .lines()
    {
        if line.starts_with("target ") || line.starts_with("attributes #") {
            ir.push_str(line);
            ir.push('\n');
        }
    }
    for function in lowering.module().get_functions() {
        let name = function.get_name().to_str().unwrap();
        if name == "probe" || name.starts_with("llvm.") {
            ir.push_str(function.print_to_string().to_str().unwrap());
            ir.push('\n');
        }
    }
    let executable = context
        .create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(),
            "classification",
        ))
        .expect("exact scalar IR");
    executable.verify().expect("valid scalar IR");
    executable
}

fn with_native(
    module: &VbcModule,
    check: impl FnOnce(&verum_llvm::execution_engine::ExecutionEngine),
) {
    Target::initialize_native(&InitializationConfig::default()).expect("native target");
    let context = Context::create();
    let executable = scalar_ir(
        &context,
        module,
        LoweringConfig::debug("classification").with_debug_info(false),
    );
    let engine = executable
        .create_jit_execution_engine(OptimizationLevel::None)
        .expect("JIT");
    check(&engine);
}

type UnaryReference = fn(f64) -> f64;
const UNARY_CASES: [(UnaryFloatOp, UnaryReference); 7] = [
    (UnaryFloatOp::Floor, f64::floor),
    (UnaryFloatOp::Ceil, f64::ceil),
    (UnaryFloatOp::Round, f64::round),
    (UnaryFloatOp::Trunc, f64::trunc),
    (UnaryFloatOp::Fract, f64::fract),
    (UnaryFloatOp::Recip, f64::recip),
    (UnaryFloatOp::Signum, f64::signum),
];

fn unary_probe(op: UnaryFloatOp) -> VbcModule {
    let body = [
        Instruction::UnaryF {
            op,
            dst: Reg(1),
            src: Reg(0),
        },
        Instruction::Ret { value: Reg(1) },
    ];
    let wire = scalar_probe(TypeId::FLOAT, 2, &body);
    assert_eq!(
        wire.functions[0].instructions.as_deref(),
        Some(body.as_slice())
    );
    wire
}

fn unary_inputs() -> impl Iterator<Item = f64> {
    // Both sides of a tie, the last half-integer below 2^52, and magnitudes
    // outside signed conversion range catch narrowing and add-0.5 shortcuts.
    let edges = [
        f64::from_bits(1),
        f64::MIN_POSITIVE.next_down(),
        0.25,
        0.5_f64.next_down(),
        0.5,
        0.5_f64.next_up(),
        3.75,
        4_503_599_627_370_496.0_f64.next_down(),
        4_503_599_627_370_496.0,
        9_223_372_036_854_775_808.0,
        f64::from_bits(0x7fff_ffff_ffff_ffff),
    ];
    // Exercise every exponent at which a binary64 can still carry a half
    // above an integer, from 1.5 through 2^51 + 0.5.
    let ties = (0..52).flat_map(|exp| {
        let half = (1_u64 << exp) as f64 + 0.5;
        [half.next_down(), half, half.next_up()]
    });
    values()
        .into_iter()
        .chain(edges.into_iter().chain(ties).flat_map(|x| [x, -x]))
}

fn check_unary_result(tier: &str, op: UnaryFloatOp, x: f64, actual: f64, expected: f64) {
    // A boxed NaN may lose payload bits. For all other results compare
    // exact IEEE bits, including the sign of zero.
    if expected.is_nan() {
        assert!(actual.is_nan(), "{tier} {op:?}({x:?}) = {actual:?}");
    } else {
        assert_eq!(
            actual.to_bits(),
            expected.to_bits(),
            "{tier} {op:?}({x:?}) = {actual:?}, expected {expected:?}"
        );
    }
}

#[test]
fn unary_float_wire_vm_and_jit_match_including_signed_zero() {
    for (op, reference) in UNARY_CASES {
        let module = unary_probe(op);
        let id = module.find_function_by_name("probe").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(module.clone())).unwrap();
        with_native(&module, |engine| {
            // SAFETY: unary_probe declares exactly (Float) -> Float.
            let native =
                unsafe { engine.get_function::<unsafe extern "C" fn(f64) -> f64>("probe") }
                    .unwrap();
            for x in unary_inputs() {
                let interpreted = vm
                    .execute_function_with_args(id, &[Value::from_f64(x)])
                    .unwrap()
                    .try_as_f64()
                    .expect("VM returned a Float");
                // SAFETY: the argument has the declared ABI and the engine is live.
                let compiled = unsafe { native.call(x) };
                let expected = reference(x);
                check_unary_result("VM", op, x, interpreted, expected);
                check_unary_result("JIT", op, x, compiled, expected);
            }
        });
    }
}

// Exercise both lowering decisions on any host. Only the host JIT executes
// code here. Object emission below uses the untouched Linux module.
fn replay_unary_ir_on_host(
    ir: &verum_llvm::module::Module<'_>,
    host: &verum_llvm::targets::TargetMachine,
    op: UnaryFloatOp,
    reference: UnaryReference,
) {
    use verum_llvm::{attributes::AttributeLoc, values::CallSiteValue};

    let triple = ir.get_triple();
    let target = triple.as_str().to_str().unwrap();
    let probe = ir.get_function("probe").unwrap();
    let float = ir.get_context().f64_type();
    assert_eq!(probe.get_type(), float.fn_type(&[float.into()], false));
    assert_eq!(probe.get_call_conventions(), 0);
    for attr in ["target-cpu", "target-features", "tune-cpu", "target-abi"] {
        assert!(
            probe
                .get_string_attribute(AttributeLoc::Function, attr)
                .is_none(),
            "{target} {attr}"
        );
    }
    // No inline assembly, external helpers or machine-specific intrinsics
    // may cross targets. Baseline x86-64 must use the portable arithmetic.
    for block in probe.get_basic_blocks() {
        for instruction in block.get_instructions() {
            if let Ok(call) = CallSiteValue::try_from(instruction) {
                let callee = call.get_called_fn_value().expect("direct intrinsic");
                let name = callee.get_name().to_str().unwrap();
                assert!(
                    target.starts_with("aarch64-")
                        && matches!(
                            name,
                            "llvm.floor.f64"
                                | "llvm.ceil.f64"
                                | "llvm.trunc.f64"
                                | "llvm.round.f64"
                        ),
                    "{target} {op:?} unexpected call to {name}"
                );
            }
        }
    }
    let replay = ir.clone();
    replay.set_triple(&host.get_triple());
    replay.set_data_layout(&host.get_target_data().get_data_layout());
    replay.verify().unwrap();
    let engine = replay
        .create_jit_execution_engine(OptimizationLevel::None)
        .unwrap();
    // SAFETY: the scalar signature and C calling convention were checked above.
    let native =
        unsafe { engine.get_function::<unsafe extern "C" fn(f64) -> f64>("probe") }.unwrap();
    for x in unary_inputs() {
        // SAFETY: replay has the host triple and layout, and the engine is live.
        let actual = unsafe { native.call(x) };
        check_unary_result(target, op, x, actual, reference(x));
    }
}

#[test]
fn unary_float_linux_ir_matches_on_host_and_objects_have_no_imports() {
    use verum_codegen::llvm::target_settings::TargetSettings;
    use verum_llvm::targets::FileType;

    let host = TargetSettings::resolve(None, None, None)
        .unwrap()
        .machine()
        .unwrap();
    for (triple, machine_id) in [
        ("x86_64-unknown-linux-gnu", 62_u16),
        ("aarch64-unknown-linux-gnu", 183_u16),
    ] {
        // An explicit target avoids borrowing the host's SIMD features.
        let machine = TargetSettings::resolve(Some(triple), None, None)
            .unwrap()
            .machine()
            .unwrap();
        for (op, reference) in UNARY_CASES {
            let context = Context::create();
            let ir = scalar_ir(
                &context,
                &unary_probe(op),
                LoweringConfig::debug("unary")
                    .with_debug_info(false)
                    .with_target(triple),
            );
            replay_unary_ir_on_host(&ir, &host, op, reference);
            // Intrinsics can acquire libm dependencies during instruction selection.
            let bytes = machine
                .write_to_memory_buffer(&ir, FileType::Object)
                .unwrap();
            assert_eq!(&bytes.as_slice()[..4], b"\x7fELF");
            assert_eq!(
                &bytes.as_slice()[18..20],
                &machine_id.to_le_bytes(),
                "{triple}"
            );
            let object = bytes.create_object_file().unwrap();
            let imports = native_symbols::checked_imports(&object, &["probe"]);
            assert!(imports.is_empty(), "{triple} {op:?} imports {imports:?}");
        }
    }
}

#[test]
fn unary_float_exp_remains_exp_in_the_vm_and_is_rejected_by_native_lowering() {
    let module = unary_probe(UnaryFloatOp::Exp);
    let id = module.find_function_by_name("probe").unwrap();
    let mut vm = Interpreter::try_new_validated(Arc::new(module.clone())).unwrap();
    let value = vm
        .execute_function_with_args(id, &[Value::from_f64(0.0)])
        .unwrap();
    assert_eq!(value.try_as_f64(), Some(1.0));
    let context = Context::create();
    let mut lowering = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("unary_exp").with_debug_info(false),
    );
    let error = lowering.lower_module(&module).expect_err("unsupported Exp");
    assert!(error.to_string().contains("Exp"), "{error}");
}

fn check(op: MathSubOpcode, wide: bool, expected: impl Fn(f64) -> bool) {
    let module = probe(op, wide, false);
    let id = module.find_function_by_name("probe").unwrap();
    let mut interpreter = Interpreter::new(Arc::new(module.clone()));
    with_native(&module, |engine| {
        // SAFETY: the explicit descriptor has one Float (f64) argument and Bool result.
        let native =
            unsafe { engine.get_function::<unsafe extern "C" fn(f64) -> bool>("probe") }.unwrap();
        for value in values() {
            let oracle = expected(value);
            let vm = interpreter
                .execute_function_with_args(id, &[Value::from_f64(value)])
                .unwrap();
            assert_eq!(vm.as_bool(), oracle, "VM {op:?} {value:?}");
            assert_eq!(
                unsafe { native.call(value) },
                oracle,
                "native {op:?} {value:?}"
            );
        }
    });
}

#[test]
fn f32_infinity_uses_operand_precision() {
    check(MathSubOpcode::IsInfF32, false, |x| (x as f32).is_infinite());
}
#[test]
fn f32_finiteness_uses_operand_precision() {
    check(MathSubOpcode::IsFiniteF32, false, |x| {
        (x as f32).is_finite()
    });
}
#[test]
fn f32_nan_uses_operand_precision() {
    check(MathSubOpcode::IsNanF32, false, |x| (x as f32).is_nan());
}
#[test]
fn f64_classification_preserves_full_range() {
    check(MathSubOpcode::IsInfF64, false, f64::is_infinite);
    check(MathSubOpcode::IsFiniteF64, false, f64::is_finite);
    check(MathSubOpcode::IsNanF64, false, f64::is_nan);
}
#[test]
fn classification_decodes_both_wide_registers() {
    check(MathSubOpcode::IsInfF32, true, |x| (x as f32).is_infinite());
    check(MathSubOpcode::IsFiniteF64, true, f64::is_finite);
}
#[test]
fn classification_never_rounds_its_source_register_in_place() {
    for op in [
        MathSubOpcode::IsInfF32,
        MathSubOpcode::IsFiniteF32,
        MathSubOpcode::IsNanF32,
    ] {
        let module = probe(op, false, true);
        let id = module.find_function_by_name("probe").unwrap();
        let mut interpreter = Interpreter::new(Arc::new(module.clone()));
        with_native(&module, |engine| {
            // SAFETY: the explicit descriptor returns its f64 argument after classification.
            let native =
                unsafe { engine.get_function::<unsafe extern "C" fn(f64) -> f64>("probe") }
                    .unwrap();
            for value in values().into_iter().filter(|x| !x.is_nan()) {
                let vm = interpreter
                    .execute_function_with_args(id, &[Value::from_f64(value)])
                    .unwrap();
                assert_eq!(vm.as_f64().to_bits(), value.to_bits());
                assert_eq!(unsafe { native.call(value) }.to_bits(), value.to_bits());
            }
        });
    }
}
#[test]
fn source_float32_producers_retain_classification_width() {
    for (name, op) in [
        ("is_nan_f32", MathSubOpcode::IsNanF32),
        ("is_infinite_f32", MathSubOpcode::IsInfF32),
        ("is_finite_f32", MathSubOpcode::IsFiniteF32),
    ] {
        let source = format!("fn probe(x: Float32) -> Bool {{ @intrinsic(\"{name}\", x) }}");
        let ast = Parser::new(&source)
            .parse_module()
            .expect("canonical grammar");
        let module = VbcCodegen::new()
            .compile_module(&ast)
            .expect("actual source producer");
        let id = module.find_function_by_name("probe").unwrap();
        let function = &module.functions[id.0 as usize];
        assert_eq!(function.params[0].type_ref, TypeRef::Concrete(TypeId::F32));
        let body = function.instructions.as_ref().expect("source instructions");
        assert!(
            body.iter().any(
                |i| matches!(i, Instruction::MathExtended { sub_op, .. } if *sub_op == op.to_byte())
            ),
            "{name}: {body:?}"
        );
        let mut interpreter = Interpreter::new(Arc::new(module.clone()));
        with_native(&module, |engine| {
            // SAFETY: the checked producer descriptor declares Float32 -> Bool.
            let native =
                unsafe { engine.get_function::<unsafe extern "C" fn(f32) -> bool>("probe") }
                    .unwrap();
            for x in values().map(|x| x as f32) {
                let expected = match op {
                    MathSubOpcode::IsNanF32 => x.is_nan(),
                    MathSubOpcode::IsInfF32 => x.is_infinite(),
                    MathSubOpcode::IsFiniteF32 => x.is_finite(),
                    _ => unreachable!(),
                };
                let vm = interpreter
                    .execute_function_with_args(id, &[Value::from_f64(f64::from(x))])
                    .unwrap();
                assert_eq!(vm.as_bool(), expected, "source VM {name} {x:?}");
                assert_eq!(
                    unsafe { native.call(x) },
                    expected,
                    "source native {name} {x:?}"
                );
            }
        });
    }
}

#[test]
fn classification_rejects_malformed_operands_and_unproven_carriers() {
    use verum_codegen::llvm::{context::FunctionContext, instruction::lower_instruction};
    let context = Context::create();
    let module = context.create_module("classification_refusal");
    let function = module.add_function("probe", context.void_type().fn_type(&[], false), None);
    let vbc = VbcModule::new("classification_refusal".into());
    let mut ctx = FunctionContext::with_vbc_module(&context, &module, &vbc, function, "probe");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    ctx.set_register(0, context.f64_type().const_float(1.0).into());
    for bytes in [&[][..], &[1], &[1, 0x80], &[1, 0, 7]] {
        assert!(
            lower_instruction(
                &mut ctx,
                &Instruction::MathExtended {
                    sub_op: MathSubOpcode::IsFiniteF32.to_byte(),
                    operands: bytes.to_vec(),
                }
            )
            .is_err(),
            "malformed {bytes:?}"
        );
    }
    for carrier in [
        context.ptr_type(Default::default()).const_null().into(),
        context.i32_type().const_zero().into(),
        context.struct_type(&[], false).const_zero().into(),
    ] {
        ctx.set_register(0, carrier);
        let error = lower_instruction(
            &mut ctx,
            &Instruction::MathExtended {
                sub_op: MathSubOpcode::IsFiniteF32.to_byte(),
                operands: [1, 0].to_vec(),
            },
        )
        .expect_err("no fabricated scalar from an unproven carrier");
        assert!(
            error.to_string().contains("floating-point value"),
            "{error}"
        );
    }
}

#[test]
fn scalar_inequality_is_true_for_either_nan_operand() {
    let ast = Parser::new("fn probe(a: Float, b: Float) -> Bool { a != b }")
        .parse_module()
        .unwrap();
    let module = VbcCodegen::new().compile_module(&ast).unwrap();
    let id = module.find_function_by_name("probe").unwrap();
    assert!(
        module
            .get_function(id)
            .unwrap()
            .instructions
            .as_ref()
            .unwrap()
            .iter()
            .any(|instruction| matches!(
                instruction,
                Instruction::CmpF {
                    op: verum_vbc::instruction::CompareOp::Ne,
                    ..
                }
            ))
    );
    let mut vm = Interpreter::new(Arc::new(module.clone()));
    with_native(&module, |engine| {
        // SAFETY: probe has the source ABI (Float, Float) -> Bool and the engine is live.
        let native =
            unsafe { engine.get_function::<unsafe extern "C" fn(f64, f64) -> bool>("probe") }
                .unwrap();
        for (a, b) in [
            (f64::NAN, f64::NAN),
            (f64::NAN, 1.0),
            (1.0, f64::NAN),
            (1.0, 1.0),
            (1.0, -1.0),
            (0.0, -0.0),
        ] {
            let result = vm
                .execute_function_with_args(id, &[Value::from_f64(a), Value::from_f64(b)])
                .unwrap();
            assert_eq!(result.as_bool(), a != b, "VBC {a} != {b}");
            // SAFETY: both arguments match probe's declared Float parameters.
            assert_eq!(unsafe { native.call(a, b) }, a != b, "native {a} != {b}");
        }
    });
}

// The allocator may reuse slots after both ends of a move have died.
// A later floating multiply uses r2 and defines r4. Neither fact makes
// the earlier integer in r1 (via the old move) or r4 into a Float.
#[test]
fn dynamic_conversions_follow_the_current_definition_of_a_reused_slot() {
    use verum_vbc::instruction::{BinaryFloatOp, Instruction as I};

    let body = [
        I::LoadI {
            dst: Reg(1),
            value: 0,
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::LoadI {
            dst: Reg(1),
            value: 1022,
        },
        I::CvtToI {
            dst: Reg(3),
            src: Reg(1),
        },
        I::LoadI {
            dst: Reg(4),
            value: 8,
        },
        I::CvtToF {
            dst: Reg(2),
            src: Reg(4),
        },
        I::BinaryF {
            op: BinaryFloatOp::Mul,
            dst: Reg(4),
            a: Reg(0),
            b: Reg(2),
        },
        I::CvtToF {
            dst: Reg(5),
            src: Reg(3),
        },
        I::BinaryF {
            op: BinaryFloatOp::Add,
            dst: Reg(6),
            a: Reg(4),
            b: Reg(5),
        },
        I::CvtToI {
            dst: Reg(7),
            src: Reg(6),
        },
        I::Ret { value: Reg(7) },
    ];
    // trunc(x * 8 + 1022), including genuine floating conversion and saturation.
    check_dynamic_conversions(
        scalar_probe(TypeId::INT, 8, &body),
        &[
            (0.0, 1022),
            (1.875, 1037),
            (-128.3125, -4),
            (f64::NAN, 0),
            (f64::INFINITY, i64::MAX),
            (f64::NEG_INFINITY, i64::MIN),
        ],
    );
}

#[test]
fn a_literal_and_an_integer_sum_merge_before_a_float_conversion() {
    use verum_vbc::instruction::{BinaryFloatOp, BinaryIntOp, CompareOp, Instruction as I};

    // Both paths produce integers in r3. Only the subsequent multiplication
    // reuses r3 for a float. Losing a class at the join can break both paths.
    let body = [
        I::LoadF {
            dst: Reg(1),
            value: 0.0,
        },
        I::CmpF {
            op: CompareOp::Lt,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        I::JmpIf {
            cond: Reg(2),
            offset: 3,
        },
        I::LoadI {
            dst: Reg(3),
            value: 8,
        },
        I::Jmp { offset: 4 },
        I::LoadI {
            dst: Reg(4),
            value: 5,
        },
        I::LoadI {
            dst: Reg(5),
            value: 7,
        },
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(3),
            a: Reg(4),
            b: Reg(5),
        },
        I::CvtToF {
            dst: Reg(6),
            src: Reg(3),
        },
        I::BinaryF {
            op: BinaryFloatOp::Mul,
            dst: Reg(3),
            a: Reg(0),
            b: Reg(6),
        },
        I::CvtToI {
            dst: Reg(7),
            src: Reg(3),
        },
        I::Ret { value: Reg(7) },
    ];
    check_dynamic_conversions(
        scalar_probe(TypeId::INT, 8, &body),
        &[(2.0, 16), (-2.0, -24)],
    );
}

fn check_dynamic_conversions(module: VbcModule, cases: &[(f64, i64)]) {
    let id = module.find_function_by_name("probe").unwrap();
    let mut vm = Interpreter::try_new_validated(Arc::new(module.clone())).unwrap();
    with_native(&module, |engine| {
        // SAFETY: scalar_probe declares exactly (Float) -> Int for this image.
        let native =
            unsafe { engine.get_function::<unsafe extern "C" fn(f64) -> i64>("probe") }.unwrap();
        for &(x, expected) in cases {
            let interpreted = vm
                .execute_function_with_args(id, &[Value::from_f64(x)])
                .unwrap();
            assert_eq!(interpreted.try_as_i64(), Some(expected), "VM {x:?}");
            // SAFETY: native is the checked scalar function and the engine is live.
            assert_eq!(unsafe { native.call(x) }, expected, "native {x:?}");
        }
    });
}

#[test]
fn ldexp_preserves_significands_across_exponent_and_normalization_casts() {
    let client = r#"
        mount core.math.ieee754.ldexp;
        mount core.intrinsics.conversion.{f64_to_bits, f64_from_bits};

        fn scaled(bits: UInt64, shift: Int) -> UInt64 {
            f64_to_bits(ldexp(f64_from_bits(bits), shift))
        }

        fn main() -> Int {
            // The reduced polynomial from exp(-1) needs only an exponent decrement.
            if scaled(0x3fe78b563529dc8a_u64, -1) != 0x3fd78b563529dc8a_u64 { return 1; }
            if scaled(0xbfd78b563529dc8a_u64, 1) != 0xbfe78b563529dc8a_u64 { return 2; }
            // Minimum subnormal times 2^52 is exactly the minimum normal.
            if scaled(1_u64, 52) != 0x0010000000000000_u64 { return 3; }
            if scaled(0x0010000000000000_u64, -1) != 0x0008000000000000_u64 { return 4; }
            if scaled(0x8000000000000000_u64, 53) != 0x8000000000000000_u64 { return 5; }
            73
        }
    "#;
    let module = stdlib_client::module(
        "intrinsics/conversion.vr f64_to_bits f64_from_bits\n\
         math/constants.vr INFINITY NEG_INFINITY\n\
         math/ieee754.vr is_zero is_nan is_infinite signbit ldexp",
        client,
    );
    let wire =
        verum_vbc::deserialize::deserialize_module_validated(&serialize_module(&module).unwrap())
            .unwrap();
    for image in [module, wire.clone()] {
        let id = image.find_function_by_name("main").unwrap();
        let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
        assert_eq!(vm.execute_function(id).unwrap().try_as_i64(), Some(73));
    }
    #[cfg(target_os = "macos")]
    source_image::run_module(wire, |_| {});
}
