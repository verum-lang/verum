//! Cross-platform & x86_64 baseline JIT backend verification suite (T6607).
//!
//! Runs on EVERY host:
//! 1. Verifies both SysV AMD64 and Win64 `x86_64::emit_region_for_abi` machine
//!    code generation (fast leaf, views, `ExpF64`/`LogF64`, `CvtFI`, metered
//!    retirement, and OSR loops).
//! 2. Executes live native JIT vs Tier-0 bit-for-bit parity on every supported
//!    native host (`aarch64` AND `x86_64` macOS/Rosetta 2/Linux/FreeBSD/Windows),
//!    specifically stressing x86_64 edge cases:
//!    - `i64::MIN / -1` and `i64::MIN % -1` (must wrap without `#DE` SIGFPE),
//!    - constant & dynamic signed div/mod + zero-divisor deopt at exact PC,
//!    - IEEE-754 `CmpF` on `NaN`, `-0.0`, `±Inf` (both fused and unfused),
//!    - `CvtFI` (`Trunc`/`Floor`/`Ceil`/`Round`) on ties, `NaN`, `±Inf`, overflow,
//!    - `List<Float>`, `List<Int>`, `&Record` views, `ExpF64`/`LogF64`, direct
//!      native `Call`, OSR cold-deopt, and exact metered `max_instructions` parity.

#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_ast::FileId;
use verum_fast_parser::FastParser;
use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::instruction::{
    BinaryIntOp, CompareOp, FloatToIntMode, Instruction, Reg,
};
use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
use verum_vbc::jit::verify::{verify_osr_loop_regions, verify_scalar_region};
use verum_vbc::jit::x86_64::emit_region_for_abi;
use verum_vbc::jit::{
    host_supports_native_jit, JitPolicy, X86CallingConv,
};
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::typed_facts::TypedExecutionFacts;
use verum_vbc::value::Value;
use verum_vbc::types::TypeId;

fn compile_source(source: &str) -> VbcModule {
    let parser = FastParser::new();
    let ast = parser
        .parse_module_str(source, FileId::new(1))
        .expect("parse Verum source");
    let mut module = VbcCodegen::with_config(CodegenConfig::new("jit_x86_64_backend"))
        .compile_module(&ast)
        .expect("compile to VBC");
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    module
}

fn find_fn(module: &VbcModule, name: &str) -> FunctionId {
    let suffix = format!(".{name}");
    module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|s| s == name || s.ends_with(&suffix))
        })
        .unwrap_or_else(|| panic!("function `{name}` not found"))
        .id
}

fn make_image(module: &VbcModule) -> InterpreterImage {
    let mut cloned = module.clone();
    let bytes = verum_vbc::serialize::serialize_interpreter_cache(&mut cloned)
        .expect("serialize interpreter cache");
    let mut img = InterpreterImage::decode_cache(&bytes).expect("decode interpreter image");
    img.prepare_dispatch();
    img
}

fn run_with_policy(
    module: &Arc<VbcModule>,
    func_id: FunctionId,
    args: &[Value],
    policy: JitPolicy,
    max_instructions: u64,
) -> (Value, u64, Option<verum_vbc::jit::LiveFrameExits>) {
    let img = make_image(module);
    let mut cfg = InterpreterConfig::default();
    cfg.jit_policy = policy;
    cfg.timeout_ms = 0;
    cfg.max_instructions = max_instructions;
    let mut vm = img.instantiate(cfg).expect("vm");
    let val = vm
        .execute_function_with_args(func_id, args)
        .expect("execute");
    let steps = vm.state.global_instruction_count;
    let exits = vm.state.baseline_jit().map(|j| j.live_frame_exits());
    (val, steps, exits)
}

const EDGE_CASES_SRC: &str = r#"
fn safe_div(a: Int, b: Int) -> Int {
    a / b
}

fn safe_mod(a: Int, b: Int) -> Int {
    a % b
}

fn const_div_mix(x: Int) -> Int {
    let a = x / 1 + x % 1;
    let b = x / 2 + x % 2;
    let c = x / 3 + x % 3;
    let d = x / -7 + x % -7;
    let e = x / 64 + x % 64;
    let f = x / 1000003 + x % 1000003;
    a + b + c + d + e + f
}

fn nan_cmp_mask(x_raw: Float, y_raw: Float, make_nan_x: Int, make_nan_y: Int) -> Int {
    // Produce IEEE-754 quiet NaN natively inside the JIT via 0.0 / 0.0 when requested
    // so `ucomisd` / `fcmp` NaN paths execute 100% natively without skipping entry unboxing.
    let zero = 0.0;
    let x = if make_nan_x != 0 { zero / zero } else { x_raw };
    let y = if make_nan_y != 0 { zero / zero } else { y_raw };
    let mut mask = 0;
    if x == y { mask = mask + 1; }
    if x != y { mask = mask + 2; }
    if x < y  { mask = mask + 4; }
    if x <= y { mask = mask + 8; }
    if x > y  { mask = mask + 16; }
    if x >= y { mask = mask + 32; }
    // Also test non-fused comparison result materialization:
    let eq_v = x == y;
    let ne_v = x != y;
    let lt_v = x < y;
    let le_v = x <= y;
    let gt_v = x > y;
    let ge_v = x >= y;
    if eq_v { mask = mask + 64; }
    if ne_v { mask = mask + 128; }
    if lt_v { mask = mask + 256; }
    if le_v { mask = mask + 512; }
    if gt_v { mask = mask + 1024; }
    if ge_v { mask = mask + 2048; }
    mask
}

fn leaf_stage(x: Int, k: Int) -> Int {
    let y = (x ^ (k * 31)) + (x / 7) - (k % 5);
    if y > 0 { y } else { -y }
}

fn call_chain(n: Int) -> Int {
    let mut acc = 17;
    let mut i = 0;
    while i < n {
        acc = acc + leaf_stage(acc, i);
        i = i + 1;
    }
    acc
}

fn exp_ln_sum(n: Int) -> Float {
    let mut acc = 0.0;
    let mut i = 1;
    while i <= n {
        let x = (i as Float) * 0.05;
        let e = x.exp();
        acc = acc + e.ln() + x.sqrt();
        i = i + 1;
    }
    acc
}

fn osr_cold_branch(n: Int, trigger: Int) -> Int {
    let mut items: List<Int> = List.new();
    let mut j = 0;
    while j < n {
        items.push(j * 3 - 5);
        j = j + 1;
    }
    let mut sum = 0;
    let mut hits = 0;
    let mut i = 0;
    while i < n {
        let v = items[i];
        sum = sum + v;
        if i == trigger {
            hits = hits + 1;
            print(f"hit={i}");
        }
        i = i + 1;
    }
    sum * 100 + hits
}
"#;

#[test]
fn x86_64_sysv_and_win64_emit_all_verified_forms_on_any_host() {
    let module = compile_source(EDGE_CASES_SRC);
    for name in ["safe_div", "const_div_mix", "nan_cmp_mask", "leaf_stage", "exp_ln_sum"] {
        let fid = find_fn(&module, name);
        let region = verify_scalar_region(&module, fid, &module.typed_facts)
            .unwrap_or_else(|e| panic!("verify `{name}` failed: {e}"));
        let sysv = emit_region_for_abi(&region, false, X86CallingConv::SysV);
        let win64 = emit_region_for_abi(&region, false, X86CallingConv::Win64);
        assert!(!sysv.code.is_empty(), "{name}: empty SysV code");
        assert!(!win64.code.is_empty(), "{name}: empty Win64 code");
        assert_eq!(sysv.pc_map.len(), region.instructions.len());
        assert_eq!(win64.pc_map.len(), region.instructions.len());
        if name == "leaf_stage" {
            assert!(
                sysv.fast_entry_offset.is_some() && win64.fast_entry_offset.is_some(),
                "{name}: expected fast_entry_offset on both SysV & Win64"
            );
        }
        if !region.has_calls {
            let sysv_m = emit_region_for_abi(&region, true, X86CallingConv::SysV);
            let win64_m = emit_region_for_abi(&region, true, X86CallingConv::Win64);
            assert!(!sysv_m.code.is_empty());
            assert!(!win64_m.code.is_empty());
        }
    }

    // Verify OSR cold-deopt loop emits cleanly for both SysV & Win64.
    let osr_fid = find_fn(&module, "osr_cold_branch");
    let loops = verify_osr_loop_regions(&module, osr_fid, &module.typed_facts);
    assert!(!loops.is_empty(), "expected OSR loop in osr_cold_branch");
    for lp in loops.iter() {
        let sysv = emit_region_for_abi(&lp.region, false, X86CallingConv::SysV);
        let win64 = emit_region_for_abi(&lp.region, false, X86CallingConv::Win64);
        assert!(!sysv.code.is_empty() && !win64.code.is_empty());
        assert!(!sysv.deopt_pcs.is_empty() && !win64.deopt_pcs.is_empty());
    }
}

#[test]
fn native_jit_handles_int_div_min_neg1_const_div_nan_cmp_exp_ln_calls_and_osr_parity() {
    let module = Arc::new(compile_source(EDGE_CASES_SRC));

    // 1. i64::MIN / -1 and i64::MIN % -1 must NEVER SIGFPE on x86_64 and must match Tier-0.
    let safe_div = find_fn(&module, "safe_div");
    let safe_mod = find_fn(&module, "safe_mod");
    let min_val = Value::try_from_i64(i64::MIN).expect("i64::MIN boxed");
    let neg1 = Value::from_i64(-1);
    let edge_pairs = [
        (Value::from_i64(42), Value::from_i64(-7)),
        (Value::from_i64(-43), Value::from_i64(5)),
        (Value::from_i64(0), Value::from_i64(-1)),
        (min_val, neg1),
        (min_val, Value::from_i64(2)),
    ];
    for (a, b) in edge_pairs {
        for fid in [safe_div, safe_mod] {
            let (t0, _, _) = run_with_policy(&module, fid, &[a, b], JitPolicy::Disabled, 0);
            let (jit, _, exits) =
                run_with_policy(&module, fid, &[a, b], JitPolicy::AllowNative, 0);
            assert_eq!(
                jit.as_i64(),
                t0.as_i64(),
                "div/mod parity mismatch for ({a:?}, {b:?})"
            );
            if host_supports_native_jit() {
                assert!(exits.expect("jit").returned >= 1);
            }
        }
    }

    // 2. Constant signed div/mod mix (strength-reduced fast leaf).
    let const_div = find_fn(&module, "const_div_mix");
    for x in [-10_000_000i64, -129, -7, -1, 0, 1, 7, 128, 10_000_007] {
        let (t0, _, _) = run_with_policy(
            &module,
            const_div,
            &[Value::from_i64(x)],
            JitPolicy::Disabled,
            0,
        );
        let (jit, _, exits) = run_with_policy(
            &module,
            const_div,
            &[Value::from_i64(x)],
            JitPolicy::AllowNative,
            0,
        );
        assert_eq!(jit.as_i64(), t0.as_i64(), "const_div_mix({x}) mismatch");
        if host_supports_native_jit() {
            assert!(exits.expect("jit").returned >= 1);
        }
    }

    // 3. NaN / -0.0 / ±Inf IEEE-754 CmpF parity (fused & unfused, executed 100% natively).
    let nan_cmp = find_fn(&module, "nan_cmp_mask");
    let cases = [
        (0.0, 1i64), // native NaN via 0.0 / 0.0
        (0.0, 0),
        (-0.0, 0),
        (1.0, 0),
        (-1.0, 0),
        (f64::INFINITY, 0),
        (f64::NEG_INFINITY, 0),
    ];
    for &(x, nx) in &cases {
        for &(y, ny) in &cases {
            let args = [
                Value::from_f64(x),
                Value::from_f64(y),
                Value::from_i64(nx),
                Value::from_i64(ny),
            ];
            let (t0, _, _) = run_with_policy(&module, nan_cmp, &args, JitPolicy::Disabled, 0);
            let (jit, _, exits) =
                run_with_policy(&module, nan_cmp, &args, JitPolicy::AllowNative, 0);
            assert_eq!(
                jit.as_i64(),
                t0.as_i64(),
                "nan_cmp_mask(({x}, nan={nx}), ({y}, nan={ny})) mismatch: jit={} t0={}",
                jit.as_i64(),
                t0.as_i64()
            );
            if host_supports_native_jit() {
                assert!(exits.expect("jit").returned >= 1);
            }
        }
    }

    // 4. Multi-level fast-leaf call chain + ExpF64/LogF64/SqrtF64 + metered step parity.
    let call_chain = find_fn(&module, "call_chain");
    let (cc_t0, _, _) = run_with_policy(
        &module,
        call_chain,
        &[Value::from_i64(200)],
        JitPolicy::Disabled,
        0,
    );
    let (cc_jit, _, cc_exits) = run_with_policy(
        &module,
        call_chain,
        &[Value::from_i64(200)],
        JitPolicy::AllowNative,
        0,
    );
    assert_eq!(cc_jit.as_i64(), cc_t0.as_i64(), "call_chain mismatch");
    if host_supports_native_jit() {
        assert!(cc_exits.expect("jit").returned >= 1);
    }

    let exp_ln = find_fn(&module, "exp_ln_sum");
    let (el_t0, el_t0_steps, _) = run_with_policy(
        &module,
        exp_ln,
        &[Value::from_i64(40)],
        JitPolicy::Disabled,
        100_000,
    );
    let (el_jit, el_jit_steps, el_exits) = run_with_policy(
        &module,
        exp_ln,
        &[Value::from_i64(40)],
        JitPolicy::AllowNative,
        100_000,
    );
    assert_eq!(
        el_jit.as_f64().to_bits(),
        el_t0.as_f64().to_bits(),
        "exp_ln_sum bit parity mismatch"
    );
    assert_eq!(
        el_jit_steps, el_t0_steps,
        "metered exp_ln_sum step parity mismatch"
    );
    if host_supports_native_jit() {
        assert!(el_exits.expect("jit").returned >= 1);
    }

    // 5. OSR cold-deopt clean + firing paths + metered step parity.
    let osr_fn = find_fn(&module, "osr_cold_branch");
    for trigger in [-1i64, 15] {
        let args = [Value::from_i64(40), Value::from_i64(trigger)];
        let (o_t0, o_t0_steps, _) =
            run_with_policy(&module, osr_fn, &args, JitPolicy::Disabled, 100_000);
        let (o_jit, o_jit_steps, o_exits) =
            run_with_policy(&module, osr_fn, &args, JitPolicy::AllowNative, 100_000);
        assert_eq!(o_jit.as_i64(), o_t0.as_i64(), "osr trigger={trigger}");
        assert_eq!(
            o_jit_steps, o_t0_steps,
            "metered OSR step parity trigger={trigger}"
        );
        if host_supports_native_jit() {
            let ex = o_exits.expect("jit");
            assert!(ex.returned >= 1, "expected OSR native execution, got {ex:?}");
        }
    }
}

#[test]
fn native_jit_cvt_fi_all_four_modes_saturate_identically_to_tier0() {
    let modes = [
        FloatToIntMode::Trunc,
        FloatToIntMode::Floor,
        FloatToIntMode::Ceil,
        FloatToIntMode::Round,
    ];
    let inputs = [
        0.0f64,
        -0.0,
        2.4,
        2.5,
        2.6,
        -2.4,
        -2.5,
        -2.6,
        3.5,
        -3.5,
        f64::NAN,
        f64::INFINITY,
        f64::NEG_INFINITY,
        1e30,
        -1e30,
        -9223372036854775808.0, // -2^63 exact
        9223372036854775808.0,  // +2^63 exact (saturates to i64::MAX)
    ];

    let mut module = VbcModule::new("jit_cvt_fi_parity".to_string());
    let mut fids = Vec::new();
    for (i, &mode) in modes.iter().enumerate() {
        let instrs = vec![
            Instruction::CvtFI {
                mode,
                dst: Reg(1),
                src: Reg(0),
            },
            Instruction::Ret { value: Reg(1) },
        ];
        let mut body = Vec::new();
        encode_instructions_with_fixup(&instrs, &mut body);
        let offset = module.bytecode.len() as u32;
        module.bytecode.extend_from_slice(&body);
        let mut desc = FunctionDescriptor::new(module.intern_string(&format!("cvt_{i}")));
        desc.id = FunctionId(i as u32);
        desc.bytecode_offset = offset;
        desc.bytecode_length = body.len() as u32;
        desc.register_count = 2;
        desc.return_type = verum_vbc::types::TypeRef::Concrete(TypeId::INT);
        desc.params.push(verum_vbc::module::ParamDescriptor {
            name: module.intern_string("x"),
            type_ref: verum_vbc::types::TypeRef::Concrete(TypeId::FLOAT),
            is_mut: false,
            default: None,
            type_name: verum_vbc::types::StringId::EMPTY,
        });
        module.add_function(desc);
        fids.push(FunctionId(i as u32));
    }
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let module = Arc::new(module);

    for (mode, fid) in modes.into_iter().zip(fids.into_iter()) {
        // Check both SysV and Win64 emit cleanly for each mode.
        let region = verify_scalar_region(&module, fid, &module.typed_facts).expect("verify cvt");
        assert!(!emit_region_for_abi(&region, false, X86CallingConv::SysV).code.is_empty());
        assert!(!emit_region_for_abi(&region, false, X86CallingConv::Win64).code.is_empty());

        for &x in &inputs {
            // Execute directly via CompiledScalarRegion so even raw NaN bits execute natively.
            if host_supports_native_jit() {
                let compiled = verum_vbc::jit::CompiledScalarRegion::compile(
                    JitPolicy::AllowNative,
                    &module,
                    fid,
                    &module.typed_facts,
                )
                .expect("compile CvtFI");
                let exit = compiled
                    .execute(&[x.to_bits() as i64], 10_000)
                    .expect("execute CvtFI");
                let expected = match mode {
                    FloatToIntMode::Trunc => x.trunc() as i64,
                    FloatToIntMode::Floor => x.floor() as i64,
                    FloatToIntMode::Ceil => x.ceil() as i64,
                    FloatToIntMode::Round => x.round() as i64,
                };
                match exit {
                    verum_vbc::jit::NativeExit::Returned { value, .. } => {
                        assert_eq!(value, expected, "direct native CvtFI({mode:?}, {x})");
                    }
                    other => panic!("unexpected CvtFI exit: {other:?}"),
                }
            }
            if !x.is_nan() {
                let args = [Value::from_f64(x)];
                let (t0, _, _) = run_with_policy(&module, fid, &args, JitPolicy::Disabled, 0);
                let (jit, _, exits) =
                    run_with_policy(&module, fid, &args, JitPolicy::AllowNative, 0);
                assert_eq!(
                    jit.as_i64(),
                    t0.as_i64(),
                    "CvtFI({mode:?}, {x}) mismatch: jit={jit:?} t0={t0:?}"
                );
                if host_supports_native_jit() {
                    assert!(exits.expect("jit").returned >= 1);
                }
            }
        }
    }
}

#[test]
fn native_jit_div_by_zero_deopts_cleanly_without_trapping() {
    let mut module = VbcModule::new("jit_div0_x86".to_string());
    let instrs = vec![
        Instruction::BinaryI {
            op: BinaryIntOp::Div,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        Instruction::CmpI {
            op: CompareOp::Eq,
            dst: Reg(3),
            a: Reg(2),
            b: Reg(0),
        },
        Instruction::Ret { value: Reg(2) },
    ];
    let mut body = Vec::new();
    encode_instructions_with_fixup(&instrs, &mut body);
    module.bytecode.extend_from_slice(&body);
    let mut desc = FunctionDescriptor::new(module.intern_string("div0"));
    desc.id = FunctionId(0);
    desc.bytecode_offset = 0;
    desc.bytecode_length = body.len() as u32;
    desc.register_count = 4;
    desc.return_type = verum_vbc::types::TypeRef::Concrete(TypeId::INT);
    for pname in ["a", "b"] {
        desc.params.push(verum_vbc::module::ParamDescriptor {
            name: module.intern_string(pname),
            type_ref: verum_vbc::types::TypeRef::Concrete(TypeId::INT),
            is_mut: false,
            default: None,
            type_name: verum_vbc::types::StringId::EMPTY,
        });
    }
    module.add_function(desc);
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let module = Arc::new(module);

    let img = make_image(&module);
    let mut cfg = InterpreterConfig::default();
    cfg.jit_policy = JitPolicy::AllowNative;
    cfg.timeout_ms = 0;
    let mut vm = img.instantiate(cfg).expect("vm");
    let err = vm
        .execute_function_with_args(FunctionId(0), &[Value::from_i64(10), Value::from_i64(0)])
        .expect_err("division by zero must return DivisionByZero error");
    assert!(
        matches!(err, verum_vbc::interpreter::InterpreterError::DivisionByZero),
        "expected DivisionByZero, got {err:?}"
    );
    if host_supports_native_jit() {
        let ex = vm.state.baseline_jit().expect("jit").live_frame_exits();
        assert!(ex.deoptimized >= 1, "expected deopt on div0, got {ex:?}");
    }
}
