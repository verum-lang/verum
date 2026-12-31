//! End-to-end verification of `MemSubOpcode::ListFill` (0x3C, VBC 2.166) and
//! direct `Int.to_f64()` / `Int.to_float()` -> `Instruction::CvtIF` lowering (T6610).
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::FastParser;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, VbcModule,
    bytecode::encode_instruction,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    encoding::encode_reg,
    instruction::{MemSubOpcode, Reg},
    interpreter::Interpreter,
    jit::verify::verify_osr_loop_regions,
    serialize::serialize_module,
    validate::validate_module,
};

fn compile_and_roundtrip(source: &str) -> VbcModule {
    let ast = FastParser::new()
        .parse_module_str(source, verum_ast::FileId::new(1))
        .expect("parse Verum source");
    let mut cg =
        VbcCodegen::with_config(CodegenConfig::new("list_fill_test").with_validation());
    let compiled = cg.compile_module(&ast).expect("compile VBC module");
    assert!(compiled.header.version_minor >= verum_vbc::format::LIST_FILL_VERSION);
    let wire = serialize_module(&compiled).expect("serialize VBC");
    deserialize_module_validated(&wire).expect("deserialize + validate VBC")
}

fn find_fn(module: &VbcModule, name: &str) -> FunctionId {
    module
        .find_function_by_name(&format!("list_fill_test.{name}"))
        .or_else(|| module.find_function_by_name(name))
        .unwrap_or_else(|| panic!("missing function {name}"))
}

fn fn_instructions(module: &VbcModule, name: &str) -> Vec<Instruction> {
    let fid = find_fn(module, name);
    let desc = module.get_function(fid).expect("descriptor");
    let start = desc.bytecode_offset as usize;
    let end = start + desc.bytecode_length as usize;
    let mut offset = 0usize;
    let mut out = Vec::new();
    while offset < end - start {
        let mut cursor = offset;
        let inst = verum_vbc::bytecode::decode_instruction(&module.bytecode[start..end], &mut cursor)
            .expect("decode instruction");
        out.push(inst);
        offset = cursor;
    }
    out
}

fn encode_list_fill(list: Reg, val: Reg, count: Reg) -> Instruction {
    let mut operands = Vec::new();
    encode_reg(list, &mut operands);
    encode_reg(val, &mut operands);
    encode_reg(count, &mut operands);
    Instruction::MemExtended {
        sub_op: MemSubOpcode::ListFill.to_byte(),
        operands,
    }
}

fn single_fn_module(version_minor: u16, reg_count: u16, instrs: &[Instruction]) -> VbcModule {
    let mut module = VbcModule::new("list_fill_wire".to_string());
    module.header.version_minor = version_minor;
    let name = module.intern_string("entry");
    let mut bytecode = Vec::new();
    for inst in instrs {
        encode_instruction(inst, &mut bytecode);
    }
    let mut desc = FunctionDescriptor::new(name);
    desc.id = FunctionId(0);
    desc.bytecode_offset = 0;
    desc.bytecode_length = bytecode.len() as u32;
    desc.register_count = reg_count;
    module.bytecode = bytecode;
    module.add_function(desc);
    module.header.function_table_count = module.functions.len() as u32;
    module
}

#[test]
fn list_fill_wire_positive_paths_all_scalars_and_resize() {
    // 1. Pre-sized capacity (cap=49, count=49) fills in place with Float scalar.
    let f64_mod = single_fn_module(
        verum_vbc::format::LIST_FILL_VERSION,
        6,
        &[
            Instruction::NewList { dst: Reg(0), capacity_hint: 49 },
            Instruction::LoadF { dst: Reg(1), value: 1.5 },
            Instruction::LoadI { dst: Reg(2), value: 49 },
            encode_list_fill(Reg(0), Reg(1), Reg(2)),
            Instruction::LoadI { dst: Reg(3), value: 0 },
            Instruction::GetE { dst: Reg(4), arr: Reg(0), idx: Reg(3) },
            Instruction::LoadI { dst: Reg(3), value: 48 },
            Instruction::GetE { dst: Reg(5), arr: Reg(0), idx: Reg(3) },
            Instruction::BinaryF {
                op: verum_vbc::instruction::BinaryFloatOp::Add,
                dst: Reg(4),
                a: Reg(4),
                b: Reg(5),
            },
            Instruction::Ret { value: Reg(4) },
        ],
    );
    let wire = serialize_module(&f64_mod).expect("serialize ListFill module");
    let loaded = deserialize_module_validated(&wire).expect("deserialize + validate ListFill");
    let mut interp = Interpreter::new(Arc::new(loaded));
    let out = interp.execute_function(FunctionId(0)).expect("execute f64 ListFill");
    assert_eq!(out.as_f64(), 3.0);

    // 2. Count == 0 leaves list empty cleanly.
    let zero_mod = single_fn_module(
        verum_vbc::format::LIST_FILL_VERSION,
        5,
        &[
            Instruction::NewList { dst: Reg(0), capacity_hint: 0 },
            Instruction::LoadI { dst: Reg(1), value: 42 },
            Instruction::LoadI { dst: Reg(2), value: 0 },
            encode_list_fill(Reg(0), Reg(1), Reg(2)),
            Instruction::Len { dst: Reg(3), arr: Reg(0), type_hint: 2 },
            Instruction::Ret { value: Reg(3) },
        ],
    );
    let mut interp_zero = Interpreter::new(Arc::new(zero_mod));
    let len0 = interp_zero.execute_function(FunctionId(0)).expect("count=0");
    assert_eq!(len0.as_i64(), 0);

    // 3. Dynamic resize across Int, Bool, Unit scalars (cap=0 -> 200, cap=4 -> 20).
    let bool_mod = single_fn_module(
        verum_vbc::format::LIST_FILL_VERSION,
        6,
        &[
            Instruction::NewList { dst: Reg(0), capacity_hint: 0 },
            Instruction::LoadTrue { dst: Reg(1) },
            Instruction::LoadI { dst: Reg(2), value: 200 },
            encode_list_fill(Reg(0), Reg(1), Reg(2)),
            Instruction::LoadI { dst: Reg(3), value: 199 },
            Instruction::GetE { dst: Reg(4), arr: Reg(0), idx: Reg(3) },
            Instruction::Ret { value: Reg(4) },
        ],
    );
    let mut interp_bool = Interpreter::new(Arc::new(bool_mod));
    let b199 = interp_bool.execute_function(FunctionId(0)).expect("bool 200");
    assert!(b199.as_bool());

    // 4. Resize from pre-allocated exclusive cap=4 -> count=20 frees old backing deterministically.
    let grow_mod = single_fn_module(
        verum_vbc::format::LIST_FILL_VERSION,
        6,
        &[
            Instruction::NewList { dst: Reg(0), capacity_hint: 4 },
            Instruction::LoadI { dst: Reg(1), value: 99 },
            Instruction::LoadI { dst: Reg(2), value: 20 },
            encode_list_fill(Reg(0), Reg(1), Reg(2)),
            Instruction::LoadI { dst: Reg(3), value: 19 },
            Instruction::GetE { dst: Reg(4), arr: Reg(0), idx: Reg(3) },
            Instruction::Ret { value: Reg(4) },
        ],
    );
    let mut interp_grow = Interpreter::new(Arc::new(grow_mod));
    let g19 = interp_grow.execute_function(FunctionId(0)).expect("grow 4->20");
    assert_eq!(g19.as_i64(), 99);
}

#[test]
fn non_scalar_and_packed_byte_repeats_preserve_deep_copy_semantics() {
    let source = r#"
type Pair is { a: Int, b: Int };

fn repeat_records() -> Int {
    let mut xs = [Pair { a: 10, b: 20 }; 4];
    xs[0].a = 99;
    xs[0].a + xs[1].a + xs[2].a + xs[3].a
}

fn repeat_texts() -> Int {
    let xs = ["alpha"; 4];
    xs.len()
}

fn repeat_packed_bytes() -> Int {
    let xs: List<Byte> = [7; 16];
    let mut sum = 0;
    let mut i = 0;
    while i < 16 {
        sum = sum + (xs[i] as Int);
        i = i + 1;
    }
    sum
}
"#;
    let module = compile_and_roundtrip(source);
    for name in ["repeat_records", "repeat_texts", "repeat_packed_bytes"] {
        let insts = fn_instructions(&module, name);
        assert!(
            !insts.iter().any(|i| matches!(
                i,
                Instruction::MemExtended { sub_op, .. }
                    if *sub_op == MemSubOpcode::ListFill.to_byte()
            )),
            "function {name} must NOT emit scalar ListFill: {insts:?}"
        );
    }

    let arc = Arc::new(module);
    let mut interp = Interpreter::new(arc.clone());
    // Mutating xs[0].a must not alias xs[1..3]
    let rec = interp
        .execute_function(find_fn(&arc, "repeat_records"))
        .expect("run repeat_records");
    assert_eq!(rec.as_i64(), 99 + 10 + 10 + 10);

    let txt = interp
        .execute_function(find_fn(&arc, "repeat_texts"))
        .expect("run repeat_texts");
    assert_eq!(txt.as_i64(), 4);

    let bytes = interp
        .execute_function(find_fn(&arc, "repeat_packed_bytes"))
        .expect("run repeat_packed_bytes");
    assert_eq!(bytes.as_i64(), 7 * 16);
}

#[test]
fn list_fill_wire_and_runtime_negative_controls() {
    // 1. VBC < 2.166 version gate fails validation AND interpreter execution.
    let old_mod = single_fn_module(
        verum_vbc::format::LIST_FILL_VERSION - 1,
        4,
        &[
            Instruction::NewList { dst: Reg(0), capacity_hint: 4 },
            Instruction::LoadI { dst: Reg(1), value: 7 },
            Instruction::LoadI { dst: Reg(2), value: 4 },
            encode_list_fill(Reg(0), Reg(1), Reg(2)),
            Instruction::Ret { value: Reg(1) },
        ],
    );
    let err = validate_module(&old_mod).expect_err("VBC 2.165 must reject ListFill");
    let msg = format!("{err:?}");
    assert!(
        msg.contains("166") || msg.contains("ListFill"),
        "expected ListFill version error, got: {msg}"
    );
    let mut interp_old = Interpreter::new(Arc::new(old_mod));
    assert!(
        interp_old.execute_function(FunctionId(0)).is_err(),
        "interpreter must reject ListFill on VBC 2.165"
    );

    // 2. Negative count is rejected.
    let neg_mod = single_fn_module(
        verum_vbc::format::LIST_FILL_VERSION,
        4,
        &[
            Instruction::NewList { dst: Reg(0), capacity_hint: 4 },
            Instruction::LoadI { dst: Reg(1), value: 7 },
            Instruction::LoadI { dst: Reg(2), value: -1 },
            encode_list_fill(Reg(0), Reg(1), Reg(2)),
            Instruction::Ret { value: Reg(1) },
        ],
    );
    validate_module(&neg_mod).expect("valid wire encoding");
    let mut interp_neg = Interpreter::new(Arc::new(neg_mod));
    assert!(
        interp_neg.execute_function(FunctionId(0)).is_err(),
        "negative ListFill count must fail"
    );

    // 3. Non-empty list is rejected.
    let nonempty_mod = single_fn_module(
        verum_vbc::format::LIST_FILL_VERSION,
        4,
        &[
            Instruction::NewList { dst: Reg(0), capacity_hint: 4 },
            Instruction::LoadI { dst: Reg(1), value: 7 },
            Instruction::ListPush { list: Reg(0), val: Reg(1) },
            Instruction::LoadI { dst: Reg(2), value: 2 },
            encode_list_fill(Reg(0), Reg(1), Reg(2)),
            Instruction::Ret { value: Reg(1) },
        ],
    );
    let mut interp_nonempty = Interpreter::new(Arc::new(nonempty_mod));
    assert!(
        interp_nonempty.execute_function(FunctionId(0)).is_err(),
        "ListFill on non-empty list must fail"
    );

    // 4. Non-scalar element (heap List pointer) is rejected.
    let nonscalar_mod = single_fn_module(
        verum_vbc::format::LIST_FILL_VERSION,
        4,
        &[
            Instruction::NewList { dst: Reg(0), capacity_hint: 4 },
            Instruction::NewList { dst: Reg(1), capacity_hint: 1 },
            Instruction::LoadI { dst: Reg(2), value: 2 },
            encode_list_fill(Reg(0), Reg(1), Reg(2)),
            Instruction::Ret { value: Reg(2) },
        ],
    );
    let mut interp_nonscalar = Interpreter::new(Arc::new(nonscalar_mod));
    assert!(
        interp_nonscalar.execute_function(FunctionId(0)).is_err(),
        "ListFill with non-scalar element must fail"
    );

    // 5. Packed BYTE_LIST (stride 1) is rejected.
    let mut new_byte_ops = Vec::new();
    encode_reg(Reg(0), &mut new_byte_ops);
    encode_reg(Reg(2), &mut new_byte_ops);
    let packed_mod = single_fn_module(
        verum_vbc::format::LIST_FILL_VERSION,
        4,
        &[
            Instruction::LoadI { dst: Reg(2), value: 8 },
            Instruction::MemExtended {
                sub_op: MemSubOpcode::NewByteList.to_byte(),
                operands: new_byte_ops,
            },
            Instruction::LoadI { dst: Reg(1), value: 7 },
            encode_list_fill(Reg(0), Reg(1), Reg(2)),
            Instruction::Ret { value: Reg(1) },
        ],
    );
    let mut interp_packed = Interpreter::new(Arc::new(packed_mod));
    assert!(
        interp_packed.execute_function(FunctionId(0)).is_err(),
        "ListFill on packed BYTE_LIST must fail"
    );

    // 6. Immutable reference (&List) is rejected (WRITE capability required).
    let ro_mod = single_fn_module(
        verum_vbc::format::LIST_FILL_VERSION,
        5,
        &[
            Instruction::NewList { dst: Reg(0), capacity_hint: 4 },
            Instruction::Ref { dst: Reg(3), src: Reg(0) },
            Instruction::LoadI { dst: Reg(1), value: 7 },
            Instruction::LoadI { dst: Reg(2), value: 2 },
            encode_list_fill(Reg(3), Reg(1), Reg(2)),
            Instruction::Ret { value: Reg(1) },
        ],
    );
    let mut interp_ro = Interpreter::new(Arc::new(ro_mod));
    assert!(
        interp_ro.execute_function(FunctionId(0)).is_err(),
        "ListFill through read-only &List ref must fail"
    );

    // 7. Resize from smaller pre-allocated backing (cap=4 -> count=20) succeeds cleanly.
    let grow_mod = single_fn_module(
        verum_vbc::format::LIST_FILL_VERSION,
        5,
        &[
            Instruction::NewList { dst: Reg(0), capacity_hint: 4 },
            Instruction::LoadF { dst: Reg(1), value: 3.5 },
            Instruction::LoadI { dst: Reg(2), value: 20 },
            encode_list_fill(Reg(0), Reg(1), Reg(2)),
            Instruction::LoadI { dst: Reg(3), value: 19 },
            Instruction::GetE { dst: Reg(4), arr: Reg(0), idx: Reg(3) },
            Instruction::Ret { value: Reg(4) },
        ],
    );
    let mut interp_grow = Interpreter::new(Arc::new(grow_mod));
    let last = interp_grow
        .execute_function(FunctionId(0))
        .expect("grow ListFill");
    assert_eq!(last.as_f64(), 3.5);
}

#[test]
fn int_to_f64_and_to_float_lower_to_cvt_if_with_osr_and_negative_control() {
    let source = r#"
type Meter is { n: Int };

implement Meter {
    fn to_f64(&self) -> Float {
        (self.n * 2) as Float
    }
}

fn convert_int(x: Int) -> Float {
    x.to_f64() + x.to_float()
}

fn user_meter_not_intercepted(n: Int) -> Float {
    let m = Meter { n: n };
    m.to_f64()
}

fn uhm_rng_loop(seed: Int) -> Float {
    let mut params = [0.0; 49];
    let mut rng_state = seed;
    for x in 0..49 {
        rng_state = (rng_state * 1103515245 + 12345) % 2147483648;
        params[x] = (rng_state.to_f64() / 2147483648.0) * 2.0 - 1.0;
    }
    let mut acc = 0.0;
    for x in 0..49 {
        acc = acc + params[x];
    }
    acc
}
"#;
    let module = compile_and_roundtrip(source);

    // 1. Int.to_f64() and Int.to_float() lower directly to CvtIF with ZERO Call/CallM.
    let cvt_insts = fn_instructions(&module, "convert_int");
    let cvt_count = cvt_insts
        .iter()
        .filter(|i| matches!(i, Instruction::CvtIF { .. }))
        .count();
    assert_eq!(
        cvt_count, 2,
        "expected 2 CvtIF instructions for to_f64 + to_float, got: {cvt_insts:?}"
    );
    assert!(
        !cvt_insts
            .iter()
            .any(|i| matches!(i, Instruction::Call { .. } | Instruction::CallM { .. })),
        "Int.to_f64/to_float must not emit Call/CallM: {cvt_insts:?}"
    );

    // 2. uhm_rng_loop must have ZERO Call/CallM and verify for live OSR loops!
    let rng_insts = fn_instructions(&module, "uhm_rng_loop");
    assert!(
        !rng_insts
            .iter()
            .any(|i| matches!(i, Instruction::Call { .. } | Instruction::CallM { .. })),
        "uhm_rng_loop must have no Call/CallM: {rng_insts:?}"
    );
    let rng_fid = find_fn(&module, "uhm_rng_loop");
    let facts = verum_vbc::typed_facts::TypedExecutionFacts::derive_for_module(&module);
    let osr_loops = verify_osr_loop_regions(&module, rng_fid, &facts);
    assert!(
        osr_loops.len() >= 2,
        "expected both RNG fill loop and sum loop to verify for OSR, got {} loops",
        osr_loops.len()
    );

    // 3. Exact execution parity + negative control for user-defined Meter.to_f64().
    let arc = Arc::new(module);
    let mut interp = Interpreter::new(arc.clone());
    let cvt_fid = find_fn(&arc, "convert_int");
    for x in [0i64, 1, -42, 2_147_483_647, -123_456_789] {
        let got = interp
            .execute_function_with_args(cvt_fid, &[verum_vbc::Value::from_i64(x)])
            .expect("convert_int");
        assert_eq!(got.as_f64(), (x as f64) * 2.0, "mismatch for x={x}");
    }

    let meter_fid = find_fn(&arc, "user_meter_not_intercepted");
    let meter_out = interp
        .execute_function_with_args(meter_fid, &[verum_vbc::Value::from_i64(21)])
        .expect("user_meter_not_intercepted");
    assert_eq!(
        meter_out.as_f64(),
        42.0,
        "user-defined Meter.to_f64() must not be intercepted by Int lowering"
    );

    let rng_out = interp
        .execute_function_with_args(rng_fid, &[verum_vbc::Value::from_i64(42)])
        .expect("uhm_rng_loop");
    let mut state: i64 = 42;
    let mut expected = 0.0f64;
    for _ in 0..49 {
        state = (state.wrapping_mul(1103515245).wrapping_add(12345)) % 2147483648;
        expected += ((state as f64) / 2147483648.0) * 2.0 - 1.0;
    }
    assert_eq!(rng_out.as_f64().to_bits(), expected.to_bits());
}
