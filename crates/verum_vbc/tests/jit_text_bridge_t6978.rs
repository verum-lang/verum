//! T6978 verification suite: extending `JitRuntimeBridge` with `TaggedValue`
//! slots, `List<Text>` (`ArrayElemKind::TaggedValue`) views, `LoadK(String)`
//! (inline `SmallString` + cached heap `MODULE_LITERAL`), checked `TextExtended`
//! (`Trim`, `HasPrefix`, `HasSuffix`, `Eq`, `ByteLen`, `IntToText`), `DropTyped(Text)`
//! (inline `SmallString`/`Unit` fast-path + canonical heap release), and
//! `TryBegin`/`TryEnd` inside native OSR loops on AArch64 and x86_64
//! (SysV AMD64 & Microsoft Win64).

use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::encoding::encode_reg;
use verum_vbc::instruction::{
    BinaryIntOp, CompareOp, Instruction as I, Reg, TextSubOpcode,
};
use verum_vbc::interpreter::{InterpreterConfig, InterpreterImage};
use verum_vbc::jit::aarch64::emit_aarch64;
use verum_vbc::jit::verify::verify_osr_loop_regions;
use verum_vbc::jit::x86_64::emit_region_for_abi;
use verum_vbc::jit::{JitPolicy, X86CallingConv, host_supports_native_jit};
use verum_vbc::module::{Constant, FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule};
use verum_vbc::serialize::serialize_interpreter_cache;
use verum_vbc::typed_facts::TypedExecutionFacts;
use verum_vbc::types::{TypeId, TypeRef};
use verum_vbc::value::Value;

fn text_ternary(sub: TextSubOpcode, dst: Reg, a: Reg, b: Reg) -> I {
    let mut operands = Vec::with_capacity(6);
    encode_reg(dst, &mut operands);
    encode_reg(a, &mut operands);
    encode_reg(b, &mut operands);
    I::TextExtended {
        sub_op: sub as u8,
        operands,
    }
}

fn text_binary(sub: TextSubOpcode, dst: Reg, a: Reg) -> I {
    let mut operands = Vec::with_capacity(4);
    encode_reg(dst, &mut operands);
    encode_reg(a, &mut operands);
    I::TextExtended {
        sub_op: sub as u8,
        operands,
    }
}

fn add_str_const(m: &mut VbcModule, s: &str) -> u32 {
    let sid = m.intern_string(s);
    m.add_constant(Constant::String(sid)).0
}

fn list_text_param(m: &mut VbcModule, name: &str) -> ParamDescriptor {
    ParamDescriptor {
        name: m.intern_string(name),
        type_ref: TypeRef::Instantiated {
            base: TypeId::LIST,
            args: vec![TypeRef::Concrete(TypeId::TEXT)],
        },
        type_name: m.intern_string(""),
        is_mut: false,
        default: None,
    }
}

/// Build an OSR loop matching `outline.main`'s exact structure:
/// - `r0`: `rows: List<Text>` (input parameter)
/// - Loops `idx = 0..rows.len()`:
///   - `row = rows[idx].trim()` (allocates heap `Text` for long rows, `SmallString` for short rows)
///   - `TryBegin -> unwind_handler` (`DropTyped(row, Text); RethrowException`)
///   - Checks `row.starts_with("@@ DOC ")` (`> 6 B` heap `MODULE_LITERAL`), `fence != ""` (inline `SmallString` `Eq`),
///     `row.starts_with("```")` / `row.ends_with(".md")` (`HasPrefix`/`HasSuffix`), `row.byte_len()` (`ByteLen`)
///   - Cold rare branch (`row.starts_with("# ")`) hits a cold `deopt_to_tier0` op (`Concat` + accumulate)
///   - `DropTyped(row, Text)` + `TryEnd` + backedge!
fn build_outline_shape_module() -> (VbcModule, FunctionId) {
    let mut m = VbcModule::new("t6978_outline_shape".to_string());

    let c_empty = add_str_const(&mut m, "");
    let c_doc = add_str_const(&mut m, "@@ DOC "); // 7 bytes -> heap MODULE_LITERAL
    let c_fence = add_str_const(&mut m, "```");
    let c_h1 = add_str_const(&mut m, "# ");
    let c_md = add_str_const(&mut m, ".md");

    // Registers:
    // r0  = rows: List<Text>
    // r1  = fence: Text (TaggedValue)
    // r2  = acc: Int (checksum of doc/heading/fence/byte_len activity)
    // r3  = idx: Int
    // r4  = len / trim_mode / temp Int
    // r5  = cond / raw row / temp
    // r6  = trimmed row (moved into r7)
    // r7  = row: Text (owned inside TryBegin scope, dropped at TryEnd & unwind handler)
    // r8  = literal temp (TaggedValue)
    // r9  = bool temp
    // r10 = temp2 (TaggedValue / Int)
    // r11 = cold concat dst
    //
    // Offsets below are instruction-index deltas fixed up by `encode_instructions_with_fixup`.
    let body = vec![
        // 0..3: prologue
        I::LoadK { dst: Reg(1), const_id: c_empty }, // 0: fence = ""
        I::LoadSmallI { dst: Reg(2), value: 0 },     // 1: acc = 0
        I::LoadSmallI { dst: Reg(3), value: 0 },     // 2: idx = 0
        // 3: loop header
        I::Len { dst: Reg(4), arr: Reg(0), type_hint: 1 }, // 3
        I::CmpI { op: CompareOp::Lt, dst: Reg(5), a: Reg(3), b: Reg(4) }, // 4
        I::DropTyped { src: Reg(4), type_ref: TypeRef::Concrete(TypeId::INT) }, // 5
        I::JmpNot { cond: Reg(5), offset: 48 },      // 6 -> 54 (exit)
        // 7..10: fetch + trim + move + TryBegin
        I::GetE { dst: Reg(5), arr: Reg(0), idx: Reg(3) }, // 7
        I::LoadSmallI { dst: Reg(4), value: 0 },     // 8: mode = 0 (both)
        text_ternary(TextSubOpcode::Trim, Reg(6), Reg(5), Reg(4)), // 9
        I::Mov { dst: Reg(7), src: Reg(6) },         // 10: row = trimmed
        I::TryBegin { handler_offset: 40 },          // 11 -> 51 (unwind handler)
        // 12..15: check `row.starts_with("@@ DOC ")` (heap MODULE_LITERAL)
        I::LoadK { dst: Reg(8), const_id: c_doc },   // 12
        text_ternary(TextSubOpcode::HasPrefix, Reg(9), Reg(7), Reg(8)), // 13
        I::DropTyped { src: Reg(8), type_ref: TypeRef::Concrete(TypeId::TEXT) }, // 14
        I::JmpNot { cond: Reg(9), offset: 5 },       // 15 -> 20
        // 16..19: doc marker arm
        I::LoadI { dst: Reg(4), value: 1000 },       // 16
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(2), b: Reg(4) }, // 17
        I::LoadK { dst: Reg(1), const_id: c_empty }, // 18: fence = ""
        I::Jmp { offset: 28 },                       // 19 -> 47 (next_iter)
        // 20..24: check `fence != ""` (inline SmallString Eq fast-path)
        I::LoadK { dst: Reg(8), const_id: c_empty }, // 20
        text_ternary(TextSubOpcode::Eq, Reg(9), Reg(1), Reg(8)), // 21
        I::Not { dst: Reg(9), src: Reg(9) },         // 22
        I::DropTyped { src: Reg(8), type_ref: TypeRef::Concrete(TypeId::TEXT) }, // 23
        I::JmpNot { cond: Reg(9), offset: 6 },       // 24 -> 30
        // 25..29: inside fence: if row.starts_with(fence) { fence = "" }
        text_ternary(TextSubOpcode::HasPrefix, Reg(9), Reg(7), Reg(1)), // 25
        I::JmpNot { cond: Reg(9), offset: 21 },      // 26 -> 47
        I::LoadK { dst: Reg(8), const_id: c_empty }, // 27
        I::Mov { dst: Reg(1), src: Reg(8) },         // 28
        I::Jmp { offset: 18 },                       // 29 -> 47
        // 30..35: check `row.starts_with("```")`
        I::LoadK { dst: Reg(8), const_id: c_fence }, // 30
        text_ternary(TextSubOpcode::HasPrefix, Reg(9), Reg(7), Reg(8)), // 31
        I::DropTyped { src: Reg(8), type_ref: TypeRef::Concrete(TypeId::TEXT) }, // 32
        I::JmpNot { cond: Reg(9), offset: 3 },       // 33 -> 36
        I::LoadK { dst: Reg(1), const_id: c_fence }, // 34: fence = "```"
        I::Jmp { offset: 12 },                       // 35 -> 47
        // 36..41: check `row.starts_with("# ")` -> cold deopt branch using Concat!
        I::LoadK { dst: Reg(8), const_id: c_h1 },    // 36
        text_ternary(TextSubOpcode::HasPrefix, Reg(9), Reg(7), Reg(8)), // 37
        I::DropTyped { src: Reg(8), type_ref: TypeRef::Concrete(TypeId::TEXT) }, // 38
        I::JmpNot { cond: Reg(9), offset: 4 },       // 39 -> 43
        // 40..42: cold deopt barrier (`Concat` is unsupported in OSR -> clean deopt!)
        I::Concat { dst: Reg(11), a: Reg(7), b: Reg(7) }, // 40 (cold deopt)
        I::DropTyped { src: Reg(11), type_ref: TypeRef::Concrete(TypeId::TEXT) }, // 41
        I::LoadSmallI { dst: Reg(4), value: 100 },   // 42 -> falls into 43? No, jump!
        // 43..46: ordinary line: check `.md` suffix + add `byte_len`
        I::LoadK { dst: Reg(8), const_id: c_md },    // 43
        text_ternary(TextSubOpcode::HasSuffix, Reg(9), Reg(7), Reg(8)), // 44
        I::DropTyped { src: Reg(8), type_ref: TypeRef::Concrete(TypeId::TEXT) }, // 45
        text_binary(TextSubOpcode::ByteLen, Reg(4), Reg(7)), // 46
        // 47..50: accumulate, idx++, DropTyped(row), TryEnd, jump over handler
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(2), b: Reg(4) }, // 47
        I::LoadSmallI { dst: Reg(4), value: 1 },     // 48
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(3), a: Reg(3), b: Reg(4) }, // 49
        I::DropTyped { src: Reg(7), type_ref: TypeRef::Concrete(TypeId::TEXT) }, // 50
        I::TryEnd,                                   // 51
        I::Jmp { offset: 3 },                        // 52 -> 55 (backedge)
        // 53..54: unwind handler (unreachable in normal flow)
        I::DropTyped { src: Reg(7), type_ref: TypeRef::Concrete(TypeId::TEXT) }, // 53
        I::RethrowException,                         // 54
        // 55: backedge -> 3
        I::Jmp { offset: -52 },                      // 55 -> 3
        // 56: exit
        I::DropTyped { src: Reg(1), type_ref: TypeRef::Concrete(TypeId::TEXT) }, // 56
        I::Ret { value: Reg(2) },                    // 57
    ];
    // Fix exact relative targets cleanly using instruction-index arithmetic:
    // Notice indices 6->56 (+50), 11->53 (+42), 15->20 (+5), 19->48 (+29), 24->30 (+6),
    // 26->48 (+22), 29->48 (+19), 33->36 (+3), 35->48 (+13), 39->44 (+5), 42->47 (+5),
    // 52->55 (+3), 55->3 (-52). Let's construct with exact offsets!
    let mut fixed = body;
    // Patch index 6 (`JmpNot -> 56`): 56 - 6 = 50
    fixed[6] = I::JmpNot { cond: Reg(5), offset: 50 };
    // Patch index 11 (`TryBegin -> 53`): 53 - 11 = 42
    fixed[11] = I::TryBegin { handler_offset: 42 };
    // Patch index 19 (`Jmp -> 48` so doc arm skips ByteLen): 48 - 19 = 29
    fixed[19] = I::Jmp { offset: 29 };
    // Patch index 26 (`JmpNot -> 48`): 48 - 26 = 22
    fixed[26] = I::JmpNot { cond: Reg(9), offset: 22 };
    // Patch index 29 (`Jmp -> 48`): 48 - 29 = 19
    fixed[29] = I::Jmp { offset: 19 };
    // Patch index 35 (`Jmp -> 48`): 48 - 35 = 13
    fixed[35] = I::Jmp { offset: 13 };
    // Insert a jump after index 42 so heading arm adds 100 and skips ByteLen?
    // Even cleaner: index 42 adds 100 directly and falls through to 43..47 (adds 100 + byte_len)!
    // Wait: let's keep 42 -> 43 fallthrough so `Concat` cold deopt runs and returns to loop cleanly!
    fixed[39] = I::JmpNot { cond: Reg(9), offset: 4 }; // 39 -> 43
    fixed[42] = I::LoadSmallI { dst: Reg(4), value: 100 }; // overwritten by ByteLen at 46 unless we add to acc:
    fixed[42] = I::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(2), b: Reg(3) };

    let start = m.bytecode.len() as u32;
    let len = encode_instructions_with_fixup(&fixed, &mut m.bytecode) as u32;
    let mut desc = FunctionDescriptor::new(m.intern_string("scan_outline"));
    desc.id = FunctionId(0);
    desc.params.push(list_text_param(&mut m, "rows"));
    desc.return_type = TypeRef::Concrete(TypeId::INT);
    desc.register_count = 12;
    desc.bytecode_offset = start;
    desc.bytecode_length = len;
    m.add_function(desc);
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    (m, FunctionId(0))
}

fn alloc_text_list(interp: &mut verum_vbc::interpreter::Interpreter, lines: &[&str]) -> Value {
    let n = lines.len();
    let backing = interp
        .state
        .heap
        .alloc(TypeId::ARRAY, n * std::mem::size_of::<Value>())
        .expect("alloc backing");
    let hdr = interp
        .state
        .heap
        .alloc(TypeId::LIST, 3 * std::mem::size_of::<i64>())
        .expect("alloc list");
    // SAFETY: newly allocated backing array has `n` Value slots.
    unsafe {
        let base = backing.data_ptr() as *mut Value;
        for (i, &line) in lines.iter().enumerate() {
            let v = if let Some(small) = Value::from_small_string(line) {
                small
            } else {
                let obj = interp.state.heap.alloc_text(line.as_bytes()).expect("alloc text");
                Value::from_ptr(obj.as_ptr())
            };
            base.add(i).write(v);
        }
        let h = hdr.data_ptr() as *mut Value;
        *h.add(0) = Value::from_i64(n as i64);
        *h.add(1) = Value::from_i64(n as i64);
        *h.add(2) = Value::from_ptr(backing.as_ptr());
    }
    Value::from_ptr(hdr.as_ptr())
}

fn instantiate(bytes: &[u8], allow_jit: bool, max_instructions: u64) -> verum_vbc::interpreter::Interpreter {
    let mut image = InterpreterImage::decode_cache(bytes).expect("decode VEX1");
    image.prepare_dispatch();
    let mut cfg = InterpreterConfig::default();
    cfg.jit_policy = if allow_jit {
        JitPolicy::AllowNative
    } else {
        JitPolicy::Disabled
    };
    cfg.count_instructions = false;
    cfg.max_instructions = max_instructions;
    cfg.timeout_ms = 0;
    image.instantiate(cfg).expect("instantiate")
}

#[test]
fn outline_loop_shape_runs_natively_cross_arch_matches_tier0_and_zero_leaks() {
    let (mut m, func_id) = build_outline_shape_module();

    // 1. Cross-architecture emission check (AArch64 + x86_64 SysV + x86_64 Win64,
    //    both unmetered and metered) works on every host!
    let loops = verify_osr_loop_regions(&m, func_id, &m.typed_facts);
    assert_eq!(loops.len(), 1, "expected exactly 1 verified OSR text loop");
    let region = &loops[0].region;
    assert!(region.has_runtime_ops, "text OSR loop must mark has_runtime_ops");
    let arm = emit_aarch64(region).expect("emit AArch64");
    assert!(!arm.code.is_empty());
    for metered in [false, true] {
        let sysv = emit_region_for_abi(region, metered, X86CallingConv::SysV);
        assert!(!sysv.code.is_empty());
        let win64 = emit_region_for_abi(region, metered, X86CallingConv::Win64);
        assert!(!win64.code.is_empty());
    }

    if !host_supports_native_jit() {
        return;
    }

    let bytes = serialize_interpreter_cache(&mut m).expect("serialize VEX1");
    let sample_lines: Vec<&str> = vec![
        "@@ DOC guide.md",
        "  # Heading One  ",
        "  plain paragraph text exceeding six bytes for heap allocation  ",
        "short",
        "   ",
        "```verum",
        "# heading inside fence must be skipped",
        "```",
        "  another long body line ending with docs/spec.md  ",
        "  # Heading Two  ",
        "  final long paragraph line for trim and drop verification  ",
    ];

    // 2. Unmetered Tier-0 vs JIT exact parity.
    let mut t0 = instantiate(&bytes, false, 0);
    let list0 = alloc_text_list(&mut t0, &sample_lines);
    let expected = t0.execute_function_with_args(func_id, &[list0]).expect("tier0");

    let mut jit = instantiate(&bytes, true, 0);
    let list1 = alloc_text_list(&mut jit, &sample_lines);
    let actual = jit.execute_function_with_args(func_id, &[list1]).expect("jit");
    assert_eq!(actual, expected, "unmetered JIT result must match Tier-0");

    let cache = jit.state.baseline_jit().expect("jit cache");
    assert!(cache.arena_code_bytes() > 0, "expected compiled native OSR code");
    let bridge = cache.runtime_bridge_stats();
    assert!(bridge.runtime_calls > 0, "expected runtime bridge calls");
    assert!(bridge.native_continuations > 0, "expected native continuations");
    assert_eq!(bridge.errors, 0, "expected zero bridge errors on valid input");

    // 3. Repeated-call lifetime proof without resetting VM: zero leaked Text
    //    objects or bytes across 20 repeated executions!
    let base_objs = jit.state.heap.object_count();
    let base_bytes = jit.state.heap.allocated();
    for _ in 0..20 {
        let r = jit
            .execute_function_with_args(func_id, &[list1])
            .expect("repeated jit run");
        assert_eq!(r, expected);
    }
    assert_eq!(
        (jit.state.heap.object_count(), jit.state.heap.allocated()),
        (base_objs, base_bytes),
        "repeated native OSR text executions must retain exact (0, 0) heap delta"
    );

    // 4. Metered parity: tight instruction limit stops at exact same point as Tier-0.
    for limit in [25u64, 60, 140] {
        let mut t0_m = instantiate(&bytes, false, limit);
        let l0 = alloc_text_list(&mut t0_m, &sample_lines);
        let r0 = t0_m.execute_function_with_args(func_id, &[l0]);

        let mut jit_m = instantiate(&bytes, true, limit);
        let l1 = alloc_text_list(&mut jit_m, &sample_lines);
        let r1 = jit_m.execute_function_with_args(func_id, &[l1]);

        assert_eq!(
            r0.is_ok(),
            r1.is_ok(),
            "metered limit={limit} outcome mismatch: t0={r0:?} jit={r1:?}"
        );
        if let (Ok(v0), Ok(v1)) = (&r0, &r1) {
            assert_eq!(v0, v1);
        }
    }
}

fn alloc_bad_list(interp: &mut verum_vbc::interpreter::Interpreter) -> Value {
    let backing = interp
        .state
        .heap
        .alloc(TypeId::ARRAY, std::mem::size_of::<Value>())
        .unwrap();
    let hdr = interp
        .state
        .heap
        .alloc(TypeId::LIST, 3 * std::mem::size_of::<i64>())
        .unwrap();
    // SAFETY: one initialized Value in the backing and three in the List descriptor.
    unsafe {
        *(backing.data_ptr() as *mut Value) = Value::from_i64(42);
        let h = hdr.data_ptr() as *mut Value;
        *h.add(0) = Value::from_i64(1);
        *h.add(1) = Value::from_i64(1);
        *h.add(2) = Value::from_ptr(backing.as_ptr());
    }
    Value::from_ptr(hdr.as_ptr())
}

#[path = "interpreter/jit_text_clone_osr.rs"]
mod clone_osr;

#[test]
fn negative_controls_wrong_type_try_unwind_and_cancel_match_tier0() {
    if !host_supports_native_jit() {
        return;
    }

    // Control A: wrong-type element (`Int`) inside `List` triggers `BRIDGE_ERROR`
    // inside `TextExtended::Trim`, matching Tier-0 error parity identically.
    let (mut m, func_id) = build_outline_shape_module();
    let bytes = serialize_interpreter_cache(&mut m).expect("serialize");

    let mut t0 = instantiate(&bytes, false, 0);
    let b0 = alloc_bad_list(&mut t0);
    let err0 = t0.execute_function_with_args(func_id, &[b0]).expect_err("tier0 must reject Int");

    let mut jit = instantiate(&bytes, true, 0);
    let b1 = alloc_bad_list(&mut jit);
    let err1 = jit.execute_function_with_args(func_id, &[b1]).expect_err("jit must reject Int");
    assert_eq!(
        std::mem::discriminant(&err0),
        std::mem::discriminant(&err1),
        "error discriminant mismatch: t0={err0:?} jit={err1:?}"
    );
    let bridge = jit.state.baseline_jit().expect("cache").runtime_bridge_stats();
    assert!(bridge.errors >= 1, "expected BRIDGE_ERROR recorded in stats");

    // Control B: active `cancel_flag` bails pre-effect with exact Tier-0 parity
    // once execution crosses the interpreter's poll window (> 4096 instructions).
    let long_lines: Vec<&str> = vec!["  hello world long text for cancellation poll  "; 200];
    let cancel0 = Arc::new(AtomicBool::new(true));
    let cancel1 = Arc::new(AtomicBool::new(true));
    let mut t0_c = instantiate(&bytes, false, 0);
    t0_c.state.config.cancel_flag = Some(cancel0);
    let lc0 = alloc_text_list(&mut t0_c, &long_lines);
    let rc0 = t0_c.execute_function_with_args(func_id, &[lc0]);

    let mut jit_c = instantiate(&bytes, true, 0);
    jit_c.state.config.cancel_flag = Some(cancel1);
    let lc1 = alloc_text_list(&mut jit_c, &long_lines);
    let rc1 = jit_c.execute_function_with_args(func_id, &[lc1]);
    let err_c0 = rc0.expect_err("tier0 cancel_flag must abort execution");
    let err_c1 = rc1.expect_err("jit cancel_flag must abort execution");
    assert_eq!(
        std::mem::discriminant(&err_c0),
        std::mem::discriminant(&err_c1),
        "cancel error mismatch: t0={err_c0:?} jit={err_c1:?}"
    );
}

#[test]
fn try_begin_unwind_inside_native_osr_loop_drops_owned_text_without_leak() {
    if !host_supports_native_jit() {
        return;
    }
    // Loop trims a heap Text into `r2`, enters `TryBegin -> handler`, then on
    // `i == 0` takes a cold `Throw` branch (deopts to Tier-0 with `TryBegin`
    // handler ALREADY pushed on `state.exception_handlers`), unwinding to the
    // handler at index 17 which drops owned `r2` cleanly and returns `777`!
    let mut m = VbcModule::new("t6978_try_unwind".to_string());
    let fixed = vec![
        I::LoadSmallI { dst: Reg(1), value: 0 }, // 0: i = 0
        I::Len { dst: Reg(5), arr: Reg(0), type_hint: 1 }, // 1: header
        I::CmpI { op: CompareOp::Lt, dst: Reg(6), a: Reg(1), b: Reg(5) }, // 2
        I::JmpNot { cond: Reg(6), offset: 17 },  // 3 -> 20 (normal exit)
        I::GetE { dst: Reg(5), arr: Reg(0), idx: Reg(1) }, // 4
        I::LoadSmallI { dst: Reg(6), value: 0 }, // 5: valid mode 0
        text_ternary(TextSubOpcode::Trim, Reg(2), Reg(5), Reg(6)), // 6: heap Text in r2
        I::TryBegin { handler_offset: 10 },      // 7 -> 17 (handler)
        I::LoadSmallI { dst: Reg(6), value: 0 }, // 8
        I::CmpI { op: CompareOp::Eq, dst: Reg(6), a: Reg(1), b: Reg(6) }, // 9: i == 0?
        I::JmpNot { cond: Reg(6), offset: 2 },   // 10 -> 12 (hot normal path)
        I::Throw { error: Reg(6) },              // 11: cold deopt -> unwinds to 17!
        I::DropTyped { src: Reg(2), type_ref: TypeRef::Concrete(TypeId::TEXT) }, // 12
        I::TryEnd,                               // 13
        I::LoadSmallI { dst: Reg(6), value: 1 }, // 14
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(1), a: Reg(1), b: Reg(6) }, // 15
        I::Jmp { offset: -15 },                  // 16 -> 1 (backedge)
        // 17..19: TryBegin handler (outside loop interval!)
        I::DropTyped { src: Reg(2), type_ref: TypeRef::Concrete(TypeId::TEXT) }, // 17
        I::LoadI { dst: Reg(4), value: 777 },    // 18
        I::Ret { value: Reg(4) },                // 19
        // 20..21: normal exit
        I::LoadSmallI { dst: Reg(4), value: 0 }, // 20
        I::Ret { value: Reg(4) },                // 21
    ];
    let start = m.bytecode.len() as u32;
    let len = encode_instructions_with_fixup(&fixed, &mut m.bytecode) as u32;
    let mut desc = FunctionDescriptor::new(m.intern_string("unwind_loop"));
    desc.id = FunctionId(0);
    desc.params.push(list_text_param(&mut m, "rows"));
    desc.return_type = TypeRef::Concrete(TypeId::INT);
    desc.register_count = 7;
    desc.bytecode_offset = start;
    desc.bytecode_length = len;
    m.add_function(desc);
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let bytes = serialize_interpreter_cache(&mut m).expect("serialize");

    let mut t0 = instantiate(&bytes, false, 0);
    let l0 = alloc_text_list(&mut t0, &["  allocated long heap text for unwind cleanup  "]);
    let r0 = t0.execute_function_with_args(FunctionId(0), &[l0]).expect("tier0 caught");
    assert_eq!(r0, Value::from_i64(777));

    let mut jit = instantiate(&bytes, true, 0);
    let l1 = alloc_text_list(&mut jit, &["  allocated long heap text for unwind cleanup  "]);
    let objs_before = jit.state.heap.object_count();
    let bytes_before = jit.state.heap.allocated();
    for _ in 0..10 {
        let r1 = jit.execute_function_with_args(FunctionId(0), &[l1]).expect("jit caught");
        assert_eq!(r1, Value::from_i64(777));
    }
    assert_eq!(
        (jit.state.heap.object_count(), jit.state.heap.allocated()),
        (objs_before, bytes_before),
        "exception unwind from native OSR TryBegin must drop owned heap Text cleanly"
    );
}

#[test]
fn osr_keeps_heap_load_before_a_branch_that_bypasses_concat() {
    use verum_vbc::bytecode::decode_instruction;
    use verum_vbc::instruction::UnaryIntOp;
    use verum_vbc::jit::{RuntimeBridgeStats, verify::ScalarSlotKind};

    let mut m = VbcModule::new("branched_literal".into());
    let literal = add_str_const(&mut m, "long text");
    let doubled = add_str_const(&mut m, "long textlong text");
    // The runtime load dominates both successors. Only the fallthrough
    // needs Tier 0, which must receive the exact loaded Text at Concat.
    let body = [
        I::LoadSmallI { dst: Reg(1), value: 0 },
        I::LoadSmallI { dst: Reg(2), value: 4 },
        I::CmpI { op: CompareOp::Lt, dst: Reg(3), a: Reg(1), b: Reg(2) }, // 2
        I::JmpNot { cond: Reg(3), offset: 7 }, // 3 -> 10
        I::LoadK { dst: Reg(4), const_id: literal },
        I::JmpCmp { op: CompareOp::Ne, a: Reg(1), b: Reg(0), offset: 3 }, // 5 -> 8
        I::Concat { dst: Reg(5), a: Reg(4), b: Reg(4) }, // 6
        I::Jmp { offset: 4 }, // 7 -> 11
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(1), src: Reg(1) },
        I::Jmp { offset: -7 }, // 9 -> 2
        I::Ret { value: Reg(3) }, // false at normal exit
        I::LoadK { dst: Reg(4), const_id: doubled },
        text_ternary(TextSubOpcode::Eq, Reg(3), Reg(5), Reg(4)),
        I::DropTyped { src: Reg(5), type_ref: TypeRef::Concrete(TypeId::TEXT) },
        I::Ret { value: Reg(3) },
    ];
    let mut f = FunctionDescriptor::new(m.intern_string("branched"));
    f.id = FunctionId(0);
    f.params.push(ParamDescriptor {
        name: m.intern_string("trigger"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    f.register_count = 6;
    f.return_type = TypeRef::Concrete(TypeId::BOOL);
    f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    let id = m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);

    let mut offset = 0;
    let pcs = body.map(|_| {
        let pc = offset as u32;
        decode_instruction(&m.bytecode, &mut offset).unwrap();
        pc
    });
    let loops = verify_osr_loop_regions(&m, id, &m.typed_facts);
    assert_eq!(loops.len(), 1);
    assert_eq!(loops[0].entry_pc, pcs[2]);
    assert_eq!(loops[0].exit_pcs.as_slice(), &[pcs[10]]);
    let region = &loops[0].region;
    assert!(region.has_runtime_ops);
    let site = |i: usize| &region.instructions[region.pc_to_index[&pcs[i]]];
    assert!(matches!(site(4).instr, I::LoadK { .. }));
    assert!(site(4).const_bits.is_none() && !site(4).deopt_to_tier0);
    assert!(!site(5).deopt_to_tier0);
    assert_eq!(site(5).branch_target, Some((region.pc_to_index[&pcs[8]], pcs[8], false)));
    assert!(matches!(site(6).instr, I::Concat { .. }));
    assert!(site(6).deopt_to_tier0);
    assert_eq!(site(6).in_slot_kinds[4], ScalarSlotKind::TaggedValue);

    for emitted in [
        emit_aarch64(region).unwrap(),
        emit_region_for_abi(region, false, X86CallingConv::SysV),
        emit_region_for_abi(region, false, X86CallingConv::Win64),
    ] {
        assert!(emitted.deopt_pcs.contains(&pcs[6]));
    }

    if !host_supports_native_jit() {
        return;
    }
    let bytes = serialize_interpreter_cache(&mut m).unwrap();
    for limit in [0, 10_000] {
        for (trigger, loads, cold) in [(4, 4, false), (2, 3, true)] {
            let args = [Value::from_i64(trigger)];
            let mut tier0 = instantiate(&bytes, false, limit);
            let mut jit = instantiate(&bytes, true, limit);
            let expected = tier0.execute_function_with_args(id, &args).unwrap();
            assert_eq!(expected, Value::from_bool(cold));
            assert_eq!(jit.execute_function_with_args(id, &args).unwrap(), expected);
            if limit != 0 {
                assert_eq!(jit.state.global_instruction_count, tier0.state.global_instruction_count);
            }
            let cache = jit.state.baseline_jit().unwrap();
            // LoadK is the only bridge operation on the native path. When unmetered
            // (limit == 0) with no slow guards, iteration 0 primes Slot 1 via
            // `jit_rt_load_const` and subsequent iterations hit the inline native
            // `MODULE_LITERAL` fast-path; metered runs always call through the bridge.
            let expected_calls = if limit == 0 { 1 } else { loads };
            assert_eq!(cache.runtime_bridge_stats(), RuntimeBridgeStats {
                runtime_calls: expected_calls,
                native_continuations: expected_calls,
                ..Default::default()
            });
            let exits = cache.live_frame_exits();
            assert_eq!((exits.returned, exits.deoptimized), if cold { (0, 1) } else { (1, 0) });
            #[cfg(feature = "dispatch_samples")]
            {
                let mut rows = cache.osr_samples().rows();
                let row = rows.next().unwrap();
                assert_eq!((row.function_id, row.entry_pc), (id, pcs[2]));
                assert_eq!(row.exit_pc, if cold { pcs[6] } else { pcs[10] });
                assert_eq!(rows.next(), None);
            }
        }
    }
}

#[test]
fn unpopulated_text_cache_rejects_positive_zero_float_in_byte_len_and_eq() {
    if !host_supports_native_jit() {
        return;
    }
    // Negative control: `Value::from_f64(0.0).to_bits() == 0`, which equals
    // `CachedTextSlice::default().bits`. When no Text has been cached yet,
    // `ByteLen`, `Eq`, `HasPrefix`, and `HasSuffix` MUST reject `+0.0f64` with
    // `InvalidOperand` (`BRIDGE_ERROR`) rather than treating it as empty `Text`.
    let zero_f64 = Value::from_f64(0.0);
    assert_eq!(zero_f64.to_bits(), 0);

    for (label, sub_op) in [
        ("ByteLen", TextSubOpcode::ByteLen),
        ("Eq", TextSubOpcode::Eq),
        ("HasPrefix", TextSubOpcode::HasPrefix),
        ("HasSuffix", TextSubOpcode::HasSuffix),
    ] {
        let mut m = VbcModule::new(format!("t6978_zero_f64_{label}"));
        let c_empty = add_str_const(&mut m, "");
        let op_instr = match sub_op {
            TextSubOpcode::ByteLen => text_binary(TextSubOpcode::ByteLen, Reg(5), Reg(4)),
            other => text_ternary(other, Reg(5), Reg(4), Reg(3)),
        };
        let body = vec![
            I::LoadSmallI { dst: Reg(1), value: 0 },            // 0: idx = 0
            I::LoadK { dst: Reg(3), const_id: c_empty },        // 1: rhs = ""
            I::Len { dst: Reg(2), arr: Reg(0), type_hint: 1 },  // 2: header
            I::CmpI { op: CompareOp::Lt, dst: Reg(6), a: Reg(1), b: Reg(2) }, // 3
            I::JmpNot { cond: Reg(6), offset: 6 },              // 4 -> 10
            I::GetE { dst: Reg(4), arr: Reg(0), idx: Reg(1) },  // 5: loads +0.0f64
            op_instr,                                           // 6: MUST fail!
            I::LoadSmallI { dst: Reg(6), value: 1 },            // 7
            I::BinaryI { op: BinaryIntOp::Add, dst: Reg(1), a: Reg(1), b: Reg(6) }, // 8
            I::Jmp { offset: -7 },                              // 9 -> 2
            I::Ret { value: Reg(1) },                           // 10
        ];
        let mut desc = FunctionDescriptor::new(m.intern_string("reject_zero_f64"));
        desc.id = FunctionId(0);
        desc.params.push(list_text_param(&mut m, "rows"));
        desc.return_type = TypeRef::Concrete(TypeId::INT);
        desc.register_count = 7;
        desc.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        m.add_function(desc);
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
        let bytes = serialize_interpreter_cache(&mut m).expect("serialize");

        // Build a List<Text> whose single element is poisoned with `+0.0f64` (bits == 0).
        let make_poisoned_list = |interp: &mut verum_vbc::interpreter::Interpreter| {
            let backing = interp
                .state
                .heap
                .alloc(TypeId::ARRAY, std::mem::size_of::<Value>())
                .expect("alloc backing");
            let hdr = interp
                .state
                .heap
                .alloc(TypeId::LIST, 3 * std::mem::size_of::<i64>())
                .expect("alloc list");
            unsafe {
                *(backing.data_ptr() as *mut Value) = zero_f64;
                let h = hdr.data_ptr() as *mut Value;
                *h.add(0) = Value::from_i64(1);
                *h.add(1) = Value::from_i64(1);
                *h.add(2) = Value::from_ptr(backing.as_ptr());
            }
            Value::from_ptr(hdr.as_ptr())
        };

        let mut t0 = instantiate(&bytes, false, 0);
        let l0 = make_poisoned_list(&mut t0);
        assert!(
            t0.execute_function_with_args(FunctionId(0), &[l0]).is_err(),
            "Tier-0 must reject +0.0f64 in {label}"
        );

        let mut jit = instantiate(&bytes, true, 0);
        let l1 = make_poisoned_list(&mut jit);
        assert!(
            jit.execute_function_with_args(FunctionId(0), &[l1]).is_err(),
            "native JIT must reject +0.0f64 in {label} even with unpopulated cache"
        );
        let stats = jit.state.baseline_jit().expect("jit").runtime_bridge_stats();
        assert_eq!(stats.errors, 1, "{label} must record exactly 1 BRIDGE_ERROR");
    }
}

/// Render each turn and either drop the owner in native code or consume it
/// via a Tier-0 Concat. The branch keeps the render off the mandatory exit.
fn decimal_loop(expected: &str) -> (VbcModule, FunctionId, [u32; 18]) {
    use verum_vbc::bytecode::decode_instruction;
    use verum_vbc::instruction::UnaryIntOp;

    let mut m = VbcModule::new("decimal".into());
    let doubled = add_str_const(&mut m, &format!("{expected}{expected}"));
    let drop_text = |src| I::DropTyped { src, type_ref: TypeRef::Concrete(TypeId::TEXT) };
    let body = [
        I::LoadSmallI { dst: Reg(2), value: 0 },
        I::LoadSmallI { dst: Reg(3), value: 2 },
        I::CmpI { op: CompareOp::Lt, dst: Reg(4), a: Reg(2), b: Reg(3) },
        I::JmpNot { cond: Reg(4), offset: 8 }, // 3 -> 11
        text_binary(TextSubOpcode::IntToText, Reg(5), Reg(0)),
        I::JmpCmp { op: CompareOp::Ne, a: Reg(2), b: Reg(1), offset: 3 }, // 5 -> 8
        I::Concat { dst: Reg(6), a: Reg(5), b: Reg(5) },
        I::Jmp { offset: 5 }, // 7 -> 12
        drop_text(Reg(5)),
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
        I::Jmp { offset: -8 }, // 10 -> 2
        I::Ret { value: Reg(4) },
        drop_text(Reg(5)),
        I::LoadK { dst: Reg(7), const_id: doubled },
        text_ternary(TextSubOpcode::Eq, Reg(4), Reg(6), Reg(7)),
        drop_text(Reg(6)),
        drop_text(Reg(7)),
        I::Ret { value: Reg(4) },
    ];
    let mut f = FunctionDescriptor::new(m.intern_string("render"));
    f.id = FunctionId(0);
    for name in ["input", "cold_at"] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
    }
    f.register_count = 8;
    f.return_type = TypeRef::Concrete(TypeId::BOOL);
    f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    let id = m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let mut offset = 0;
    let pcs = body.map(|_| {
        let pc = offset as u32;
        decode_instruction(&m.bytecode, &mut offset).unwrap();
        pc
    });
    (m, id, pcs)
}

#[test]
fn decimal_word_reaches_both_resume_and_native_drop_without_reboxing() {
    use verum_vbc::jit::verify::ScalarSlotKind;
    use verum_vbc::value::ValueTableUsage;

    // A valid integer can have the same *unboxed* bits as a register reference.
    let patterned = Value::cbgr_regref(1, 2, false).to_bits() as i64;
    for word in [-99_999, -100_000, i64::MIN, patterned] {
        let (mut m, id, pcs) = decimal_loop(&format!("{word}"));
        let loops = verify_osr_loop_regions(&m, id, &m.typed_facts);
        assert_eq!(loops.len(), 1);
        let region = &loops[0].region;
        let at = |i: usize| &region.instructions[region.pc_to_index[&pcs[i]]];
        assert!(region.has_runtime_ops && !at(4).deopt_to_tier0);
        assert_eq!(at(4).in_slot_kinds[0], ScalarSlotKind::Int);
        assert!(at(6).deopt_to_tier0 && !at(8).deopt_to_tier0);
        for pc in [5, 6, 8] {
            assert_eq!(at(pc).in_slot_kinds[5], ScalarSlotKind::TaggedValue);
        }
        assert!(emit_aarch64(region).unwrap().deopt_pcs.contains(&pcs[6]));
        for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
            for metered in [false, true] {
                assert!(emit_region_for_abi(region, metered, abi).deopt_pcs.contains(&pcs[6]));
            }
        }
        if !host_supports_native_jit() {
            continue;
        }

        let bytes = serialize_interpreter_cache(&mut m).unwrap();
        for limit in [0, 10_000] {
            let mut tier0 = instantiate(&bytes, false, limit);
            let mut jit = instantiate(&bytes, true, limit);
            let input = Value::from_i64(word);
            let entries = || ValueTableUsage::current_thread().boxed_i64.entries;
            let before = entries();
            let mut retained = None;
            let mut clean = 0;
            let mut deopt = 0;
            for trigger in [0, 2, 1, 0] {
                let args = [input, Value::from_i64(trigger)];
                let expected = tier0.execute_function_with_args(id, &args).unwrap();
                assert_eq!(expected, Value::from_bool(trigger < 2));
                let prior = jit.state.baseline_jit()
                    .map(|cache| cache.runtime_bridge_stats())
                    .unwrap_or_default();
                assert_eq!(jit.execute_function_with_args(id, &args).unwrap(), expected);
                let cache = jit.state.baseline_jit().unwrap();
                let after = cache.runtime_bridge_stats();
                // The first cold arm executes exactly one native conversion
                // before Tier 0 receives and consumes the owner.
                if trigger == 0 {
                    assert_eq!(after.runtime_calls, prior.runtime_calls + 1);
                }
                if trigger < 2 {
                    deopt += 1;
                } else {
                    clean += 1;
                }
                let exits = cache.live_frame_exits();
                assert_eq!((exits.returned, exits.deoptimized), (clean, deopt));
                assert!(after.native_continuations > prior.native_continuations);
                assert_eq!((after.reentries, after.errors), (0, 0));
                assert_eq!(entries(), before);
                if limit != 0 {
                    assert_eq!(jit.state.global_instruction_count, tier0.state.global_instruction_count);
                }
                let held = (jit.state.heap.object_count(), jit.state.heap.allocated());
                // The first cold arm also initializes the module literal.
                assert_eq!(*retained.get_or_insert(held), held);
            }
        }
    }
}

#[test]
fn decimal_budget_and_full_width_fallback_preserve_the_guest_value() {
    use verum_vbc::interpreter::InterpreterError;

    let (mut m, id, pcs) = decimal_loop(&format!("{}", i128::MIN));
    let bytes = serialize_interpreter_cache(&mut m).unwrap();
    for native in [false, true] {
        if native && !host_supports_native_jit() {
            continue;
        }
        // A boxed i128 must reach the ordinary width-aware handler intact.
        let mut vm = instantiate(&bytes, native, 0);
        let args = [Value::from_i128(i128::MIN), Value::from_i64(0)];
        assert_eq!(vm.execute_function_with_args(id, &args).unwrap(), Value::from_bool(true));
        if native {
            assert_eq!(vm.state.baseline_jit().unwrap().runtime_bridge_stats().runtime_calls, 0);
        }
        for limit in [4, 5] {
            let mut stopped = instantiate(&bytes, native, limit);
            let before = stopped.state.heap.object_count();
            let args = [Value::from_i64(-100_000), Value::from_i64(0)];
            let err = stopped.execute_function_with_args(id, &args).unwrap_err();
            assert!(matches!(err, InterpreterError::InstructionLimitExceeded { count, limit: cap }
                if cap == limit && count == limit + 1));
            let state = &stopped.state;
            assert_eq!(state.call_stack.current().unwrap().pc, pcs[limit as usize]);
            assert_eq!(state.heap.object_count(), before + usize::from(limit == 5));
            assert_eq!(state.get_reg(Reg(0)), args[0]);
            if limit == 5 {
                let owner = state.get_reg(Reg(5));
                assert!(owner.is_regular_ptr() && state.heap.contains(owner.as_ptr()));
            }
        }
    }
}

fn concat_graph(expected: &str, suffix: TypeId, method: bool) -> (VbcModule, FunctionId, [u32; 22]) {
    use verum_vbc::bytecode::decode_instruction;
    use verum_vbc::instruction::{RegRange, UnaryIntOp};

    let mut m = VbcModule::new("direct_text".into());
    let separator = add_str_const(&mut m, ":");
    let output = add_str_const(&mut m, expected);
    let drop_text = |src| I::DropTyped { src, type_ref: TypeRef::Concrete(TypeId::TEXT) };
    let mut body = [
        I::LoadSmallI { dst: Reg(2), value: 0 },
        I::LoadSmallI { dst: Reg(3), value: 2 },
        I::CmpI { op: CompareOp::Lt, dst: Reg(4), a: Reg(2), b: Reg(3) },
        I::JmpNot { cond: Reg(4), offset: 16 }, // 3 -> 19
        I::Nop,
        text_binary(TextSubOpcode::IntToText, Reg(5), Reg(0)),
        I::LoadK { dst: Reg(6), const_id: separator },
        I::Concat { dst: Reg(7), a: Reg(5), b: Reg(6) },
        drop_text(Reg(5)),
        drop_text(Reg(6)),
        I::Concat { dst: Reg(6), a: Reg(7), b: Reg(1) },
        drop_text(Reg(7)),
        I::LoadK { dst: Reg(7), const_id: output },
        text_ternary(TextSubOpcode::Eq, Reg(4), Reg(6), Reg(7)),
        drop_text(Reg(7)),
        drop_text(Reg(6)),
        I::JmpNot { cond: Reg(4), offset: 5 }, // 16 -> 21
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
        I::Jmp { offset: -16 }, // 18 -> 2
        I::LoadTrue { dst: Reg(4) },
        I::Ret { value: Reg(4) },
        I::Ret { value: Reg(4) },
    ];
    if method {
        // Static admission only. One path can still reach the backedge
        // without crossing a method call and its implicit receiver loan.
        body[4] = I::JmpCmp { op: CompareOp::Ne, a: Reg(2), b: Reg(0), offset: 13 };
        body[12] = I::Mov { dst: Reg(8), src: Reg(6) };
        body[13] = I::RefLocal { dst: Reg(7), src: Reg(1) };
        body[14] = I::SetCallWitness { type_args: vec![TypeRef::Concrete(TypeId::TEXT)] };
        body[15] = I::CallM {
            dst: Reg(6), receiver: Reg(7), method_id: 0,
            args: RegRange { start: Reg(8), count: 1 },
        };
    }
    // Bare join/2 is dispatched by the runtime. This test needs a
    // normal function whose bytecode can actually be selected.
    let mut f = FunctionDescriptor::new(m.intern_string("render_pair"));
    f.id = FunctionId(0);
    for (name, ty) in [("value", TypeId::INT), ("suffix", suffix)] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(ty),
            ..Default::default()
        });
    }
    f.register_count = 9;
    f.return_type = TypeRef::Concrete(TypeId::BOOL);
    f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    let id = m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let mut offset = 0;
    let pcs = body.map(|_| {
        let pc = offset as u32;
        decode_instruction(&m.bytecode, &mut offset).unwrap();
        pc
    });
    (m, id, pcs)
}

#[test]
fn concat_keeps_method_loan_and_display_outside_the_native_prefix() {
    let (m, id, pcs) = concat_graph("", TypeId::TEXT, true);
    let loops = verify_osr_loop_regions(&m, id, &m.typed_facts);
    assert_eq!(loops.len(), 1);
    let region = &loops[0].region;
    let at = |i: usize| &region.instructions[region.pc_to_index[&pcs[i]]];
    assert!(!at(4).deopt_to_tier0 && !at(17).deopt_to_tier0);
    assert!(at(5).deopt_to_tier0);
    assert!(!region.has_runtime_ops);
    for pc in [7, 10, 13, 14, 15] {
        assert!(at(pc).deopt_to_tier0);
    }
}

#[test]
fn concat_direct_or_display_fallback_preserves_owners_and_charges() {
    use verum_vbc::jit::verify::ScalarSlotKind;
    for (word, suffix, ty, text, indirect) in [
        (8, Value::from_small_string("x").unwrap(), TypeId::TEXT, "8:x", false),
        (-100_000, Value::from_small_string("Å").unwrap(), TypeId::TEXT, "-100000:Å", false),
        (-100_000, Value::from_i64(42), TypeId::INT, "-100000:42", true),
    ] {
        let (mut m, id, pcs) = concat_graph(text, ty, false);
        let loops = verify_osr_loop_regions(&m, id, &m.typed_facts);
        assert_eq!(loops.len(), 1);
        let region = &loops[0].region;
        assert!(region.has_runtime_ops);
        for pc in [7, 10] {
            let item = &region.instructions[region.pc_to_index[&pcs[pc]]];
            let I::Concat { a, b, .. } = &item.instr else { panic!("missing Concat") };
            assert!(!item.deopt_to_tier0);
            assert_eq!(item.in_slot_kinds[usize::from(a.0)], ScalarSlotKind::TaggedValue);
            assert_eq!(item.in_slot_kinds[usize::from(b.0)], ScalarSlotKind::TaggedValue);
        }
        for emitted in [
            emit_aarch64(region).unwrap(),
            emit_region_for_abi(region, false, X86CallingConv::SysV),
            emit_region_for_abi(region, true, X86CallingConv::Win64),
        ] {
            for pc in [7, 10] {
                assert!(emitted.deopt_pcs.contains(&pcs[pc]));
            }
        }
        if !host_supports_native_jit() {
            continue;
        }
        let bytes = serialize_interpreter_cache(&mut m).unwrap();
        for limit in [0, 10_000] {
            let mut tier0 = instantiate(&bytes, false, limit);
            let mut jit = instantiate(&bytes, true, limit);
            let args = [Value::from_i64(word), suffix];
            let mut retained = None;
            for round in 1..=3u64 {
                let expected = tier0.execute_function_with_args(id, &args).unwrap();
                assert_eq!(expected, Value::from_bool(true));
                assert_eq!(jit.execute_function_with_args(id, &args).unwrap(), expected);
                let cache = jit.state.baseline_jit().unwrap();
                let exits = cache.live_frame_exits();
                let stats = cache.runtime_bridge_stats();
                let fallbacks = if indirect { 2 * round } else { 0 };
                assert_eq!((exits.returned, exits.deoptimized), (round, fallbacks));
                assert_eq!((stats.reentries, stats.errors), (fallbacks, 0));
                assert!(stats.native_continuations >= round * if indirect { 4 } else { 6 });
                if limit != 0 {
                    assert_eq!(jit.state.global_instruction_count, tier0.state.global_instruction_count);
                }
                let heap = |vm: &verum_vbc::interpreter::Interpreter| {
                    let h = &vm.state.heap;
                    (h.object_count(), h.allocated(), h.stats().total_allocs, h.stats().total_frees)
                };
                let held = heap(&jit);
                assert_eq!(held, heap(&tier0));
                assert_eq!(*retained.get_or_insert((held.0, held.1)), (held.0, held.1));
            }
        }
    }
}
