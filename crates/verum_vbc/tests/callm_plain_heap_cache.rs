//! Verification and negative controls for the direct-mapped plain heap-receiver
//! `CallM` site cache (`BoundCache::plain_heap_call`) (T6610).
//!
//! Covers:
//! - Monomorphic record (`Counter`) & generic sum (`Choice<T>`) instance methods
//!   executing genuine `Instruction::CallM` with direct pointers, CBGR `&mut self`
//!   register references, and `SetCallWitness` sidecars.
//! - Polymorphic receiver switching at the EXACT SAME `CallM` PC (alternating
//!   `Alpha` and `Beta` heap objects -> cache misses cleanly on receiver TypeId
//!   mismatch and dispatches each type's own method).
//! - `method_profile` observability negative control: enabling profiling
//!   bypasses the site cache and records all 50 `CallM` dispatches.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::FastParser;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, VbcModule,
    bytecode::encode_instruction,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    instruction::{CompareOp, Reg, RegRange},
    interpreter::Interpreter,
    module::ParamDescriptor,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

fn compile_raw(source: &str, name: &str) -> VbcModule {
    let ast = FastParser::new()
        .parse_module_str(source, verum_ast::FileId::new(1))
        .expect("parse Verum source");
    VbcCodegen::with_config(CodegenConfig::new(name).with_validation())
        .compile_module(&ast)
        .expect("compile VBC")
}

fn find_fn(module: &VbcModule, prefix: &str, name: &str) -> FunctionId {
    module
        .find_function_by_name(&format!("{prefix}.{name}"))
        .or_else(|| module.find_function_by_name(name))
        .unwrap_or_else(|| panic!("missing fn {name}"))
}

fn add_driver(
    module: &mut VbcModule,
    name: &str,
    reg_count: u16,
    int_params: &[&str],
    code: &[u8],
) -> FunctionId {
    let driver_name = module.intern_string(name);
    let driver_id = FunctionId(module.functions.len() as u32);
    let offset = module.bytecode.len() as u32;
    module.bytecode.extend_from_slice(code);
    let mut desc = FunctionDescriptor::new(driver_name);
    desc.id = driver_id;
    desc.bytecode_offset = offset;
    desc.bytecode_length = code.len() as u32;
    desc.register_count = reg_count;
    desc.has_source_body = true;
    desc.owned_value_parameters = true;
    let int_sym = module.intern_string("Int");
    for &pname in int_params {
        let p = module.intern_string(pname);
        desc.params.push(ParamDescriptor {
            name: p,
            type_ref: TypeRef::Concrete(TypeId::INT),
            type_name: int_sym,
            is_mut: false,
            default: None,
        });
    }
    module.add_function(desc);
    driver_id
}

#[test]
fn monomorphic_record_and_generic_sum_callm_hit_site_cache_with_exact_results() {
    let source = r#"
type Counter is { count: Int };

implement Counter {
    fn bump(&mut self, delta: Int) -> Int {
        self.count = self.count + delta;
        self.count
    }
}

type Choice<T> is Empty | Full(T);

implement<T> Choice<T> {
    fn unwrap_or(self, fallback: T) -> T {
        match self {
            Choice.Full(v) => v,
            Choice.Empty => fallback,
        }
    }
}

fn make_counter() -> Counter { Counter { count: 0 } }
fn make_choice(flag: Int, v: Int) -> Choice<Int> {
    if flag == 0 { Choice.Full(v) } else { Choice.Empty }
}
"#;
    let mut module = compile_raw(source, "mono_callm");
    let make_c = find_fn(&module, "mono_callm", "make_counter");
    let make_opt = find_fn(&module, "mono_callm", "make_choice");
    let bump_sym = module.intern_string("Counter.bump");
    let unwrap_sym = module.intern_string("Choice.unwrap_or");

    // Loop `n` times calling genuine `CallM("Counter.bump")` (direct ptr + `&mut self`),
    // genuine `CallM("Counter.bump")` through a CBGR `&mut` reg ref, and
    // `SetCallWitness([Int]) + CallM("Choice.unwrap_or")` on both Full and Empty variants!
    // r0 = n, r1 = counter, r2 = &mut counter, r3 = i, r4 = acc,
    // r5 = delta (3), r6 = cur, r7 = flag (i & 1), r8 = opt, r9 = fallback (5), r10 = val, r11 = cond
    let emit = |loop_back_off: i32, exit_off: i32| -> (Vec<u8>, usize, usize, usize, usize) {
        let mut bc = Vec::new();
        encode_instruction(
            &Instruction::Call {
                dst: Reg(1),
                func_id: make_c.0,
                args: RegRange::new(Reg(0), 0),
            },
            &mut bc,
        );
        encode_instruction(&Instruction::RefMut { dst: Reg(2), src: Reg(1) }, &mut bc);
        encode_instruction(&Instruction::LoadI { dst: Reg(3), value: 0 }, &mut bc);
        encode_instruction(&Instruction::LoadI { dst: Reg(4), value: 0 }, &mut bc);
        encode_instruction(&Instruction::LoadI { dst: Reg(5), value: 3 }, &mut bc);
        encode_instruction(&Instruction::LoadI { dst: Reg(9), value: 5 }, &mut bc);
        let hdr_pc = bc.len();
        encode_instruction(
            &Instruction::CmpI {
                op: CompareOp::Lt,
                dst: Reg(11),
                a: Reg(3),
                b: Reg(0),
            },
            &mut bc,
        );
        encode_instruction(
            &Instruction::JmpNot {
                cond: Reg(11),
                offset: exit_off,
            },
            &mut bc,
        );
        let after_jmp_not = bc.len();
        // Direct-pointer CallM("Counter.bump", 3)
        encode_instruction(
            &Instruction::CallM {
                dst: Reg(6),
                receiver: Reg(1),
                method_id: bump_sym.0,
                args: RegRange::new(Reg(5), 1),
            },
            &mut bc,
        );
        // CBGR-ref CallM("Counter.bump", 3)
        encode_instruction(
            &Instruction::CallM {
                dst: Reg(6),
                receiver: Reg(2),
                method_id: bump_sym.0,
                args: RegRange::new(Reg(5), 1),
            },
            &mut bc,
        );
        // flag = i & 1; opt = make_choice(flag, cur)
        encode_instruction(&Instruction::LoadI { dst: Reg(10), value: 1 }, &mut bc);
        encode_instruction(
            &Instruction::Bitwise {
                op: verum_vbc::instruction::BitwiseOp::And,
                dst: Reg(7),
                a: Reg(3),
                b: Reg(10),
            },
            &mut bc,
        );
        // args for make_choice(flag=r7, v=r6) -> place into r12, r13
        encode_instruction(&Instruction::Mov { dst: Reg(12), src: Reg(7) }, &mut bc);
        encode_instruction(&Instruction::Mov { dst: Reg(13), src: Reg(6) }, &mut bc);
        encode_instruction(
            &Instruction::Call {
                dst: Reg(8),
                func_id: make_opt.0,
                args: RegRange::new(Reg(12), 2),
            },
            &mut bc,
        );
        // Witnessed generic variant CallM("Choice.unwrap_or", 5)
        encode_instruction(
            &Instruction::SetCallWitness {
                type_args: vec![TypeRef::Concrete(TypeId::INT)],
            },
            &mut bc,
        );
        encode_instruction(
            &Instruction::CallM {
                dst: Reg(10),
                receiver: Reg(8),
                method_id: unwrap_sym.0,
                args: RegRange::new(Reg(9), 1),
            },
            &mut bc,
        );
        encode_instruction(
            &Instruction::BinaryI {
                op: verum_vbc::instruction::BinaryIntOp::Add,
                dst: Reg(4),
                a: Reg(4),
                b: Reg(10),
            },
            &mut bc,
        );
        encode_instruction(
            &Instruction::UnaryI {
                op: verum_vbc::instruction::UnaryIntOp::Inc,
                dst: Reg(3),
                src: Reg(3),
            },
            &mut bc,
        );
        encode_instruction(
            &Instruction::Jmp {
                offset: loop_back_off,
            },
            &mut bc,
        );
        let after_back_jmp = bc.len();
        encode_instruction(&Instruction::Ret { value: Reg(4) }, &mut bc);
        (bc, hdr_pc, after_jmp_not, after_back_jmp, after_back_jmp)
    };

    let (_, hdr, after_jn, after_bj, exit_pc) = emit(0, 0);
    let back_off = (hdr as isize - after_bj as isize) as i32;
    let exit_off = (exit_pc as isize - after_jn as isize) as i32;
    // Re-converge offsets (varint length can change by 1 byte once negative offset is non-zero).
    let (_, hdr2, after_jn2, after_bj2, exit_pc2) = emit(back_off, exit_off);
    let back_off2 = (hdr2 as isize - after_bj2 as isize) as i32;
    let exit_off2 = (exit_pc2 as isize - after_jn2 as isize) as i32;
    let (code, _, _, _, _) = emit(back_off2, exit_off2);

    let driver_id = add_driver(&mut module, "mono_driver", 14, &["n"], &code);
    let wire = serialize_module(&module).expect("serialize");
    let loaded = Arc::new(deserialize_module_validated(&wire).expect("validate"));
    let mut vm = Interpreter::new(loaded);

    let out = vm
        .execute_function_with_args(driver_id, &[verum_vbc::Value::from_i64(200)])
        .expect("mono_driver");
    let mut val = 0i64;
    let mut acc = 0i64;
    for i in 0..200i64 {
        val += 6; // two bumps of +3 (direct + CBGR &mut ref)
        acc += if (i & 1) == 0 { val } else { 5 };
    }
    assert_eq!(out.as_i64(), acc);

    // Repeat on the same warm VM.
    let out2 = vm
        .execute_function_with_args(driver_id, &[verum_vbc::Value::from_i64(200)])
        .expect("mono_driver repeat");
    assert_eq!(out2.as_i64(), acc);
}

#[test]
fn polymorphic_same_pc_callm_switches_cleanly_between_distinct_receiver_types() {
    let source = r#"
type Alpha is { x: Int };
type Beta is { y: Int };

implement Alpha {
    fn score(&self) -> Int { self.x * 10 }
}

implement Beta {
    fn score(&self) -> Int { self.y * 100 + 7 }
}

fn make_alpha(x: Int) -> Alpha { Alpha { x: x } }
fn make_beta(y: Int) -> Beta { Beta { y: y } }
"#;
    let mut compiled = compile_raw(source, "poly_callm_test");
    let make_a = find_fn(&compiled, "poly_callm_test", "make_alpha");
    let make_b = find_fn(&compiled, "poly_callm_test", "make_beta");
    let score_sym = compiled.intern_string("score");

    let emit = |off_else: i32, off_join: i32| -> (Vec<u8>, usize, usize, usize) {
        let mut bc = Vec::new();
        encode_instruction(&Instruction::LoadI { dst: Reg(4), value: 0 }, &mut bc);
        encode_instruction(
            &Instruction::CmpI {
                op: CompareOp::Eq,
                dst: Reg(5),
                a: Reg(0),
                b: Reg(4),
            },
            &mut bc,
        );
        encode_instruction(
            &Instruction::JmpNot {
                cond: Reg(5),
                offset: off_else,
            },
            &mut bc,
        );
        let after_jn = bc.len();
        encode_instruction(&Instruction::LoadI { dst: Reg(1), value: 3 }, &mut bc);
        encode_instruction(
            &Instruction::Call {
                dst: Reg(2),
                func_id: make_a.0,
                args: RegRange::new(Reg(1), 1),
            },
            &mut bc,
        );
        encode_instruction(&Instruction::Jmp { offset: off_join }, &mut bc);
        let else_pc = bc.len();
        encode_instruction(&Instruction::LoadI { dst: Reg(1), value: 4 }, &mut bc);
        encode_instruction(
            &Instruction::Call {
                dst: Reg(2),
                func_id: make_b.0,
                args: RegRange::new(Reg(1), 1),
            },
            &mut bc,
        );
        let join_pc = bc.len();
        encode_instruction(
            &Instruction::CallM {
                dst: Reg(3),
                receiver: Reg(2),
                method_id: score_sym.0,
                args: RegRange::new(Reg(0), 0),
            },
            &mut bc,
        );
        encode_instruction(&Instruction::Ret { value: Reg(3) }, &mut bc);
        (bc, after_jn, else_pc, join_pc)
    };
    let (_, a1, e1, j1) = emit(0, 0);
    let (code, _, _, _) = emit((e1 - a1) as i32, (j1 - e1) as i32);

    let driver_id = add_driver(&mut compiled, "poly_driver", 6, &["flag"], &code);
    let wire = serialize_module(&compiled).expect("serialize poly");
    let loaded = Arc::new(deserialize_module_validated(&wire).expect("validate poly"));
    let mut vm = Interpreter::new(loaded);

    // Alternate Alpha (30) and Beta (407) across the exact same CallM PC 20 times!
    for round in 0..20i64 {
        let flag = round & 1;
        let expected = if flag == 0 { 30 } else { 407 };
        let got = vm
            .execute_function_with_args(driver_id, &[verum_vbc::Value::from_i64(flag)])
            .expect("poly_driver");
        assert_eq!(
            got.as_i64(),
            expected,
            "polymorphic CallM mismatch at round={round} (flag={flag})"
        );
    }
}

#[test]
fn method_profile_bypass_preserves_full_callm_accounting() {
    let source = r#"
type Boxed is { n: Int };

implement Boxed {
    fn inc(&mut self) -> Int {
        self.n = self.n + 1;
        self.n
    }
}

fn make_boxed() -> Boxed { Boxed { n: 0 } }
"#;
    let mut module = compile_raw(source, "prof_callm");
    let make_b = find_fn(&module, "prof_callm", "make_boxed");
    let inc_sym = module.intern_string("Boxed.inc");

    // Loop 50 times calling genuine CallM("Boxed.inc") on r1.
    let emit = |back_off: i32, exit_off: i32| -> (Vec<u8>, usize, usize, usize) {
        let mut bc = Vec::new();
        encode_instruction(
            &Instruction::Call {
                dst: Reg(1),
                func_id: make_b.0,
                args: RegRange::new(Reg(0), 0),
            },
            &mut bc,
        );
        encode_instruction(&Instruction::LoadI { dst: Reg(2), value: 0 }, &mut bc);
        encode_instruction(&Instruction::LoadI { dst: Reg(3), value: 50 }, &mut bc);
        encode_instruction(&Instruction::LoadI { dst: Reg(4), value: 0 }, &mut bc);
        let hdr = bc.len();
        encode_instruction(
            &Instruction::CmpI {
                op: CompareOp::Lt,
                dst: Reg(5),
                a: Reg(2),
                b: Reg(3),
            },
            &mut bc,
        );
        encode_instruction(
            &Instruction::JmpNot {
                cond: Reg(5),
                offset: exit_off,
            },
            &mut bc,
        );
        let after_jn = bc.len();
        encode_instruction(
            &Instruction::CallM {
                dst: Reg(6),
                receiver: Reg(1),
                method_id: inc_sym.0,
                args: RegRange::new(Reg(0), 0),
            },
            &mut bc,
        );
        encode_instruction(
            &Instruction::BinaryI {
                op: verum_vbc::instruction::BinaryIntOp::Add,
                dst: Reg(4),
                a: Reg(4),
                b: Reg(6),
            },
            &mut bc,
        );
        encode_instruction(
            &Instruction::UnaryI {
                op: verum_vbc::instruction::UnaryIntOp::Inc,
                dst: Reg(2),
                src: Reg(2),
            },
            &mut bc,
        );
        encode_instruction(&Instruction::Jmp { offset: back_off }, &mut bc);
        let after_bj = bc.len();
        encode_instruction(&Instruction::Ret { value: Reg(4) }, &mut bc);
        (bc, hdr, after_jn, after_bj)
    };
    let (_, h1, jn1, bj1) = emit(0, 0);
    let (_, h2, jn2, bj2) = emit((h1 as isize - bj1 as isize) as i32, (bj1 - jn1) as i32);
    let (code, _, _, _) = emit((h2 as isize - bj2 as isize) as i32, (bj2 - jn2) as i32);

    let driver_id = add_driver(&mut module, "profile_driver", 7, &[], &code);
    let wire = serialize_module(&module).expect("serialize");
    let loaded = Arc::new(deserialize_module_validated(&wire).expect("validate"));
    let mut vm = Interpreter::new(loaded);
    vm.state
        .enable_method_dispatch_profile(64)
        .expect("enable method dispatch profile");
    let out = vm.execute_function(driver_id).expect("profile_driver");
    assert_eq!(out.as_i64(), 50 * 51 / 2);
    let report = vm
        .state
        .method_dispatch_report()
        .expect("method profile must be recorded");
    assert!(
        report.rows.iter().any(|entry| entry.count == 50),
        "method_profile must record all 50 CallM dispatches when active (cache bypassed), got: {report:?}"
    );
}
