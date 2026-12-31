//! Native Tier-1 LLVM IR lowering contract for `MemSubOpcode::ListFill`
//! (0x3C, VBC 2.166) (T6610).
//!
//! Enforces:
//! - Malformed operand immediate rejection
//! - Valid LLVM IR verification across Darwin, Linux, and Windows target triples
//! - Null/negative-count/non-empty trapping blocks (`lf_chk_empty`, `lf_denied`)
//! - STRICT NO-LIBC invariant (zero `@memset`, `@memcpy`, `@memmove`, `@malloc`, `@free`).

use verum_codegen::llvm::{
    LoweringConfig, VbcToLlvmLowering, context::FunctionContext, instruction::lower_instruction,
};
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    FunctionDescriptor, FunctionId, VbcModule,
    bytecode::encode_instruction,
    encoding::encode_reg,
    instruction::{Instruction as I, MemSubOpcode, Reg},
};

fn encode_list_fill(regs: [Reg; 3]) -> Vec<u8> {
    let mut out = Vec::new();
    for r in regs {
        encode_reg(r, &mut out);
    }
    out
}

#[test]
fn malformed_list_fill_operands_are_rejected() {
    let context = Context::create();
    let module = context.create_module("malformed_list_fill");
    let word = context.i64_type();
    let function = module.add_function("probe", word.fn_type(&[], false), None);
    let mut ctx = FunctionContext::new(&context, &module, function, "probe");
    ctx.builder()
        .position_at_end(context.append_basic_block(function, "entry"));
    for r in 0..=4 {
        ctx.set_register(r, word.const_int(0, false).into());
    }

    for bad in [
        vec![],
        vec![0, 1],       // truncated (missing count_reg)
        vec![0, 1, 2, 3], // trailing junk byte
    ] {
        let inst = I::MemExtended {
            sub_op: MemSubOpcode::ListFill.to_byte(),
            operands: bad.clone(),
        };
        assert!(
            lower_instruction(&mut ctx, &inst).is_err(),
            "malformed ListFill operands {bad:?} must be rejected"
        );
    }
}

#[test]
fn list_fill_lowers_to_verified_no_libc_llvm_ir_across_targets() {
    let mut vbc = VbcModule::new("list_fill_llvm_test".to_string());
    let name = vbc.intern_string("fill_and_read");
    let mut bytecode = Vec::new();
    for inst in [
        I::NewList {
            dst: Reg(0),
            capacity_hint: 49,
        },
        I::LoadF {
            dst: Reg(1),
            value: 1.5,
        },
        I::LoadI {
            dst: Reg(2),
            value: 49,
        },
        I::MemExtended {
            sub_op: MemSubOpcode::ListFill.to_byte(),
            operands: encode_list_fill([Reg(0), Reg(1), Reg(2)]),
        },
        I::LoadI {
            dst: Reg(3),
            value: 48,
        },
        I::GetE {
            dst: Reg(4),
            arr: Reg(0),
            idx: Reg(3),
        },
        I::Ret { value: Reg(4) },
    ] {
        encode_instruction(&inst, &mut bytecode);
    }
    let mut desc = FunctionDescriptor::new(name);
    desc.id = FunctionId(0);
    desc.bytecode_offset = 0;
    desc.bytecode_length = bytecode.len() as u32;
    desc.register_count = 5;
    vbc.bytecode = bytecode;
    vbc.add_function(desc);
    let wire = verum_vbc::serialize::serialize_module(&vbc).expect("serialize VBC");
    let vbc = verum_vbc::deserialize::deserialize_module_validated(&wire).expect("validate VBC");

    for triple in [
        "arm64-apple-darwin",
        "x86_64-unknown-linux-gnu",
        "x86_64-pc-windows-msvc",
    ] {
        let context = Context::create();
        let config = LoweringConfig::debug("list_fill_llvm_test")
            .with_debug_info(false)
            .with_target(triple);
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering
            .lower_module(&vbc)
            .unwrap_or_else(|e| panic!("lowering failed for {triple}: {e:?}"));
        let llvm_mod = lowering.into_module();
        llvm_mod
            .verify()
            .unwrap_or_else(|e| panic!("LLVM IR verify failed for {triple}: {e}"));
        let user_fn = llvm_mod
            .get_functions()
            .find(|f| f.get_name().to_str().unwrap_or("").contains("fill_and_read"))
            .expect("expected lowered fill_and_read function");
        let ir = user_fn.print_to_string().to_string();
        assert!(
            ir.contains("lf_chk_empty") && ir.contains("lf_denied") && ir.contains("lf_hdr"),
            "expected ListFill validation and fill blocks in IR for {triple}:\n{ir}"
        );
        for forbidden in ["@memset", "@memcpy", "@memmove", "@malloc", "@calloc", "@free"] {
            assert!(
                !ir.contains(forbidden),
                "forbidden libc call {forbidden} leaked into {triple} IR:\n{ir}"
            );
        }
    }
}
