//! End-to-end LLVM IR + MCJIT verification of `TextSubOpcode::{Slice, HasPrefix, HasSuffix, Trim}`
//! (VBC 2.163, T6602): cross-target lowering (Darwin, Linux, Windows), strict no-libc IR,
//! and native execution parity on UTF-8, interior NUL, U+3000, and empty ranges.
#![allow(clippy::unwrap_used, clippy::expect_used)]

#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, jit};
use verum_llvm::context::Context;
use verum_vbc::instruction::{Instruction, TextSubOpcode};
use verum_vbc::interpreter::Interpreter;

fn assert_no_libc_calls(ir: &str) {
    for forbidden in ["@memchr(", "@memcmp(", "@bcmp(", "@strncmp(", "@strlen("] {
        assert!(
            !ir.contains(forbidden),
            "forbidden libc symbol `{forbidden}` emitted in Text ops LLVM IR"
        );
    }
    for helper in [
        "define internal i64 @verum_text_slice_checked",
        "define internal i64 @verum_text_has_prefix",
        "define internal i64 @verum_text_has_suffix",
        "define internal i64 @verum_text_trim_checked",
    ] {
        let start = ir.find(helper).unwrap_or_else(|| panic!("missing {helper}"));
        let end = ir[start..].find("\n}\n").map(|n| start + n).unwrap_or(ir.len());
        let body = &ir[start..end];
        for forbidden in ["@malloc(", "@free(", "@memcpy(", "@memmove(", "@memset("] {
            assert!(
                !body.contains(forbidden),
                "forbidden libc call `{forbidden}` inside {helper}"
            );
        }
    }
}

#[test]
fn jit_runs_text_slice_affix_trim_on_utf8_nul_and_lowers_cross_target() {
    let wire = source_image::module(
        r#"
        fn main() -> Int {
            let s: Text = " \u{3000}猫\0λ\u{3000} ";
            let trimmed: Text = @intrinsic("text_trim_checked", &s, 0);
            let trim_s: Text = @intrinsic("text_trim_checked", &s, 1);
            let trim_e: Text = @intrinsic("text_trim_checked", &s, 2);

            let p1: Bool = @intrinsic("text_has_prefix", &trimmed, &"\u{3000}猫");
            let p2: Bool = @intrinsic("text_has_prefix", &trimmed, &" ");
            let x1: Bool = @intrinsic("text_has_suffix", &trimmed, &"\0λ");
            let x2: Bool = @intrinsic("text_has_suffix", &trimmed, &"\u{3000}");

            // trimmed bytes: "\u{3000}" (3) + "猫" (3) + "\0" (1) + "λ" (2) = 9 bytes
            let mid: Text = @intrinsic("text_slice_checked", &trimmed, 3, 7);
            let mid_ok: Bool = @intrinsic("text_has_prefix", &mid, &"猫\0");
            let mid_len: Int = @intrinsic("text_byte_len", &mid);
            let emp: Text = @intrinsic("text_slice_checked", &trimmed, 9, 9);
            let emp_len: Int = @intrinsic("text_byte_len", &emp);

            let ts_ok: Bool = @intrinsic("text_has_suffix", &trim_s, &"\u{3000} ");
            let te_ok: Bool = @intrinsic("text_has_prefix", &trim_e, &" \u{3000}");

            // Checking only the opposite edge also accepts an identity implementation.
            let ts_lead: Bool = @intrinsic("text_has_prefix", &trim_s, &"\u{3000}猫");
            let te_tail: Bool = @intrinsic("text_has_suffix", &trim_e, &"\0λ");
            let mixed: Text = " \u{000B}🙂\u{0085}\u{00A0}\u{2005}\u{202F}\u{205F}\u{3000}\u{000B}";
            let kept: Text = @intrinsic("text_trim_checked", &mixed, 0);
            let kept_ok: Bool = @intrinsic("text_has_prefix", &kept, &"\u{000B}🙂");
            let kept_len: Int = @intrinsic("text_byte_len", &kept);
            let too_long: Bool = @intrinsic("text_has_suffix", &emp, &kept);
            let empty_prefix: Bool = @intrinsic("text_has_prefix", &kept, &emp);

            if p1 && !p2 && x1 && !x2 && mid_ok && mid_len == 4 && emp_len == 0
                && ts_ok && te_ok && ts_lead && te_tail
                && kept_ok && kept_len == 5 && !too_long && empty_prefix {
                83
            } else {
                1
            }
        }
        "#,
    );
    let entry = wire.find_function_by_name("main").unwrap();
    let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(83));
    let input = source_image::specialize(wire);
    let id = input.find_function_by_name("main").unwrap();
    let body = input.get_function(id).unwrap().instructions.as_ref().unwrap();
    for expected in [
        TextSubOpcode::Slice,
        TextSubOpcode::HasPrefix,
        TextSubOpcode::HasSuffix,
        TextSubOpcode::Trim,
    ] {
        assert!(
            body.iter().any(|op| matches!(
                op,
                Instruction::TextExtended { sub_op, .. } if *sub_op == expected.to_byte()
            )),
            "expected TextExtended::{expected:?} in VBC body"
        );
    }

    for target in [
        "aarch64-apple-darwin",
        "x86_64-unknown-linux-gnu",
        "x86_64-pc-windows-msvc",
    ] {
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("text_ops_cross")
                .with_debug_info(false)
                .with_target(target),
        );
        lowering.lower_module(&input).unwrap();
        lowering.module().verify().unwrap();
        let ir = lowering.module().print_to_string().to_string();
        assert_no_libc_calls(&ir);
        // No per-scalar stack growth on a long suffix of non-ASCII whitespace.
        let trim = lowering.module().get_function("verum_text_trim_checked").unwrap();
        for block in trim.get_basic_blocks().into_iter().skip(1) {
            assert!(
                block.get_instructions().all(|op| {
                    op.get_opcode() != verum_llvm::values::InstructionOpcode::Alloca
                }),
                "trim allocated outside the entry block on {target}",
            );
        }
        assert!(ir.contains("define internal i64 @verum_text_slice_checked"), "{target}");
        assert!(ir.contains("define internal i64 @verum_text_has_prefix"), "{target}");
        assert!(ir.contains("define internal i64 @verum_text_has_suffix"), "{target}");
        assert!(ir.contains("define internal i64 @verum_text_trim_checked"), "{target}");
    }

    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("text_ops_jit").with_debug_info(false),
    );
    lower.lower_module(&input).unwrap();
    lower.module().verify().unwrap();
    let status = unsafe { jit::run_main(lower.into_module(), "text_ops_jit.vr") }.unwrap();
    assert_eq!(status, 83);
}

// The existing source_image linker emits a Darwin executable. A panic must
// terminate that process, never the test runner. Exercise the same wire image
// on both tiers, and distinguish a bounds panic from a signal or a UTF-8 error.
#[cfg(target_os = "macos")]
#[test]
fn checked_slice_rejects_invalid_bounds_and_boundaries_on_both_tiers() {
    for (start, end, why) in [
        (1_i64 << 32, 1_i64 << 32, "slice start out of bounds"),
        (0, (1_i64 << 32) + 1, "slice end out of bounds"),
        (2, 2, "slice start not on UTF-8 boundary"),
        (1, 2, "slice end not on UTF-8 boundary"),
    ] {
        let source = format!(
            r#"fn main() -> Int {{
                let s: Text = "a猫";
                let sub: Text = @intrinsic("text_slice_checked", &s, {start}, {end});
                @intrinsic("text_byte_len", &sub)
            }}"#
        );
        let wire = source_image::module(&source);
        let entry = wire.find_function_by_name("main").unwrap();
        let mut vm = Interpreter::try_new_validated(wire.clone().into()).unwrap();
        let err = vm.execute_function(entry).unwrap_err();
        assert!(err.to_string().contains(why), "{start}..{end}: {err}");

        let out = source_image::execute_module(wire, |_| {});
        assert_eq!(out.status.code(), Some(134), "{start}..{end}: {out:?}");
        assert_eq!(out.stderr, format!("PANIC: {why}\n").as_bytes());
    }
}
