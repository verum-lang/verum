//! Cross-target LLVM IR verification (no-libc, no C shim, constant stack) and
//! live MCJIT execution of `TextSubOpcode::{Split, FxHash}`
//! (`verum_text_split_checked`, `verum_text_fxhash`, VBC 2.164, T6610).
#![allow(clippy::unwrap_used, clippy::expect_used)]

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering, jit};
use verum_fast_parser::FastParser;
use verum_llvm::context::Context;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

fn compile_vbc(source: &str) -> verum_vbc::VbcModule {
    let ast = FastParser::new()
        .parse_module_str(source, verum_ast::FileId::new(1))
        .expect("parse Verum source");
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("aot_text_split_hash").with_validation());
    cg.compile_module(&ast).expect("compile VBC module")
}

fn reference_fxhash(bytes: &[u8]) -> i64 {
    let mut h: u64 = 0;
    for &b in bytes {
        h = (h.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517cc1b727220a95);
    }
    h as i64
}

fn assert_no_libc_calls(ir: &str, target: &str) {
    for banned in ["@memchr(", "@memcmp(", "@bcmp(", "@strncmp(", "@strlen("] {
        assert!(
            !ir.contains(banned),
            "{target}: generated IR must not call libc {banned}"
        );
    }
    for helper in [
        "define internal ptr @verum_text_split_checked",
        "define internal i64 @verum_text_fxhash",
        "define internal i64 @verum_text_eq_checked",
        "define internal i64 @verum_text_cmp_checked",
    ] {
        let start = ir
            .find(helper)
            .unwrap_or_else(|| panic!("{target}: missing {helper} in IR"));
        let end = ir[start..]
            .find("\n}\n")
            .map(|n| start + n)
            .unwrap_or(ir.len());
        let body = &ir[start..end];
        for libc_fn in ["@malloc(", "@free(", "@memcpy(", "@memmove(", "@memset("] {
            assert!(
                !body.contains(libc_fn),
                "{target}: {helper} must not call libc {libc_fn}"
            );
        }
    }
}

#[test]
fn split_and_fxhash_verify_no_libc_across_targets_and_execute_in_mcjit() {
    let expected_utf8_hash = reference_fxhash("crates/verum_vbc/src/猫λ".as_bytes());
    let source = format!(
        r#"
@intrinsic("text_split_checked")
public fn text_split_checked(text: &Text, sep: &Text) -> List<Text>;

@intrinsic("text_fxhash")
public fn text_fxhash(text: &Text) -> Int;

@intrinsic("text_eq_checked")
public fn text_eq_checked(lhs: &Text, rhs: &Text) -> Bool;

@intrinsic("text_cmp_checked")
public fn text_cmp_checked(lhs: &Text, rhs: &Text) -> Int;

@intrinsic("text_byte_len")
public fn text_byte_len(text: &Text) -> Int;

fn main() -> Int {{
    let mut score = 0;

    // 1. Empty separator -> [copy]
    let s1 = "crates/verum_vbc/src/lib.rs";
    let p_empty = text_split_checked(&s1, &"");
    if p_empty.len() == 1 && text_byte_len(&p_empty[0]) == 27 {{ score += 1; }}

    // 2. Leading/trailing/adjacent delimiters
    let adj = "/a//b/";
    let p_adj = text_split_checked(&adj, &"/");
    if p_adj.len() == 5
        && text_byte_len(&p_adj[0]) == 0
        && text_byte_len(&p_adj[1]) == 1
        && text_byte_len(&p_adj[2]) == 0
        && text_byte_len(&p_adj[3]) == 1
        && text_byte_len(&p_adj[4]) == 0
    {{
        score += 2;
    }}

    // 3. Multi-byte non-overlapping: "ababa" / "aba" -> ["", "ba"] (len 0, 2)
    let ababa = "ababa";
    let p_aba = text_split_checked(&ababa, &"aba");
    if p_aba.len() == 2
        && text_byte_len(&p_aba[0]) == 0
        && text_byte_len(&p_aba[1]) == 2
    {{
        score += 4;
    }}

    // 4. Single-byte path split + exact segment lengths
    let p_path = text_split_checked(&s1, &"/");
    if p_path.len() == 4
        && text_byte_len(&p_path[0]) == 6
        && text_byte_len(&p_path[1]) == 9
        && text_byte_len(&p_path[2]) == 3
        && text_byte_len(&p_path[3]) == 6
    {{
        score += 8;
    }}

    // 5. UTF-8 multi-byte delimiter: "a猫b猫c" / "猫" -> ["a", "b", "c"]
    let utf8 = "a猫b猫c";
    let p_u = text_split_checked(&utf8, &"猫");
    if p_u.len() == 3
        && text_byte_len(&p_u[0]) == 1
        && text_byte_len(&p_u[1]) == 1
        && text_byte_len(&p_u[2]) == 1
    {{
        score += 16;
    }}

    // 6. Split segment hash matches literal hash directly, empty hash == 0
    if text_fxhash(&p_path[1]) == text_fxhash(&"verum_vbc")
        && text_fxhash(&"") == 0
    {{
        score += 32;
    }}

    // 7. Exact FxHash parity on multi-byte UTF-8 against Rust reference
    let h_in = "crates/verum_vbc/src/猫λ";
    if text_fxhash(&h_in) == {expected_utf8_hash} {{
        score += 64;
    }}

    // 8. Checked Text eq and cmp (Small, Heap, embedded NUL, UTF-8 unsigned bytes)
    let eq_a = "crates/verum_vbc";
    let eq_b = "crates/verum_vbc";
    let eq_c = "crates/verum_vbd";
    let nul_a = "a\0b";
    let nul_b = "a\0c";
    if text_eq_checked(&eq_a, &eq_b)
        && !text_eq_checked(&eq_a, &eq_c)
        && text_eq_checked(&p_path[1], &"verum_vbc")
        && !text_eq_checked(&nul_a, &nul_b)
        && text_cmp_checked(&eq_a, &eq_b) == 0
        && text_cmp_checked(&eq_a, &eq_c) == -1
        && text_cmp_checked(&eq_c, &eq_a) == 1
        && text_cmp_checked(&"z", &"λ") == -1
        && text_cmp_checked(&nul_a, &nul_b) == -1
    {{
        score += 128;
    }}

    score
}}
"#
    );
    let module = compile_vbc(&source);

    // 1. Cross-target LLVM IR verification, strict no-libc, and constant stack checks.
    for target in [
        "aarch64-apple-darwin",
        "x86_64-unknown-linux-gnu",
        "x86_64-pc-windows-msvc",
    ] {
        let context = Context::create();
        let mut lowering = VbcToLlvmLowering::new(
            &context,
            LoweringConfig::debug("split_hash_xtarget")
                .with_debug_info(false)
                .with_target(target),
        );
        lowering
            .lower_module(&module)
            .unwrap_or_else(|e| panic!("{target}: lower_module failed: {e:?}"));
        lowering.module().verify().unwrap();
        let ir = lowering.module().print_to_string().to_string();
        assert_no_libc_calls(&ir, target);

        // Constant stack: no dynamic allocas inside loops of either helper.
        for helper_name in [
            "verum_text_split_checked",
            "verum_text_fxhash",
            "verum_text_eq_checked",
            "verum_text_cmp_checked",
        ] {
            let func = lowering.module().get_function(helper_name).unwrap();
            for block in func.get_basic_blocks().into_iter().skip(1) {
                assert!(
                    block.get_instructions().all(|op| {
                        op.get_opcode() != verum_llvm::values::InstructionOpcode::Alloca
                    }),
                    "{helper_name} allocated stack outside entry block on {target}"
                );
            }
        }
    }

    // 2. Live MCJIT execution on the host target.
    let context = Context::create();
    let mut lower = VbcToLlvmLowering::new(
        &context,
        LoweringConfig::debug("split_hash_mcjit").with_debug_info(false),
    );
    lower.lower_module(&module).expect("lower host module");
    lower.module().verify().unwrap();
    let status = unsafe { jit::run_main(lower.into_module(), "split_hash_mcjit.vr") }.unwrap();
    assert_eq!(status, 1 + 2 + 4 + 8 + 16 + 32 + 64 + 128);
}
