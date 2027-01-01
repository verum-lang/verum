//! End-to-end verification of `TextSubOpcode::{Split, FxHash}` (VBC 2.164, T6610):
//! direct `@intrinsic`, first-class function values, empty/adjacent/trailing/multi-byte
//! non-overlapping/Unicode/interior-NUL split cases, bit-exact FxHash parity with
//! `DefaultHasher`, VBC < 2.164 fail-closed version gate, and shadowed user functions.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::FastParser;
use verum_vbc::{
    Instruction, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    instruction::TextSubOpcode,
    interpreter::Interpreter,
    serialize::serialize_module,
    validate::validate_module,
};

fn compile_and_roundtrip(source: &str) -> VbcModule {
    let ast = FastParser::new()
        .parse_module_str(source, verum_ast::FileId::new(1))
        .expect("parse Verum source");
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("text_split_hash_test").with_validation());
    let compiled = cg.compile_module(&ast).expect("compile VBC module");
    assert!(compiled.header.version_minor >= verum_vbc::format::TEXT_SPLIT_HASH_OPS_VERSION);
    let wire = serialize_module(&compiled).expect("serialize VBC");
    deserialize_module_validated(&wire).expect("deserialize + validate VBC")
}

fn find_fn(module: &VbcModule, name: &str) -> verum_vbc::FunctionId {
    module
        .find_function_by_name(&format!("text_split_hash_test.{name}"))
        .or_else(|| module.find_function_by_name(name))
        .unwrap_or_else(|| panic!("missing function {name}"))
}

fn reference_fxhash(bytes: &[u8]) -> i64 {
    let mut h: u64 = 0;
    for &b in bytes {
        h = (h.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517cc1b727220a95);
    }
    h as i64
}

#[test]
fn split_and_fxhash_direct_and_first_class_cover_all_boundaries_and_nul() {
    let source = r#"
@intrinsic("text_split_checked")
public fn text_split_checked(text: &Text, sep: &Text) -> List<Text>;

@intrinsic("text_fxhash")
public fn text_fxhash(text: &Text) -> Int;

@intrinsic("text_byte_len")
public fn text_byte_len(text: &Text) -> Int;

fn check_split_and_hash() -> Int {
    let mut ok = 0;

    // 1. Empty separator -> single independent element
    let s1 = "crates/verum_vbc/src/lib.rs";
    let p_empty = text_split_checked(&s1, &"");
    if p_empty.len() == 1 && text_byte_len(&p_empty[0]) == 27 { ok += 1; }

    // 2. Empty haystack with non-empty separator -> [""]
    let e = "";
    let p_e = text_split_checked(&e, &"/");
    if p_e.len() == 1 && text_byte_len(&p_e[0]) == 0 { ok += 2; }

    // 3. Leading, trailing, and adjacent single-byte delimiters: "/a//b/" -> ["", "a", "", "b", ""]
    let adj = "/a//b/";
    let p_adj = text_split_checked(&adj, &"/");
    if p_adj.len() == 5
        && text_byte_len(&p_adj[0]) == 0
        && text_byte_len(&p_adj[1]) == 1
        && text_byte_len(&p_adj[2]) == 0
        && text_byte_len(&p_adj[3]) == 1
        && text_byte_len(&p_adj[4]) == 0
    {
        ok += 4;
    }

    // 4. Multi-byte non-overlapping: "aaaa" / "aa" -> ["", "", ""], "ababa" / "aba" -> ["", "ba"]
    let aaaa = "aaaa";
    let p_aa = text_split_checked(&aaaa, &"aa");
    if p_aa.len() == 3
        && text_byte_len(&p_aa[0]) == 0
        && text_byte_len(&p_aa[1]) == 0
        && text_byte_len(&p_aa[2]) == 0
    {
        ok += 8;
    }
    let ababa = "ababa";
    let p_aba = text_split_checked(&ababa, &"aba");
    if p_aba.len() == 2
        && text_byte_len(&p_aba[0]) == 0
        && text_byte_len(&p_aba[1]) == 2
    {
        ok += 16;
    }

    // 5. Delimiter longer than haystack -> [copy]
    let short = "ab";
    let p_long = text_split_checked(&short, &"abcd");
    if p_long.len() == 1 && text_byte_len(&p_long[0]) == 2 { ok += 32; }

    // 6. Multi-byte UTF-8 delimiter & content: "a猫b猫c" / "猫" -> ["a", "b", "c"]
    let utf8 = "a猫b猫c";
    let p_u = text_split_checked(&utf8, &"猫");
    if p_u.len() == 3
        && text_byte_len(&p_u[0]) == 1
        && text_byte_len(&p_u[1]) == 1
        && text_byte_len(&p_u[2]) == 1
    {
        ok += 64;
    }

    // 7. Interior NUL bytes must NOT truncate into SmallString
    let nul = "a\0b/c\0d";
    let p_nul = text_split_checked(&nul, &"/");
    if p_nul.len() == 2
        && text_byte_len(&p_nul[0]) == 3
        && text_byte_len(&p_nul[1]) == 3
    {
        ok += 128;
    }

    // 8. First-class function value route (exercises handlers/calls.rs)
    let f_split: fn(&Text, &Text) -> List<Text> = text_split_checked;
    let p_fc = f_split(&s1, &"/");
    if p_fc.len() == 4
        && text_byte_len(&p_fc[0]) == 6
        && text_byte_len(&p_fc[1]) == 9
        && text_byte_len(&p_fc[2]) == 3
        && text_byte_len(&p_fc[3]) == 6
    {
        ok += 256;
    }

    // 9. Hash consistency between direct & first-class value AND between original & split segment
    let f_hash: fn(&Text) -> Int = text_fxhash;
    let h_direct = text_fxhash(&p_fc[1]);
    let h_fc = f_hash(&"verum_vbc");
    if h_direct == h_fc && text_fxhash(&e) == 0 {
        ok += 512;
    }

    ok
}

fn hash_long_utf8() -> Int {
    let s = "crates/verum_vbc/src/猫\0λ";
    text_fxhash(&s)
}

fn hash_short_smallstr() -> Int {
    let s = "crates";
    text_fxhash(&s)
}

fn hash_nul_small() -> Int {
    let s = "a\0b";
    text_fxhash(&s)
}

// Shadowed user helper must NOT be hijacked by intrinsic names.
fn split(x: Int) -> Int { x + 77 }
fn check_shadow() -> Int { split(23) }
"#;

    let module = compile_and_roundtrip(source);

    // Confirm canonical TextExtended sub-opcodes were actually emitted.
    let f_check = module.get_function(find_fn(&module, "check_split_and_hash")).unwrap();
    let bc = &module.bytecode[f_check.bytecode_offset as usize
        ..f_check.bytecode_offset as usize + f_check.bytecode_length as usize];
    let ops = decode_instructions(bc).expect("decode check_split_and_hash");
    assert!(
        ops.iter().any(|op| matches!(
            op,
            Instruction::TextExtended { sub_op, .. } if *sub_op == TextSubOpcode::Split as u8
        )),
        "expected TextSubOpcode::Split in bytecode"
    );
    assert!(
        ops.iter().any(|op| matches!(
            op,
            Instruction::TextExtended { sub_op, .. } if *sub_op == TextSubOpcode::FxHash as u8
        )),
        "expected TextSubOpcode::FxHash in bytecode"
    );

    let mut vm = Interpreter::try_new_validated(Arc::new(module.clone())).expect("validated vm");
    let got = vm.execute_function(find_fn(&module, "check_split_and_hash")).expect("run");
    assert_eq!(got.as_i64(), 1 + 2 + 4 + 8 + 16 + 32 + 64 + 128 + 256 + 512);

    let h_long = vm.execute_function(find_fn(&module, "hash_long_utf8")).unwrap().as_i64();
    assert_eq!(h_long, reference_fxhash("crates/verum_vbc/src/猫\0λ".as_bytes()));

    let h_short = vm.execute_function(find_fn(&module, "hash_short_smallstr")).unwrap().as_i64();
    assert_eq!(h_short, reference_fxhash(b"crates"));

    let h_nul = vm.execute_function(find_fn(&module, "hash_nul_small")).unwrap().as_i64();
    assert_eq!(h_nul, reference_fxhash(b"a\0b"));

    let shadow = vm.execute_function(find_fn(&module, "check_shadow")).unwrap().as_i64();
    assert_eq!(shadow, 100);
}

#[test]
fn split_locals_use_typed_cleanup_before_return_and_preserve_copied_text() {
    use verum_vbc::types::{TypeId, TypeRef};
    let module = Arc::new(compile_and_roundtrip(
        r#"
        fn count_fields(line: &Text) -> Int {
            let fields = line.split("/");
            fields.len()
        }
        fn keep_field(line: &Text) -> Text {
            let fields = line.split("/");
            let saved: Text = fields[0];
            saved
        }
        fn keep_trimmed(line: &Text) -> Text {
            let fields = line.split("/");
            fields[1].trim()
        }
    "#,
    ));
    let count = find_fn(&module, "count_fields");
    let f = module.get_function(count).unwrap();
    let start = f.bytecode_offset as usize;
    let ops =
        decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize]).unwrap();
    // An unwind-only DropTyped is insufficient. This straight-line body
    // must retire the actual List before leaving the protected region.
    let owner = ops
        .iter()
        .find_map(|op| match op {
            Instruction::Len { arr, .. } => Some(*arr),
            _ => None,
        })
        .expect("List length");
    assert!(
        ops.iter()
            .take_while(|op| !matches!(op, Instruction::TryEnd))
            .any(|op| matches!(
                op, Instruction::DropTyped {
                    src,
                    type_ref: TypeRef::Instantiated { base: TypeId::LIST, args },
                } if *src == owner && args.as_slice() == [TypeRef::Concrete(TypeId::TEXT)]
            )),
        "normal exit lost the element type: {ops:?}"
    );

    let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
    let source = "first long field/   second long field  /tail";
    let line = vm.alloc_string(source).unwrap();
    let saved = vm
        .execute_function_with_args(find_fn(&module, "keep_field"), &[line])
        .unwrap();
    let trimmed = vm
        .execute_function_with_args(find_fn(&module, "keep_trimmed"), &[line])
        .unwrap();
    assert_eq!(
        vm.execute_function_with_args(count, &[line])
            .unwrap()
            .as_i64(),
        3
    );
    let live = vm.state.heap.object_count();
    for _ in 0..32 {
        assert_eq!(
            vm.execute_function_with_args(count, &[line])
                .unwrap()
                .as_i64(),
            3
        );
        assert_eq!(vm.state.heap.object_count(), live);
        assert_eq!(vm.read_text(line).as_deref(), Some(source));
        assert_eq!(vm.read_text(saved).as_deref(), Some("first long field"));
        assert_eq!(vm.read_text(trimmed).as_deref(), Some("second long field"));
    }
}

#[test]
fn split_and_trim_owners_retire_on_nested_unwind_and_normal_return() {
    use verum_vbc::{TypeId, TypeRef, Value};

    // Both owners are still required after the nested call succeeds.
    // A throw must consume them in the middle frame, before recovery.
    let module = Arc::new(compile_and_roundtrip(
        r#"
        fn decide(score: Int, fail: Bool) -> Int {
            if fail { throw score; }
            7
        }
        fn parse_row(line: &Text, column: Int, fail: Bool) -> Int {
            let fields = line.split("猫");
            let word: Text = fields[column].trim();
            let score: Int = fields.len() * 100 + word.len();
            let extra: Int = decide(score, fail);
            fields.len() * 100 + word.len() + extra
        }
        fn read_row(line: &Text, column: Int, fail: Bool) -> Int {
            try { parse_row(line, column, fail) } recover |code| { 0 - code }
        }
    "#,
    ));
    let read = find_fn(&module, "read_row");
    let parse = find_fn(&module, "parse_row");
    let decide = find_fn(&module, "decide");
    let body = |id| {
        let f = module.get_function(id).unwrap();
        let at = f.bytecode_offset as usize;
        decode_instructions(&module.bytecode[at..at + f.bytecode_length as usize]).unwrap()
    };
    assert!(body(read).iter().any(|op| matches!(op,
        Instruction::Call { func_id, .. } if *func_id == parse.0)));
    let ops = body(parse);
    let call = ops
        .iter()
        .position(|op| {
            matches!(op,
        Instruction::Call { func_id, .. } if *func_id == decide.0)
        })
        .unwrap();
    for op in [TextSubOpcode::Split, TextSubOpcode::Trim] {
        assert!(ops[..call].iter().any(|i| matches!(i,
            Instruction::TextExtended { sub_op, .. } if *sub_op == op as u8)));
    }
    let exits = &ops[call + 1..];
    assert!(
        exits
            .iter()
            .any(|op| matches!(op, Instruction::RethrowException))
    );
    for ty in [
        TypeRef::Concrete(TypeId::TEXT),
        TypeRef::Instantiated {
            base: TypeId::LIST,
            args: [TypeRef::Concrete(TypeId::TEXT)].into(),
        },
    ] {
        assert!(
            exits.iter().any(|op| matches!(op,
            Instruction::DropTyped { type_ref, .. } if *type_ref == ty)),
            "{ty:?}: {ops:?}"
        );
    }

    let mut vm = Interpreter::try_new_validated(module).unwrap();
    let source = "猫 a 猫猫  independent field  猫x\0y猫";
    let line = vm.alloc_string(source).unwrap();
    let live = (vm.state.heap.object_count(), vm.state.heap.allocated());
    // Empty, inline, adjacent, heap, NUL-bearing and trailing fields.
    for (column, len) in [0, 1, 0, 17, 3, 0].into_iter().enumerate() {
        let score = 600 + len;
        for fail in [true, false] {
            let args = [line, Value::from_i64(column as i64), Value::from_bool(fail)];
            for turn in 0..8 {
                let before = vm.state.heap.stats().clone();
                let actual = vm.execute_function_with_args(read, &args).unwrap();
                assert_eq!(
                    actual.try_as_i64(),
                    Some(if fail { -score } else { score + 7 })
                );
                assert_eq!(vm.state.call_stack.depth(), 0);
                assert!(vm.state.exception_handlers.is_empty());
                assert!(vm.state.current_exception.is_none());
                assert_eq!(vm.read_text(line).as_deref(), Some(source));
                let after = vm.state.heap.stats();
                assert!(after.total_allocs > before.total_allocs);
                assert_eq!(
                    after.total_allocs - before.total_allocs,
                    after.total_frees - before.total_frees,
                    "column={column} fail={fail} turn={turn}"
                );
                assert_eq!(
                    (vm.state.heap.object_count(), vm.state.heap.allocated()),
                    live,
                    "column={column} fail={fail} turn={turn}"
                );
            }
        }
    }
}

#[test]
fn vbc_below_2_164_rejects_split_and_fxhash_sub_opcodes() {
    let source = r#"
@intrinsic("text_split_checked")
public fn text_split_checked(text: &Text, sep: &Text) -> List<Text>;

@intrinsic("text_fxhash")
public fn text_fxhash(text: &Text) -> Int;

fn use_split() -> Int {
    let s = "a/b";
    text_split_checked(&s, &"/").len()
}

fn use_hash() -> Int {
    let s = "abc";
    text_fxhash(&s)
}
"#;
    let mut module = compile_and_roundtrip(source);
    assert!(validate_module(&module).is_ok());

    module.header.version_minor = verum_vbc::format::TEXT_SPLIT_HASH_OPS_VERSION - 1;
    let err = validate_module(&module).expect_err("VBC 2.163 must reject Split and FxHash");
    let msg = format!("{err:?}");
    assert!(
        msg.contains("2.164"),
        "expected version 2.164 rejection, got: {msg}"
    );
}

#[test]
fn checked_text_eq_and_cmp_cover_small_heap_nul_utf8_and_version_gate() {
    let source = r#"
@intrinsic("text_eq_checked")
public fn text_eq_checked(lhs: &Text, rhs: &Text) -> Bool;

@intrinsic("text_cmp_checked")
public fn text_cmp_checked(lhs: &Text, rhs: &Text) -> Int;

fn check_eq_and_cmp() -> Int {
    let mut score = 0;

    // 1. SmallString vs SmallString (empty, equal, unequal, length diff)
    let e1 = "";
    let e2 = "";
    let a = "abc";
    let b = "abc";
    let c = "abd";
    let d = "ab";
    if text_eq_checked(&e1, &e2)
        && text_eq_checked(&a, &b)
        && !text_eq_checked(&a, &c)
        && !text_eq_checked(&a, &d)
        && !text_eq_checked(&e1, &a)
    {
        score = score + 1;
    }

    // 2. Heap Text vs Heap Text (long > 6 bytes) and SmallString vs Heap Text
    let h1 = "crates/verum_vbc/src/lib.rs";
    let h2 = "crates/verum_vbc/src/lib.rs";
    let h3 = "crates/verum_vbc/src/mod.rs";
    if text_eq_checked(&h1, &h2)
        && !text_eq_checked(&h1, &h3)
        && !text_eq_checked(&a, &h1)
        && !text_eq_checked(&h1, &a)
    {
        score = score + 2;
    }

    // 3. Embedded NUL bytes (never truncated at NUL!)
    let n1 = "a\0b";
    let n2 = "a\0b";
    let n3 = "a\0c";
    let n4 = "a";
    if text_eq_checked(&n1, &n2)
        && !text_eq_checked(&n1, &n3)
        && !text_eq_checked(&n1, &n4)
        && text_cmp_checked(&n1, &n3) == -1
        && text_cmp_checked(&n3, &n1) == 1
        && text_cmp_checked(&n4, &n1) == -1
    {
        score = score + 4;
    }

    // 4. Lexicographic unsigned byte comparison (ASCII + UTF-8 > 0x7F)
    let u1 = "猫";
    let u2 = "λ";
    let ascii = "z";
    if text_cmp_checked(&a, &b) == 0
        && text_cmp_checked(&a, &c) == -1
        && text_cmp_checked(&c, &a) == 1
        && text_cmp_checked(&d, &a) == -1
        && text_cmp_checked(&a, &d) == 1
        && text_cmp_checked(&e1, &e2) == 0
        && text_cmp_checked(&ascii, &u2) == -1
        && text_cmp_checked(&u2, &u1) == -1
        && text_cmp_checked(&u1, &u1) == 0
    {
        score = score + 8;
    }

    score
}
"#;
    let mut module = compile_and_roundtrip(source);
    let fid = find_fn(&module, "check_eq_and_cmp");
    let f = module.get_function(fid).unwrap();
    let bc = &module.bytecode[f.bytecode_offset as usize
        ..f.bytecode_offset as usize + f.bytecode_length as usize];
    let ops = decode_instructions(bc).expect("decode check_eq_and_cmp");
    assert!(
        ops.iter().any(|op| matches!(
            op,
            Instruction::TextExtended { sub_op, .. } if *sub_op == TextSubOpcode::Eq as u8
        )),
        "expected TextSubOpcode::Eq in bytecode"
    );
    assert!(
        ops.iter().any(|op| matches!(
            op,
            Instruction::TextExtended { sub_op, .. } if *sub_op == TextSubOpcode::Cmp as u8
        )),
        "expected TextSubOpcode::Cmp in bytecode"
    );

    let mut vm = Interpreter::try_new_validated(Arc::new(module.clone())).expect("validated vm");
    assert_eq!(vm.execute_function(fid).unwrap().as_i64(), 1 + 2 + 4 + 8);

    // Negative control: VBC 2.164 must reject Eq and Cmp.
    module.header.version_minor = verum_vbc::format::TEXT_EQ_CMP_OPS_VERSION - 1;
    let err = validate_module(&module).expect_err("VBC 2.164 must reject Eq and Cmp");
    let msg = format!("{err:?}");
    assert!(msg.contains("2.165"), "expected version 2.165 rejection, got: {msg}");
}

#[test]
fn direct_text_method_lowering_emits_text_extended_and_preserves_user_types() {
    let source = r###"
type BoxedText is { raw: Int };

implement BoxedText {
    fn starts_with(&self, needle: Int) -> Bool {
        self.raw == needle
    }

    fn trim(&self) -> Int {
        self.raw + 100
    }
}

fn direct_text_ops(line: &Text, sep: &Text) -> Int {
    let trimmed = line.trim();
    let ls = line.trim_start();
    let rs = line.trim_end();
    let mut score = 0;
    if trimmed.starts_with("## ") {
        score = score + 1;
    }
    if trimmed.ends_with("end") {
        score = score + 2;
    }
    if line.trim().starts_with("## ") {
        score = score + 4;
    }
    if ls.ends_with("  ") {
        score = score + 8;
    }
    if rs.starts_with("  ") {
        score = score + 16;
    }
    let parts = trimmed.split(sep);
    if parts.len() == 3 {
        score = score + 32;
    }
    score
}

fn direct_text_temp_retirement(line: &Text) -> Int {
    let trimmed = line.trim();
    let ls = line.trim_start();
    let rs = line.trim_end();
    let mut score = 0;
    if trimmed.starts_with("## ") && trimmed.ends_with("end") {
        score = score + 1;
    }
    if line.trim().starts_with("## ") && ls.ends_with("  ") && rs.starts_with("  ") {
        score = score + 2;
    }
    score
}

fn user_type_not_intercepted() -> Int {
    let b = BoxedText { raw: 7 };
    let mut s = b.trim();
    if b.starts_with(7) {
        s = s + 1;
    }
    s
}
"###;
    let module = Arc::new(compile_and_roundtrip(source));
    let fid = find_fn(&module, "direct_text_ops");
    let f = module.get_function(fid).unwrap();
    let bc = &module.bytecode[f.bytecode_offset as usize
        ..f.bytecode_offset as usize + f.bytecode_length as usize];
    let ops = decode_instructions(bc).expect("decode direct_text_ops");
    for op in &ops {
        assert!(
            !matches!(op, Instruction::CallM { .. }),
            "direct_text_ops must lower Text affix/trim/split directly without CallM, found {op:?}"
        );
    }
    for required in [
        TextSubOpcode::Trim,
        TextSubOpcode::HasPrefix,
        TextSubOpcode::HasSuffix,
        TextSubOpcode::Split,
    ] {
        assert!(
            ops.iter().any(|op| matches!(
                op,
                Instruction::TextExtended { sub_op, .. } if *sub_op == required as u8
            )),
            "expected TextSubOpcode::{required:?} in direct_text_ops"
        );
    }
    // Verify `intrinsic_result_type()` preserves declared `List<Text>` drop plans
    // for `trimmed.split(sep)` so full-stdlib builds retire the split list cleanly.
    assert!(
        ops.iter().any(|op| matches!(
            op,
            Instruction::DropTyped {
                type_ref: verum_vbc::types::TypeRef::Instantiated {
                    base: verum_vbc::types::TypeId::LIST,
                    args,
                },
                ..
            } if args.as_slice() == [verum_vbc::types::TypeRef::Concrete(verum_vbc::types::TypeId::TEXT)]
        )),
        "expected DropTyped(List<Text>) for direct Text.split result in {ops:?}"
    );

    let mut vm = Interpreter::try_new_validated(module.clone()).expect("validated vm");
    let line = vm.alloc_string("  ## alpha/beta/end  ").unwrap();
    let sep = vm.alloc_string("/").unwrap();
    let res = vm
        .execute_function_with_args(fid, &[line, sep])
        .expect("execute direct_text_ops");
    assert_eq!(res.as_i64(), 1 + 2 + 4 + 8 + 16 + 32);

    // Repeat 32 times without resetting the VM and verify all owned & temporary
    // heap `Text` values (`trimmed`, `ls`, `rs`, `line.trim()`) retire with zero growth.
    let tfid = find_fn(&module, "direct_text_temp_retirement");
    assert_eq!(vm.execute_function_with_args(tfid, &[line]).unwrap().as_i64(), 3);
    let before = vm.state.heap.object_count();
    for _ in 0..32 {
        let r = vm.execute_function_with_args(tfid, &[line]).unwrap();
        assert_eq!(r.as_i64(), 3);
    }
    let after = vm.state.heap.object_count();
    assert_eq!(
        after, before,
        "direct TextExtended lowering must retire temporary Text objects deterministically"
    );

    // Negative control: user-defined record with same method names keeps Call/CallM.
    let ufid = find_fn(&module, "user_type_not_intercepted");
    let ures = vm.execute_function(ufid).expect("user type method parity");
    assert_eq!(ures.as_i64(), 108);
}

#[test]
fn direct_text_equality_operators_emit_text_extended_and_respect_drop_budget() {
    let source = r###"
type CustomKey is { id: Int };

implement CustomKey {
    fn eq(&self, other: &CustomKey) -> Bool {
        self.id == other.id
    }
}

fn direct_text_eq_ne(a: Text, b: Text, c: &Text) -> Int {
    let mut score = 0;
    if a == "crates" { score = score + 1; }
    if b != "" { score = score + 2; }
    if a != b { score = score + 4; }
    if a == *c { score = score + 8; }
    if "a\0b" == "a\0b" && "a\0b" != "a\0c" && "a\0b" != "a" { score = score + 16; }
    let long1 = "crates/verum_vbc/src/lib.rs";
    let long2 = "crates/verum_vbc/src/lib.rs";
    let long3 = "crates/verum_vbc/src/mod.rs";
    if long1 == long2 && long1 != long3 && long1 != a { score = score + 32; }
    score
}

fn drop_heap_and_small_text() -> Int {
    let s = "abc";
    let h = "  prefix/middle/suffix  ".trim();
    if s == "abc" && h == "prefix/middle/suffix" { 1 } else { 0 }
}

fn user_eq_not_intercepted() -> Int {
    let k1 = CustomKey { id: 7 };
    let k2 = CustomKey { id: 7 };
    let k3 = CustomKey { id: 8 };
    let mut s = 0;
    if k1 == k2 { s = s + 10; }
    if k1 != k3 { s = s + 20; }
    s
}
"###;
    let module = Arc::new(compile_and_roundtrip(source));
    let fid = find_fn(&module, "direct_text_eq_ne");
    let f = module.get_function(fid).unwrap();
    let bc = &module.bytecode[f.bytecode_offset as usize
        ..f.bytecode_offset as usize + f.bytecode_length as usize];
    let ops = decode_instructions(bc).expect("decode direct_text_eq_ne");
    assert!(
        ops.iter().any(|op| matches!(
            op,
            Instruction::TextExtended { sub_op, .. } if *sub_op == TextSubOpcode::Eq as u8
        )),
        "expected direct TextExtended::Eq for Text == / != in {ops:?}"
    );
    assert!(
        !ops.iter().any(|op| matches!(op, Instruction::CmpG { .. })),
        "direct Text == / != must not fall back to generic CmpG in {ops:?}"
    );

    let mut vm = Interpreter::try_new_validated(module.clone()).expect("validated vm");
    let a = vm.alloc_string("crates").unwrap();
    let b = vm.alloc_string("docs").unwrap();
    let c = vm.alloc_string("crates").unwrap();
    assert_eq!(
        vm.execute_function_with_args(fid, &[a, b, c]).unwrap().as_i64(),
        1 + 2 + 4 + 8 + 16 + 32
    );

    // Repeated calls without resetting VM must retire every heap Text via the
    // checked `drop_typed_text` path with zero leaked objects.
    let dfid = find_fn(&module, "drop_heap_and_small_text");
    assert_eq!(vm.execute_function(dfid).unwrap().as_i64(), 1);
    let before = vm.state.heap.object_count();
    for _ in 0..32 {
        assert_eq!(vm.execute_function(dfid).unwrap().as_i64(), 1);
    }
    assert_eq!(
        vm.state.heap.object_count(),
        before,
        "checked DropTyped(Text) fast path must retire heap Text deterministically"
    );

    // Negative control 1: zero typed_copy_limits.max_work must still refuse
    // DropTyped(Text) without retiring or leaking.
    let mut cfg = verum_vbc::interpreter::InterpreterConfig::default();
    cfg.typed_copy_limits.max_work = 0;
    let mut zero_vm = Interpreter::try_new_with_config(module.clone(), cfg).unwrap();
    let err = zero_vm
        .execute_function(dfid)
        .expect_err("max_work=0 must reject DropTyped(Text)");
    let msg = format!("{err:?}");
    assert!(
        msg.contains("work budget") || msg.contains("budget") || msg.contains("limit"),
        "expected budget error on max_work=0, got: {msg}"
    );

    // Negative control 2: custom record Eq/Ne must not emit TextExtended::Eq.
    let ufid = find_fn(&module, "user_eq_not_intercepted");
    let uf = module.get_function(ufid).unwrap();
    let ubc = &module.bytecode[uf.bytecode_offset as usize
        ..uf.bytecode_offset as usize + uf.bytecode_length as usize];
    let uops = decode_instructions(ubc).expect("decode user_eq_not_intercepted");
    assert!(
        !uops.iter().any(|op| matches!(
            op,
            Instruction::TextExtended { sub_op, .. } if *sub_op == TextSubOpcode::Eq as u8
        )),
        "user CustomKey == / != must not lower to TextExtended::Eq"
    );
    assert_eq!(vm.execute_function(ufid).unwrap().as_i64(), 30);
}

#[test]
fn split_index_and_trim_propagate_text_type_for_direct_eq_and_affix() {
    let source = r###"
fn route_like(filename: Text) -> Int {
    let parts = filename.split("/");
    if parts.len() < 3 {
        return 0;
    }
    if parts[0] == "crates" && filename.ends_with(".rs") {
        if parts[2] == "tests" {
            return 1;
        }
        return 2;
    }
    if parts[0] == "core" && parts[1] != "private" {
        return 3;
    }
    4
}

fn outline_like(line: Text) -> Int {
    let row = line.trim();
    if row.starts_with("# ") || row.starts_with("## ") {
        return 10;
    }
    if row == "```" {
        return 20;
    }
    30
}
"###;
    let module = Arc::new(compile_and_roundtrip(source));
    for name in ["route_like", "outline_like"] {
        let fid = find_fn(&module, name);
        let f = module.get_function(fid).unwrap();
        let bc = &module.bytecode[f.bytecode_offset as usize
            ..f.bytecode_offset as usize + f.bytecode_length as usize];
        let ops = decode_instructions(bc).unwrap();
        assert!(
            !ops.iter().any(|op| matches!(op, Instruction::CmpG { .. })),
            "{name} must lower split/trim Text comparisons directly without CmpG: {ops:?}"
        );
        assert!(
            ops.iter().any(|op| matches!(
                op,
                Instruction::TextExtended { sub_op, .. } if *sub_op == TextSubOpcode::Eq as u8
            )),
            "{name} must emit TextExtended::Eq: {ops:?}"
        );
    }

    let mut vm = Interpreter::try_new_validated(module.clone()).expect("validated vm");
    let r_id = find_fn(&module, "route_like");
    let o_id = find_fn(&module, "outline_like");
    for (input, expected) in [
        ("short", 0),
        ("crates/verum_vbc/tests/foo.rs", 1),
        ("crates/verum_vbc/src/lib.rs", 2),
        ("core/text/text.vr", 3),
        ("core/private/x.vr", 4),
    ] {
        let s = vm.alloc_string(input).unwrap();
        assert_eq!(
            vm.execute_function_with_args(r_id, &[s]).unwrap().as_i64(),
            expected,
            "route_like({input:?})"
        );
    }
    for (input, expected) in [
        ("  # Heading  ", 10),
        ("\t## Sub\n", 10),
        ("  ```  ", 20),
        ("plain", 30),
    ] {
        let s = vm.alloc_string(input).unwrap();
        assert_eq!(
            vm.execute_function_with_args(o_id, &[s]).unwrap().as_i64(),
            expected,
            "outline_like({input:?})"
        );
    }
}
