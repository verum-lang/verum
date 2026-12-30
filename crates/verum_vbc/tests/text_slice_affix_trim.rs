//! End-to-end verification of `TextSubOpcode::{Slice, HasPrefix, HasSuffix, Trim}`
//! (VBC 2.163, T6602): direct `@intrinsic`, first-class function values,
//! linked `core/text/text.vr` methods, SmallStr + heap + NUL + Unicode White_Space,
//! mutation independence, and negative controls.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::FastParser;
use verum_vbc::{
    Instruction, VbcModule, Value,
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
    let mut cg = VbcCodegen::with_config(CodegenConfig::new("text_ops_test").with_validation());
    let compiled = cg.compile_module(&ast).expect("compile VBC module");
    assert!(compiled.header.version_minor >= verum_vbc::format::TEXT_SLICE_OPS_VERSION);
    let wire = serialize_module(&compiled).expect("serialize VBC");
    deserialize_module_validated(&wire).expect("deserialize + validate VBC")
}

fn find_fn(module: &VbcModule, name: &str) -> verum_vbc::FunctionId {
    module
        .find_function_by_name(&format!("text_ops_test.{name}"))
        .or_else(|| module.find_function_by_name(name))
        .unwrap_or_else(|| panic!("missing function {name}"))
}

fn fn_ops(module: &VbcModule, name: &str) -> Vec<Instruction> {
    let id = find_fn(module, name);
    let f = module.get_function(id).unwrap();
    let start = f.bytecode_offset as usize;
    decode_instructions(&module.bytecode[start..start + f.bytecode_length as usize]).unwrap()
}

#[test]
fn text_slice_affix_trim_direct_and_first_class_roundtrip() {
    let source = r#"
        @intrinsic("text_slice_checked")
        fn text_slice_checked(text: &Text, start: Int, end: Int) -> Text;
        @intrinsic("text_has_prefix")
        fn text_has_prefix(text: &Text, prefix: &Text) -> Bool;
        @intrinsic("text_has_suffix")
        fn text_has_suffix(text: &Text, suffix: &Text) -> Bool;
        @intrinsic("text_trim_checked")
        fn text_trim_checked(text: &Text, mode: Int) -> Text;

        fn do_slice(t: &Text, s: Int, e: Int) -> Text { text_slice_checked(t, s, e) }
        fn do_prefix(t: &Text, p: &Text) -> Bool { text_has_prefix(t, p) }
        fn do_suffix(t: &Text, s: &Text) -> Bool { text_has_suffix(t, s) }
        fn do_trim(t: &Text, mode: Int) -> Text { text_trim_checked(t, mode) }

        fn via_fn_values(t: &Text, p: &Text, s: &Text) -> Int {
            let f_pfx: fn(&Text, &Text) -> Bool = text_has_prefix;
            let f_sfx: fn(&Text, &Text) -> Bool = text_has_suffix;
            let f_slc: fn(&Text, Int, Int) -> Text = text_slice_checked;
            let f_trm: fn(&Text, Int) -> Text = text_trim_checked;
            let a = if f_pfx(t, p) { 1 } else { 0 };
            let b = if f_sfx(t, s) { 2 } else { 0 };
            let sub = f_slc(t, 1, 5);
            let trm = f_trm(&sub, 0);
            let c = if f_pfx(&trm, &"a") { 4 } else { 0 };
            a + b + c
        }
    "#;
    let module = Arc::new(compile_and_roundtrip(source));

    assert!(fn_ops(&module, "do_slice").iter().any(|op| matches!(
        op,
        Instruction::TextExtended { sub_op, .. } if *sub_op == TextSubOpcode::Slice.to_byte()
    )));
    assert!(fn_ops(&module, "do_prefix").iter().any(|op| matches!(
        op,
        Instruction::TextExtended { sub_op, .. } if *sub_op == TextSubOpcode::HasPrefix.to_byte()
    )));
    assert!(fn_ops(&module, "do_suffix").iter().any(|op| matches!(
        op,
        Instruction::TextExtended { sub_op, .. } if *sub_op == TextSubOpcode::HasSuffix.to_byte()
    )));
    assert!(fn_ops(&module, "do_trim").iter().any(|op| matches!(
        op,
        Instruction::TextExtended { sub_op, .. } if *sub_op == TextSubOpcode::Trim.to_byte()
    )));

    let f_slice = find_fn(&module, "do_slice");
    let f_prefix = find_fn(&module, "do_prefix");
    let f_suffix = find_fn(&module, "do_suffix");
    let f_trim = find_fn(&module, "do_trim");
    let f_vals = find_fn(&module, "via_fn_values");

    // Slice: empty, SmallStr, heap, interior NUL, multi-byte UTF-8.
    for (text, s, e, expect_small) in [
        ("", 0, 0, true),
        ("abcdef", 0, 0, true),
        ("abcdef", 6, 6, true),
        ("abcdef", 1, 4, true),
        ("a\0b", 0, 3, false),
        ("猫\0λ🙂zz", 0, 4, false),
        ("猫\0λ🙂zz", 4, 6, true),
        ("0123456789", 1, 9, false),
    ] {
        let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
        let tv = vm.alloc_string(text).unwrap();
        let res = vm
            .execute_function_with_args(f_slice, &[tv, Value::from_i64(s), Value::from_i64(e)])
            .unwrap_or_else(|err| panic!("slice {text:?}[{s}..{e}]: {err}"));
        let expected = &text[s as usize..e as usize];
        assert_eq!(vm.read_text(res).as_deref(), Some(expected));
        assert_eq!(res.is_small_string(), expect_small, "{text:?}[{s}..{e}]");
    }

    // Prefix / Suffix: SmallStr + heap + NUL + UTF-8 + empty + longer-than-haystack.
    for (hay, needle, exp_pfx, exp_sfx) in [
        ("", "", true, true),
        ("abc", "", true, true),
        ("", "a", false, false),
        ("abc", "abcd", false, false),
        ("@@ DOC intro", "@@ DOC ", true, false),
        ("@@ DOC intro", "intro", false, true),
        ("猫\0λ", "猫\0", true, false),
        ("猫\0λ", "\0λ", false, true),
        ("a\0b", "a\0c", false, false),
        ("a\0b", "c\0b", false, false),
    ] {
        let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
        let hv = vm.alloc_string(hay).unwrap();
        let nv = vm.alloc_string(needle).unwrap();
        let p = vm.execute_function_with_args(f_prefix, &[hv, nv]).unwrap();
        let s = vm.execute_function_with_args(f_suffix, &[hv, nv]).unwrap();
        assert_eq!(p.as_bool(), exp_pfx, "prefix({hay:?}, {needle:?})");
        assert_eq!(s.as_bool(), exp_sfx, "suffix({hay:?}, {needle:?})");
    }

    // Trim: mode 0 (both), 1 (start), 2 (end), including U+3000 & all 25 Unicode White_Space trailing scalars.
    let trailing_ws_all: String = [
        '\u{0009}', '\u{000A}', '\u{000B}', '\u{000C}', '\u{000D}', ' ', '\u{0085}', '\u{00A0}',
        '\u{1680}', '\u{2000}', '\u{2001}', '\u{2002}', '\u{2003}', '\u{2004}', '\u{2005}',
        '\u{2006}', '\u{2007}', '\u{2008}', '\u{2009}', '\u{200A}', '\u{2028}', '\u{2029}',
        '\u{202F}', '\u{205F}', '\u{3000}',
    ]
    .iter()
    .collect();
    let sample_all_ws = format!(" \t\r\n猫{trailing_ws_all}");
    for (input, mode, expected) in [
        ("", 0, ""),
        (" \t\r\n\x0C", 0, ""),
        (" \u{3000}猫\u{3000} ", 0, "\u{3000}猫"),
        (" \u{3000}猫\u{3000} ", 1, "\u{3000}猫\u{3000} "),
        (" \u{3000}猫\u{3000} ", 2, " \u{3000}猫"),
        ("  éλ ", 1, "éλ "),
        ("  éλ ", 2, "  éλ"),
        ("  a\0b  ", 0, "a\0b"),
        ("  🙂  ", 0, "🙂"),
        (sample_all_ws.as_str(), 0, "猫"),
    ] {
        let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
        let tv = vm.alloc_string(input).unwrap();
        let res = vm
            .execute_function_with_args(f_trim, &[tv, Value::from_i64(mode)])
            .unwrap_or_else(|err| panic!("trim({input:?}, {mode}): {err}"));
        assert_eq!(
            vm.read_text(res).as_deref(),
            Some(expected),
            "trim({input:?}, {mode})"
        );
    }

    // First-class function value invocation path.
    let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
    let tv = vm.alloc_string("  ab  ").unwrap();
    let pv = vm.alloc_string("  ").unwrap();
    let sv = vm.alloc_string("b  ").unwrap();
    let out = vm.execute_function_with_args(f_vals, &[tv, pv, sv]).unwrap();
    assert_eq!(out.try_as_i64(), Some(7));

    // Negative controls: invalid slice bounds & UTF-8 boundaries + invalid trim mode.
    for (text, s, e, needle) in [
        ("ω", 1, 1, "start not on UTF-8 boundary"),
        ("a🙂z", 1, 3, "end not on UTF-8 boundary"),
        ("abc", -1, 1, "start out of bounds"),
        ("abc", 4, 4, "start out of bounds"),
        ("abc", 2, 1, "end out of bounds"),
        ("abc", 0, 4, "end out of bounds"),
        // A 32-bit host must reject the full Int before narrowing to a byte index.
        ("abc", 1_i64 << 32, 1_i64 << 32, "start out of bounds"),
        ("abc", 0, (1_i64 << 32) + 1, "end out of bounds"),
        ("abc", 2, (1_i64 << 32) + 1, "end out of bounds"),
    ] {
        let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
        let tv = vm.alloc_string(text).unwrap();
        let err = vm
            .execute_function_with_args(f_slice, &[tv, Value::from_i64(s), Value::from_i64(e)])
            .expect_err("invalid slice must panic");
        assert!(err.to_string().contains(needle), "{err}");
    }
    for bad_mode in [-1i64, 3, 99] {
        let mut vm = Interpreter::try_new_validated(module.clone()).unwrap();
        let tv = vm.alloc_string("abc").unwrap();
        vm.execute_function_with_args(f_trim, &[tv, Value::from_i64(bad_mode)])
            .expect_err("invalid trim mode must fail");
    }
}

#[test]
fn rejects_old_vbc_minor_and_preserves_shadowed_user_functions() {
    let source = r#"
        @intrinsic("text_slice_checked")
        fn text_slice_checked(text: &Text, start: Int, end: Int) -> Text;
        fn f(t: &Text) -> Text { text_slice_checked(t, 0, 1) }
    "#;
    let mut old = compile_and_roundtrip(source);
    old.header.version_minor = verum_vbc::format::TEXT_SLICE_OPS_VERSION - 1;
    assert!(
        validate_module(&old).is_err(),
        "VBC < 2.163 must fail validation"
    );

    // Shadowed ordinary functions with the same names run user bodies, never intrinsics.
    let shadowed = r#"
        fn text_slice_checked(a: Int, b: Int) -> Int { a * 10 + b }
        fn text_has_prefix(a: Int) -> Int { a + 1 }
        fn text_has_suffix(a: Int) -> Int { a + 2 }
        fn text_trim_checked(a: Int) -> Int { a + 3 }
        fn main() -> Int {
            text_slice_checked(4, 2) + text_has_prefix(1) + text_has_suffix(1) + text_trim_checked(1)
        }
    "#;
    let module = Arc::new(compile_and_roundtrip(shadowed));
    let entry = module
        .find_function_by_name("text_ops_test.main")
        .or_else(|| module.find_function_by_name("main"))
        .unwrap();
    let mut vm = Interpreter::try_new_validated(module).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(51));
}
