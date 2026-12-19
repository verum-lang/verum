//! Tier-1 LLVM IR and native execution tests for `verum.io.write_stderr` (T5590).

use verum_codegen::llvm::{LoweringConfig, VbcToLlvmLowering};
use verum_fast_parser::Parser;
use verum_llvm::{context::Context, values::AnyValue};
use verum_vbc::{
    codegen::VbcCodegen,
    deserialize::deserialize_module,
    serialize::serialize_module,
    validate::validate_module,
};

#[cfg(target_os = "macos")]
#[path = "support/source_image.rs"]
mod source_image;

const SOURCE: &str = r#"
@intrinsic("verum.io.write_stderr")
fn write_stderr(s: &Text);

type Holder is { msg: Text };

fn log_forwarded(s: &Text) {
    write_stderr(s)
}

fn main() -> Int {
    write_stderr(&"lit|");
    let local: Text = "local|";
    write_stderr(&local);
    let holder = Holder { msg: "field|" };
    write_stderr(&holder.msg);
    let mut mutable: Text = "mut|";
    write_stderr(&mut mutable);
    log_forwarded(&"wrap");
    73
}
"#;

#[test]
fn write_stderr_lowers_and_verifies_for_darwin_and_linux_targets() {
    let ast = Parser::new(SOURCE).parse_module().expect("parse source");
    let compiled = VbcCodegen::new().compile_module(&ast).expect("compile VBC");
    let wire = deserialize_module(&serialize_module(&compiled).expect("serialize"))
        .expect("deserialize");
    validate_module(&wire).expect("validate");

    for triple in ["aarch64-apple-darwin", "x86_64-unknown-linux-gnu"] {
        let context = Context::create();
        let config = LoweringConfig::debug("write_stderr_test")
            .with_debug_info(false)
            .with_target(triple);
        let mut lowering = VbcToLlvmLowering::new(&context, config);
        lowering.lower_module(&wire).expect("lower module");
        lowering.module().verify().expect("verify LLVM IR");

        let main_fn = lowering
            .module()
            .get_function("main")
            .or_else(|| lowering.module().get_function("verum_main"))
            .expect("lowered entry function");
        let log_fn = lowering
            .module()
            .get_function("log_forwarded")
            .expect("log_forwarded");
        let combined = format!(
            "{}\n{}",
            main_fn.print_to_string().to_string(),
            log_fn.print_to_string().to_string()
        );
        assert!(
            combined.contains("call void @write_stderr("),
            "target {triple}: expected @write_stderr call in lowered IR:\n{combined}"
        );
    }
}

#[cfg(target_os = "macos")]
#[test]
fn write_stderr_executes_all_borrowed_text_shapes_natively() {
    let output = source_image::execute_module(source_image::module(SOURCE), |_| {});
    assert_eq!(
        output.status.code(),
        Some(73),
        "stderr={:?}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        "lit|local|field|mut|wrap"
    );
    assert!(
        output.stdout.is_empty(),
        "unexpected stdout: {:?}",
        String::from_utf8_lossy(&output.stdout)
    );
}
