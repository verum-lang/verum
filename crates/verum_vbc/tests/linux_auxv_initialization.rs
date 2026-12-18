//! The Linux auxv cache starts empty in every program instance.
#![cfg(feature = "codegen")]

use verum_ast::cfg::TargetConfig;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, CodegenError, CodegenErrorKind, VbcCodegen},
    interpreter::Interpreter,
    value::Value,
};

const SOURCE: &str = include_str!("../../../core/sys/linux/auxv.vr");
const MODULE: &str = "core.sys.linux.auxv";

fn compile(source: &str) -> Result<VbcModule, CodegenError> {
    let ast = Parser::new(source).parse_module().unwrap();
    VbcCodegen::with_config(
        CodegenConfig::new(MODULE)
            .with_target(TargetConfig::for_target("x86_64-unknown-linux-gnu"))
            .with_validation(),
    )
    .compile_module(&ast)
}

#[test]
fn checked_auxv_state_survives_wire_roundtrip() {
    let image = compile(SOURCE).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    for module in [image, decoded] {
        let lookup = |name: &str| {
            module
                .find_function_by_name(&format!("{MODULE}.{name}"))
                .unwrap()
        };
        let initialized = lookup("is_auxv_initialized");
        let page_size = lookup("page_size");
        let init = lookup("init_auxv");

        // The kernel places argv, environ and tag/value pairs consecutively.
        // Keep the addresses and the word storage alive throughout the VM.
        // The second page size must stay invisible beyond AT_NULL.
        let arg = b"verum\0";
        let var = b"LANG=C\0";
        let mut startup = [
            arg.as_ptr() as usize,
            0,
            var.as_ptr() as usize,
            0,
            16,
            37,
            6,
            16384,
            0,
            0,
            6,
            8192,
            26,
            41,
            0,
            0,
        ];
        let hwcap = lookup("hwcap");
        let hwcap2 = lookup("hwcap2");
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(
            vm.execute_function(initialized).unwrap().try_as_bool(),
            Some(false)
        );
        assert_eq!(
            vm.execute_function(page_size).unwrap().try_as_i64(),
            Some(4096)
        );
        let argv = Value::from_ptr(startup.as_mut_ptr().cast::<u8>());
        vm.execute_function_with_args(init, &[argv]).unwrap();
        assert_eq!(
            vm.execute_function(initialized).unwrap().try_as_bool(),
            Some(true)
        );
        assert_eq!(
            vm.execute_function(page_size).unwrap().try_as_i64(),
            Some(16384)
        );
        assert_eq!(vm.execute_function(hwcap).unwrap().try_as_i64(), Some(37));
        assert_eq!(vm.execute_function(hwcap2).unwrap().try_as_i64(), Some(0));
    }
}

#[test]
fn an_unresolved_initializer_is_not_a_null_pointer() {
    let source = SOURCE.replace(r#"@intrinsic("null_ptr")"#, "unknown_auxv_address");
    assert_ne!(source, SOURCE);
    let error = match compile(&source) {
        Ok(_) => panic!("accepted an unbound auxv initializer"),
        Err(error) => error,
    };
    assert!(
        matches!(&error.kind, CodegenErrorKind::UndefinedVariable(name) if name == "unknown_auxv_address"),
        "{error}"
    );
    assert!(
        error
            .context
            .as_deref()
            .is_some_and(|name| name.contains("__tls_init_AUXV_PTR"))
    );
    assert!(error.span.is_some());
}
