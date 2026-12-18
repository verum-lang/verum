#![cfg(feature = "codegen")]
//! Deferred initializers resolve bare values in their own source unit.
use std::fs;
use verum_ast::cfg::TargetConfig;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, CodegenError, CodegenErrorKind, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
};

const TOKEN: &str = "public const TOKEN: Int = 37;";

fn compile(
    foreign: &str,
    unit: &str,
    ty: &str,
    caller: Option<&str>,
) -> Result<VbcModule, CodegenError> {
    let scratch = tempfile::tempdir().unwrap();
    let core = scratch.path().join("core");
    for dir in ["a", "b"] {
        fs::create_dir_all(core.join(dir)).unwrap();
    }
    fs::write(core.join("mod.vr"), "module core; public module a; public module b; public module foreign; public module prelude;").unwrap();
    fs::write(core.join("prelude.vr"), "module core.prelude;").unwrap();
    fs::write(core.join("a/mod.vr"), "module core.a; public module unit;").unwrap();
    fs::write(core.join("b/mod.vr"), "module core.b; public module entry;").unwrap();
    fs::write(
        core.join("foreign.vr"),
        format!("module core.foreign; public fn ping() -> Int {{ 7 }} {foreign}"),
    )
    .unwrap();
    fs::write(
        core.join("a/unit.vr"),
        format!("module core.a.unit; {unit} public fn read_cell() -> {ty} {{ CELL }}"),
    )
    .unwrap();
    let (path, owner) = if let Some(imports) = caller {
        let path = core.join("b/entry.vr");
        fs::write(&path, format!("module core.b.entry; mount core.a.unit.read_cell; {imports} public fn consume() -> {ty} {{ read_cell() }}")).unwrap();
        (path, "core.b.entry")
    } else {
        (core.join("a/unit.vr"), "core.a.unit")
    };
    let src = fs::read_to_string(&path).unwrap();
    let ast = Parser::new(&src).parse_module().unwrap();
    let config = CodegenConfig::new(owner)
        .with_target(TargetConfig::for_target("x86_64-unknown-linux-gnu"))
        .with_validation();
    let module = VbcCodegen::with_config(config).compile_module_with_mounts(
        &ast,
        path.to_str().unwrap(),
        core.to_str().unwrap(),
    )?;
    let module = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    let mut ctors = module
        .functions
        .iter()
        .filter(|f| module.get_string(f.name) == Some("__tls_init_CELL"));
    let ctor = ctors.next().expect("deferred initializer");
    assert!(ctors.next().is_none());
    assert!(ctor.has_source_body);
    assert_eq!(
        ctor.origin_module.and_then(|id| module.get_string(id)),
        Some("core.a.unit")
    );
    Ok(module)
}

fn read(foreign: &str, unit: &str) -> i64 {
    let module = compile(foreign, unit, "Int", None).unwrap();
    let id = module
        .find_function_by_name("core.a.unit.read_cell")
        .unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    vm.run_global_ctors().unwrap();
    vm.execute_function(id).unwrap().as_i64()
}

fn reject(result: Result<VbcModule, CodegenError>, name: &str) {
    let error = result
        .err()
        .expect("ambient declaration captured as a source initializer");
    assert_eq!(error.context.as_deref(), Some("__tls_init_CELL"));
    assert!(error.span.is_some());
    assert!(
        matches!(&error.kind, CodegenErrorKind::UndefinedVariable(found) if found == name),
        "{error:?}"
    );
}

#[test]
fn bare_values_require_owner_or_import_after_wire_roundtrip() {
    for (unit, expected) in [
        ("mount core.foreign.TOKEN; static CELL: Int = TOKEN;", 37),
        (
            "mount core.foreign.TOKEN as seed; static mut CELL: Int = seed;",
            37,
        ),
        ("mount core.foreign.*; static CELL: Int = TOKEN;", 37),
        (
            "mount core.foreign.*; const TOKEN: Int = 91; static CELL: Int = TOKEN;",
            91,
        ),
    ] {
        assert_eq!(read(TOKEN, unit), expected);
    }
}

#[test]
fn loading_a_dependency_or_renaming_a_value_does_not_import_its_bare_name() {
    for foreign in [TOKEN, "const TOKEN: Int = 37;"] {
        reject(
            compile(
                foreign,
                "mount core.foreign.ping; static CELL: Int = TOKEN;",
                "Int",
                None,
            ),
            "TOKEN",
        );
    }
    reject(
        compile(
            TOKEN,
            "mount core.foreign.TOKEN as seed; static mut CELL: Int = TOKEN;",
            "Int",
            None,
        ),
        "TOKEN",
    );
    reject(
        compile(
            TOKEN,
            "mount core.foreign.ping; static CELL: Int = TOKEN + 1;",
            "Int",
            None,
        ),
        "TOKEN",
    );
}

#[test]
fn consumer_mount_does_not_change_dependency_initializer() {
    let unit = "static CELL: Int = TOKEN;";
    reject(compile(TOKEN, unit, "Int", None), "TOKEN");
    reject(
        compile(TOKEN, unit, "Int", Some("mount core.foreign.TOKEN;")),
        "TOKEN",
    );
    compile(
        TOKEN,
        "mount core.foreign.TOKEN; static CELL: Int = TOKEN;",
        "Int",
        Some(""),
    )
    .unwrap();
}

#[test]
fn static_cell_read_uses_the_selected_declaration() {
    let cell = "public static START: Int = 13;";
    reject(
        compile(
            cell,
            "mount core.foreign.ping; static CELL: Int = START;",
            "Int",
            None,
        ),
        "START",
    );
    assert_eq!(
        read(cell, "mount core.foreign.START; static CELL: Int = START;"),
        13
    );
    assert_eq!(
        read(
            cell,
            "mount core.foreign.START as seed; static CELL: Int = seed;"
        ),
        13
    );
    assert_eq!(
        read(cell, "mount core.foreign.*; static CELL: Int = START;"),
        13
    );
}

#[test]
fn unrelated_callable_cannot_turn_an_undefined_pointer_initializer_into_a_closure() {
    let foreign = "public fn null() -> Int { 37 }";
    for caller in [None, Some("")] {
        reject(
            compile(
                foreign,
                "mount core.foreign.ping; static mut CELL: *const Byte = null;",
                "*const Byte",
                caller,
            ),
            "null",
        );
        let module = compile(
            foreign,
            r#"mount core.foreign.ping; static mut CELL: *const Byte = @intrinsic("null_ptr");"#,
            "*const Byte",
            caller,
        )
        .unwrap();
        let ctor = module
            .functions
            .iter()
            .find(|f| module.get_string(f.name) == Some("__tls_init_CELL"))
            .unwrap();
        assert!(matches!(
            &ctor.return_type,
            verum_vbc::TypeRef::Reference {
                tier: verum_vbc::types::CbgrTier::Tier2,
                ..
            }
        ));
        let start = ctor.bytecode_offset as usize;
        let code = verum_vbc::bytecode::decode_instructions(
            &module.bytecode[start..start + ctor.bytecode_length as usize],
        )
        .unwrap();
        assert!(matches!(code.as_slice(), [
            verum_vbc::Instruction::LoadI {dst, value: 0},
            verum_vbc::Instruction::ProgramStaticSet {value, ..}, ..
        ] if dst == value));
    }
    compile(
        foreign,
        "mount core.foreign.null; static CELL: fn() -> Int = null;",
        "fn() -> Int",
        None,
    )
    .unwrap();
}
