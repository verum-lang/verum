//! T2835: a glob selects a source module, not its fallback file's directory.
#![cfg(feature = "codegen")]

use std::{fs, path::Path, sync::Arc};
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, CodegenError, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn write(root: &Path, path: &str, source: &str) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, source).unwrap();
}

fn compile(root: &Path, mount: &str, implicit: bool) -> Result<VbcModule, CodegenError> {
    let source = format!(r#"
        {} module core.entry;
        {mount}
        type Holder is {{ token:Token }};
        public fn probe()->Int {{ let value = Holder {{ token:Token {{ value:41 }} }}; value.token.value }}
    "#, if implicit { "" } else { "@no_implicit_prelude" });
    let path = root.join("entry.vr");
    fs::write(&path, &source).unwrap();
    VbcCodegen::with_config(CodegenConfig::new("core.entry").with_validation())
        .compile_module_with_mounts(&Parser::new(&source).parse_module().unwrap(),
            path.to_str().unwrap(), root.to_str().unwrap())
}

fn assert_source_and_wire(module: VbcModule, owner: &str) {
    let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    for module in [module, wire] {
        let token = module.types.iter().find(|ty|
            module.get_string(ty.name) == Some("Token")
                && ty.origin_module.and_then(|id| module.get_string(id)) == Some(owner))
            .expect("selected canonical declaration");
        let holder = module.types.iter().find(|ty| module.get_string(ty.name) == Some("Holder")).unwrap();
        assert_eq!(holder.fields[0].declaration_type.as_ref().and_then(|ty| ty.base_type_id()), Some(token.id));
        let entry = module.find_function_by_name("core.entry.probe").unwrap();
        let result = Interpreter::try_new_validated(Arc::new(module)).unwrap().execute_function(entry).unwrap();
        assert_eq!(result.try_as_i64(), Some(41));
    }
}

#[test]
fn implicit_inline_prelude_does_not_read_unrelated_source() {
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    write(root, "mod.vr", "module core; public module prelude { public mount core.token.Token; }");
    write(root, "token.vr", "module core.token; public type Token is { public value:Int };");
    write(root, "unrelated/poison.vr", "module core.unrelated.poison; type Broken is {");
    assert_source_and_wire(compile(root, "", true).unwrap(), "core.token");
}

#[test]
fn nested_inline_globs_use_the_actual_source_owner_and_remaining_path() {
    for (path, source, mount) in [
        ("mod.vr", "module core; public module facade { public module deep { public module selected { public mount core.token.Token; } } }", "mount core.facade.deep.selected.*;"),
        ("facade.vr", "module core.facade; public module deep { public module selected { public mount core.token.Token; } }", "mount core.facade.deep.selected.*;"),
        ("facade.vr", "public module deep { public module selected { public mount core.token.Token; } }", "mount core.facade.deep.selected.*;"),
    ] {
        let scratch = tempfile::tempdir().unwrap();
        let root = scratch.path();
        write(root, "mod.vr", "module core;");
        write(root, path, source);
        write(root, "token.vr", "module core.token; public type Token is { public value:Int };");
        write(root, "unrelated/poison.vr", "module core.unrelated.poison; type Broken is {");
        assert_source_and_wire(compile(root, mount, false)
            .unwrap_or_else(|error| panic!("{path}: {source}: {error}")), "core.token");
    }
}

#[test]
fn directory_glob_reads_the_selected_directory_and_reports_its_poison() {
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    write(root, "mod.vr", "module core; public module selected;");
    write(root, "selected/mod.vr", "module core.selected; public mount .token.Token;");
    write(root, "selected/token.vr", "module core.selected.token; public type Token is { public value:Int };");
    write(root, "unrelated/poison.vr", "module core.unrelated.poison; type Broken is {");
    assert_source_and_wire(compile(root, "mount core.selected.*;", false).unwrap(), "core.selected.token");
    write(root, "selected/poison.vr", "module core.selected.poison; type Broken is {");
    let error = compile(root, "mount core.selected.*;", false).expect_err("selected source was not inspected");
    assert!(error.to_string().contains("selected/poison.vr"), "{error}");
}

#[test]
fn inline_glob_cannot_bypass_private_missing_or_wrong_case_targets() {
    for (visibility, provider, mount) in [
        ("public", "type Token is { public value:Int };", "mount core.facade.selected.*;"),
        ("private", "public type Token is { public value:Int };", "mount core.facade.selected.*;"),
        ("public", "public type Token is { public value:Int };", "mount core.facade.Selected.*;"),
        ("public", "public type Token is { public value:Int };", "mount core.facade.absent.*;"),
    ] {
        let scratch = tempfile::tempdir().unwrap();
        let root = scratch.path();
        write(root, "mod.vr", "module core;");
        write(root, "facade.vr", &format!("module core.facade; {visibility} module selected {{ public mount core.token.Token; }}"));
        write(root, "token.vr", &format!("module core.token; {provider}"));
        let error = compile(root, mount, false).expect_err("unavailable target acquired declaration authority");
        assert!(error.to_string().contains("Token") || error.to_string().contains("selected"), "{error}");
    }
}

#[test]
fn inline_glob_cycles_are_bounded_without_dropping_reachable_exports() {
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    write(root, "mod.vr", "module core; public module first { public mount core.second.*; } public module second { public mount core.first.*; public mount core.token.Token; }");
    write(root, "token.vr", "module core.token; public type Token is { public value:Int };");
    assert_source_and_wire(compile(root, "mount core.first.*;", false).unwrap(), "core.token");
}

#[test]
fn repeated_selected_source_does_not_fall_through_to_an_unrelated_parent() {
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    write(root, "mod.vr", "module core;");
    write(root, "tree/leaf.vr", "module core.tree.leaf; public type Token is { public value:Int };");
    write(root, "tree.vr", "module core.tree; type Broken is {");
    assert_source_and_wire(compile(root,
        "mount core.tree.leaf.{Token, Token as Other};", false).unwrap(), "core.tree.leaf");
    let error = compile(root, "mount core.tree.Token;", false).expect_err("selected parent was ignored");
    assert!(error.to_string().contains("tree.vr"), "{error}");
}

#[test]
fn relative_inline_export_uses_the_declaring_module_instead_of_the_file_directory() {
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    write(root, "mod.vr", "module core;");
    write(root, "facade.vr", "module core.facade; public module selected { public mount super.token.Token; }");
    write(root, "facade/token.vr", "module core.facade.token; public type Token is { public value:Int };");
    write(root, "token.vr", "module core.token; public type Token is { public value:Bool };");
    assert_source_and_wire(compile(root, "mount core.facade.selected.*;", false).unwrap(), "core.facade.token");
}

#[test]
fn inherited_bodies_resolve_globbed_callables_in_the_protocols_lexical_scope() {
    use verum_vbc::codegen::ItemFailurePolicy;

    let parse = |source: &str| Parser::new(source).parse_module().unwrap();
    let provider = parse("module api.helpers; public fn picked() -> Int { 37 }");
    let facade = parse("module api.facade; public mount super.helpers.picked;");
    let rival = parse("module rival; public fn picked() -> Int { 81 }");
    let hidden = parse("module hidden; private fn picked() -> Int { 63 }");
    let prelude = parse("module core.prelude; public fn picked() -> Int { 77 }");
    let owner = parse(r#"
        module consumer;
        mount api.contract.Read;
        type Cell is { value: Int };
        fn picked() -> Int { 91 }
        implement Read for Cell {}
        fn run() -> Int { Cell { value: 0 }.read() }
    "#);
    for (attribute, mounts, local, expected) in [
        ("", "mount super.facade.*;", "", Ok(74)),
        ("", "mount super.helpers.*; mount super.facade.*;", "", Ok(74)),
        ("", "mount super.facade.*; mount rival.*;", "fn picked()->Int { 11 }", Ok(22)),
        ("", "mount super.facade.*; mount rival.picked;", "", Ok(162)),
        ("", "mount hidden.*; mount super.facade.*;", "", Ok(74)),
        ("@no_implicit_prelude", "mount hidden.*;", "", Err("inaccessible")),
        ("", "mount super.facade.*; mount rival.*;", "", Err("api.helpers.picked, rival.picked")),
        ("", "mount super.facade.*; mount core.prelude.*;", "", Err("api.helpers.picked, core.prelude.picked")),
        ("", "", "", Ok(154)),
        ("@no_implicit_prelude", "", "", Err("picked")),
    ] {
        let protocol = parse(&format!(r#"
            {attribute} module api.contract;
            {mounts}
            {local}
            public type Read is protocol {{
                fn read(self) -> Int {{
                    let supplier: fn() -> Int = picked;
                    supplier() + picked()
                }}
            }};
        "#));
        for files in [
            [&provider, &hidden, &rival, &facade, &protocol, &owner, &prelude],
            [&prelude, &owner, &protocol, &facade, &rival, &hidden, &provider],
        ] {
            let mut generator = VbcCodegen::with_config(CodegenConfig::new("main"));
            generator.collect_unit_declarations(&files).unwrap();
            generator.resolve_pending_imports();
            let result = generator.compile_unit_items(&files, ItemFailurePolicy::Strict);
            let want = match expected {
                Ok(want) => want,
                Err(reason) => {
                    let error = result.expect_err("unavailable lexical value selected an unrelated method");
                    assert!(error.to_string().contains(reason), "{mounts}: {error}");
                    continue;
                }
            };
            result.unwrap_or_else(|error| panic!("{mounts}: {error}"));
            let module = generator.finalize_module_from_state().unwrap();
            let encoded = serialize_module(&module).unwrap();
            for module in [module, deserialize_module(&encoded).unwrap()] {
                let entry = module.find_function_by_name("consumer.run").unwrap();
                let result = Interpreter::new(Arc::new(module)).execute_function(entry).unwrap();
                assert_eq!(result.try_as_i64(), Some(want), "{mounts}");
            }
        }
    }
}

#[test]
fn written_globs_select_nominal_owners_before_synthetic_siblings_and_prelude() {
    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    write(root, "mod.vr", "module core;");
    write(root, "prelude/mod.vr", "module core.prelude; public type Token is { ambient: Int };");
    write(root, "catalog/mod.vr", "module core.catalog; public type Token is { serial: Int };");
    write(root, "hidden/mod.vr", "module core.hidden; private type Token is { secret: Int };");
    write(root, "group/mod.vr", "module core.group; public mount .entry.Wrapped as Token;");
    let path = root.join("group/entry.vr");
    for (mounts, expected) in [
        ("mount core.catalog.*;", Some(("core.catalog", "Token"))),
        ("", Some(("core.group.entry", "Wrapped"))),
        ("mount core.catalog.*; mount super.*; mount core.catalog.Token;", Some(("core.catalog", "Token"))),
        ("mount super.*; mount core.catalog.*;", None),
        ("mount core.catalog.*; mount super.*;", None),
        ("mount core.prelude.*; mount core.catalog.*;", None),
        ("mount core.hidden.*;", None),
    ] {
        let source = format!(
            "module core.group.entry; {mounts}
             public type Wrapped is {{ item: Int }};
             public type Holder is {{ token: Token }};"
        );
        fs::write(&path, &source).unwrap();
        let result = VbcCodegen::with_config(CodegenConfig::new("core.group.entry").with_validation())
            .compile_module_with_mounts(
                &Parser::new(&source).parse_module().unwrap(),
                path.to_str().unwrap(),
                root.to_str().unwrap(),
            );
        let Some((owner, name)) = expected else {
            let error = result.expect_err("an explicit ambiguity or inaccessible type cannot fall through");
            assert!(error.to_string().contains("Token"), "{mounts}: {error}");
            continue;
        };
        let module = result.unwrap_or_else(|error| panic!("{mounts}: {error}"));
        let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        let holder = wire.types.iter().find(|ty| wire.get_string(ty.name) == Some("Holder")).unwrap();
        let id = holder.fields[0].declaration_type.as_ref().unwrap().base_type_id().unwrap();
        let selected = wire.get_type(id).unwrap();
        assert_eq!(wire.get_string(selected.name), Some(name), "{mounts}");
        assert_eq!(selected.origin_module.and_then(|id| wire.get_string(id)), Some(owner), "{mounts}");
    }
}

#[test]
fn a_named_callable_selects_one_of_two_implicit_sibling_exports() {
    use verum_vbc::instruction::Instruction;

    let scratch = tempfile::tempdir().unwrap();
    let root = scratch.path();
    write(root, "mod.vr", "module core;");
    write(root, "prelude/mod.vr", "module core.prelude;");
    write(
        root,
        "group/mod.vr",
        "module core.group; public mount .alpha.*; public mount .beta.*;",
    );
    write(
        root,
        "group/alpha.vr",
        "module core.group.alpha; public fn picked() -> Int { 11 }",
    );
    write(
        root,
        "group/beta.vr",
        "module core.group.beta; public fn picked() -> Int { 29 }",
    );
    let path = root.join("group/entry.vr");
    let alpha = "core.group.alpha.picked";
    let beta = "core.group.beta.picked";
    for selected in [None, Some(alpha), Some(beta)] {
        let import = selected
            .map(|name| format!("mount {name};"))
            .unwrap_or_default();
        let source =
            format!("module core.group.entry; {import} public fn probe() -> Int {{ picked() }}");
        fs::write(&path, &source).unwrap();
        let mut generator =
            VbcCodegen::with_config(CodegenConfig::new("core.group.entry").with_validation());
        let result = generator.compile_module_with_mounts(
            &Parser::new(&source).parse_module().unwrap(),
            path.to_str().unwrap(),
            root.to_str().unwrap(),
        );
        let Some(name) = selected else {
            let error = result
                .expect_err("both sibling exports must remain ambiguous")
                .to_string();
            assert!(
                error.contains("ambiguous wildcard value `picked`")
                    && error.contains(alpha)
                    && error.contains(beta),
                "{error}"
            );
            continue;
        };
        // Imported bodies are not part of a standalone module. A Call operand
        // names an external declaration through the consumer's name table.
        let module = result.unwrap();
        let ctx = generator.ctx_mut();
        let id = |name: &str| ctx.lookup_qualified_function(name).unwrap().id;
        assert_ne!(id(alpha), id(beta));
        let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        for module in [module, wire] {
            let entry = module
                .find_function_by_name("core.group.entry.probe")
                .unwrap();
            let probe = module.get_function(entry).unwrap();
            let mut pc = probe.bytecode_offset as usize;
            let end = pc + probe.bytecode_length as usize;
            let mut called = None;
            while pc < end {
                let op =
                    verum_vbc::bytecode::decode_instruction(&module.bytecode, &mut pc).unwrap();
                if let Instruction::Call { func_id, .. } | Instruction::TailCall { func_id, .. } =
                    op
                {
                    assert!(verum_vbc::stub_ranges::is_xmod_name_reference(func_id));
                    assert!(
                        called.replace(func_id).is_none(),
                        "multiple calls in {name}"
                    );
                }
            }
            let callee = called.expect("missing imported call");
            assert_eq!(module.band_reference_name(callee), Some(name), "{name}");
        }
    }
}
