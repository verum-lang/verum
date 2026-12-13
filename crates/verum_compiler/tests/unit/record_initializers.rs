use super::*;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::Interpreter;

fn prepare(source: &str, target: &TargetConfig) -> Module {
    let mut module = Parser::new(source).parse_module().unwrap();
    select_members(
        &mut module.items,
        &CfgEvaluator::with_config(target.clone()),
    )
    .unwrap();
    module
}

fn diagnostics(module: &Module, target: &TargetConfig) -> List<Text> {
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_cfg_target(target.clone());
    checker.set_current_module_path("fields");
    checker.register_builtins();
    let mut errors = checker.prepare_module_declarations(module);
    for item in &module.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| error.to_string().into())
        .collect()
}

fn execute(module: &Module, target: TargetConfig) -> i64 {
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("fields").with_target(target));
    let vbc = codegen.compile_module(module).unwrap();
    let entry = vbc.find_function_by_name("fields.probe").unwrap();
    let mut interpreter = Interpreter::try_new_validated(Arc::new(vbc)).unwrap();
    interpreter
        .execute_function(entry)
        .unwrap()
        .try_as_i64()
        .unwrap()
}

#[test]
fn explicit_and_shorthand_values_follow_the_selected_layout_through_vbc() {
    let source = r#"module fields;
        type Pair is { value: Int, @cfg(target_os = "macos") extra: Int };
        type Packet is Data { pair: Pair, @cfg(target_os = "windows") tag: Int } | Empty;
        implement Pair {
            fn make(extra: Int) -> Pair {
                Self {
                    @cfg(target_os = "macos") extra,
                    @cfg(target_os = "linux") value: 11,
                    @cfg(not(target_os = "linux")) value: 23,
                }
            }
        }
        fn probe() -> Int {
            let tag = 3;
            let part = Pair {
                @cfg(target_os = "macos") extra: 5,
                @cfg(target_os = "other") missing,
                value: 17,
            };
            let packet: Packet = Packet.Data {
                @cfg(target_os = "windows") tag,
                pair: Pair.make(7),
                @cfg(target_os = "other") dead: unavailable(),
            };
            match packet {
                Packet.Data { pair, .. } => pair.value + part.value,
                Packet.Empty => 0,
            }
        }"#;
    for (triple, expected) in [
        ("aarch64-unknown-linux-gnu", 28),
        ("aarch64-apple-darwin", 40),
        ("x86_64-pc-windows-msvc", 40),
    ] {
        let target = TargetConfig::for_target(triple);
        let module = prepare(source, &target);
        let errors = diagnostics(&module, &target);
        assert!(errors.is_empty(), "{triple}: {errors:?}");
        assert_eq!(execute(&module, target), expected, "{triple}");
    }
}

#[test]
fn vbc_writes_only_the_selected_value_even_when_both_alternatives_type_check() {
    let source = r#"module fields;
        type Word is { value: Int };
        fn probe() -> Int {
            let value = 29;
            let word = Word {
                @cfg(target_os = "windows") value,
                @cfg(not(target_os = "windows")) value: 17,
            };
            word.value
        }"#;
    for (triple, expected) in [
        ("x86_64-pc-windows-msvc", 29),
        ("aarch64-unknown-linux-gnu", 17),
    ] {
        let target = TargetConfig::for_target(triple);
        let module = prepare(source, &target);
        assert_eq!(execute(&module, target), expected, "{triple}");
    }
}

#[test]
fn selected_initializers_preserve_field_errors() {
    let target = TargetConfig::for_target("x86_64-pc-windows-msvc");
    for (fields, message) in [
        (
            r#"@cfg(target_os = "linux") value: 1"#,
            "Missing required field",
        ),
        (r#"@cfg(target_os = "windows") value: true"#, "Bool"),
        (r#"value: 1, @cfg(target_os = "windows") extra"#, "extra"),
        (r#"@cfg(target_os = "windows") value"#, "value"),
    ] {
        let source = format!(
            "module fields; type Pair is {{ value: Int }}; fn probe() -> Pair {{ Pair {{ {fields} }} }}"
        );
        let errors = diagnostics(&prepare(&source, &target), &target);
        assert!(
            errors.iter().any(|error| error.contains(message)),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn invalid_initializer_cfg_is_reported_even_after_a_false_condition() {
    let target = TargetConfig::for_target("x86_64-pc-windows-msvc");
    for value in ["value", "value: 1"] {
        let source = format!(
            r#"fn probe() {{ let pair = Pair {{ @cfg(target_os = "linux") @cfg(not()) {value} }}; }}"#
        );
        let mut module = Parser::new(&source).parse_module().unwrap();
        let span = select_members(
            &mut module.items,
            &CfgEvaluator::with_config(target.clone()),
        )
        .unwrap_err();
        assert!(
            source[span.start as usize..span.end as usize].contains("not"),
            "{span:?}"
        );
    }
}
