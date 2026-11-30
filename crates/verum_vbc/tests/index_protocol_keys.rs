#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_ast::ItemKind;
use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, CodegenError, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

const HEADER: &str = r#"
module index_keys;
mount core.base.protocols.{Index, IndexMut};
type Dual is { number: Int, flag: Bool };
"#;
const INT: &str = r#"
implement Index<Int> for Dual {
    type Output = Int;
    fn index(&self, key: Int) -> &Int { &self.number }
}
implement IndexMut<Int> for Dual {
    fn index_mut(&mut self, key: Int) -> &mut Int { &mut self.number }
}
"#;
const TEXT: &str = r#"
implement Index<Text> for Dual {
    type Output = Bool;
    fn index(&self, key: Text) -> &Bool { &self.flag }
}
implement IndexMut<Text> for Dual {
    fn index_mut(&mut self, key: Text) -> &mut Bool { &mut self.flag }
}
"#;

fn compile(first: &str, second: &str, body: &str) -> Result<VbcModule, CodegenError> {
    compile_with_targets(first, second, body, |_| {})
}

fn compile_with_targets(
    first: &str, second: &str, body: &str, annotate: impl FnOnce(&mut verum_ast::Module),
) -> Result<VbcModule, CodegenError> {
    let mut protocols = Parser::new(include_str!("../../../core/base/protocols.vr"))
        .parse_module()
        .unwrap();
    protocols.items.retain(|item| {
        matches!(&item.kind, ItemKind::Module(decl) if decl.items.is_none())
            || item
                .kind
                .type_or_protocol_name()
                .is_some_and(|name| matches!(name.as_str(), "Index" | "IndexMut"))
    });
    let source = format!("{HEADER}\n{first}\n{second}\n{body}");
    let mut client = Parser::new(&source).parse_module().unwrap();
    annotate(&mut client);
    let units: List<_> = [&protocols, &client].into_iter().collect();
    let mut generator = VbcCodegen::with_config(CodegenConfig::new(""));
    generator.initialize();
    generator.collect_unit_declarations(&units)?;
    generator.resolve_pending_imports();
    generator.compile_unit_items(&units, ItemFailurePolicy::Strict)?;
    generator.finalize_module_from_state()
}

#[test]
fn two_keys_select_their_own_result_and_mutable_slot_in_both_orders() {
    let body = r#"
        fn probe() -> Int {
            let mut value = Dual { number: 29, flag: false };
            if value[3] != 29 || value["flag"] { return 0; }
            value["flag"] = true;
            value[3] += 8;
            let borrowed: &Int = &value[0];
            if value.flag && *borrowed == 37 { value.number } else { 0 }
        }
    "#;
    for (first, second) in [(INT, TEXT), (TEXT, INT)] {
        let source = compile(first, second, body).unwrap();
        let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
        for module in [source, wire] {
            let owner = module
                .types
                .iter()
                .find(|ty| module.get_string(ty.name) == Some("Dual"))
                .unwrap();
            for (key, output) in [(TypeId::INT, TypeId::INT), (TypeId::TEXT, TypeId::BOOL)] {
                let rows: List<_> = owner
                    .protocols
                    .iter()
                    .filter(|row| {
                        row.application
                            .as_ref()
                            .is_some_and(|head| head.arguments == [TypeRef::Concrete(key)])
                            && row.associated_types.iter().any(|(name, ty)| {
                                module.get_string(*name) == Some("Output")
                                    && ty == &TypeRef::Concrete(output)
                            })
                    })
                    .collect();
                assert_eq!(rows.len(), 1);
            }
            let probe = module
                .functions
                .iter()
                .find(|f| module.get_string(f.name) == Some("index_keys.probe"))
                .unwrap()
                .id;
            let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
            assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(37));
        }
    }
}

#[test]
fn index_result_can_name_its_own_output() {
    let text = TEXT.replace("-> &Bool", "-> &Self.Output");
    let int = INT.replace("-> &Int", "-> &Self.Output");
    let source = compile(
        &text,
        &int,
        r#"
        fn probe() -> Int {
            let dual = Dual { number: 29, flag: true };
            if dual["flag"] { dual[3] } else { 0 }
        }
    "#,
    )
    .expect("Output belongs to the selected key");
    let image = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    let probe = image
        .functions
        .iter()
        .find(|f| image.get_string(f.name) == Some("index_keys.probe"))
        .unwrap()
        .id;
    let mut vm = Interpreter::try_new_validated(Arc::new(image)).unwrap();
    assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(29));
}

#[test]
fn conditional_index_uses_the_implementation_obligations_when_the_reference_is_emitted() {
    let implementations = r#"
        type Key is protocol { fn ordinal(&self) -> Int; };
        type Good is { code: Int };
        type Bad is { code: Int };
        implement Key for Good { fn ordinal(&self) -> Int { self.code } }
        type Table<K> is { key: K, value: Int };
        implement<K: Key> Index<K> for Table<K> {
            type Output = Int;
            fn index(&self, key: K) -> &Int { &self.value }
        }
    "#;
    let good = r#"
        fn probe() -> Int {
            let t: Table<Good> = Table { key: Good { code: 3 }, value: 47 };
            t[Good { code: 3 }]
        }
    "#;
    let accepted = compile(implementations, "", good).expect("satisfied index premise");
    let entry = accepted
        .functions
        .iter()
        .find(|f| accepted.get_string(f.name) == Some("index_keys.probe"))
        .unwrap()
        .id;
    let mut vm = Interpreter::try_new_validated(Arc::new(accepted)).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(47));
    let refused = compile(implementations, "", &good.replace("Good", "Bad"))
        .err()
        .expect("missing Key implementation");
    assert!(refused.to_string().contains("index"), "{refused}");
}

#[test]
fn unsupported_key_and_an_inconsistent_output_have_no_read_projection() {
    let unsupported = "fn probe(d: &Dual) -> Int { d[true] }";
    let wrong_output = TEXT.replace("type Output = Bool", "type Output = Int");
    for result in [
        compile(INT, TEXT, unsupported),
        compile(TEXT, INT, unsupported),
        compile(
            INT,
            &wrong_output,
            "fn probe(d: &Dual) -> Bool { d[\"flag\"] }",
        ),
    ] {
        let message = result
            .err()
            .expect("should reject this projection")
            .to_string();
        assert!(message.contains("no declared read projection"), "{message}");
    }
}

fn assert_probe_on_both(source: VbcModule, expected: i64) {
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for module in [source, wire] {
        let probe = module.functions.iter()
            .find(|function| module.get_string(function.name) == Some("index_keys.probe"))
            .unwrap().id;
        let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
        assert_eq!(vm.execute_function(probe).unwrap().try_as_i64(), Some(expected));
    }
}

#[test]
fn explicit_protocol_calls_select_the_key_and_return_its_own_reference() {
    let text = TEXT.replace("-> &Bool", "-> &Self.Output");
    let int = INT.replace("-> &Int", "-> &Self.Output");
    let program = r#"
        fn probe() -> Int {
            let mut dual = Dual { number: 31, flag: false };
            let old_flag: &Bool = dual.index("flag");
            if *old_flag { return 0; }
            *dual.index_mut("flag") = true;
            *dual.index_mut(3) = 44;
            let number: &Int = dual.index(3);
            if *dual.index("flag") { *number } else { 0 }
        }
    "#;
    for (first, second) in [(&int, &text), (&text, &int)] {
        assert_probe_on_both(compile(first, second, program).unwrap(), 44);
        let refused = compile(first, second, "fn probe(d: &Dual) -> Int { *d.index(true) }")
            .err().expect("undeclared key must be rejected");
        assert!(refused.to_string().contains("no protocol implementation matches"), "{refused}");
    }
}

#[test]
fn an_ordinary_protocol_method_selects_the_application_using_all_its_operands() {
    let declarations = r#"
        type Tag<K> is protocol { fn tag(&self, enabled: Bool, key: K) -> Int; };
        implement Dual { fn own(&self) -> Int { self.number } }
    "#;
    let int = r#"
        implement Tag<Int> for Dual {
            fn tag(&self, enabled: Bool, key: Int) -> Int { if enabled { self.number + key } else { 0 } }
        }
    "#;
    let text = r#"
        implement Tag<Text> for Dual {
            fn tag(&self, enabled: Bool, key: Text) -> Int { if enabled { 40 } else { 0 } }
        }
    "#;
    let program = r#"
        fn probe() -> Int {
            let dual = Dual { number: 7, flag: false };
            dual.tag(true, 3) + dual.tag(true, "tag") + dual.own()
        }
    "#;
    for (first, second) in [(text, int), (int, text)] {
        assert_probe_on_both(compile(declarations, &format!("{first}\n{second}"), program).unwrap(), 57);
    }
}

#[test]
fn indistinguishable_applications_do_not_acquire_an_arbitrary_body() {
    let declarations = r#"
        type Tag<K> is protocol { fn tag(&self, n: Int) -> Int; };
        implement Tag<Int> for Dual { fn tag(&self, n: Int) -> Int { n } }
        implement Tag<Text> for Dual { fn tag(&self, n: Int) -> Int { n + 1 } }
    "#;
    let failure = compile(declarations, "", "fn probe(d: &Dual) -> Int { d.tag(1) }")
        .err().expect("the call provides no evidence for either application");
    assert!(failure.to_string().contains("more than one protocol implementation"), "{failure}");
}

#[test]
fn deferred_result_keeps_the_concrete_method_selected_by_the_checker() {
    use verum_ast::{FunctionBody, StmtKind, expr::ResolvedCallTarget};
    let protocol = "type Convert<T> is protocol { fn convert(&self) -> T; };";
    let int = "implement Convert<Int> for Dual { fn convert(&self) -> Int { self.number } }";
    let flag = "implement Convert<Bool> for Dual { fn convert(&self) -> Bool { self.flag } }";
    let program = r#"
        fn probe() -> Int {
            let dual = Dual { number: 29, flag: true };
            let n: Int = dual.convert();
            let b: Bool = dual.convert();
            if b { n } else { 0 }
        }
    "#;
    for (first, second, targets) in [
        (int, flag, ["index_keys.Dual.convert", "index_keys.Dual.convert#impl2"]),
        (flag, int, ["index_keys.Dual.convert#impl2", "index_keys.Dual.convert"]),
    ] {
        let implementations = format!("{first}\n{second}");
        let image = compile_with_targets(protocol, &implementations, program, |client| {
            let Some(ItemKind::Function(probe)) = client.items.last_mut().map(|item| &mut item.kind) else { panic!("probe") };
            let Some(FunctionBody::Block(body)) = &mut probe.body else { panic!("probe body") };
            for (statement, name) in body.stmts.iter_mut().skip(1).zip(targets) {
                let StmtKind::Let { value: Some(value), .. } = &mut statement.kind else { panic!("selected call") };
                value.set_resolved_call_target(ResolvedCallTarget::StaticCall {
                    qualified_name: name.into(), source_method: None, type_prefix_receiver: false, resolver_pinned: true,
                });
            }
        }).unwrap();
        assert_probe_on_both(image, 29);
    }
}
