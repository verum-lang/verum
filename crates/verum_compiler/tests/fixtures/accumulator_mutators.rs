use super::*;
use verum_ast::ItemKind;
use verum_ast::source_signature::{checked_receiver_writes, set_checked_receiver_writes};

const MUTATORS: &str = r#"
    public type New is protocol { fn empty()->Self; };
    public type Put<T> is protocol { fn append(&mut self, value:T); };
    public type Slot is Missing | Held(&Int);
    public type Owned is { public n:Int };
    public type Saved is { public slot:Slot };
    public type Inline is { n:Int, public slot:Slot };
    implement New for Owned { fn empty()->Owned {Owned{n:0}} }
    implement Put<Int> for Owned { fn append(&mut self, value:Int) {self.n+=value;} }
    implement New for Saved { fn empty()->Saved {Saved{slot:Slot.Missing}} }
    implement Put<&Int> for Saved { fn append(&mut self, value:&Int) {self.slot=Slot.Held(value);} }
    implement New for Inline { fn empty()->Inline {Inline{n:3,slot:Slot.Missing}} }
    implement Put<&Int> for Inline { fn append(&mut self, value:&Int){self.slot=Slot.Held(&self.n);} }
    public fn pack<T, C:New+Put<T>>(value:T)->C {
        let mut out=C.empty(); out.append(value); out
    }
    public fn relay<T, C:New+Put<T>>(value:T)->C {pack<T,C>(value)}
    public type Gather is protocol {
        fn finish<T,C:New+Put<T>>(self,value:T)->C {
            let mut out=C.empty(); out.append(value); out
        }
    };
    public type Source is {};
    public type Ignore is {};
    implement Gather for Source {}
    implement Gather for Ignore {
        fn finish<T,C:New+Put<T>>(self,value:T)->C {C.empty()}
    }
"#;

#[test]
fn generic_accumulator_checks_the_selected_mutator_after_archiving() {
    let mut ast = parse(MUTATORS);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, MUTATORS);
    assert!(
        failures.is_empty() && checker.diagnostic_sources().is_empty(),
        "{failures:?} {:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut ast);
    let mut observed = 0;
    let mut mutations = List::new();
    for item in &ast.items {
        if let ItemKind::Impl(block) = &item.kind {
            for method in &block.items {
                if let verum_ast::decl::ImplItemKind::Function(function) = &method.kind
                    && function.name.as_str() == "append"
                {
                    mutations.push(
                        checked_receiver_writes(function).map(|contract| contract.input_bounded),
                    );
                }
            }
        }
        if let ItemKind::Function(function) = &item.kind {
            let contract = checked_receiver_writes(function).expect("checked result binder");
            let [required] = contract.required.as_slice() else {
                panic!("{}: {contract:?}", function.name);
            };
            assert_eq!(required.parameter, 1);
            assert_eq!(required.protocol.as_str(), "archive.equalities.Put");
            assert_eq!(required.method.as_str(), "append");
            let mut other = function.clone();
            let mut wrong = contract.clone();
            wrong.required[0].parameter = 0;
            set_checked_receiver_writes(&mut other, wrong);
            assert!(verum_ast::source_signature::validate_source_signature(&other, false).is_err());
            observed += 1;
        }
    }
    assert_eq!(observed, 2);
    assert_eq!(mutations.as_slice(), &[Some(true), Some(true), Some(false)]);
    for interface in [true, false] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let module = if interface {
            codegen.collect_declaration_interface(&[&ast])
        } else {
            codegen.compile_module(&ast)
        }
        .unwrap();
        let metadata = publish(&module).unwrap();
        let prior = before_consuming_receiver_borrows(&module);
        for mut bytes in [
            verum_vbc::serialize::serialize_module(&prior).unwrap(),
            verum_vbc::serialize::serialize_archive_member(&prior).unwrap(),
        ] {
            bytes[6..8].copy_from_slice(&113u16.to_le_bytes());
            let error = verum_vbc::deserialize::deserialize_module(&bytes).unwrap_err();
            assert!(error.to_string().contains("2.114"), "{error}");
        }
        let mut missing = module.clone();
        let header = missing
            .functions
            .iter_mut()
            .filter_map(|row| row.source_signature.as_mut())
            .find(|f| f.name.as_str() == "pack")
            .unwrap();
        header
            .generic_where_clause
            .as_mut()
            .unwrap()
            .predicates
            .retain(|p| !matches!(p.kind, verum_ast::ty::WherePredicateKind::ReceiverWrites(_)));
        assert!(publish(&missing).unwrap_err().contains("mutator"));
        let mut missing_default = module.clone();
        let declaration = missing_default
            .types
            .iter_mut()
            .filter_map(|ty| ty.source_declaration.as_mut())
            .find(|ty| ty.name.as_str() == "Gather")
            .unwrap();
        let verum_ast::TypeDeclBody::Protocol(body) = &mut declaration.body else {
            unreachable!()
        };
        let finish = body
            .items
            .iter_mut()
            .find_map(|item| match &mut item.kind {
                verum_ast::decl::ProtocolItemKind::Function { decl, .. }
                    if decl.name.as_str() == "finish" =>
                {
                    Some(decl)
                }
                _ => None,
            })
            .unwrap();
        finish
            .generic_where_clause
            .as_mut()
            .unwrap()
            .predicates
            .retain(|p| !matches!(p.kind, verum_ast::ty::WherePredicateKind::ReceiverWrites(_)));
        let invalid =
            verum_ast::source_signature::validate_published_source_type_declaration(declaration)
                .unwrap_err();
        assert!(invalid.contains("mutator"), "{invalid}");
        let error = publish(&missing_default).expect_err("a stripped default cannot be published");
        assert!(
            error.contains("mutator") || error.contains("declaration-owned implementation header"),
            "{error}"
        );
        for eager in [false, true] {
            for factory in ["pack", "relay"] {
                for (valid, body) in [
                    (
                        true,
                        format!("fn test()->Int {{{factory}<Int,Owned>(73).n}}"),
                    ),
                    (
                        true,
                        format!("fn test(x:&Int)->Saved {{{factory}<&Int,Saved>(x)}}"),
                    ),
                    (
                        false,
                        format!("fn test(x:&Int)->Inline {{{factory}<&Int,Inline>(x)}}"),
                    ),
                    (
                        false,
                        format!("fn test()->Saved {{let short=73;{factory}<&Int,Saved>(&short)}}"),
                    ),
                ] {
                    let program = format!(
                        "mount archive.equalities.{{{factory},Owned,Saved,Inline,New,Put,Slot}}; {body}"
                    );
                    let errors = consumer_errors(&metadata, &program, eager);
                    if valid {
                        assert!(
                            errors.is_empty(),
                            "{factory} {interface} {eager} {body}: {errors:?}"
                        );
                    } else {
                        assert!(
                            errors.iter().any(|e| e.contains("E312")),
                            "{factory} {interface} {eager} {body}: {errors:?}"
                        );
                    }
                }
            }
            for (valid, body) in [
                (
                    true,
                    "fn test()->Int { (Source{}).finish<Int,Owned>(73).n }",
                ),
                (
                    true,
                    "fn test(x:&Int)->Saved { (Source{}).finish<&Int,Saved>(x) }",
                ),
                (
                    false,
                    "fn test(x:&Int)->Inline { (Source{}).finish<&Int,Inline>(x) }",
                ),
                (
                    false,
                    "fn test()->Saved {let short=73; (Source{}).finish<&Int,Saved>(&short) }",
                ),
                (
                    true,
                    "fn test(x:&Int)->Inline { (Ignore{}).finish<&Int,Inline>(x) }",
                ),
            ] {
                let program = format!(
                    "mount archive.equalities.{{Owned,Saved,Inline,New,Put,Slot,Source,Ignore,Gather}}; {body}"
                );
                let errors = consumer_errors(&metadata, &program, eager);
                if valid {
                    assert!(errors.is_empty(), "{interface} {eager} {body}: {errors:?}");
                } else {
                    assert!(
                        errors.iter().any(|e| e.contains("E312")),
                        "{interface} {eager} {body}: {errors:?}"
                    );
                }
            }
        }
    }
}
