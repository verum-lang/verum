//! A concrete structural call keeps its checked source declaration in VBC.
use verum_ast::{
    FunctionBody, ItemKind, Module,
    decl::{ImplItemKind, ImplKind},
    expr::ResolvedCallTarget,
};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
};

const OWNER: &str = "measurements";

fn selected(module: &mut Module) -> &mut (verum_common::Text, verum_ast::Span) {
    for item in &mut module.items {
        if let ItemKind::Function(function) = &mut item.kind
            && function.name.as_str() == "read"
            && let Some(FunctionBody::Block(block)) = &mut function.body
            && let Some(call) = &mut block.expr
            && let Some(ResolvedCallTarget::StaticCall {
                source_method: Some(source),
                ..
            }) = &mut call.resolved_call_target
        {
            return source;
        }
    }
    panic!("missing selected method on data.reading()");
}

fn generator() -> VbcCodegen {
    VbcCodegen::with_config(CodegenConfig::new(OWNER))
}

#[test]
fn a_slice_call_preserves_the_exact_inherent_method_through_serialization() {
    let inherent = "implement<T> [T] { public fn reading(&self)->Int { 73 } }";
    let protocol = "implement<T> Sample for [T] { fn reading(&self)->Int { 19 } }";
    for pair in [
        format!("{inherent} {protocol}"),
        format!("{protocol} {inherent}"),
    ] {
        let source = format!(
            "module {OWNER};
            type Sample is protocol {{ fn reading(&self)->Int; }};
            {pair}
            fn read(data:&[Int])->Int {{ data.reading() }}
            fn main()->Int {{ let data:[Int;2]=[1,2]; read(&data) }}"
        );
        let mut ast = Parser::new(&source).parse_module().unwrap();
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_builtins();
        checker.set_current_module_path(OWNER);
        let mut errors = checker.prepare_module_declarations(&ast);
        errors.extend(
            ast.items
                .iter()
                .filter_map(|item| checker.check_item(item).err()),
        );
        errors.extend(checker.take_deferred_errors());
        assert!(errors.is_empty(), "{errors:?}");
        assert!(
            checker.diagnostic_sources().is_empty(),
            "{:?}",
            checker.diagnostic_sources()
        );
        checker.commit_resolved_call_targets(&mut ast);
        let expected = ast
            .items
            .iter()
            .find_map(|item| {
                let ItemKind::Impl(block) = &item.kind else {
                    return None;
                };
                let ImplKind::Inherent(_) = &block.kind else {
                    return None;
                };
                let ImplItemKind::Function(declaration) = &block.items.first()?.kind else {
                    return None;
                };
                Some(declaration.span)
            })
            .unwrap();
        assert_eq!(selected(&mut ast), &(OWNER.into(), expected));
        let module = generator().compile_module(&ast).unwrap();
        let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            let main = image.find_function_by_name("measurements.main").unwrap();
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            assert_eq!(
                vm.execute_function(main).unwrap().try_as_i64(),
                Some(73),
                "{pair}"
            );
        }
        for corrupt_owner in [true, false] {
            let mut stale = ast.clone();
            let (owner, site) = selected(&mut stale);
            if corrupt_owner {
                *owner = "another".into();
            } else {
                site.start += 1;
            }
            let error = generator()
                .compile_module(&stale)
                .expect_err("stale method selection");
            assert!(
                error.to_string().contains("no unique implementation"),
                "{error}"
            );
        }
    }
}
