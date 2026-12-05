//! The bytecode source carrier must not erase associated equalities or binders.
#![cfg(feature = "codegen")]
use verum_ast::{
    TypeDeclBody,
    decl::ProtocolItemKind,
    ty::{GenericArg, TypeBoundKind},
};
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module,
    serialize::serialize_module,
};

#[test]
fn family_bound_roundtrips_with_its_source_telescope() {
    let ast = Parser::new("module families; type Stream is protocol { type Item; }; type Connection<A> is protocol { type Rows<R>: Stream<Item = R>; };").parse_module().unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("families"))
        .compile_module(&ast)
        .unwrap();
    let restored = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    let original = module
        .types
        .iter()
        .find(|ty| module.get_string(ty.name) == Some("Connection"))
        .unwrap()
        .source_declaration
        .as_ref()
        .expect("family needs source carrier");
    let source = restored
        .types
        .iter()
        .find(|ty| restored.get_string(ty.name) == Some("Connection"))
        .unwrap()
        .source_declaration
        .as_ref()
        .unwrap();
    assert_eq!(original, source);
    let TypeDeclBody::Protocol(body) = &source.body else {
        panic!("protocol")
    };
    let ProtocolItemKind::Type {
        type_params,
        bounds,
        ..
    } = &body.items[0].kind
    else {
        panic!("family")
    };
    assert_eq!(type_params.len(), 1);
    let TypeBoundKind::GenericProtocol(ty) = &bounds[0].kind else {
        panic!("full generic bound")
    };
    let verum_ast::TypeKind::Generic { args, .. } = &ty.kind else {
        panic!("arguments")
    };
    assert!(
        matches!(&args[0], GenericArg::Binding(binding) if binding.name.as_str() == "Item" && matches!(&binding.ty.kind, verum_ast::TypeKind::Path(path) if path.as_ident().unwrap().as_str() == "R"))
    );
}

#[test]
fn cubical_square_declares_its_four_corners_before_their_edges() {
    use verum_ast::{Expr, ExprKind, FunctionParamKind, PatternKind, TypeKind};
    use verum_common::List;

    fn endpoint(expr: &Expr) -> &str {
        let ExprKind::Path(path) = &expr.kind else {
            panic!("expected a corner in the declared edge");
        };
        path.as_ident().unwrap().as_str()
    }

    let source = include_str!("../../../core/math/cubical.vr");
    let mut cubical = Parser::new(source).parse_module().unwrap();
    cubical.items.retain(|item| {
        matches!(
            &item.kind,
            verum_ast::ItemKind::Module(_) | verum_ast::ItemKind::Mount(_)
        ) || matches!(&item.kind, verum_ast::ItemKind::Type(decl) if decl.name.as_str() == "Square")
    });
    let mut hott = Parser::new(include_str!("../../../core/math/hott.vr"))
        .parse_module()
        .unwrap();
    hott.items.retain(|item| {
        matches!(&item.kind, verum_ast::ItemKind::Module(_))
            || matches!(&item.kind, verum_ast::ItemKind::Type(decl) if decl.name.as_str() == "I")
    });
    let built = VbcCodegen::with_config(CodegenConfig::new("core.math.cubical"))
        .collect_owned_declaration_interface(&[
            ("core.math.hott", &hott),
            ("core.math.cubical", &cubical),
        ])
        .unwrap();
    let restored =
        verum_vbc::deserialize::deserialize_module_validated(&serialize_module(&built).unwrap())
            .unwrap();
    let square = restored
        .types
        .iter()
        .filter_map(|ty| ty.source_declaration.as_ref())
        .find(|decl| decl.name.as_str() == "Square")
        .unwrap();
    let slots: List<_> = square
        .value_params
        .iter()
        .map(|parameter| {
            let FunctionParamKind::Regular { pattern, ty, .. } = &parameter.kind else {
                panic!("expected a value parameter");
            };
            let PatternKind::Ident { name, .. } = &pattern.kind else {
                panic!("expected a named value parameter");
            };
            (name.as_str(), &ty.kind)
        })
        .collect();
    assert_eq!(slots.len(), 8);
    for ((name, kind), expected) in slots.iter().take(4).zip(["a00", "a01", "a10", "a11"]) {
        assert_eq!(*name, expected);
        assert!(
            matches!(kind, TypeKind::Path(carrier) if carrier.as_ident().unwrap().as_str() == "A")
        );
    }
    for ((name, kind), (edge, start, finish)) in slots.iter().skip(4).zip([
        ("top", "a00", "a01"),
        ("bottom", "a10", "a11"),
        ("left", "a00", "a10"),
        ("right", "a01", "a11"),
    ]) {
        let TypeKind::PathType { lhs, rhs, .. } = kind else {
            panic!("expected an edge between two corners");
        };
        assert_eq!((*name, endpoint(lhs), endpoint(rhs)), (edge, start, finish));
    }
}
