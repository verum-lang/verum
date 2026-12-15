//! Both registrations must dispatch to the same classification contract.
use verum_ast::Span;
use verum_ast::ty::{GenericArg, Type, TypeKind as Ast};
use verum_common::{Heap, List, Text};
use verum_compiler::derives::path_from_str;
use verum_compiler::meta::{TypeDefinition, TypeKind};

fn path(name: &str) -> Type {
    let span = Span::default();
    Type::new(Ast::Path(path_from_str(name, span)), span)
}

fn alias(name: &str, target: Type) -> TypeDefinition {
    TypeDefinition::Alias {
        name: name.into(),
        target,
        attributes: List::new(),
        doc: None,
        generic_params: List::new(),
    }
}

fn applied(name: &str, arg: Type) -> Type {
    Type::new(
        Ast::Generic {
            base: Heap::new(path(name)),
            args: List::from_iter([GenericArg::Type(arg)]),
        },
        Span::default(),
    )
}

fn check_cases(mut call: impl FnMut(&[TypeDefinition], Type) -> Result<i128, Text>) {
    let mut definitions = List::from_iter([
        TypeDefinition::simple_struct("data.Point".into(), List::new()),
        TypeDefinition::simple_enum("Point".into(), List::new()),
        TypeDefinition::simple_enum("data".into(), List::new()),
        TypeDefinition::Newtype {
            name: "Wrapper".into(),
            inner: Type::int(Span::default()),
            attributes: List::new(),
            doc: None,
            methods: List::new(),
        },
        alias("PublicPoint", path("PointAlias")),
        alias("PointAlias", path("data.Point")),
        alias("Wrapped", path("Wrapper")),
        alias("Scalar", Type::int(Span::default())),
        alias("Broken", path("missing.Point")),
        alias("A", path("B")),
        alias("B", path("A")),
        TypeDefinition::Alias {
            name: "Identity".into(),
            target: path("T"),
            attributes: List::new(),
            doc: None,
            generic_params: List::from_iter(["T".into()]),
        },
    ]);
    for (ty, expected) in [
        (path("PublicPoint"), TypeKind::Struct),
        (path("Point"), TypeKind::Enum),
        (path("Wrapped"), TypeKind::Newtype),
        (path("Scalar"), TypeKind::Primitive),
        (
            applied("Identity", applied("Identity", path("Wrapped"))),
            TypeKind::Newtype,
        ),
        (Type::inferred(Span::default()), TypeKind::Infer),
        (Type::new(Ast::Unknown, Span::default()), TypeKind::Unknown),
    ] {
        assert_eq!(call(&definitions, ty), Ok(expected as i128));
    }
    for (name, reason) in [
        ("Broken", "missing.Point"),
        ("missing.Point", "missing.Point"),
        ("A", "cyclic"),
        ("Identity", "argument count"),
    ] {
        let error = call(&definitions, path(name)).unwrap_err();
        assert!(error.contains(reason), "{name} yielded {error}");
    }
    for i in 0..=100 {
        let next = if i == 0 {
            path("Wrapper")
        } else {
            path(&format!("Depth{}", i - 1))
        };
        definitions.push(alias(&format!("Depth{i}"), next));
    }
    assert_eq!(
        call(&definitions, path("Depth99")),
        Ok(TypeKind::Newtype as i128)
    );
    assert!(
        call(&definitions, path("Depth100"))
            .unwrap_err()
            .contains("depth")
    );
}

#[test]
fn registered_kind_of_observes_transparent_aliases_and_rejects_invalid_owners() {
    use verum_compiler::meta::builtins::{
        context_requirements::BuiltinRegistry, reflection, tier1,
    };
    use verum_compiler::meta::{ConstValue, MetaContext, MetaError};
    for register in [
        reflection::register_builtins,
        tier1::type_introspection::register_builtins,
    ] {
        let mut builtins = BuiltinRegistry::new();
        register(&mut builtins);
        let kind_of = builtins.get(&Text::from("kind_of")).unwrap().function;
        check_cases(|definitions, ty| {
            let mut ctx = MetaContext::new();
            for definition in definitions {
                ctx.register_type_definition(definition.clone());
            }
            match kind_of(&mut ctx, List::from_iter([ConstValue::Type(ty)])) {
                Ok(ConstValue::Int(kind)) => Ok(kind),
                Err(MetaError::TypeReductionFailed { message, .. }) => Err(message),
                result => panic!("unexpected kind_of result {result:?}"),
            }
        });
        let mut ctx = MetaContext::new();
        assert!(matches!(
            kind_of(&mut ctx, List::new()),
            Err(MetaError::ArityMismatch { .. })
        ));
        assert!(matches!(
            kind_of(&mut ctx, List::from_iter([ConstValue::Bool(false)])),
            Err(MetaError::TypeMismatch { .. })
        ));
    }
}
