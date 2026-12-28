use verum_ast::decl::{
    FunctionBody, FunctionDecl, FunctionParam, FunctionParamKind, ProtocolBody, ProtocolItem,
    ProtocolItemKind, RecordField, TypeDecl, TypeDeclBody, Variant, VariantData, Visibility,
};
use verum_ast::source_signature::{
    signature_uses_universes, source_signature, source_type_declaration,
    type_declaration_uses_universes, type_uses_universes, validate_source_signature,
    validate_source_type_declaration,
};
use verum_ast::ty::{
    GenericParam, GenericParamKind, Ident, Path, Type, TypeBound, TypeBoundKind, TypeKind,
    UniverseLevelExpr, WhereClause, WherePredicate, WherePredicateKind,
};
use verum_ast::{Expr, ExprKind, Literal, Span};
use verum_common::{Heap, List};

fn ident(name: &str) -> Ident {
    Ident::new(name, Span::dummy())
}
fn universe(level: UniverseLevelExpr) -> Type {
    Type::new(TypeKind::Universe { level: Some(level) }, Span::dummy())
}
fn variable(name: &str) -> UniverseLevelExpr {
    UniverseLevelExpr::Variable(ident(name))
}
fn level(name: &str) -> GenericParam {
    GenericParam {
        kind: GenericParamKind::Level { name: ident(name) },
        is_implicit: false,
        span: Span::dummy(),
    }
}
fn ordinary(name: &str) -> GenericParam {
    GenericParam {
        kind: GenericParamKind::Type {
            name: ident(name),
            bounds: List::new(),
            default: None,
        },
        is_implicit: false,
        span: Span::dummy(),
    }
}
fn function() -> FunctionDecl {
    FunctionDecl {
        visibility: Visibility::Public,
        is_async: false,
        is_meta: false,
        stage_level: 0,
        is_pure: true,
        is_generator: false,
        is_cofix: false,
        is_unsafe: false,
        is_transparent: false,
        extern_abi: None,
        is_variadic: false,
        name: ident("retain"),
        generics: List::new(),
        params: List::new(),
        return_type: None,
        throws_clause: None,
        std_attr: None,
        contexts: List::new(),
        generic_where_clause: None,
        meta_where_clause: None,
        decreases: List::new(),
        requires: List::new(),
        ensures: List::new(),
        attributes: List::new(),
        body: None,
        span: Span::dummy(),
    }
}
fn parameter(ty: Type) -> FunctionParam {
    FunctionParam::new(
        FunctionParamKind::Regular {
            pattern: verum_ast::pattern::Pattern::new(
                verum_ast::pattern::PatternKind::Wildcard,
                Span::dummy(),
            ),
            ty,
            default_value: None,
        },
        Span::dummy(),
    )
}
fn retained() -> FunctionDecl {
    let mut declaration = function();
    declaration.generics.push(level("u"));
    declaration.params.push(parameter(universe(variable("u"))));
    declaration.return_type = Some(universe(UniverseLevelExpr::Max(
        Heap::new(variable("u")),
        Heap::new(UniverseLevelExpr::Concrete(1)),
    )));
    declaration
}

#[test]
fn receiver_result_names_one_type_binder_and_survives_a_body_free_header() {
    use verum_ast::source_signature::{
        checked_receiver_results, set_checked_receiver_results, signature_constraint_features,
    };
    use verum_ast::ty::ReceiverResultCondition;
    let mut source = function();
    source.generics.extend([level("u"), ordinary("T")]);
    let requirement = ReceiverResultCondition {
        parameter: 1,
        protocol: "library.Duplicate".into(),
        method: "duplicate".into(),
    };
    set_checked_receiver_results(&mut source, &[requirement.clone(), requirement.clone()]);
    let header = source_signature(&source, false).unwrap().unwrap();
    assert!(
        signature_constraint_features(&header)
            .unwrap()
            .receiver_results
    );
    assert_eq!(
        checked_receiver_results(&header),
        Some(std::slice::from_ref(&requirement))
    );
    for (slot, owner, member) in [
        (0, "library.Duplicate", "duplicate"),
        (2, "library.Duplicate", "duplicate"),
        (1, "library..Duplicate", "duplicate"),
        (1, "library.Duplicate", "duplicate.extra"),
    ] {
        let mut malformed = header.clone();
        malformed.generic_where_clause = None;
        set_checked_receiver_results(
            &mut malformed,
            &[ReceiverResultCondition {
                parameter: slot,
                protocol: owner.into(),
                method: member.into(),
            }],
        );
        assert!(validate_source_signature(&malformed, false).is_err());
    }
}

#[test]
fn whole_signature_roundtrips_without_erasing_binder_kinds_or_constraints() {
    let mut declaration = retained();
    declaration.is_async = true;
    declaration.is_unsafe = true;
    declaration.generics.push(GenericParam {
        kind: GenericParamKind::Type {
            name: ident("A"),
            bounds: List::from_iter([TypeBound {
                kind: TypeBoundKind::Equality(Type::new(TypeKind::Int, Span::dummy())),
                span: Span::dummy(),
            }]),
            default: Some(Type::new(TypeKind::Int, Span::dummy())),
        },
        is_implicit: true,
        span: Span::dummy(),
    });
    declaration
        .requires
        .push(Expr::literal(Literal::bool(true, Span::dummy())));
    declaration
        .ensures
        .push(Expr::literal(Literal::bool(true, Span::dummy())));
    declaration.body = Some(FunctionBody::Expr(Expr::new(
        ExprKind::Path(Path::single(ident("value"))),
        Span::dummy(),
    )));
    let carrier = source_signature(&declaration, false).unwrap().unwrap();
    declaration.body = None;
    assert_eq!(carrier, declaration);
    let roundtrip: FunctionDecl =
        serde_json::from_slice(&serde_json::to_vec(&carrier).unwrap()).unwrap();
    validate_source_signature(&roundtrip, false).unwrap();
    assert_eq!(roundtrip, carrier);
    assert!(matches!(
        roundtrip.generics[0].kind,
        GenericParamKind::Level { .. }
    ));
}

#[test]
fn bodies_do_not_create_or_consume_signature_evidence() {
    let mut declaration = function();
    declaration.is_pure = false;
    let mut body = Expr::new(
        ExprKind::TypeExpr(universe(variable("not_in_scope"))),
        Span::dummy(),
    );
    for _ in 0..300 {
        body = Expr::new(ExprKind::Paren(Heap::new(body)), Span::dummy());
    }
    declaration.body = Some(FunctionBody::Expr(body));
    assert!(!signature_uses_universes(&declaration).unwrap());
    assert!(source_signature(&declaration, true).unwrap().is_none());
    declaration.return_type = Some(universe(UniverseLevelExpr::Concrete(1)));
    let carrier = source_signature(&declaration, false).unwrap().unwrap();
    assert!(carrier.body.is_none());
    assert!(validate_source_signature(&declaration, false).is_err());
}

#[test]
fn pure_headers_retain_the_obligation_without_certifying_the_body() {
    use verum_ast::source_signature::{
        PureWriteEvidence, pure_write_evidence, set_pure_write_evidence,
        validate_published_source_signature,
    };
    let mut declaration = function();
    declaration.is_pure = true;
    declaration.params.push(parameter(Type::new(TypeKind::Int, Span::dummy())));
    let header = declaration.clone();
    declaration.body = Some(FunctionBody::Expr(Expr::literal(Literal::bool(true, Span::dummy()))));
    for is_method in [false, true] {
        let mut carrier = source_signature(&declaration, is_method)
            .unwrap()
            .expect("purity requires a source header");
        assert_eq!(carrier, header);
        validate_source_signature(&carrier, is_method).unwrap();
        assert_eq!(pure_write_evidence(&carrier), None);
        assert!(validate_published_source_signature(&carrier, is_method)
            .unwrap_err()
            .contains("lacks checked pure write evidence"));

        set_pure_write_evidence(&mut carrier, PureWriteEvidence::Body);
        validate_published_source_signature(&carrier, is_method).unwrap();
        carrier.is_pure = false;
        assert!(validate_source_signature(&carrier, is_method).is_err());
    }
}

#[test]
fn invalid_binding_and_wrong_kind_never_produce_a_carrier() {
    let mut unbound = retained();
    unbound.generics.clear();
    assert!(source_signature(&unbound, false).is_err());
    let mut wrong_kind = retained();
    wrong_kind.generics[0] = ordinary("u");
    assert!(source_signature(&wrong_kind, false).is_err());
    let mut duplicate = retained();
    duplicate.generics.push(ordinary("u"));
    assert!(source_signature(&duplicate, false).is_err());
    let mut level_as_type = retained();
    level_as_type.return_type = Some(Type::new(
        TypeKind::Path(Path::single(ident("u"))),
        Span::dummy(),
    ));
    assert!(source_signature(&level_as_type, false).is_err());
    let mut changed = retained();
    changed.return_type = Some(universe(variable("v")));
    assert!(validate_source_signature(&changed, false).is_err());
}

#[test]
fn concrete_universes_and_generic_bounds_are_detected() {
    let mut concrete = function();
    concrete.return_type = Some(universe(UniverseLevelExpr::Concrete(0)));
    assert!(source_signature(&concrete, false).unwrap().is_some());
    let mut bound_only = function();
    bound_only.generics.push(ordinary("A"));
    let GenericParamKind::Type { bounds, .. } = &mut bound_only.generics[0].kind else {
        panic!("type generic")
    };
    bounds.push(TypeBound {
        kind: TypeBoundKind::Equality(universe(variable("missing"))),
        span: Span::dummy(),
    });
    assert!(signature_uses_universes(&bound_only).unwrap());
    assert!(source_signature(&bound_only, false).is_err());
}

#[test]
fn callable_result_universes_keep_their_lexical_binders() {
    for result_level in [variable("u"), UniverseLevelExpr::Concrete(1)] {
        let mut declaration = retained();
        let mut callable = ordinary("F");
        let GenericParamKind::Type { bounds, .. } = &mut callable.kind else {
            panic!("type")
        };
        bounds.push(TypeBound {
            kind: TypeBoundKind::Callable(Type::new(
                TypeKind::Function {
                    is_async: false,
                    params: List::new(),
                    return_type: Heap::new(universe(result_level)),
                    calling_convention: None,
                    contexts: Default::default(),
                },
                Span::dummy(),
            )),
            span: Span::dummy(),
        });
        declaration.generics.push(callable);
        let carrier = source_signature(&declaration, false).unwrap().unwrap();
        validate_source_signature(&carrier, false).unwrap();
        assert_eq!(carrier.generics, declaration.generics);
    }
}

#[test]
fn universe_kind_bounds_are_detected_but_refused_until_formation_is_checked() {
    for level_expression in [variable("u"), UniverseLevelExpr::Concrete(1)] {
        for kind in [
            TypeBoundKind::Equality(universe(level_expression.clone())),
            TypeBoundKind::GenericProtocol(universe(level_expression.clone())),
        ] {
            let bound = TypeBound {
                kind,
                span: Span::dummy(),
            };
            let mut generic = function();
            generic.generics.push(level("u"));
            generic.generics.push(GenericParam {
                kind: GenericParamKind::Type {
                    name: ident("A"),
                    bounds: List::from_iter([bound.clone()]),
                    default: None,
                },
                is_implicit: false,
                span: Span::dummy(),
            });
            assert!(signature_uses_universes(&generic).unwrap());
            assert!(
                source_signature(&generic, false)
                    .unwrap_err()
                    .contains("formation checking")
            );
            assert!(validate_source_signature(&generic, false).is_err());

            let mut where_bound = function();
            where_bound.generics.push(level("u"));
            where_bound.generics.push(ordinary("A"));
            where_bound.generic_where_clause = Some(WhereClause::new(
                List::from_iter([WherePredicate {
                    kind: WherePredicateKind::Type {
                        ty: Type::new(TypeKind::Path(Path::single(ident("A"))), Span::dummy()),
                        bounds: List::from_iter([bound]),
                    },
                    span: Span::dummy(),
                }]),
                Span::dummy(),
            ));
            assert!(signature_uses_universes(&where_bound).unwrap());
            assert!(
                source_signature(&where_bound, false)
                    .unwrap_err()
                    .contains("formation checking")
            );
            assert!(validate_source_signature(&where_bound, false).is_err());
        }
    }
}

#[test]
fn method_universes_retain_their_scope_and_rank_two_universes_refuse() {
    let method = source_signature(&retained(), true).unwrap().unwrap();
    validate_source_signature(&method, true).unwrap();
    assert_eq!(method.generics, retained().generics);
    assert_eq!(method.return_type, retained().return_type);
    let mut declaration = function();
    declaration.params.push(parameter(Type::new(
        TypeKind::Rank2Function {
            is_async: false,
            type_params: List::from_iter([level("u")]),
            params: List::from_iter([universe(variable("u"))]),
            return_type: Heap::new(universe(variable("u"))),
            contexts: Default::default(),
            calling_convention: None,
            where_clause: None,
        },
        Span::dummy(),
    )));
    assert!(source_signature(&declaration, false).is_err());
    let mut ordinary_method = function();
    ordinary_method.is_pure = false;
    ordinary_method
        .params
        .push(parameter(Type::new(TypeKind::Int, Span::dummy())));
    assert!(source_signature(&ordinary_method, true).unwrap().is_none());
}

#[test]
fn retained_ast_has_structural_and_text_budgets() {
    let mut declaration = function();
    let mut expression = UniverseLevelExpr::Concrete(0);
    for _ in 0..200 {
        expression = UniverseLevelExpr::Succ(Heap::new(expression));
    }
    declaration.return_type = Some(universe(expression));
    assert!(source_signature(&declaration, false).is_err());
    let mut oversized = retained();
    oversized.name = ident(&"x".repeat(1_048_577));
    assert!(source_signature(&oversized, false).is_err());
    assert!(source_signature(&retained(), false).is_ok());
}

#[test]
fn cache_type_detection_uses_ast_kinds_not_rendered_names() {
    assert!(
        !type_uses_universes(&Type::new(
            TypeKind::Path(Path::single(ident("Type(0)"))),
            Span::dummy(),
        ))
        .unwrap()
    );
    assert!(type_uses_universes(&universe(UniverseLevelExpr::Concrete(0))).unwrap());
    let mut declaration = TypeDecl {
        visibility: Visibility::Public,
        name: ident("Carrier"),
        generics: List::new(),
        attributes: List::new(),
        body: TypeDeclBody::Alias(Type::new(TypeKind::Int, Span::dummy())),
        value_params: List::new(),
        resource_modifier: None,
        generic_where_clause: None,
        meta_where_clause: None,
        span: Span::dummy(),
    };
    assert!(!type_declaration_uses_universes(&declaration).unwrap());
    declaration.generics.push(ordinary("Level"));
    assert!(!type_declaration_uses_universes(&declaration).unwrap());
    declaration.body = TypeDeclBody::Alias(universe(UniverseLevelExpr::Concrete(0)));
    assert!(type_declaration_uses_universes(&declaration).unwrap());
    declaration.body = TypeDeclBody::Alias(Type::new(TypeKind::Int, Span::dummy()));
    declaration.generics.push(level("u"));
    assert!(type_declaration_uses_universes(&declaration).unwrap());
}

fn type_declaration(body: TypeDeclBody) -> TypeDecl {
    TypeDecl {
        visibility: Visibility::Public,
        name: ident("Carrier"),
        generics: List::new(),
        attributes: List::new(),
        body,
        value_params: List::new(),
        resource_modifier: None,
        generic_where_clause: None,
        meta_where_clause: None,
        span: Span::dummy(),
    }
}

fn carrier_field() -> RecordField {
    RecordField::new(
        Visibility::Public,
        ident("carrier"),
        Type::new(TypeKind::Universe { level: None }, Span::dummy()),
        Span::dummy(),
    )
}

fn callable_universe() -> Type {
    Type::new(
        TypeKind::Function {
            is_async: false,
            params: List::from_iter([Type::new(TypeKind::Int, Span::dummy())]),
            return_type: Heap::new(universe(UniverseLevelExpr::Concrete(1))),
            calling_convention: None,
            contexts: Default::default(),
        },
        Span::dummy(),
    )
}

#[test]
fn private_callback_cleanup_contract_survives_the_declaration_carrier() {
    let callback = Type::new(
        TypeKind::Function {
            is_async: false,
            params: List::from_iter([Type::new(TypeKind::Int, Span::dummy())]),
            return_type: Heap::new(Type::new(TypeKind::Unit, Span::dummy())),
            calling_convention: None,
            contexts: Default::default(),
        },
        Span::dummy(),
    );
    let mut declaration = type_declaration(TypeDeclBody::Alias(callback));
    declaration.visibility = Visibility::Private;
    let marker = verum_ast::attr::Attribute::simple("sync_cleanup".into(), Span::dummy());
    declaration.attributes.push(marker.clone());
    let carrier = source_type_declaration(&declaration).unwrap().expect("cleanup contract");
    let mut decoded: TypeDecl = serde_json::from_slice(&serde_json::to_vec(&carrier).unwrap()).unwrap();
    validate_source_type_declaration(&decoded).unwrap();
    assert_eq!(decoded, declaration);
    decoded.visibility = Visibility::Public;
    assert!(validate_source_type_declaration(&decoded).is_err());
    decoded.visibility = Visibility::Private;
    decoded.attributes.push(marker);
    assert!(validate_source_type_declaration(&decoded).is_err());
    declaration.body = TypeDeclBody::Alias(Type::new(TypeKind::Int, Span::dummy()));
    assert!(source_type_declaration(&declaration).is_err());
}

#[test]
fn data_carrier_roundtrips_complete_record_constraints_and_defaults() {
    let mut field = carrier_field();
    field.default_value = Some(Expr::new(
        ExprKind::TypeExpr(Type::new(TypeKind::Int, Span::dummy())),
        Span::dummy(),
    ));
    let mut declaration = type_declaration(TypeDeclBody::Record(List::from_iter([field])));
    declaration.name = ident("NType");
    declaration.resource_modifier = Some(verum_ast::decl::ResourceModifier::Affine);
    declaration.generics.push(GenericParam {
        kind: GenericParamKind::Meta {
            name: ident("N"),
            ty: Type::new(TypeKind::Int, Span::dummy()),
            refinement: Some(Heap::new(Expr::literal(Literal::bool(true, Span::dummy())))),
        },
        is_implicit: false,
        span: Span::dummy(),
    });
    declaration.meta_where_clause = Some(WhereClause::new(
        List::from_iter([WherePredicate {
            kind: WherePredicateKind::Meta {
                constraint: Expr::literal(Literal::bool(true, Span::dummy())),
            },
            span: Span::dummy(),
        }]),
        Span::dummy(),
    ));
    let carrier = source_type_declaration(&declaration).unwrap().unwrap();
    assert_eq!(carrier, declaration);
    let decoded: TypeDecl = serde_json::from_slice(&serde_json::to_vec(&carrier).unwrap()).unwrap();
    validate_source_type_declaration(&decoded).unwrap();
    assert_eq!(decoded, declaration);
}

#[test]
fn data_shapes_and_callable_bounds_preserve_full_declarations() {
    let ty = universe(UniverseLevelExpr::Concrete(0));
    let variant = Variant::new(
        ident("Pack"),
        Some(VariantData::Tuple(List::from_iter([ty.clone()]))),
        Span::dummy(),
    );
    for body in [
        TypeDeclBody::Alias(ty.clone()),
        TypeDeclBody::Newtype(ty.clone()),
        TypeDeclBody::Tuple(List::from_iter([ty.clone()])),
        TypeDeclBody::SigmaTuple(List::from_iter([ty])),
        TypeDeclBody::Variant(List::from_iter([variant.clone()])),
        TypeDeclBody::Inductive(List::from_iter([variant])),
    ] {
        let declaration = type_declaration(body);
        assert_eq!(
            source_type_declaration(&declaration).unwrap().unwrap(),
            declaration
        );
    }
    let mut declaration = type_declaration(TypeDeclBody::Unit);
    declaration.generics.push(GenericParam {
        kind: GenericParamKind::Type {
            name: ident("F"),
            bounds: List::from_iter([TypeBound {
                kind: TypeBoundKind::Callable(callable_universe()),
                span: Span::dummy(),
            }]),
            default: Some(callable_universe()),
        },
        is_implicit: false,
        span: Span::dummy(),
    });
    declaration
        .value_params
        .push(parameter(callable_universe()));
    assert_eq!(
        source_type_declaration(&declaration).unwrap().unwrap(),
        declaration
    );
    let ordinary = type_declaration(TypeDeclBody::Alias(Type::new(TypeKind::Int, Span::dummy())));
    assert!(source_type_declaration(&ordinary).unwrap().is_none());
}

fn method_item() -> ProtocolItem {
    let mut method = function();
    method.name = ident("sections");
    method.params.push(FunctionParam::new(
        FunctionParamKind::SelfRef,
        Span::dummy(),
    ));
    method.return_type = Some(universe(UniverseLevelExpr::Concrete(0)));
    ProtocolItem {
        kind: ProtocolItemKind::Function {
            decl: method,
            default_impl: None,
        },
        span: Span::dummy(),
    }
}

#[test]
fn protocol_carriers_strip_source_bodies_and_reject_bodies_on_decode() {
    let mut item = method_item();
    let ProtocolItemKind::Function { decl, default_impl } = &mut item.kind else {
        panic!("method")
    };
    let mut expression = Expr::new(
        ExprKind::TypeExpr(universe(variable("body_only_free_level"))),
        Span::dummy(),
    );
    for _ in 0..300 {
        expression = Expr::new(ExprKind::Paren(Heap::new(expression)), Span::dummy());
    }
    decl.body = Some(FunctionBody::Expr(expression.clone()));
    *default_impl = Some(FunctionBody::Expr(expression));
    let retained = source_signature(decl, true).unwrap().unwrap();
    assert!(retained.body.is_none());
    assert_eq!(retained.return_type, decl.return_type);
    let associated = ProtocolItem {
        kind: ProtocolItemKind::Type {
            name: ident("Item"),
            type_params: List::from_iter([ordinary("A")]),
            bounds: List::new(),
            where_clause: None,
            default_type: Some(universe(UniverseLevelExpr::Concrete(1))),
        },
        span: Span::dummy(),
    };
    let mut axiom = verum_ast::decl::AxiomDecl::new(
        ident("law"),
        Expr::literal(Literal::bool(true, Span::dummy())),
        Span::dummy(),
    );
    axiom.return_type = Some(universe(UniverseLevelExpr::Concrete(1)));
    let axiom = ProtocolItem {
        kind: ProtocolItemKind::Axiom(axiom),
        span: Span::dummy(),
    };
    let body = ProtocolBody::new(List::from_iter([item, associated, axiom]));
    for body in [
        TypeDeclBody::Protocol(body.clone()),
        TypeDeclBody::Coinductive(body),
    ] {
        let declaration = type_declaration(body);
        let original_error = validate_source_type_declaration(&declaration).unwrap_err();
        assert!(original_error.contains("Carrier") && original_error.contains("sections"));
        let carrier = source_type_declaration(&declaration).unwrap().unwrap();
        let (TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body)) = &carrier.body else {
            panic!("protocol")
        };
        let ProtocolItemKind::Function { decl, default_impl } = &body.items[0].kind else {
            panic!("method")
        };
        assert!(decl.body.is_none() && default_impl.is_none());
        assert_eq!(body.declared_default_methods.as_slice(), &[verum_common::Text::from("sections")]);
        validate_source_type_declaration(&carrier).unwrap();
        let decoded: TypeDecl =
            serde_json::from_slice(&serde_json::to_vec(&carrier).unwrap()).unwrap();
        assert_eq!(decoded, carrier);
        validate_source_type_declaration(&decoded).unwrap();
        for extra in ["sections", "missing"] {
            let mut malformed = decoded.clone();
            let (TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body)) = &mut malformed.body else {
                panic!("protocol")
            };
            body.declared_default_methods.push(extra.into());
            assert!(validate_source_type_declaration(&malformed).is_err());
        }
        let (TypeDeclBody::Protocol(original) | TypeDeclBody::Coinductive(original)) =
            &declaration.body
        else {
            panic!("protocol")
        };
        assert_eq!(&body.items.as_slice()[1..], &original.items.as_slice()[1..]);
        for into_default in [false, true] {
            let mut malicious = carrier.clone();
            let (TypeDeclBody::Protocol(body) | TypeDeclBody::Coinductive(body)) =
                &mut malicious.body
            else {
                panic!("protocol")
            };
            let ProtocolItemKind::Function { decl, default_impl } = &mut body.items[0].kind else {
                panic!("method")
            };
            let body = Some(FunctionBody::Expr(Expr::literal(Literal::bool(
                true,
                Span::dummy(),
            ))));
            if into_default {
                *default_impl = body;
            } else {
                decl.body = body;
            }
            assert!(
                validate_source_type_declaration(&malicious)
                    .unwrap_err()
                    .contains("Carrier")
            );
        }
    }
}

#[test]
fn nominal_level_binders_in_all_declaration_scopes_refuse() {
    let mut top = type_declaration(TypeDeclBody::Alias(universe(variable("u"))));
    top.generics.push(level("u"));
    let mut variant = Variant::new(ident("Pack"), None, Span::dummy());
    variant.generic_params.push(level("u"));
    let constructor = type_declaration(TypeDeclBody::Inductive(List::from_iter([variant])));
    let mut method = method_item();
    let ProtocolItemKind::Function { decl, .. } = &mut method.kind else {
        panic!("method")
    };
    decl.generics.push(level("u"));
    let method = type_declaration(TypeDeclBody::Protocol(ProtocolBody::new(List::from_iter(
        [method],
    ))));
    let associated = type_declaration(TypeDeclBody::Protocol(ProtocolBody::new(List::from_iter(
        [ProtocolItem {
            kind: ProtocolItemKind::Type {
                name: ident("Item"),
                type_params: List::from_iter([level("u")]),
                bounds: List::new(),
                where_clause: None,
                default_type: None,
            },
            span: Span::dummy(),
        }],
    ))));
    let mut axiom = verum_ast::decl::AxiomDecl::new(
        ident("law"),
        Expr::literal(Literal::bool(true, Span::dummy())),
        Span::dummy(),
    );
    axiom.generics.push(level("u"));
    let axiom = type_declaration(TypeDeclBody::Protocol(ProtocolBody::new(List::from_iter(
        [ProtocolItem {
            kind: ProtocolItemKind::Axiom(axiom),
            span: Span::dummy(),
        }],
    ))));
    for declaration in [top, constructor, method, associated, axiom] {
        assert!(type_declaration_uses_universes(&declaration).unwrap());
        let error = source_type_declaration(&declaration).unwrap_err();
        assert!(
            error.contains("Carrier") && error.contains("level instantiation"),
            "{error}"
        );
        assert!(validate_source_type_declaration(&declaration).is_err());
    }
}

#[test]
fn nominal_carriers_reject_free_wrong_kind_duplicate_rank_two_and_oversize_annotations() {
    let free = type_declaration(TypeDeclBody::Alias(universe(variable("u"))));
    let mut wrong = free.clone();
    wrong.generics.push(ordinary("u"));
    let mut duplicate = type_declaration(TypeDeclBody::Alias(universe(
        UniverseLevelExpr::Concrete(0),
    )));
    duplicate.generics.extend([ordinary("A"), ordinary("A")]);
    let rank_two = type_declaration(TypeDeclBody::Alias(Type::new(
        TypeKind::Rank2Function {
            is_async: false,
            type_params: List::from_iter([ordinary("A")]),
            params: List::new(),
            return_type: Heap::new(universe(UniverseLevelExpr::Concrete(0))),
            contexts: Default::default(),
            calling_convention: None,
            where_clause: None,
        },
        Span::dummy(),
    )));
    let mut expression = UniverseLevelExpr::Concrete(0);
    for _ in 0..200 {
        expression = UniverseLevelExpr::Succ(Heap::new(expression));
    }
    let deep = type_declaration(TypeDeclBody::Alias(universe(expression)));
    for declaration in [free, wrong, duplicate, rank_two, deep] {
        assert!(
            source_type_declaration(&declaration)
                .unwrap_err()
                .contains("Carrier")
        );
        assert!(
            validate_source_type_declaration(&declaration)
                .unwrap_err()
                .contains("Carrier")
        );
    }
    for name in ["", "other.Carrier", "other::Carrier"] {
        let mut declaration = type_declaration(TypeDeclBody::Alias(universe(
            UniverseLevelExpr::Concrete(0),
        )));
        declaration.name = ident(name);
        let error = source_type_declaration(&declaration).unwrap_err();
        assert!(error.contains(format!("`{name}`").as_str()) && error.contains("unqualified"));
        assert!(validate_source_type_declaration(&declaration).is_err());
    }
}

#[test]
fn nominal_detection_and_validation_include_record_defaults_and_variant_constraints() {
    let mut field = RecordField::new(
        Visibility::Public,
        ident("value"),
        Type::new(TypeKind::Int, Span::dummy()),
        Span::dummy(),
    );
    field.default_value = Some(Expr::new(
        ExprKind::TypeExpr(universe(variable("free"))),
        Span::dummy(),
    ));
    let default = type_declaration(TypeDeclBody::Record(List::from_iter([field])));
    let mut variant = Variant::new(ident("Pack"), None, Span::dummy());
    let mut bound = ordinary("F");
    let GenericParamKind::Type { bounds, .. } = &mut bound.kind else {
        panic!("type")
    };
    bounds.push(TypeBound {
        kind: TypeBoundKind::Callable(Type::new(
            TypeKind::Function {
                is_async: false,
                params: List::new(),
                return_type: Heap::new(universe(variable("free"))),
                contexts: Default::default(),
                calling_convention: None,
            },
            Span::dummy(),
        )),
        span: Span::dummy(),
    });
    variant.generic_params.push(bound);
    let variant = type_declaration(TypeDeclBody::Variant(List::from_iter([variant])));
    let mut axiom = verum_ast::decl::AxiomDecl::new(
        ident("law"),
        Expr::literal(Literal::bool(true, Span::dummy())),
        Span::dummy(),
    );
    axiom.return_type = Some(universe(variable("free")));
    let axiom = type_declaration(TypeDeclBody::Protocol(ProtocolBody::new(List::from_iter(
        [ProtocolItem {
            kind: ProtocolItemKind::Axiom(axiom),
            span: Span::dummy(),
        }],
    ))));
    for declaration in [default, variant, axiom] {
        assert!(type_declaration_uses_universes(&declaration).unwrap());
        let error = source_type_declaration(&declaration).unwrap_err();
        assert!(
            error.contains("Carrier") && error.contains("free"),
            "{error}"
        );
    }
}

#[test]
fn nested_callable_contexts_retain_exact_declaration_carriers() {
    let callback = Type::new(TypeKind::Function {
        is_async: true, params: vec![Type::new(TypeKind::Int, Span::dummy())].into(),
        return_type: Heap::new(Type::new(TypeKind::Int, Span::dummy())),
        calling_convention: None,
        contexts: verum_ast::context::ContextList::new(vec![
            verum_ast::context::ContextRequirement::simple(Path::single(ident("Trace")), List::new(), Span::dummy()),
        ].into()),
    }, Span::dummy());
    let nested = Type::new(TypeKind::Tuple(vec![callback].into()), Span::dummy());
    let mut declaration = function();
    declaration.params.push(parameter(nested.clone()));
    let carrier = source_signature(&declaration, false).unwrap().expect("context declaration carrier");
    assert_eq!(carrier.params, declaration.params);
    validate_source_signature(&carrier, false).unwrap();
    let nominal = type_declaration(TypeDeclBody::Alias(nested));
    let nominal_carrier = source_type_declaration(&nominal).unwrap().expect("nested alias carrier");
    assert_eq!(nominal_carrier.body, nominal.body);
    validate_source_type_declaration(&nominal_carrier).unwrap();
}

#[test]
fn explicit_signature_capture_excludes_large_executable_body() {
    let mut declaration = function();
    declaration.is_pure = false;
    declaration.params.push(parameter(Type::new(TypeKind::Int, Span::dummy())));
    let expected = declaration.clone();
    declaration.body = Some(FunctionBody::Expr(Expr::new(
        ExprKind::Literal(Literal::string("x".repeat(2 * 1_048_576).into(), Span::dummy())),
        Span::dummy(),
    )));
    assert!(source_signature(&declaration, false).unwrap().is_none());
    let captured = verum_ast::source_signature::capture_source_signature(&declaration, false).unwrap();
    assert_eq!(captured, expected);
    assert!(declaration.body.is_some());
    validate_source_signature(&captured, false).unwrap();
}

#[test]
fn explicit_signature_capture_preserves_validation_and_size_refusal() {
    let mut unbound = function();
    unbound.return_type = Some(universe(variable("missing")));
    assert!(verum_ast::source_signature::capture_source_signature(&unbound, false).is_err());
    let mut oversized = function();
    oversized.name = ident(&"x".repeat(1_048_577));
    assert!(verum_ast::source_signature::capture_source_signature(&oversized, false).is_err());
}


#[test]
fn ordinary_nominal_bounds_retain_their_source_telescope() {
    let bounds = List::from_iter([TypeBound {
        kind: TypeBoundKind::Protocol(Path::single(ident("P"))),
        span: Span::dummy(),
    }]);
    for kind in [
        GenericParamKind::Type {
            name: ident("T"),
            bounds: bounds.clone(),
            default: None,
        },
        GenericParamKind::HigherKinded {
            name: ident("F"),
            arity: 1,
            bounds: bounds.clone(),
        },
        GenericParamKind::KindAnnotated {
            name: ident("F"),
            kind: verum_ast::ty::KindAnnotation::Type,
            bounds,
        },
    ] {
        let mut declaration = type_declaration(TypeDeclBody::Unit);
        declaration.generics.push(GenericParam {
            kind,
            is_implicit: false,
            span: Span::dummy(),
        });
        let carrier = source_type_declaration(&declaration).unwrap().unwrap();
        let decoded: TypeDecl =
            serde_json::from_slice(&serde_json::to_vec(&carrier).unwrap()).unwrap();
        validate_source_type_declaration(&decoded).unwrap();
        assert_eq!(decoded, declaration);
    }
    let mut unconstrained = type_declaration(TypeDeclBody::Unit);
    unconstrained.generics.push(ordinary("T"));
    assert_eq!(source_type_declaration(&unconstrained).unwrap(), Some(unconstrained.clone()));
}

#[test]
fn ordinary_nominal_where_predicates_survive_source_carrier_roundtrip() {
    let predicate = WherePredicate {
        kind: WherePredicateKind::Type {
            ty: Type::new(TypeKind::Path(Path::single(ident("T"))), Span::dummy()),
            bounds: List::from_iter([TypeBound {
                kind: TypeBoundKind::Protocol(Path::single(ident("P"))),
                span: Span::dummy(),
            }]),
        },
        span: Span::dummy(),
    };
    for meta in [false, true] {
        let mut declaration = type_declaration(TypeDeclBody::Unit);
        declaration.generics.push(ordinary("T"));
        let clause = Some(WhereClause::new(
            List::from_iter([predicate.clone()]),
            Span::dummy(),
        ));
        if meta {
            declaration.meta_where_clause = clause;
        } else {
            declaration.generic_where_clause = clause;
        }
        let carrier = source_type_declaration(&declaration).unwrap().unwrap();
        let decoded: TypeDecl =
            serde_json::from_slice(&serde_json::to_vec(&carrier).unwrap()).unwrap();
        validate_source_type_declaration(&decoded).unwrap();
        assert_eq!(decoded, declaration);
    }
}

#[test]
fn ordinary_nominal_constructors_retain_source_authority() {
    let inner = Type::new(TypeKind::Path(Path::single(ident("T"))), Span::dummy());
    for body in [TypeDeclBody::Unit, TypeDeclBody::Tuple(List::from_single(inner.clone())),
        TypeDeclBody::Newtype(inner.clone()), TypeDeclBody::Record(List::from_single(RecordField::new(
            Visibility::Public, ident("value"), inner, Span::dummy())))] {
        let mut declaration = type_declaration(body);
        declaration.generics.push(ordinary("T"));
        let carried = source_type_declaration(&declaration).unwrap().unwrap();
        assert_eq!(carried, declaration);
        validate_source_type_declaration(&carried).unwrap();
    }
}

#[test]
fn refined_alias_keeps_its_predicate_in_the_declaration_carrier() {
    let refined = Type::new(
        TypeKind::Refined {
            base: Heap::new(Type::new(TypeKind::Int, Span::dummy())),
            predicate: Heap::new(verum_ast::ty::RefinementPredicate::new(
                Expr::literal(Literal::bool(false, Span::dummy())),
                Span::dummy(),
            )),
        },
        Span::dummy(),
    );
    let declaration = type_declaration(TypeDeclBody::Alias(refined));
    let carrier = source_type_declaration(&declaration).unwrap().unwrap();
    let restored: TypeDecl = serde_json::from_slice(&serde_json::to_vec(&carrier).unwrap()).unwrap();
    validate_source_type_declaration(&restored).unwrap();
    assert_eq!(restored, declaration);

    let ordinary = type_declaration(TypeDeclBody::Alias(Type::new(TypeKind::Int, Span::dummy())));
    assert!(source_type_declaration(&ordinary).unwrap().is_none());
}

#[test]
fn callable_bound_payloads_are_validated_and_distinct_from_exact_equations() {
    let callable = Type::new(TypeKind::Function {
        is_async: false, params: List::from_iter([Type::int(Span::dummy())]),
        return_type: Heap::new(Type::int(Span::dummy())), contexts: Default::default(), calling_convention: None,
    }, Span::dummy());
    for kind in [TypeBoundKind::Callable(callable.clone()), TypeBoundKind::Equality(callable)] {
        let bound = TypeBound { kind, span: Span::dummy() };
        let wire = serde_json::to_vec(&bound).unwrap();
        let recovered: TypeBound = serde_json::from_slice(&wire).unwrap();
        assert_eq!(bound, recovered);
    }
    let mut declaration = function();
    let mut parameter = ordinary("F");
    let GenericParamKind::Type { bounds, .. } = &mut parameter.kind else { panic!("type parameter") };
    bounds.push(TypeBound { kind: TypeBoundKind::Callable(Type::int(Span::dummy())), span: Span::dummy() });
    declaration.generics.push(parameter);
    assert!(validate_source_signature(&declaration, false).unwrap_err().to_string()
        .contains("callable bound requires a function signature"));
}

#[test]
fn applied_consuming_receivers_keep_the_constructor_and_bound_parameter_order() {
    use verum_ast::source_signature::{
        checked_consumed_applications, set_checked_consumed_applications,
        signature_constraint_features,
    };
    use verum_ast::ty::{ConsumedApplicationCondition, ConsumedApplicationPart as Part};
    let mut source = function();
    source
        .generics
        .extend([level("u"), ordinary("A"), ordinary("B")]);
    let nominal = |owner: &str, arguments| Part::Nominal {
        owner: owner.into(),
        arguments,
    };
    let condition = ConsumedApplicationCondition {
        receiver: List::from_iter([
            Part::Parameter(2),
            Part::Parameter(1),
            nominal("library.Pair", 2),
            Part::Parameter(2),
            nominal("library.Driver", 2),
        ]),
        protocol: "library.Advance".into(),
        method: "advance".into(),
        arguments: 1,
    };
    set_checked_consumed_applications(&mut source, &[condition.clone(), condition.clone()]);
    let header = source_signature(&source, false).unwrap().unwrap();
    assert!(
        signature_constraint_features(&header)
            .unwrap()
            .consumed_applications
    );
    let bytes = serde_json::to_vec(&header).unwrap();
    let reloaded = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        checked_consumed_applications(&reloaded),
        Some(std::slice::from_ref(&condition))
    );
    validate_source_signature(&reloaded, false).unwrap();
    let mut invalid = List::from_iter([
        List::new(),
        List::from_iter([Part::Parameter(0), nominal("library.Driver", 1)]),
        List::from_iter([Part::Parameter(3), nominal("library.Driver", 1)]),
        List::from_single(Part::Parameter(1)),
        List::from_iter([Part::Parameter(1), nominal("Driver", 1)]),
        List::from_iter([Part::Parameter(1), nominal("library..Driver", 1)]),
        List::from_iter([Part::Parameter(1), nominal("library.Driver", 2)]),
        List::from_iter([
            Part::Parameter(2),
            Part::Parameter(1),
            nominal("library.Driver", 1),
        ]),
        List::from_iter([nominal("library.Scalar", 0), nominal("library.Driver", 1)]),
    ]);
    let nested: List<_> = std::iter::once(Part::Parameter(1))
        .chain(std::iter::repeat_n(nominal("library.Driver", 1), 128))
        .collect();
    invalid.push(nested);
    for receiver in invalid {
        let mut malformed = header.clone();
        set_checked_consumed_applications(
            &mut malformed,
            &[ConsumedApplicationCondition {
                receiver,
                ..condition.clone()
            }],
        );
        assert!(validate_source_signature(&malformed, false).is_err());
    }
    let mut duplicate = header.clone();
    let predicates = &mut duplicate.generic_where_clause.as_mut().unwrap().predicates;
    predicates.push(predicates[0].clone());
    assert!(validate_source_signature(&duplicate, false).is_err());
    let mut misplaced = header.clone();
    misplaced.meta_where_clause = misplaced.generic_where_clause.take();
    assert!(validate_source_signature(&misplaced, false).is_err());
    let mut oversized = List::from_iter(std::iter::repeat_n(Part::Parameter(1), 65_535));
    oversized.push(nominal("library.Wide", u16::MAX));
    let mut capped = header;
    set_checked_consumed_applications(
        &mut capped,
        &[ConsumedApplicationCondition {
            receiver: oversized,
            ..condition
        }],
    );
    assert!(validate_source_signature(&capped, false).is_err());
}

#[test]
fn t5591_json_nesting_depth_guard_enforces_exact_boundary_and_ignores_strings() {
    use verum_ast::source_implementation::json_nesting_depth_within;

    let ok_128 = format!("{}{}", "[".repeat(128), "]".repeat(128));
    assert!(json_nesting_depth_within(ok_128.as_bytes(), 128));
    let fail_129 = format!("{}{}", "[".repeat(129), "]".repeat(129));
    assert!(!json_nesting_depth_within(fail_129.as_bytes(), 128));
    // Braces/brackets inside JSON string literals (including escaped quotes) must not count.
    let string_braces = format!(
        r#"{{"payload":"{}\"{}"}}"#,
        "{".repeat(256),
        "[".repeat(256)
    );
    assert!(json_nesting_depth_within(string_braces.as_bytes(), 128));
}

#[test]
fn explicit_evidence_keeps_variance_and_depth_without_materializing_names() {
    use verum_ast::source_signature::{
        NominalPureOutputs, can_supply_nominal_pure_output, needs_pure_write_evidence,
    };
    let mut f = function();
    f.is_pure = false;
    let pure = Type::new(TypeKind::PureCallable(Heap::new(callable_universe())), Span::dummy());
    f.params.push(parameter(pure.clone()));
    assert!(!needs_pure_write_evidence(&f));
    f.return_type = Some(pure);
    assert!(needs_pure_write_evidence(&f));

    // A path hidden by the type binder still consumes one type node.
    f.params.clear();
    f.generics.push(ordinary("T"));
    let bindings = Default::default();
    let catalog = NominalPureOutputs::new(&bindings, true);
    for (layers, exceeded) in [(127, false), (128, true)] {
        let mut ty = Type::new(TypeKind::Path(Path::single(ident("T"))), Span::dummy());
        for _ in 0..layers {
            ty = Type::new(
                TypeKind::Reference { mutable: true, inner: Heap::new(ty) },
                Span::dummy(),
            );
        }
        f.return_type = Some(ty);
        assert!(!can_supply_nominal_pure_output(&f));
        assert_eq!(needs_pure_write_evidence(&f), exceeded);
        assert_eq!(catalog.check("lib", &f, None, false).is_err(), exceeded);
    }
}

#[test]
fn nominal_keys_follow_declaring_scope_and_exact_parameter_segments() {
    use verum_ast::{source_signature::NominalPureOutputs, ty::PathSegment};
    use verum_common::{OrderedMap, Text};
    let path = |name: &str| {
        let parts = name.split('.').map(|s| PathSegment::Name(ident(s))).collect();
        Type::new(TypeKind::Path(Path::new(parts, Span::dummy())), Span::dummy())
    };
    let mut bindings = OrderedMap::new();
    for (scope, target) in [("client", "other.Leaf"), ("lib", "lib.Leaf")] {
        let mut local = OrderedMap::new();
        local.insert(Text::from("Tag"), Some(Text::from(target)));
        bindings.insert(Text::from(scope), local);
    }
    let mut catalog = NominalPureOutputs::new(&bindings, true);
    let mut f = function();
    f.generics.push(ordinary("T"));
    let pure = Type::new(TypeKind::PureCallable(Heap::new(callable_universe())), Span::dummy());
    catalog.add_archived_storage("lib.Leaf".into(), List::from_single(pure), List::new(), true);
    catalog.add_archived_storage(
        "lib.Container".into(),
        List::from_iter([path("T"), path("T.Item"), path("Tag")]),
        List::from_single("T".into()),
        true,
    );
    for _ in 0..2 {
        for name in ["T", "T.Item"] {
            f.return_type = Some(path(name));
            catalog.check("client", &f, None, false).unwrap();
        }
        f.return_type = Some(path("Tag"));
        assert!(catalog.check("client", &f, None, false).is_err());
        catalog.add_archived_storage("other.Leaf".into(), List::new(), List::new(), true);
        catalog.check("client", &f, None, false).unwrap();
        f.return_type = Some(path("lib.Container"));
        assert!(catalog.check("client", &f, None, false).is_err());
        catalog.add_archived_storage("other.Leaf".into(), List::new(), List::new(), false);
    }
}

#[test]
fn nominal_shapes_preserve_direction_scope_and_receiver_on_reuse() {
    use verum_ast::source_signature::NominalPureOutputs;
    use verum_common::{OrderedMap, Text};
    let path = |name: &str| Type::new(TypeKind::Path(Path::single(ident(name))), Span::dummy());
    let mut bindings = OrderedMap::new();
    for (owner, target) in [
        ("client", Some("lib.Carrier")),
        ("scalar", Some("other.Carrier")),
        ("blocked", None),
    ] {
        let mut scope = OrderedMap::new();
        scope.insert(Text::from("Alias"), target.map(Text::from));
        bindings.insert(Text::from(owner), scope);
    }
    let pure = Type::new(TypeKind::PureCallable(Heap::new(callable_universe())), Span::dummy());
    let carrier = type_declaration(TypeDeclBody::Alias(pure));
    let scalar = type_declaration(TypeDeclBody::Unit);
    let mut catalog = NominalPureOutputs::new(&bindings, true);
    catalog.add("lib.Carrier".into(), &carrier);
    catalog.add("other.Carrier".into(), &scalar);
    catalog.add("blocked.Alias".into(), &carrier);

    let mut input = function();
    input.params.push(parameter(path("Alias")));
    let mut output = function();
    output.return_type = Some(path("Alias"));
    let mut write = function();
    write.params.push(parameter(Type::new(
        TypeKind::Reference { mutable: true, inner: Heap::new(path("Alias")) },
        Span::dummy(),
    )));
    let mut receiver = function();
    receiver.return_type = Some(path("Self"));
    catalog
        .checks()
        .check_with_receiver("scalar", &output, || panic!("no Self path"), false)
        .unwrap();
    // Self can first occur inside a stored representation. Reusing its
    // shape must still consult the receiver of this particular call.
    let indirect = type_declaration(TypeDeclBody::Alias(path("Self")));
    catalog.add("client.Indirect".into(), &indirect);
    let mut wrapped = function();
    wrapped.return_type = Some(path("Indirect"));
    let mut checks = catalog.checks();
    for _ in 0..2 {
        catalog.check("client", &input, None, false).unwrap();
        assert!(catalog.check("client", &output, None, false).is_err());
        assert!(catalog.check("client", &write, None, false).is_err());
        catalog.check("scalar", &output, None, false).unwrap();
        catalog.check("blocked", &output, None, false).unwrap();
        catalog.check("client", &receiver, Some("other.Carrier"), false).unwrap();
        assert!(catalog.check("client", &receiver, Some("lib.Carrier"), false).is_err());
        for (target, accepted) in [("other.Carrier", true), ("lib.Carrier", false)] {
            assert_eq!(
                checks
                    .check_with_receiver("client", &wrapped, || Some(("", target)), false)
                    .is_ok(),
                accepted
            );
        }
    }

    // Publishing a new declaration invalidates precisely its local shape.
    catalog.add("lib.Carrier".into(), &scalar);
    catalog.check("client", &output, None, false).unwrap();
}

#[test]
fn archived_nominal_cycles_recheck_replaced_and_incomplete_storage() {
    use verum_ast::source_signature::NominalPureOutputs;
    let path = |name: &str| Type::new(TypeKind::Path(Path::single(ident(name))), Span::dummy());
    let bindings = Default::default();
    let mut catalog = NominalPureOutputs::new(&bindings, true);
    let mut output = function();
    output.return_type = Some(path("Outer"));
    catalog.add_archived_storage("lib.Outer".into(), List::from_single(path("Inner")), List::new(), true);
    for complete in [true, false, true] {
        catalog.add_archived_storage("lib.Inner".into(), List::from_single(path("Outer")), List::new(), complete);
        for _ in 0..2 {
            assert_eq!(catalog.check("lib", &output, None, false).is_ok(), complete);
        }
    }
}

#[test]
fn nominal_session_restarts_traversal_after_rejection_and_wide_signatures() {
    use verum_ast::source_signature::NominalPureOutputs;
    let path = |name: &str| Type::new(TypeKind::Path(Path::single(ident(name))), Span::dummy());
    let bindings = Default::default();
    let mut catalog = NominalPureOutputs::new(&bindings, true);
    // Both branches fail. Whichever is visited first leaves another pending.
    for name in ["lib.Left", "lib.Right"] {
        catalog.add_archived_storage(name.into(), List::new(), List::new(), false);
    }
    let mut bad = function();
    bad.return_type = Some(path("Left"));
    bad.params.push(parameter(path("Right")));
    let mut good = function();
    good.return_type = Some(path("Local"));
    let mut wide = function();
    for i in 0..256 {
        wide.params.push(parameter(path(&format!("T{i}"))));
    }
    let mut deep = function();
    let mut nested = path("Local");
    for _ in 0..128 {
        nested = Type::new(
            TypeKind::Reference {
                mutable: false,
                inner: Heap::new(nested),
            },
            Span::dummy(),
        );
    }
    deep.return_type = Some(nested);
    let empty = function();
    let mut checks = catalog.checks();
    for _ in 0..2 {
        for (f, accepted) in [
            (&bad, false),
            (&bad, false),
            (&good, true),
            (&deep, false),
            (&good, true),
            (&wide, true),
            (&bad, false),
            (&empty, true),
        ] {
            assert_eq!(
                checks.check_with_receiver("lib", f, || None, false).is_ok(),
                accepted
            );
        }
    }
}

#[test]
fn nominal_session_requalifies_self_and_missing_foreign_providers() {
    use verum_ast::source_signature::NominalPureOutputs;
    use verum_common::{OrderedMap, Text};
    let mut bindings = OrderedMap::new();
    let mut scope = OrderedMap::new();
    scope.insert(Text::from("Leaf"), Some(Text::from("foreign.Leaf")));
    bindings.insert(Text::from("client"), scope);
    let mut catalog = NominalPureOutputs::new(&bindings, true);
    catalog.add_archived_storage("a.lib.Node".into(), List::new(), List::new(), false);
    catalog.add_archived_storage("b.lib.Node".into(), List::new(), List::new(), true);
    let mut checks = catalog.checks();
    let mut f = function();
    f.return_type = Some(Type::new(
        TypeKind::Path(Path::single(ident("Self"))),
        Span::dummy(),
    ));
    for (owner, name, accepted) in [
        ("a.lib", "lib.Node", false),
        ("b.lib", "Node", true),
        ("a.lib", "a.lib.Node", false),
        ("b.lib", "lib.Node", true),
    ] {
        assert_eq!(
            checks
                .check_with_receiver("client", &f, || Some((owner, name)), false)
                .is_ok(),
            accepted
        );
    }
    f.return_type = Some(Type::new(
        TypeKind::Path(Path::single(ident("Leaf"))),
        Span::dummy(),
    ));
    for (owner, accepted) in [("client", false), ("local", true), ("client", false)] {
        assert_eq!(
            checks
                .check_with_receiver(owner, &f, || None, false)
                .is_ok(),
            accepted
        );
    }
}
