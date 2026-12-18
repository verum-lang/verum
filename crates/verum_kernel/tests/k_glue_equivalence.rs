use verum_ast::{Expr, ExprKind, FunctionBody, ItemKind, TypeKind, pattern::PatternKind};
use verum_common::{FileId, Heap};
use verum_fast_parser::FastParser;
use verum_kernel::{
    AxiomRegistry, Context, CoreTerm, FaceFormula, KernelError, UniverseLevel, normalize,
    total_glue::{GlueEquivalence, GlueError, GlueHalfAdjoint, GlueIndex},
    verify_full,
};

fn v(name: &str) -> CoreTerm {
    CoreTerm::Var(name.into())
}

fn lam(x: &str, a: &CoreTerm, body: CoreTerm) -> CoreTerm {
    CoreTerm::Lam {
        binder: x.into(),
        domain: Heap::new(a.clone()),
        body: Heap::new(body),
    }
}

fn app(f: &CoreTerm, x: CoreTerm) -> CoreTerm {
    CoreTerm::App(Heap::new(f.clone()), Heap::new(x))
}

fn refl(t: CoreTerm) -> CoreTerm {
    CoreTerm::Refl(Heap::new(t))
}

fn context() -> Context {
    Context::new()
        .extend("A".into(), CoreTerm::Universe(UniverseLevel::Concrete(0)))
        .extend("x".into(), v("A"))
        .extend("y".into(), v("A"))
}

fn index<'a>(a: &'a CoreTerm, id: &'a CoreTerm, face: &'a FaceFormula) -> GlueIndex<'a> {
    GlueIndex {
        carrier: a,
        fiber: a,
        forward: id,
        inverse: id,
        face,
    }
}

// Fixture reader for this one explicit record in the standard library. No
// name matching or source trust is delegated to the kernel. In particular,
// read each actual field, including the nested maps and all proof bodies.
fn record<'a>(expr: &'a Expr, ty: &str) -> impl Fn(&str) -> &'a Expr {
    let ExprKind::Record {
        path,
        fields,
        base: None,
    } = &expr.kind
    else {
        panic!("expected explicit record")
    };
    assert_eq!(path.as_ident().unwrap().as_str(), ty);
    assert_eq!(fields.len(), 5);
    move |name| {
        let field = fields.iter().find(|f| f.name.as_str() == name).unwrap();
        assert!(field.attributes.is_empty());
        field.value.as_ref().unwrap()
    }
}

fn field_term(expr: &Expr, ty: &CoreTerm) -> CoreTerm {
    let ExprKind::Closure {
        params,
        body,
        async_: false,
        contexts,
        return_type: None,
        ..
    } = &expr.kind
    else {
        panic!("expected simple lambda")
    };
    assert!(contexts.is_empty());
    let [p] = params.as_slice() else {
        panic!("expected unary lambda")
    };
    let PatternKind::Ident {
        name,
        mutable: false,
        by_ref: false,
        subpattern: None,
    } = &p.pattern.kind
    else {
        panic!("expected lexical binder")
    };
    let TypeKind::Path(domain) = &p.ty.as_ref().unwrap().kind else {
        panic!("expected declared domain")
    };
    let mut tail = body.as_ref();
    let mut applications = 0;
    while let ExprKind::Call {
        func,
        type_args,
        args,
    } = &tail.kind
    {
        assert!(type_args.is_empty());
        assert!(
            matches!(&func.kind,ExprKind::Path(path) if path.as_ident().is_some_and(|id| id.as_str()=="refl"))
        );
        let [arg] = args.as_slice() else {
            panic!("expected one argument")
        };
        applications += 1;
        assert!(applications <= 2);
        tail = arg;
    }
    let ExprKind::Path(point) = &tail.kind else {
        panic!("expected point")
    };
    let mut result = v(point.as_ident().unwrap().as_str());
    for _ in 0..applications {
        result = refl(result);
    }
    assert_eq!(domain.as_ident().unwrap().as_str(), "A");
    lam(name.as_str(), ty, result)
}

fn identity_from_source(ty: &CoreTerm) -> GlueEquivalence {
    let field_term = |expr: &Expr| field_term(expr, ty);
    let module = FastParser::new()
        .parse_module_str(include_str!("../../../core/math/hott.vr"), FileId::new(1))
        .unwrap();
    let body = |name: &str| {
        let f = module
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Function(f) if f.name.as_str() == name => Some(f),
                _ => None,
            })
            .unwrap();
        let Some(FunctionBody::Block(block)) = &f.body else {
            panic!("expected function block")
        };
        assert!(block.stmts.is_empty());
        block.expr.as_deref().unwrap()
    };
    assert!(
        matches!(&body("refl").kind,ExprKind::MetaFunction {name,args,..}
        if name.as_str().trim_start_matches('@')=="builtin_refl"
        && matches!(args.as_slice(),[arg] if matches!(&arg.kind,ExprKind::Path(p) if p.as_ident().is_some_and(|n| n.as_str()=="x"))))
    );
    let e = record(body("equiv_id"), "Equiv");
    let p = record(e("proof"), "IsEquiv");
    GlueEquivalence {
        forward: field_term(e("forward")),
        backward: field_term(e("backward")),
        fwd: field_term(e("fwd")),
        bwd: field_term(e("bwd")),
        proof: GlueHalfAdjoint {
            forward: field_term(p("forward")),
            inverse: field_term(p("inverse")),
            section: field_term(p("section")),
            retraction: field_term(p("retraction")),
            coherence: field_term(p("coherence")),
        },
    }
}

#[test]
fn stdlib_specialization_projects_both_points_and_accepts_convertible_aliases() {
    let a = v("A");
    let mut eq = identity_from_source(&a);
    let id = lam("z", &a, v("z"));
    eq.fwd = lam("renamed", &a, app(&id, v("renamed")));
    let face = FaceFormula::at_one("i");
    let ctx = context().extend_dimension("i".into()).unwrap();
    let selected = index(&a, &id, &face);
    assert!(matches!(
        selected.unglue_from_equivalence(&ctx, &eq),
        Err(GlueError::PartialFace)
    ));
    let local = ctx.assume_face(&face).unwrap();
    let projection = selected.unglue_from_equivalence(&local, &eq).unwrap();
    for name in ["x", "y"] {
        let projected = app(&projection, v(name));
        verify_full(&local, &projected, &a, &AxiomRegistry::new()).unwrap();
        assert_eq!(normalize(&projected), v(name));
    }
}

#[test]
fn matching_at_one_point_never_authenticates_any_of_the_six_maps() {
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let face = FaceFormula::top();
    let ctx = context();
    let selected = index(&a, &id, &face);
    let replacement = lam("z", &a, v("x"));
    assert_eq!(normalize(&app(&replacement, v("x"))), v("x"));
    let mut eq = identity_from_source(&a);
    selected.unglue_from_equivalence(&ctx, &eq).unwrap();
    for (i, name) in [
        "forward",
        "backward",
        "fwd",
        "bwd",
        "proof.forward",
        "proof.inverse",
    ]
    .into_iter()
    .enumerate()
    {
        fn slot(e: &mut GlueEquivalence, i: usize) -> &mut CoreTerm {
            match i {
                0 => &mut e.forward,
                1 => &mut e.backward,
                2 => &mut e.fwd,
                3 => &mut e.bwd,
                4 => &mut e.proof.forward,
                _ => &mut e.proof.inverse,
            }
        }
        let saved = std::mem::replace(slot(&mut eq, i), replacement.clone());
        assert!(
            matches!(selected.unglue_from_equivalence(&ctx,&eq),Err(GlueError::EquivalenceField {field,source:KernelError::TypeMismatch {..}}) if field==name),
            "field {i}"
        );
        *slot(&mut eq, i) = saved;
    }
}

#[test]
fn generic_section_retraction_and_triangle_are_independently_obligatory() {
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let face = FaceFormula::top();
    let ctx = context();
    let selected = index(&a, &id, &face);
    let mut eq = identity_from_source(&a);
    let stale = lam("z", &a, refl(v("x")));
    let section = std::mem::replace(&mut eq.proof.section, stale.clone());
    assert!(
        matches!(selected.unglue_from_equivalence(&ctx,&eq),Err(GlueError::EquivalenceField {field,source:KernelError::TypeMismatch {..}}) if field=="proof.section")
    );
    eq.proof.section = section;
    let retraction = std::mem::replace(&mut eq.proof.retraction, stale);
    assert!(
        matches!(selected.unglue_from_equivalence(&ctx,&eq),Err(GlueError::EquivalenceField {field,source:KernelError::TypeMismatch {..}}) if field=="proof.retraction")
    );
    eq.proof.retraction = retraction;
    // A well-typed neutral 2-cell need not compute to the canonical cell.
    let ty = verum_kernel::infer(&ctx, &eq.proof.coherence, &AxiomRegistry::new()).unwrap();
    let ctx = ctx.extend("other".into(), ty.clone());
    eq.proof.coherence = v("other");
    verify_full(&ctx, &eq.proof.coherence, &ty, &AxiomRegistry::new()).unwrap();
    assert!(
        matches!(selected.unglue_from_equivalence(&ctx,&eq),Err(GlueError::EquivalenceField {field,source:KernelError::TypeMismatch {..}}) if field=="proof.coherence")
    );
}

#[test]
fn no_fresh_binder_capture_or_unbounded_traversal_in_source_fields() {
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let face = FaceFormula::top();
    let ctx = context();
    let selected = index(&a, &id, &face);
    let mut eq = identity_from_source(&a);
    eq.bwd = lam("z", &a, v("_kernel_unglue_0"));
    assert!(matches!(
        selected.unglue_from_equivalence(&ctx, &eq),
        Err(GlueError::EquivalenceField {
            field: "bwd",
            source: KernelError::UnboundVariable(_)
        })
    ));
    for _ in 0..4096 {
        eq.bwd = app(&id, eq.bwd);
    }
    assert!(matches!(
        selected.unglue_from_equivalence(&ctx, &eq),
        Err(GlueError::UnsupportedTerm)
    ));
    while let CoreTerm::App(_, arg) = eq.bwd {
        eq.bwd = *arg;
    }
}

#[test]
fn a_nested_map_at_another_family_index_is_rejected() {
    let family = CoreTerm::Pi {
        binder: "index".into(),
        domain: Heap::new(v("A")),
        codomain: Heap::new(CoreTerm::Universe(UniverseLevel::Concrete(0))),
    };
    let ctx = context().extend("T".into(), family);
    let tx = app(&v("T"), v("x"));
    let ty = app(&v("T"), v("y"));
    let face = FaceFormula::top();
    let id = lam("u", &tx, v("u"));
    let selected = index(&tx, &id, &face);
    let mut eq = identity_from_source(&tx);
    selected.unglue_from_equivalence(&ctx, &eq).unwrap();
    eq.proof.inverse = lam("u", &ty, v("u"));
    assert!(matches!(
        selected.unglue_from_equivalence(&ctx, &eq),
        Err(GlueError::EquivalenceField {
            field: "proof.inverse",
            source: KernelError::TypeMismatch { .. }
        })
    ));
}
