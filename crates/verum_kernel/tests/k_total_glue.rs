use verum_common::{Heap, Text};
use verum_kernel::{
    AxiomRegistry, Context, CoreTerm, FaceFormula, KernelError, UniverseLevel, normalize,
    total_glue::{GlueError, GlueIndex},
    verify_full,
};

fn var(name: &str) -> CoreTerm {
    CoreTerm::Var(Text::from(name))
}

fn universe(n: u32) -> CoreTerm {
    CoreTerm::Universe(UniverseLevel::Concrete(n))
}

fn app(f: &CoreTerm, arg: CoreTerm) -> CoreTerm {
    CoreTerm::App(Heap::new(f.clone()), Heap::new(arg))
}

fn lam(name: &str, ty: &CoreTerm, body: CoreTerm) -> CoreTerm {
    CoreTerm::Lam {
        binder: Text::from(name),
        domain: Heap::new(ty.clone()),
        body: Heap::new(body),
    }
}

fn identity<'a>(face: &'a FaceFormula, ty: &'a CoreTerm, id: &'a CoreTerm) -> GlueIndex<'a> {
    GlueIndex {
        face,
        carrier: ty,
        fiber: ty,
        forward: id,
        inverse: id,
    }
}

#[test]
fn closed_elimination_replays_and_projects_the_checked_graph() {
    let ctx = Context::new();
    let face = FaceFormula::top();
    let t = universe(1);
    let a = app(&lam("U", &universe(2), var("U")), t.clone());
    let f = lam("t", &t, app(&lam("u", &t, var("u")), var("t")));
    let g = lam("x", &a, var("x"));
    let index = GlueIndex {
        face: &face,
        carrier: &a,
        fiber: &t,
        forward: &f,
        inverse: &g,
    };
    let point = universe(0);
    let base = app(&f, point.clone());
    let glued = index.introduce(&ctx, &point, &base).unwrap();
    let term = glued.unglue(index).unwrap();
    let registry = AxiomRegistry::new();
    verify_full(&ctx, &term, &a, &registry).unwrap();
    assert_eq!(normalize(&term), point);
    verify_full(&ctx, &normalize(&term), &a, &registry).unwrap();
    // Replacing the projected point without updating the boundary must
    // invalidate the ordinary kernel term, independently of the constructor.
    let CoreTerm::App(elim, mut graph) = term else {
        panic!("missing projection")
    };
    let CoreTerm::Pair(point, _) = &mut *graph else {
        panic!("missing graph")
    };
    **point = a.clone();
    assert!(verify_full(&ctx, &CoreTerm::App(elim, graph), &a, &registry).is_err());
}

#[test]
fn face_must_be_scoped_entailed_and_nonvacuous() {
    let ctx = Context::new().extend(Text::from("i"), universe(0));
    let face = FaceFormula::at_one("i");
    let a = universe(1);
    let id = lam("x", &a, var("x"));
    let index = identity(&face, &a, &id);
    let run = |ctx: &Context| index.introduce(ctx, &universe(0), &universe(0)).map(|_| ());
    assert!(matches!(
        run(&ctx),
        Err(GlueError::Kernel(KernelError::UnboundDimension(_)))
    ));
    let ctx = ctx.extend_dimension(Text::from("i")).unwrap();
    let bot = FaceFormula::bottom();
    assert!(matches!(
        identity(&bot, &a, &id).introduce(&ctx, &universe(0), &universe(0)),
        Err(GlueError::PartialFace)
    ));
    assert!(matches!(run(&ctx), Err(GlueError::PartialFace)));
    let assumed = ctx.assume_face(&face).unwrap();
    run(&assumed).unwrap();
    let false_ctx = assumed.assume_face(&FaceFormula::at_zero("i")).unwrap();
    assert!(matches!(run(&false_ctx), Err(GlueError::EmptyContext)));
}

fn locals() -> Context {
    Context::new()
        .extend(Text::from("A"), universe(0))
        .extend(Text::from("x"), var("A"))
        .extend(Text::from("y"), var("A"))
}

#[test]
fn matching_one_point_cannot_establish_a_generic_inverse() {
    let ctx = locals();
    let face = FaceFormula::top();
    let a = var("A");
    let x = var("x");
    let id = lam("z", &a, var("z"));
    let constant = lam("z", &a, x.clone());
    let index = identity(&face, &a, &id);
    let wrong_domain = lam("z", &universe(0), x.clone());
    for bad in [
        GlueIndex {
            forward: &constant,
            ..index
        },
        GlueIndex {
            inverse: &constant,
            ..index
        },
        GlueIndex {
            inverse: &wrong_domain,
            ..index
        },
        GlueIndex {
            forward: &wrong_domain,
            ..index
        },
    ] {
        assert!(matches!(
            bad.introduce(&ctx, &x, &x),
            Err(GlueError::Kernel(KernelError::TypeMismatch { .. }))
        ));
    }
    assert!(matches!(
        index.introduce(&ctx, &x, &var("y")),
        Err(GlueError::Kernel(KernelError::TypeMismatch { .. }))
    ));
    let glued = index.introduce(&ctx, &x, &x).unwrap();
    assert!(matches!(
        glued.unglue(GlueIndex {
            inverse: &constant,
            ..index
        }),
        Err(GlueError::IndexMismatch)
    ));
}

#[test]
fn replay_rejects_a_same_typed_replacement_with_a_stale_boundary() {
    let ctx = locals();
    let face = FaceFormula::top();
    let a = var("A");
    let x = var("x");
    let id = lam("z", &a, var("z"));
    let index = identity(&face, &a, &id);
    let term = index
        .introduce(&ctx, &x, &x)
        .unwrap()
        .unglue(index)
        .unwrap();
    let CoreTerm::App(elim, mut graph) = term else {
        panic!("missing projection")
    };
    let CoreTerm::Pair(point, _) = &mut *graph else {
        panic!("missing graph")
    };
    **point = var("y");
    let registry = AxiomRegistry::new();
    verify_full(&ctx, point, &a, &registry).unwrap();
    assert!(matches!(
        verify_full(&ctx, &CoreTerm::App(elim, graph), &a, &registry),
        Err(KernelError::TypeMismatch { .. })
    ));
}

#[test]
fn expected_types_and_arbitrary_glue_terms_do_not_supply_evidence() {
    let ctx = locals();
    let face = FaceFormula::top();
    let a = var("A");
    let x = var("x");
    let id = lam("z", &a, var("z"));
    let index = identity(&face, &a, &id);
    let high = universe(0);
    assert!(matches!(
        GlueIndex {
            fiber: &high,
            ..index
        }
        .unglue_function(&ctx),
        Err(GlueError::Universe)
    ));
    assert!(matches!(
        GlueIndex {
            fiber: &high,
            ..index
        }
        .introduce(&ctx, &x, &x),
        Err(GlueError::Universe)
    ));
    let missing = var("_kernel_glue_0");
    assert!(matches!(
        index.introduce(&ctx, &x, &missing),
        Err(GlueError::Kernel(KernelError::UnboundVariable(_)))
    ));
    let unverified = CoreTerm::Glue {
        carrier: Heap::new(a.clone()),
        phi: Heap::new(var("top")),
        fiber: Heap::new(a.clone()),
        equiv: Heap::new(id.clone()),
    };
    assert!(matches!(
        GlueIndex {
            fiber: &unverified,
            ..index
        }
        .unglue_function(&ctx),
        Err(GlueError::UnsupportedTerm)
    ));
    assert!(matches!(
        index.introduce(&ctx, &unverified, &x),
        Err(GlueError::UnsupportedTerm)
    ));
}

#[test]
fn dependent_fiber_and_face_are_both_part_of_the_index() {
    let face = FaceFormula::at_zero("i");
    let other = FaceFormula::at_one("j");
    let family = CoreTerm::Pi {
        binder: Text::from("p"),
        domain: Heap::new(var("A")),
        codomain: Heap::new(universe(0)),
    };
    let ti = app(&var("T"), var("i"));
    let tj = app(&var("T"), var("j"));
    let ctx = locals()
        .extend_dimension(Text::from("i"))
        .unwrap()
        .extend_dimension(Text::from("j"))
        .unwrap()
        .assume_face(&face.and(&other))
        .unwrap()
        .extend(Text::from("T"), family)
        .extend(Text::from("i"), var("A"))
        .extend(Text::from("j"), var("A"))
        .extend(Text::from("_kernel_glue_0"), ti.clone())
        .extend(Text::from("v"), tj.clone());
    let t = var("_kernel_glue_0");
    let id_i = lam("z", &ti, var("z"));
    let id_j = lam("z", &tj, var("z"));
    let index = identity(&face, &ti, &id_i);
    let eliminate = index.unglue_function(&ctx).unwrap();
    let axioms = AxiomRegistry::new();
    verify_full(&ctx, &app(&eliminate, t.clone()), &ti, &axioms).unwrap();
    assert!(matches!(
        verify_full(&ctx, &app(&eliminate, var("v")), &ti, &axioms),
        Err(KernelError::TypeMismatch { .. })
    ));
    assert!(matches!(
        index.introduce(&ctx, &var("v"), &t),
        Err(GlueError::Kernel(KernelError::TypeMismatch { .. }))
    ));
    let glued = index.introduce(&ctx, &t, &t).unwrap();
    assert_eq!(normalize(&glued.unglue(index).unwrap()), t);
    for bad in [
        GlueIndex {
            face: &other,
            ..index
        },
        GlueIndex {
            fiber: &tj,
            ..index
        },
        identity(&face, &tj, &id_j),
    ] {
        assert!(matches!(glued.unglue(bad), Err(GlueError::IndexMismatch)));
    }
}

#[test]
fn reject_deep_terms_before_recursive_typing_or_cloning() {
    let ctx = locals();
    let face = FaceFormula::top();
    let a = var("A");
    let id = lam("z", &a, var("z"));
    let index = identity(&face, &a, &id);
    let mut deep = var("x");
    for _ in 0..4096 {
        deep = app(&id, deep);
    }
    assert!(matches!(
        index.introduce(&ctx, &deep, &var("x")),
        Err(GlueError::UnsupportedTerm)
    ));
    // Tear down the adversarial input iteratively, too.
    while let CoreTerm::App(_, arg) = deep {
        deep = *arg;
    }
}

#[test]
fn neutral_unglue_binds_an_arbitrary_point_without_an_ambient_element() {
    let ctx = Context::new().extend("A".into(), universe(0));
    let face = FaceFormula::top();
    let a = var("A");
    let fiber = app(&lam("U", &universe(0), var("U")), a.clone());
    let forward = lam("t", &fiber, app(&lam("u", &a, var("u")), var("t")));
    let inverse = lam("a", &a, var("a"));
    let index = GlueIndex {
        face: &face,
        carrier: &a,
        fiber: &fiber,
        forward: &forward,
        inverse: &inverse,
    };
    let term = index.unglue_function(&ctx).unwrap();
    let goal = CoreTerm::Pi {
        binder: "argument".into(),
        domain: Heap::new(fiber.clone()),
        codomain: Heap::new(a.clone()),
    };
    let axioms = AxiomRegistry::new();
    verify_full(&ctx, &term, &goal, &axioms).unwrap();
    assert!(verify_full(&ctx, &term, &a, &axioms).is_err());
    let target = ctx
        .extend("x".into(), a.clone())
        .extend("y".into(), a.clone());
    for name in ["x", "y"] {
        let projection = app(&term, var(name));
        verify_full(&target, &projection, &a, &axioms).unwrap();
        assert_eq!(normalize(&projection), var(name));
    }
    let wrong = app(&term, universe(0));
    assert!(verify_full(&target, &wrong, &a, &axioms).is_err());

    // Independently replay a changed graph with its original boundary.
    let mut stale = term;
    let CoreTerm::Lam { body, .. } = &mut stale else {
        panic!("missing binder")
    };
    let CoreTerm::App(_, pair) = &mut **body else {
        panic!("missing projection")
    };
    let CoreTerm::Pair(point, _) = &mut **pair else {
        panic!("missing graph")
    };
    **point = var("y");
    assert!(verify_full(&target, &stale, &goal, &axioms).is_err());
}

#[test]
fn neutral_unglue_checks_the_face_before_admitting_its_fiber() {
    let a = var("A");
    let ctx = Context::new().extend("A".into(), universe(0));
    let face = FaceFormula::at_one("i");
    let id = lam("x", &a, var("x"));
    let index = identity(&face, &a, &id);
    assert!(matches!(
        index.unglue_function(&ctx),
        Err(GlueError::Kernel(KernelError::UnboundDimension(_)))
    ));
    let open = ctx.extend_dimension("i".into()).unwrap();
    assert!(matches!(
        index.unglue_function(&open),
        Err(GlueError::PartialFace)
    ));
    let restricted = open.assume_face(&face).unwrap();
    index.unglue_function(&restricted).unwrap();
    let impossible = restricted.assume_face(&FaceFormula::at_zero("i")).unwrap();
    assert!(matches!(
        index.unglue_function(&impossible),
        Err(GlueError::EmptyContext)
    ));
}

#[test]
fn neutral_unglue_rejects_non_inverse_maps_and_unknown_names() {
    let a = var("A");
    let ctx = locals().extend("B".into(), universe(0));
    let face = FaceFormula::top();
    let id = lam("x", &a, var("x"));
    let index = identity(&face, &a, &id);
    let constant = lam("z", &a, var("x"));
    let unbound = lam("z", &a, var("_kernel_unglue_0"));
    for bad in [
        GlueIndex {
            inverse: &constant,
            ..index
        },
        GlueIndex {
            forward: &constant,
            ..index
        },
        GlueIndex {
            fiber: &var("B"),
            ..index
        },
        GlueIndex {
            carrier: &var("B"),
            ..index
        },
    ] {
        assert!(matches!(
            bad.unglue_function(&ctx),
            Err(GlueError::Kernel(_))
        ));
    }

    assert!(matches!(
        GlueIndex { forward: &unbound, ..index }.unglue_function(&ctx),
        Err(GlueError::Kernel(KernelError::UnboundVariable(name))) if name.as_str() == "_kernel_unglue_0"
    ));

    let capture = ctx.extend("_kernel_unglue_0".into(), a.clone());
    let term = index.unglue_function(&capture).unwrap();
    let CoreTerm::Lam { binder, .. } = &term else {
        panic!("missing binder")
    };
    assert_ne!(binder.as_str(), "_kernel_unglue_0");
    assert_eq!(normalize(&app(&term, var("y"))), var("y"));
}

#[test]
fn neutral_unglue_bounds_indices_before_freshening_or_cloning() {
    let ctx = Context::new().extend("A".into(), universe(0));
    let face = FaceFormula::top();
    let a = var("A");
    let id = lam("x", &a, var("x"));
    let mut deep = a.clone();
    for _ in 0..4096 {
        deep = CoreTerm::Fst(Heap::new(deep));
    }
    let index = identity(&face, &a, &id);
    for bad in [
        GlueIndex {
            fiber: &deep,
            ..index
        },
        GlueIndex {
            carrier: &deep,
            ..index
        },
        GlueIndex {
            forward: &deep,
            ..index
        },
        GlueIndex {
            inverse: &deep,
            ..index
        },
    ] {
        assert!(matches!(
            bad.unglue_function(&ctx),
            Err(GlueError::UnsupportedTerm)
        ));
    }
    while let CoreTerm::Fst(inner) = deep {
        deep = *inner;
    }
}
