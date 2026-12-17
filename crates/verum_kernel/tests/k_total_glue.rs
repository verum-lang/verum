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
