use verum_common::Heap;
use verum_kernel::{
    AxiomRegistry, Context, CoreTerm, FaceFormula as Face, IntervalExpr as I, KernelError,
    UniverseLevel, normalize,
    total_glue::{GlueCover, GlueError, GlueIndex},
    verify_full,
};

fn v(name: &str) -> CoreTerm {
    CoreTerm::Var(name.into())
}
fn u() -> CoreTerm {
    CoreTerm::Universe(UniverseLevel::Concrete(0))
}
fn lam(x: &str, a: &CoreTerm, body: CoreTerm) -> CoreTerm {
    CoreTerm::Lam {
        binder: x.into(),
        domain: Heap::new(a.clone()),
        body: Heap::new(body),
    }
}
fn pi(x: &str, a: &CoreTerm, codomain: CoreTerm) -> CoreTerm {
    CoreTerm::Pi {
        binder: x.into(),
        domain: Heap::new(a.clone()),
        codomain: Heap::new(codomain),
    }
}
fn app(f: &CoreTerm, x: CoreTerm) -> CoreTerm {
    CoreTerm::App(Heap::new(f.clone()), Heap::new(x))
}
fn context() -> Context {
    Context::new()
        .extend("A".into(), u())
        .extend("x".into(), v("A"))
        .extend("y".into(), v("A"))
}
fn wall<'a>(face: &'a Face, a: &'a CoreTerm, id: &'a CoreTerm) -> GlueIndex<'a> {
    GlueIndex {
        face,
        carrier: a,
        fiber: a,
        forward: id,
        inverse: id,
    }
}
fn cover<'a>(face: &'a Face, a: &'a CoreTerm, walls: &'a [GlueIndex<'a>]) -> GlueCover<'a> {
    GlueCover {
        face,
        carrier: a,
        walls,
    }
}

#[test]
fn projection_after_composition_replays_the_selected_point() {
    let target = context();
    let source = target.extend_dimension("i".into()).unwrap();
    let middle = target.extend_dimension("j".into()).unwrap();
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let (left, right) = (Face::at_zero("i"), Face::at_one("i"));
    let face = left.or(&right);
    let walls = [wall(&left, &a, &id), wall(&right, &a, &id)];
    let base = v("x");
    let point = app(&id, base.clone());
    let glued = cover(&face, &a, &walls)
        .introduce(&source, &[base.clone(), point.clone()], &base)
        .unwrap();

    let (first, second) = (Face::at_one("j"), Face::at_zero("j"));
    let union = first.or(&second);
    let swapped = [wall(&first, &a, &id), wall(&second, &a, &id)];
    let step = glued
        .reindex(
            &middle,
            "i",
            &I::variable("j").reverse(),
            cover(&union, &a, &swapped),
        )
        .unwrap();
    let top = Face::top();
    let end = [wall(&top, &a, &id)];
    let expected = cover(&top, &a, &end);
    let twice = step.reindex(&target, "j", &I::zero(), expected).unwrap();
    let direct = glued.reindex(&target, "i", &I::one(), expected).unwrap();
    let projection = twice.project(expected).unwrap();
    assert_eq!(projection, direct.project(expected).unwrap());
    assert_eq!(normalize(&projection), base);
    let CoreTerm::App(_, receiver) = &projection else {
        panic!("lost graph")
    };
    let CoreTerm::Pair(element, _) = &**receiver else {
        panic!("lost point")
    };
    assert_eq!(**element, point);
    let axioms = AxiomRegistry::new();
    verify_full(&target, &projection, &a, &axioms).unwrap();
    let mut agreement = twice.restrict(&top).unwrap();
    assert_eq!(projection, agreement.projection);
    verify_full(&target, &agreement.proof, &agreement.goal, &axioms).unwrap();
    let CoreTerm::PathTy { rhs, .. } = &mut agreement.goal else {
        panic!("lost path")
    };
    **rhs = v("y");
    assert!(verify_full(&target, &agreement.proof, &agreement.goal, &axioms).is_err());
}

#[test]
fn involution_does_not_make_a_boolean_cube() {
    let ctx = context();
    let source = ctx.extend_dimension("i".into()).unwrap();
    let target = ctx.extend_dimension("j".into()).unwrap();
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let face = Face::at_one("i");
    let original = [wall(&face, &a, &id)];
    let glued = cover(&face, &a, &original)
        .introduce(&source, &[v("x")], &v("x"))
        .unwrap();
    let j = I::variable("j");
    let both = j.join(&j.reverse());
    let boundary = Face::at_zero("j").or(&Face::at_one("j"));
    let walls = [wall(&boundary, &a, &id)];
    let expected = cover(&boundary, &a, &walls);
    let image = glued.reindex(&target, "i", &both, expected).unwrap();
    assert_eq!(image.project(expected).unwrap(), v("x"));
    assert!(image.restrict(&boundary).is_ok());
    assert!(matches!(
        image.restrict(&Face::top()),
        Err(GlueError::NoSingleWall)
    ));
    let top = Face::top();
    assert!(matches!(
        glued.reindex(&target, "i", &both, cover(&top, &a, &[wall(&top, &a, &id)])),
        Err(GlueError::IndexMismatch)
    ));
    let bottom = Face::bottom();
    let empty = cover(&bottom, &a, &[]);
    let image = glued
        .reindex(&target, "i", &j.meet(&j.reverse()), empty)
        .unwrap();
    assert_eq!(image.project(empty).unwrap(), v("x"));
    assert!(matches!(image.restrict(&top), Err(GlueError::NoSingleWall)));
}

#[test]
fn diagonal_keeps_all_wall_obligations_in_order() {
    let target = context().extend_dimension("j".into()).unwrap();
    let source = target.extend_dimension("i".into()).unwrap();
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let other = lam("q", &a, v("q"));
    let (i, j) = (Face::at_one("i"), Face::at_one("j"));
    let union = i.or(&j);
    let walls = [wall(&i, &a, &id), wall(&j, &a, &other)];
    let glued = cover(&union, &a, &walls)
        .introduce(&source, &[v("x"), v("x")], &v("x"))
        .unwrap();
    let both = [wall(&j, &a, &id), wall(&j, &a, &other)];
    let parameter = I::variable("j");
    let replay = glued
        .reindex(&target, "i", &parameter, cover(&j, &a, &both))
        .unwrap();
    assert_eq!(normalize(&replay.restrict(&j).unwrap().projection), v("x"));
    // Valid introductions in isolation cannot replace the indexed image.
    let one = cover(&j, &a, &both[..1]);
    one.introduce(&target, &[v("x")], &v("x")).unwrap();
    assert!(matches!(
        glued.reindex(&target, "i", &parameter, one),
        Err(GlueError::IndexMismatch)
    ));
    let mut changed = both;
    changed[1].inverse = &id;
    let wrong = cover(&j, &a, &changed);
    wrong
        .introduce(&target, &[v("x"), v("x")], &v("x"))
        .unwrap();
    assert!(matches!(
        glued.reindex(&target, "i", &parameter, wrong),
        Err(GlueError::IndexMismatch)
    ));
    assert!(matches!(
        glued.reindex(&target, "i", &parameter, cover(&j, &a, &[both[1], both[0]])),
        Err(GlueError::IndexMismatch)
    ));
}

#[test]
fn substitution_checks_the_context_even_for_an_empty_system() {
    let weak = context().extend_dimension("j".into()).unwrap();
    let i = Face::at_one("i");
    let source = weak
        .extend_dimension("i".into())
        .unwrap()
        .assume_face(&i)
        .unwrap();
    let a = v("A");
    let bottom = Face::bottom();
    let empty = cover(&bottom, &a, &[]);
    let glued = empty.introduce(&source, &[], &v("x")).unwrap();
    let j = I::variable("j");
    let target = weak.assume_face(&Face::at_one("j")).unwrap();
    assert_eq!(
        glued
            .reindex(&target, "i", &j, empty)
            .unwrap()
            .project(empty)
            .unwrap(),
        v("x")
    );
    assert!(matches!(
        glued.reindex(&weak, "i", &j, empty),
        Err(GlueError::ContextMismatch)
    ));
    assert!(matches!(
        glued.reindex(&target, "i", &I::zero(), empty),
        Err(GlueError::ContextMismatch)
    ));
    assert!(matches!(
        glued.reindex(&context(), "i", &I::one(), empty),
        Err(GlueError::ContextMismatch)
    ));
    let drift = target.extend("y".into(), u());
    assert!(matches!(
        glued.reindex(&drift, "i", &j, empty),
        Err(GlueError::ContextMismatch)
    ));
    let vacuous = weak.assume_face(&bottom).unwrap();
    assert!(matches!(
        glued.reindex(&vacuous, "i", &j, empty),
        Err(GlueError::EmptyContext)
    ));
    for (name, replacement) in [("i", I::variable("missing")), ("missing", j)] {
        assert!(matches!(
            glued.reindex(&target, name, &replacement, empty),
            Err(GlueError::Kernel(KernelError::UnboundDimension(_)))
        ));
    }
}

#[test]
fn bound_both_endpoint_expansions_before_substitution() {
    let mut target = context();
    let mut e = I::zero();
    for (x, y) in [("a", "b"), ("c", "d"), ("e", "f"), ("g", "h")] {
        target = target
            .extend_dimension(x.into())
            .unwrap()
            .extend_dimension(y.into())
            .unwrap();
        e = e.join(&I::variable(x).meet(&I::variable(y)));
    }
    let source = target.extend_dimension("i".into()).unwrap();
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let face = Face::at_zero("i");
    let walls = [wall(&face, &a, &id)];
    let original = cover(&face, &a, &walls);
    let glued = original.introduce(&source, &[v("x")], &v("x")).unwrap();
    assert_eq!(e.clauses().len(), 4);
    assert!(matches!(
        glued.reindex(&target, "i", &e, original),
        Err(GlueError::CoverLimit)
    ));
}

#[test]
fn instantiate_open_family_then_specialize_the_same_named_dimension() {
    let a = v("A");
    let family = |name| app(&v("T"), v(name));
    let element = |name| app(&v("w"), v(name));
    let ground = context()
        .extend("T".into(), pi("t", &a, u()))
        .extend("w".into(), pi("t", &a, family("t")));
    let target = ground.extend_dimension("i".into()).unwrap();
    let source = target.extend("i".into(), a);
    let face = Face::at_one("i");
    let old = family("i");
    let id = lam("z", &old, v("z"));
    let walls = [wall(&face, &old, &id)];
    let original = cover(&face, &old, &walls);
    let glued = original
        .introduce(&source, &[element("i")], &element("i"))
        .unwrap();
    let new = family("x");
    let identity = lam("z", &new, v("z"));
    let specialized = [wall(&face, &new, &identity)];
    let expected = cover(&face, &new, &specialized);
    let image = glued.instantiate(&target, &v("x"), expected).unwrap();
    assert_eq!(image.project(expected).unwrap(), element("x"));
    let top = Face::top();
    let closed = [wall(&top, &new, &identity)];
    let final_index = cover(&top, &new, &closed);
    let end = image.reindex(&ground, "i", &I::one(), final_index).unwrap();
    let projection = end.project(final_index).unwrap();
    assert_eq!(normalize(&projection), element("x"));
    let axioms = AxiomRegistry::new();
    verify_full(&ground, &projection, &new, &axioms).unwrap();
    assert!(verify_full(&ground, &projection, &family("y"), &axioms).is_err());
    assert!(matches!(
        glued.instantiate(&target, &v("x"), original),
        Err(GlueError::IndexMismatch)
    ));
    assert!(matches!(
        glued.instantiate(&target, &v("y"), expected),
        Err(GlueError::IndexMismatch)
    ));
    let malformed = [GlueIndex {
        fiber: &old,
        ..specialized[0]
    }];
    assert!(matches!(
        glued.instantiate(&target, &v("x"), cover(&face, &new, &malformed)),
        Err(GlueError::IndexMismatch)
    ));
}

#[test]
fn lexical_substitution_avoids_capture_in_the_graph() {
    let target = context();
    let a = v("A");
    let source = target.extend("parameter".into(), a.clone());
    let id = lam("z", &a, v("z"));
    let face = Face::top();
    let walls = [wall(&face, &a, &id)];
    let index = cover(&face, &a, &walls);
    // The argument x occurs free under the inner lambda after substitution.
    // Blind replacement would give (λx. x) y, which still has the right type.
    let base = app(&lam("x", &a, v("parameter")), v("y"));
    let open = index
        .introduce(&source, std::slice::from_ref(&base), &base)
        .unwrap();
    let applied = open.instantiate(&target, &v("x"), index).unwrap();
    let projection = applied.project(index).unwrap();
    assert_eq!(normalize(&projection), v("x"));
    let CoreTerm::App(_, receiver) = &projection else {
        panic!("lost graph")
    };
    let CoreTerm::Pair(point, _) = &**receiver else {
        panic!("lost point")
    };
    let CoreTerm::App(f, _) = &**point else {
        panic!("lost application")
    };
    let CoreTerm::Lam { binder, body, .. } = &**f else {
        panic!("lost binder")
    };
    assert_ne!(binder.as_str(), "x");
    assert_eq!(**body, v("x"));
}

#[test]
fn unused_arguments_must_still_typecheck_in_the_exact_prefix() {
    let target = context();
    let source = target.extend("parameter".into(), v("A"));
    let bottom = Face::bottom();
    let a = v("A");
    let index = cover(&bottom, &a, &[]);
    let open = index.introduce(&source, &[], &v("x")).unwrap();
    assert_eq!(
        open.instantiate(&target, &v("y"), index)
            .unwrap()
            .project(index)
            .unwrap(),
        v("x")
    );
    for argument in [u(), v("parameter"), v("A")] {
        assert!(matches!(
            open.instantiate(&target, &argument, index),
            Err(GlueError::Kernel(_))
        ));
    }
    let drift = Context::new()
        .extend("A".into(), u())
        .extend("x".into(), a.clone())
        .extend("y".into(), u());
    assert!(matches!(
        open.instantiate(&drift, &v("x"), index),
        Err(GlueError::ContextMismatch)
    ));
    let shadow = target.extend("x".into(), a.clone());
    let ambiguous = index.introduce(&shadow, &[], &v("x")).unwrap();
    assert!(matches!(
        ambiguous.instantiate(&target, &v("y"), index),
        Err(GlueError::ContextMismatch)
    ));
    let mut deep = v("x");
    for _ in 0..17 {
        deep = app(&lam("z", &a, v("z")), deep);
    }
    assert!(matches!(
        open.instantiate(&target, &deep, index),
        Err(GlueError::UnsupportedTerm)
    ));
}

#[test]
fn pi_glue_replays_after_capture_avoiding_instantiation() {
    let target = context();
    let a = v("A");
    let source = target.extend("parameter".into(), a.clone());
    let function = pi("arg", &a, a.clone());
    let id = lam("z", &function, v("z"));
    let face = Face::top();
    let walls = [wall(&face, &function, &id)];
    let index = cover(&face, &function, &walls);
    let base = lam("x", &a, v("parameter"));
    let open = index
        .introduce(&source, std::slice::from_ref(&base), &base)
        .unwrap();
    let applied = open.instantiate(&target, &v("x"), index).unwrap();
    let projection = applied.project(index).unwrap();
    let axioms = AxiomRegistry::new();
    verify_full(&target, &projection, &function, &axioms).unwrap();
    assert_eq!(normalize(&app(&projection, v("y"))), v("x"));
    assert_ne!(normalize(&projection), lam("x", &a, v("x")));
    assert!(verify_full(&target, &projection, &a, &axioms).is_err());
}

#[test]
fn sigma_glue_replays_its_overlapping_walls_at_the_inferred_maximum() {
    let ctx = context();
    let face = Face::top();
    let carrier = CoreTerm::Sigma {
        binder: "value".into(),
        fst_ty: Heap::new(u()),
        snd_ty: Heap::new(v("value")),
    };
    let point = CoreTerm::Pair(Heap::new(v("A")), Heap::new(v("x")));
    let wrong = CoreTerm::Pair(Heap::new(v("A")), Heap::new(v("y")));
    let id = lam("z", &carrier, v("z"));
    let wall = wall(&face, &carrier, &id);
    let walls = [wall, wall];
    let index = cover(&face, &carrier, &walls);
    let intro = index
        .introduce(&ctx, &[point.clone(), point.clone()], &point)
        .unwrap();
    let projection = intro.project(index).unwrap();
    let axioms = AxiomRegistry::new();
    verify_full(&ctx, &projection, &carrier, &axioms).unwrap();
    assert_eq!(normalize(&projection), point);
    let agreement = intro.restrict(&face).unwrap();
    verify_full(&ctx, &agreement.proof, &agreement.goal, &axioms).unwrap();
    assert!(matches!(
        index.introduce(&ctx, &[point.clone(), wrong], &point),
        Err(GlueError::Kernel(_))
    ));
}

#[test]
fn glue_checks_both_level_orders_before_it_checks_the_maps() {
    let ctx = context();
    let face = Face::top();
    let a = v("A");
    let low = pi("i", &a, a.clone());
    let high = pi("i", &a, u());
    let id = lam("z", &low, v("z"));
    for (carrier, fiber) in [(&low, &high), (&high, &low)] {
        let index = GlueIndex {
            fiber,
            ..wall(&face, carrier, &id)
        };
        assert!(matches!(
            index.introduce(&ctx, &v("x"), &v("x")),
            Err(GlueError::Universe)
        ));
    }
    // Type(max(0,0)) and Type(0) are the same level. A map with the
    // wrong domain still fails the separate ordinary Pi judgment.
    let bad = GlueIndex {
        fiber: &a,
        ..wall(&face, &low, &id)
    };
    assert!(matches!(
        bad.introduce(&ctx, &v("x"), &v("x")),
        Err(GlueError::Kernel(KernelError::TypeMismatch { .. }))
    ));
}

#[test]
fn glue_never_turns_open_or_overflowing_levels_into_equal_universes() {
    use UniverseLevel::{Concrete, Max, Prop, Succ, Variable};
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let face = Face::top();
    let empty = Face::bottom();
    let check = |level| {
        let ctx = Context::new()
            .extend("A".into(), CoreTerm::Universe(level))
            .extend("x".into(), a.clone());
        let total = wall(&face, &a, &id)
            .introduce(&ctx, &v("x"), &v("x"))
            .map(|_| ());
        let partial = cover(&empty, &a, &[])
            .introduce(&ctx, &[], &v("x"))
            .map(|_| ());
        [total, partial]
    };
    for result in check(Max(
        Heap::new(Concrete(0)),
        Heap::new(Succ(Heap::new(Concrete(0)))),
    )) {
        result.unwrap();
    }
    for invalid in [Variable("u".into()), Prop] {
        for result in check(Max(Heap::new(Concrete(2)), Heap::new(invalid))) {
            assert!(matches!(result, Err(GlueError::Universe)));
        }
    }
    for result in check(Succ(Heap::new(Max(
        Heap::new(Concrete(0)),
        Heap::new(Concrete(u32::MAX)),
    )))) {
        assert!(matches!(
            result,
            Err(GlueError::Kernel(KernelError::UniverseLevelOverflow { .. }))
        ));
    }
    let mut deep = Concrete(0);
    for _ in 0..17 {
        deep = Succ(Heap::new(deep));
    }
    for result in check(deep) {
        assert!(matches!(result, Err(GlueError::UnsupportedTerm)));
    }
}
