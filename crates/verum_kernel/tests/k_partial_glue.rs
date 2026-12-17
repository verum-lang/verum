use verum_common::{Heap, List, Text};
use verum_kernel::{
    AxiomRegistry, Context, CoreTerm, FaceFormula, KernelError, UniverseLevel, normalize,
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
fn app(f: &CoreTerm, x: CoreTerm) -> CoreTerm {
    CoreTerm::App(Heap::new(f.clone()), Heap::new(x))
}
fn context() -> Context {
    Context::new()
        .extend("A".into(), u())
        .extend("x".into(), v("A"))
        .extend("y".into(), v("A"))
        .extend_dimension("i".into())
        .unwrap()
        .extend_dimension("j".into())
        .unwrap()
}
fn wall<'a>(face: &'a FaceFormula, a: &'a CoreTerm, id: &'a CoreTerm) -> GlueIndex<'a> {
    GlueIndex {
        face,
        carrier: a,
        fiber: a,
        forward: id,
        inverse: id,
    }
}

#[test]
fn proper_face_projects_globally_and_replays_after_restriction() {
    let ctx = context();
    let face = FaceFormula::at_zero("i");
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let walls = [wall(&face, &a, &id)];
    let index = GlueCover {
        face: &face,
        carrier: &a,
        walls: &walls,
    };
    let base = v("x");
    let point = app(&id, base.clone());
    let glued = index.introduce(&ctx, &[point], &base).unwrap();
    assert_eq!(glued.project(index).unwrap(), base);
    assert!(matches!(
        glued.restrict(&FaceFormula::top()),
        Err(GlueError::NoSingleWall)
    ));
    assert!(matches!(
        glued.restrict(&FaceFormula::at_one("i")),
        Err(GlueError::NoSingleWall)
    ));
    let subface = face.and(&FaceFormula::at_one("j"));
    let local = ctx.assume_face(&subface).unwrap();
    let mut evidence = glued.restrict(&subface).unwrap();
    assert!(matches!(evidence.projection, CoreTerm::App(..)));
    let axioms = AxiomRegistry::new();
    verify_full(&local, &evidence.projection, &a, &axioms).unwrap();
    verify_full(&local, &evidence.proof, &evidence.goal, &axioms).unwrap();
    assert_eq!(normalize(&evidence.projection), base);
    let CoreTerm::PathTy { lhs, rhs, .. } = &mut evidence.goal else {
        panic!("missing boundary")
    };
    assert_eq!(**lhs, evidence.projection);
    assert_eq!(**rhs, base);
    **rhs = v("y");
    assert!(verify_full(&local, &evidence.proof, &evidence.goal, &axioms).is_err());
    assert!(ctx.face_assumption().is_top());
}

#[test]
fn a_boundary_union_is_not_the_interval_and_neither_endpoint_can_be_omitted() {
    let ctx = context();
    let left = FaceFormula::at_zero("i");
    let right = FaceFormula::at_one("i");
    let face = left.or(&right);
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let t = app(&lam("U", &u(), v("U")), a.clone());
    let transfer = lam("z", &t, v("z"));
    let walls = [
        wall(&left, &a, &id),
        GlueIndex {
            face: &right,
            carrier: &a,
            fiber: &t,
            forward: &transfer,
            inverse: &id,
        },
    ];
    let cover = GlueCover {
        face: &face,
        carrier: &a,
        walls: &walls,
    };
    let base = v("x");
    let points = [base.clone(), app(&id, base.clone())];
    let value = cover.introduce(&ctx, &points, &base).unwrap();
    for part in [&left, &right] {
        let proof = value.restrict(part).unwrap();
        verify_full(
            &ctx.assume_face(part).unwrap(),
            &proof.proof,
            &proof.goal,
            &AxiomRegistry::new(),
        )
        .unwrap();
        assert_eq!(normalize(&proof.projection), base);
    }
    assert!(matches!(
        value.restrict(&face),
        Err(GlueError::NoSingleWall)
    ));
    let top = FaceFormula::top();
    let larger = GlueCover {
        face: &top,
        ..cover
    };
    assert!(matches!(
        larger.introduce(&ctx, &points, &base),
        Err(GlueError::Coverage)
    ));
    let incomplete = GlueCover {
        walls: &walls[..1],
        ..cover
    };
    assert!(matches!(
        incomplete.introduce(&ctx, &points[..1], &base),
        Err(GlueError::Coverage)
    ));
    let smaller = GlueCover {
        face: &left,
        ..cover
    };
    assert!(matches!(
        smaller.introduce(&ctx, &points, &base),
        Err(GlueError::Coverage)
    ));
    assert!(matches!(
        value.project(incomplete),
        Err(GlueError::IndexMismatch)
    ));
    assert!(matches!(
        value.project(larger),
        Err(GlueError::IndexMismatch)
    ));
    assert!(matches!(
        cover.introduce(&ctx, &points[..1], &base),
        Err(GlueError::PointCount)
    ));
    assert!(
        cover
            .introduce(&ctx, &[base.clone(), v("y")], &base)
            .is_err()
    );
}

#[test]
fn overlapping_walls_check_alpha_and_beta_equal_data_and_every_point() {
    let ctx = context();
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let beta = lam("w", &a, app(&id, v("w")));
    let i = FaceFormula::at_one("i");
    let j = FaceFormula::at_one("j");
    let face = i.or(&j);
    let walls = [wall(&i, &a, &id), wall(&j, &a, &beta)];
    let cover = GlueCover {
        face: &face,
        carrier: &a,
        walls: &walls,
    };
    let base = v("x");
    let points = [base.clone(), app(&beta, base.clone())];
    let value = cover.introduce(&ctx, &points, &base).unwrap();
    let meet = i.and(&j);
    let evidence = value.restrict(&meet).unwrap();
    verify_full(
        &ctx.assume_face(&meet).unwrap(),
        &evidence.proof,
        &evidence.goal,
        &AxiomRegistry::new(),
    )
    .unwrap();
    assert_eq!(normalize(&evidence.projection), base);
    let fake = lam("w", &a, v("x"));
    for second in [
        GlueIndex {
            forward: &fake,
            ..walls[1]
        },
        GlueIndex {
            inverse: &fake,
            ..walls[1]
        },
    ] {
        let changed = [walls[0], second];
        let forged = GlueCover {
            walls: &changed,
            ..cover
        };
        assert!(forged.introduce(&ctx, &points, &base).is_err());
        assert!(matches!(
            value.project(forged),
            Err(GlueError::IndexMismatch)
        ));
    }
    // A redundant wall is still an obligation even if the DNF absorbs it.
    let extra = [walls[0], walls[1], wall(&meet, &a, &id)];
    assert!(
        GlueCover {
            walls: &extra,
            ..cover
        }
        .introduce(&ctx, &[base.clone(), base.clone(), v("y")], &base)
        .is_err()
    );
}

#[test]
fn empty_support_checks_the_base_but_cannot_supply_evidence() {
    let ctx = context();
    let a = v("A");
    let x = v("x");
    let empty = FaceFormula::bottom();
    let i = FaceFormula::at_one("i");
    let away = ctx.assume_face(&FaceFormula::at_zero("i")).unwrap();
    for (ambient, face) in [(&ctx, &empty), (&away, &i)] {
        let cover = GlueCover {
            face,
            carrier: &a,
            walls: &[],
        };
        let glued = cover.introduce(ambient, &[], &x).unwrap();
        assert_eq!(glued.project(cover).unwrap(), x);
        assert!(matches!(glued.restrict(face), Err(GlueError::EmptyContext)));
        assert!(matches!(
            cover.introduce(ambient, &[v("x")], &x),
            Err(GlueError::PointCount)
        ));
        assert!(cover.introduce(ambient, &[], &v("unknown")).is_err());
        assert!(cover.introduce(ambient, &[], &u()).is_err());
        assert!(matches!(
            GlueCover {
                carrier: &x,
                ..cover
            }
            .introduce(ambient, &[], &x),
            Err(GlueError::Universe)
        ));
        let fake = lam("z", &a, v("x"));
        let fake_wall = [wall(face, &a, &fake)];
        assert!(matches!(
            GlueCover {
                walls: &fake_wall,
                ..cover
            }
            .introduce(ambient, &[v("x")], &x),
            Err(GlueError::EmptyWall)
        ));
    }
    let impossible = away.assume_face(&i).unwrap();
    let cover = GlueCover {
        face: &empty,
        carrier: &a,
        walls: &[],
    };
    assert!(matches!(
        cover.introduce(&impossible, &[], &x),
        Err(GlueError::EmptyContext)
    ));
}

#[test]
fn ambient_assumptions_can_make_a_single_wall_total() {
    let ctx = context();
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let i = FaceFormula::at_one("i");
    let on = ctx.assume_face(&i).unwrap();
    let walls = [wall(&i, &a, &id)];
    let top = FaceFormula::top();
    let cover = GlueCover {
        face: &top,
        carrier: &a,
        walls: &walls,
    };
    assert!(matches!(
        cover.introduce(&ctx, &[v("x")], &v("x")),
        Err(GlueError::Coverage)
    ));
    let value = cover.introduce(&on, &[v("x")], &v("x")).unwrap();
    let projection = value.project(cover).unwrap();
    assert_eq!(projection, value.restrict(&top).unwrap().projection);
    assert!(matches!(projection, CoreTerm::App(..)));
    assert_eq!(normalize(&projection), v("x"));
    verify_full(&on, &projection, &a, &AxiomRegistry::new()).unwrap();
}

#[test]
fn reject_unbound_dimensions_and_excessive_inputs_before_cloning() {
    let ctx = context().extend(Text::from("k"), u());
    let a = v("A");
    let id = lam("z", &a, v("z"));
    let face = FaceFormula::at_zero("i");
    let missing = FaceFormula::at_zero("k");
    let walls = [wall(&face, &a, &id)];
    let cover = GlueCover {
        face: &face,
        carrier: &a,
        walls: &walls,
    };
    let y = v("x");
    let value = cover.introduce(&ctx, &[v("x")], &y).unwrap();
    assert!(matches!(
        value.restrict(&missing),
        Err(GlueError::Kernel(KernelError::UnboundDimension(_)))
    ));
    let bad = [walls[0], wall(&missing, &a, &id)];
    assert!(matches!(
        GlueCover {
            walls: &bad,
            ..cover
        }
        .introduce(&ctx, &[v("x"), v("x")], &y),
        Err(GlueError::Kernel(KernelError::UnboundDimension(_)))
    ));
    let many = [walls[0]; 9];
    let points: List<_> = (0..9).map(|_| v("x")).collect();
    assert!(matches!(
        GlueCover {
            walls: &many,
            ..cover
        }
        .introduce(&ctx, &points, &y),
        Err(GlueError::CoverLimit)
    ));
    let mut deep = v("x");
    for _ in 0..4096 {
        deep = app(&id, deep);
    }
    assert!(matches!(
        cover.introduce(&ctx, std::slice::from_ref(&deep), &y),
        Err(GlueError::UnsupportedTerm)
    ));
    while let CoreTerm::App(_, arg) = deep {
        deep = *arg;
    }
}

#[test]
fn a_hypothesis_cannot_replace_strict_agreement_or_a_generic_inverse() {
    let a = v("A");
    let x = v("x");
    let y = v("y");
    let equal = CoreTerm::PathTy {
        carrier: Heap::new(a.clone()),
        lhs: Heap::new(x.clone()),
        rhs: Heap::new(y.clone()),
    };
    let map = CoreTerm::Pi {
        binder: "z".into(),
        domain: Heap::new(a.clone()),
        codomain: Heap::new(a.clone()),
    };
    let ctx = context()
        .extend("hypothesis".into(), equal.clone())
        .extend("f".into(), map.clone())
        .extend("g".into(), map);
    let face = FaceFormula::at_zero("i");
    let id = lam("z", &a, v("z"));
    let walls = [wall(&face, &a, &id)];
    let cover = GlueCover {
        face: &face,
        carrier: &a,
        walls: &walls,
    };
    // A legitimate path in the local context does not make its endpoints
    // judgmentally equal. The rule cannot consume it as strict conversion.
    verify_full(
        &ctx.assume_face(&face).unwrap(),
        &v("hypothesis"),
        &equal,
        &AxiomRegistry::new(),
    )
    .unwrap();
    assert!(cover.introduce(&ctx, std::slice::from_ref(&x), &y).is_err());
    let f = v("f");
    let g = v("g");
    let fake = [GlueIndex {
        forward: &f,
        inverse: &g,
        ..walls[0]
    }];
    let proposed = GlueCover {
        walls: &fake,
        ..cover
    };
    assert!(
        proposed
            .introduce(&ctx, std::slice::from_ref(&x), &app(&f, x.clone()))
            .is_err()
    );
    // Even an empty cover may project only a well-typed ordinary base.
    let empty = FaceFormula::bottom();
    let erased = GlueCover {
        face: &empty,
        carrier: &a,
        walls: &[],
    };
    let raw = CoreTerm::Glue {
        carrier: Heap::new(a.clone()),
        phi: Heap::new(v("top")),
        fiber: Heap::new(a.clone()),
        equiv: Heap::new(id),
    };
    assert!(matches!(
        erased.introduce(&ctx, &[], &raw),
        Err(GlueError::UnsupportedTerm)
    ));
}
