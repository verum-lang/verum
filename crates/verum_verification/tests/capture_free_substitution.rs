//! Substitution across lexical scopes must preserve the replacement's free names.
use verum_common::{Heap, List};
use verum_verification::hoare_logic::{Command, HoareTriple};
use verum_verification::vcgen::SmtUnOp;
use verum_verification::{Formula, HoareZ3Verifier, SmtExpr, VCVariable as Variable, VarType};

fn one(v: Variable) -> List<Variable> {
    [v].into_iter().collect()
}
fn x() -> Variable {
    Variable::new("x")
}
fn y() -> Variable {
    Variable::typed("y", VarType::Int)
}
fn equality() -> Formula {
    Formula::eq(SmtExpr::Var(x()), SmtExpr::Var(y()))
}

fn verify_assignment(post: Formula, valid: bool) {
    let ctx = verum_smt::context::Context::new();
    let triple = HoareTriple::new(
        Formula::True,
        Command::Assign {
            var: x(),
            expr: SmtExpr::Var(y()),
        },
        post,
    );
    let result = HoareZ3Verifier::new(&ctx).verify_triple(&triple).unwrap();
    assert_eq!(result.valid, valid, "{triple}");
}

#[test]
fn explicit_quantifiers_cannot_capture_the_assignment_source() {
    verify_assignment(Formula::Forall(one(y()), Heap::new(equality())), false);
    verify_assignment(
        Formula::Exists(one(y()), Heap::new(Formula::not(equality()))),
        true,
    );
    verify_assignment(Formula::Exists(one(y()), Heap::new(equality())), true);
}

#[test]
fn lets_in_both_languages_bind_the_body_only() {
    let let_formula = Formula::Let(y(), Heap::new(SmtExpr::int(0)), Heap::new(equality()));
    verify_assignment(let_formula, false);
    let let_term = SmtExpr::Let(
        y(),
        Heap::new(SmtExpr::int(0)),
        Heap::new(SmtExpr::Var(x())),
    );
    verify_assignment(Formula::eq(let_term, SmtExpr::int(0)), false);
    let rhs = SmtExpr::Let(
        x(),
        Heap::new(SmtExpr::Var(x())),
        Heap::new(SmtExpr::Var(x())),
    );
    assert_eq!(
        rhs.substitute(&x(), &SmtExpr::Var(y())),
        SmtExpr::Let(
            x(),
            Heap::new(SmtExpr::Var(y())),
            Heap::new(SmtExpr::Var(x()))
        )
    );
}

#[test]
fn repeated_names_in_nested_scopes_do_not_escape_into_siblings() {
    let inner = Formula::Forall(one(y()), Heap::new(equality()));
    let outer = Formula::Forall(one(y()), Heap::new(Formula::and([inner, equality()])));
    let substituted = outer.substitute(&x(), &SmtExpr::Var(y()));
    let Formula::Forall(a, body) = substituted else {
        panic!()
    };
    let Formula::And(pair) = *body else { panic!() };
    let Formula::Forall(b, inner) = &pair[0] else {
        panic!()
    };
    assert_ne!(a[0], b[0]);
    assert_ne!(a[0], y());
    assert_ne!(b[0], y());
    assert_eq!(a[0].ty, Some(VarType::Int));
    assert_eq!(
        **inner,
        Formula::eq(SmtExpr::Var(y()), SmtExpr::Var(b[0].clone()))
    );
    assert_eq!(
        pair[1],
        Formula::eq(SmtExpr::Var(y()), SmtExpr::Var(a[0].clone()))
    );
}

#[test]
fn shadowed_sites_and_closed_replacements_leave_binders_intact() {
    let scoped = Formula::Forall(
        one(y()),
        Heap::new(Formula::Exists(one(x()), Heap::new(equality()))),
    );
    assert_eq!(scoped.substitute(&x(), &SmtExpr::Var(y())), scoped);
    let closed = SmtExpr::Let(
        y(),
        Heap::new(SmtExpr::int(1)),
        Heap::new(SmtExpr::Var(y())),
    );
    let scoped = Formula::Forall(one(y()), Heap::new(equality()));
    let Formula::Forall(vars, body) = scoped.substitute(&x(), &closed) else {
        panic!()
    };
    assert_eq!(vars, one(y()));
    assert_eq!(*body, Formula::eq(closed, SmtExpr::Var(y())));
}

#[test]
fn labels_and_boolean_sorts_survive_a_term_containing_a_formula() {
    let flag = Variable::typed("flag", VarType::Bool);
    let test = Formula::Forall(
        one(flag.clone()),
        Heap::new(Formula::Labeled(
            17,
            Heap::new(Formula::Iff(
                Heap::new(Formula::Var(x())),
                Heap::new(Formula::Var(flag.clone())),
            )),
        )),
    );
    let term = SmtExpr::Ite(
        Heap::new(test),
        Heap::new(SmtExpr::int(2)),
        Heap::new(SmtExpr::int(3)),
    );
    let updated = term.substitute(&x(), &SmtExpr::Var(flag.clone()));
    let SmtExpr::Ite(test, left, right) = updated else {
        panic!()
    };
    assert_eq!((*left, *right), (SmtExpr::int(2), SmtExpr::int(3)));
    let Formula::Forall(vars, body) = *test else {
        panic!()
    };
    assert_ne!(vars[0], flag);
    assert_eq!(vars[0].ty, Some(VarType::Bool));
    assert_eq!(
        *body,
        Formula::Labeled(
            17,
            Heap::new(Formula::Iff(
                Heap::new(Formula::Var(flag)),
                Heap::new(Formula::Var(vars[0].clone()))
            ))
        )
    );
}

#[test]
fn multiple_binders_avoid_free_names_and_respect_ssa_identity() {
    let user = Variable::new("vc!alpha!0");
    let other = Variable::new("vc!alpha!1");
    let versioned = Variable::versioned("y", 2);
    let binders = [versioned.clone(), y(), Variable::new("z")]
        .into_iter()
        .collect();
    let scoped = Formula::Exists(
        binders,
        Heap::new(Formula::eq(SmtExpr::Var(x()), SmtExpr::Var(user.clone()))),
    );
    let value = SmtExpr::add(SmtExpr::Var(y()), SmtExpr::Var(other.clone()));
    let got = scoped.substitute(&x(), &value);
    let free = got.free_variables();
    assert_eq!(free.len(), 3);
    assert!(free.contains(&user) && free.contains(&other) && free.contains(&y()));
    let Formula::Exists(vars, _) = got else {
        panic!()
    };
    assert_eq!(vars[0], versioned);
    assert_ne!(vars[1], y());
    assert_eq!(vars[2], Variable::new("z"));
}

#[test]
fn deeply_nested_terms_and_scopes_use_an_explicit_work_list() {
    const DEPTH: usize = 4096;
    let mut source = equality();
    let mut value = SmtExpr::Var(y());
    for _ in 0..DEPTH {
        source = Formula::Forall(one(y()), Heap::new(source));
        value = SmtExpr::UnOp(SmtUnOp::Neg, Heap::new(value));
    }
    let result = source.substitute(&x(), &value);
    // Consume the owned test trees without using derived recursive Drop.
    fn peel(mut f: Formula) -> SmtExpr {
        for _ in 0..DEPTH {
            let Formula::Forall(_, inner) = f else {
                panic!()
            };
            f = *inner;
        }
        let Formula::Eq(a, _) = f else { panic!() };
        *a
    }
    assert_eq!(peel(source), SmtExpr::Var(x()));
    for mut tree in [value, peel(result)] {
        for _ in 0..DEPTH {
            let SmtExpr::UnOp(SmtUnOp::Neg, inner) = tree else {
                panic!()
            };
            tree = *inner;
        }
        assert_eq!(tree, SmtExpr::Var(y()));
    }
}

#[test]
fn mixed_children_and_initializer_values_keep_their_order() {
    let make = |value: SmtExpr| {
        let args = [
            SmtExpr::sub(value.clone(), SmtExpr::int(1)),
            SmtExpr::int(2),
            SmtExpr::add(SmtExpr::int(3), value.clone()),
        ]
        .into_iter()
        .collect();
        let store = SmtExpr::Store(
            Heap::new(SmtExpr::var("a")),
            Heap::new(SmtExpr::Apply("index".into(), args)),
            Heap::new(SmtExpr::int(7)),
        );
        Formula::implies(
            Formula::Predicate("test".into(), [value.clone(), store].into_iter().collect()),
            Formula::Let(x(), Heap::new(value), Heap::new(equality())),
        )
    };
    let replacement = SmtExpr::sub(SmtExpr::Var(y()), SmtExpr::Var(x()));
    assert_eq!(
        make(SmtExpr::Var(x())).substitute(&x(), &replacement),
        make(replacement)
    );
}
