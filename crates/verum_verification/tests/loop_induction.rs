//! A loop initiated at x = 0 cannot discharge all of its obligations at x = 0.
//! Exercise the direct Hoare API independently of the source VC generator.

use verum_verification::hoare_logic::{Command, HoareLogic, HoareTriple, WPCalculator, WPError};
use verum_verification::{Formula, HoareZ3Verifier, SmtExpr, VCVariable as Variable, VarType};

fn check(pre: Formula, cmd: Command, post: Formula, expected: bool) {
    let wp = WPCalculator::new().wp(&cmd, &post).unwrap();
    let vc = Formula::implies(pre.clone(), wp);
    let ctx = verum_smt::context::Context::new();
    let result = HoareZ3Verifier::new(&ctx).verify_formula(&vc).unwrap();
    assert_eq!(result.valid, expected, "{}", vc.to_smtlib());

    let triple = HoareTriple::new(pre, cmd, post);
    match HoareLogic::new().verify(&triple) {
        Ok(true) if expected => {}
        Err(WPError::VerificationFailed { .. }) if !expected => {}
        verdict => panic!("unexpected verdict for {triple}: {verdict:?}"),
    }
}

fn x() -> SmtExpr {
    SmtExpr::var("x")
}

fn at(n: i64) -> Formula {
    Formula::eq(x(), SmtExpr::int(n))
}

fn bounded(upper: i64) -> Formula {
    Formula::and([
        Formula::ge(x(), SmtExpr::int(0)),
        Formula::le(x(), SmtExpr::int(upper)),
    ])
}

fn counting_loop(invariant: Formula) -> Command {
    Command::While {
        condition: Formula::lt(x(), SmtExpr::int(2)),
        invariant,
        body: Box::new(Command::Assign {
            var: Variable::new("x"),
            expr: SmtExpr::add(x(), SmtExpr::int(1)),
        }),
        decreases: None,
        lexicographic_decreases: None,
    }
}

#[test]
fn entry_and_exit_have_separate_states() {
    let cmd = counting_loop(bounded(2));
    check(at(0), cmd.clone(), at(2), true);
    check(at(2), cmd.clone(), at(2), true);
    check(at(3), cmd.clone(), Formula::True, false);
    check(at(0), cmd, at(0), false);
}

#[test]
fn second_step_must_preserve_the_invariant() {
    check(at(0), counting_loop(bounded(1)), Formula::True, false);
}

#[test]
fn entry_alias_is_not_captured_by_the_iteration_binder() {
    let cmd = Command::Seq {
        first: Box::new(Command::Assign {
            var: Variable::new("saved"),
            expr: x(),
        }),
        second: Box::new(counting_loop(bounded(2))),
    };
    let saved = SmtExpr::var("saved");
    check(
        at(0),
        cmd.clone(),
        Formula::eq(saved.clone(), SmtExpr::int(0)),
        true,
    );
    check(at(0), cmd, Formula::eq(saved, x()), false);
}

#[test]
fn second_step_checks_measure_bounds_and_strict_progress() {
    let good = SmtExpr::sub(SmtExpr::int(2), x());
    let negative = SmtExpr::sub(SmtExpr::int(0), x());
    let delta = SmtExpr::sub(SmtExpr::int(1), x());
    let rebounds = SmtExpr::mul(delta.clone(), delta);
    for (measure, expected) in [(good, true), (negative, false), (rebounds, false)] {
        for lex in [false, true] {
            let mut cmd = counting_loop(bounded(2));
            let Command::While {
                decreases,
                lexicographic_decreases,
                ..
            } = &mut cmd
            else {
                unreachable!()
            };
            if lex {
                *lexicographic_decreases =
                    Some([SmtExpr::int(0), measure.clone()].into_iter().collect());
            } else {
                *decreases = Some(measure.clone());
            }
            check(at(0), cmd, at(2), expected);
        }
    }
}

#[test]
fn for_range_checks_the_second_iteration_and_excludes_the_end() {
    for (limit, expected) in [(2, true), (1, false)] {
        let cmd = Command::For {
            var: Variable::new("x"),
            start: SmtExpr::int(0),
            end: SmtExpr::int(2),
            invariant: bounded(2),
            body: Box::new(Command::Assert(Formula::lt(x(), SmtExpr::int(limit)))),
        };
        check(Formula::True, cmd, at(2), expected);
    }
}

#[test]
fn outer_loop_sees_the_implicit_writes_of_a_nested_for() {
    // Even an empty range initializes x. Its body must never execute.
    let mut cmd = counting_loop(bounded(2));
    let Command::While { body, .. } = &mut cmd else {
        unreachable!()
    };
    **body = Command::For {
        var: Variable::new("x"),
        start: SmtExpr::int(2),
        end: SmtExpr::int(2),
        invariant: at(2),
        body: Box::new(Command::Assert(Formula::False)),
    };
    check(at(0), cmd.clone(), at(2), true);
    check(at(0), cmd, at(0), false);
}

#[test]
fn boolean_iteration_keeps_the_declared_or_inferred_sort() {
    for flag in [
        Variable::typed("flag", VarType::Bool),
        Variable::new("flag"),
    ] {
        let enabled = Formula::Var(flag.clone());
        let cmd = Command::While {
            condition: enabled.clone(),
            invariant: Formula::True,
            body: Box::new(Command::Assign {
                var: flag,
                expr: SmtExpr::BoolConst(false),
            }),
            decreases: None,
            lexicographic_decreases: None,
        };
        check(
            enabled.clone(),
            cmd.clone(),
            Formula::not(enabled.clone()),
            true,
        );
        check(enabled.clone(), cmd, enabled, false);
    }
}

#[test]
fn a_measure_cannot_replace_preservation_or_be_empty() {
    let mut cmd = counting_loop(bounded(1));
    if let Command::While { decreases, .. } = &mut cmd {
        *decreases = Some(SmtExpr::sub(SmtExpr::int(2), x()));
    }
    check(at(0), cmd.clone(), Formula::True, false);
    if let Command::While {
        lexicographic_decreases,
        ..
    } = &mut cmd
    {
        *lexicographic_decreases = Some(Default::default());
    }
    assert!(matches!(
        WPCalculator::new().wp(&cmd, &Formula::True),
        Err(WPError::InvalidCommand(_))
    ));
}

#[test]
fn nested_loops_have_independent_states_for_the_same_accumulator() {
    let i = SmtExpr::var("i");
    let j = SmtExpr::var("j");
    let twice_i = SmtExpr::mul(SmtExpr::int(2), i.clone());
    let range = |v: &SmtExpr| {
        Formula::and([
            Formula::ge(v.clone(), SmtExpr::int(0)),
            Formula::le(v.clone(), SmtExpr::int(2)),
        ])
    };
    let inner = Command::For {
        var: Variable::new("j"),
        start: SmtExpr::int(0),
        end: SmtExpr::int(2),
        invariant: Formula::and([
            range(&j),
            Formula::eq(x(), SmtExpr::add(twice_i.clone(), j)),
        ]),
        body: Box::new(Command::Assign {
            var: Variable::new("x"),
            expr: SmtExpr::add(x(), SmtExpr::int(1)),
        }),
    };
    let cmd = Command::While {
        condition: Formula::lt(i.clone(), SmtExpr::int(2)),
        invariant: Formula::and([range(&i), Formula::eq(x(), twice_i)]),
        body: Box::new(Command::Seq {
            first: Box::new(inner),
            second: Box::new(Command::Assign {
                var: Variable::new("i"),
                expr: SmtExpr::add(i.clone(), SmtExpr::int(1)),
            }),
        }),
        decreases: Some(SmtExpr::sub(SmtExpr::int(2), i.clone())),
        lexicographic_decreases: None,
    };
    let pre = Formula::and([at(0), Formula::eq(i, SmtExpr::int(0))]);
    check(pre.clone(), cmd.clone(), at(4), true);
    check(pre, cmd, at(0), false);
}

fn bad_step(measure: SmtExpr) -> Command {
    Command::While {
        condition: at(0),
        invariant: at(0),
        body: Box::new(Command::Assert(Formula::False)),
        decreases: Some(measure),
        lexicographic_decreases: None,
    }
}

#[test]
fn fractional_measures_cannot_discharge_a_failing_step() {
    let calc = WPCalculator::new();
    let half = SmtExpr::real(0.5);
    for measure in [
        half.clone(),
        SmtExpr::Var(Variable::typed("m", VarType::Real)),
        SmtExpr::add(SmtExpr::int(1), half.clone()),
        SmtExpr::Ite(
            Box::new(Formula::True),
            Box::new(half.clone()),
            Box::new(x()),
        ),
        SmtExpr::Let(
            Variable::new("m"),
            Box::new(half),
            Box::new(SmtExpr::var("m")),
        ),
        SmtExpr::BoolConst(true),
        SmtExpr::BitVecConst(1, 32),
    ] {
        let cmd = bad_step(measure);
        assert!(
            matches!(calc.wp(&cmd, &Formula::False), Err(WPError::TypeError(_))),
            "{cmd}"
        );
    }
    let mut typed = WPCalculator::new();
    typed.add_symbol("m".into(), VarType::Real);
    assert!(matches!(
        typed.wp(&bad_step(SmtExpr::var("m")), &Formula::False),
        Err(WPError::TypeError(_))
    ));
    check(at(0), bad_step(SmtExpr::int(1)), Formula::False, false);
}

#[test]
fn each_lexicographic_component_requires_an_integer() {
    for index in 0..2 {
        let mut measures = [SmtExpr::int(1), SmtExpr::int(1)];
        measures[index] = SmtExpr::real(0.5);
        let cmd = Command::While {
            condition: at(0),
            invariant: at(0),
            body: Box::new(Command::Assign {
                var: Variable::new("x"),
                expr: SmtExpr::int(1),
            }),
            decreases: None,
            lexicographic_decreases: Some(measures.into_iter().collect()),
        };
        let Err(WPError::TypeError(message)) = WPCalculator::new().wp(&cmd, &Formula::False) else {
            panic!("fractional measure in component {} accepted", index + 1);
        };
        assert!(message.contains(format!("component {}", index + 1).as_str()));
    }
}

#[test]
fn a_fraction_exposed_by_backward_substitution_still_requires_a_witness() {
    // The loop alone sees an untyped m. Only handling the preceding
    // assignment reveals that there is no valid integer snapshot.
    let cmd = Command::Seq {
        first: Box::new(Command::Assign {
            var: Variable::new("m"),
            expr: SmtExpr::real(0.5),
        }),
        second: Box::new(bad_step(SmtExpr::var("m"))),
    };
    let pre = at(0);
    let wp = WPCalculator::new().wp(&cmd, &Formula::False).unwrap();
    let vc = Formula::implies(pre.clone(), wp);
    let ctx = verum_smt::context::Context::new();
    let result = HoareZ3Verifier::new(&ctx).verify_formula(&vc).unwrap();
    assert!(!result.valid, "{}", vc.to_smtlib());

    let triple = HoareTriple::new(pre, cmd, Formula::False);
    assert!(matches!(
        HoareLogic::new().verify(&triple),
        Err(WPError::TypeError(_))
    ));
}

#[test]
fn loop_frame_rejects_conflicting_sort_hints_in_either_order() {
    for (first, second) in [(VarType::Bool, VarType::Int), (VarType::Int, VarType::Bool)] {
        let mut cmd = counting_loop(Formula::True);
        if let Command::While { body, .. } = &mut cmd {
            **body = Command::Block(
                [
                    Command::Havoc(Variable::typed("flag", first)),
                    Command::Havoc(Variable::new("flag")),
                    Command::Havoc(Variable::typed("flag", second)),
                ]
                .into_iter()
                .collect(),
            );
        }
        assert!(matches!(
            WPCalculator::new().wp(&cmd, &Formula::True),
            Err(WPError::TypeError(_))
        ));
    }
}

#[test]
fn loop_frame_and_symbol_table_must_agree() {
    let mut wp = WPCalculator::new();
    wp.add_symbol("x".into(), VarType::Int);
    let mut cmd = counting_loop(Formula::True);
    if let Command::While { body, .. } = &mut cmd {
        **body = Command::Havoc(Variable::typed("x", VarType::Bool));
    }
    assert!(matches!(
        wp.wp(&cmd, &Formula::True),
        Err(WPError::TypeError(_))
    ));
}
