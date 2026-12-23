//! Regressions for pre-state references and fresh post-state bindings.
use verum_ast::{BinOp, Expr, ExprKind, Ident, Span, Stmt};
use verum_common::{Heap, List, Maybe};
use verum_verification::hoare_logic::{
    Command, FrameRule, FunctionBody, FunctionContract, HoareLogic, HoareTriple, WPCalculator,
    WPError,
};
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

fn at(name: &str, n: i64) -> Formula {
    Formula::eq(SmtExpr::var(name), SmtExpr::int(n))
}

fn save_then(name: &str, command: Command) -> Command {
    Command::Seq {
        first: Heap::new(Command::Assign {
            var: Variable::new("saved"),
            expr: SmtExpr::var(name),
        }),
        second: Heap::new(command),
    }
}

#[test]
fn havoc_cannot_capture_the_value_saved_before_it() {
    let cmd = save_then("x", Command::Havoc(Variable::new("x")));
    check(at("x", 3), cmd.clone(), at("saved", 3), true);
    check(
        at("x", 3),
        cmd,
        Formula::eq(SmtExpr::var("saved"), SmtExpr::var("x")),
        false,
    );
}

#[test]
fn havoc_binds_a_new_boolean_even_if_its_sort_is_inferred() {
    for var in [
        Variable::typed("flag", VarType::Bool),
        Variable::new("flag"),
    ] {
        let enabled = Formula::Var(var.clone());
        let cmd = save_then("flag", Command::Havoc(var));
        let saved = Formula::Var(Variable::new("saved"));
        check(enabled.clone(), cmd.clone(), saved.clone(), true);
        check(
            enabled.clone(),
            cmd,
            Formula::Iff(Heap::new(saved), Heap::new(enabled)),
            false,
        );
    }
}

#[test]
fn havoc_respects_ssa_identity_and_local_quantifier_scope() {
    let x1 = Variable::versioned("x", 1);
    let x2 = Variable::versioned("x", 2);
    let untouched = Formula::eq(SmtExpr::Var(x1), SmtExpr::int(9));
    let target = Formula::eq(SmtExpr::Var(x2.clone()), SmtExpr::int(9));
    let cmd = Command::Havoc(x2.clone());
    check(untouched.clone(), cmd.clone(), untouched, true);
    check(target.clone(), cmd.clone(), target.clone(), false);
    let scoped = Formula::Exists([x2].into_iter().collect(), Heap::new(target));
    check(Formula::True, cmd, scoped, true);
}

fn call(result: Maybe<&str>, writes: &[&str], requires: Formula, ensures: Formula) -> Command {
    Command::Call {
        result: result.map(Variable::new),
        function: "step".into(),
        args: List::new(),
        writes: writes.iter().map(|name| Variable::new(*name)).collect(),
        requires,
        ensures,
    }
}

#[test]
fn a_call_without_assignment_preserves_the_continuation() {
    let cmd = call(None, &[], Formula::True, Formula::True);
    check(at("x", 3), cmd.clone(), at("x", 3), true);
    check(Formula::True, cmd.clone(), Formula::False, false);

    let body = Command::Seq {
        first: Heap::new(cmd),
        second: Heap::new(Command::Assign {
            var: Variable::new("x"),
            expr: SmtExpr::int(1),
        }),
    };
    let cycle = Command::While {
        condition: at("x", 0),
        invariant: at("x", 0),
        body: Heap::new(body),
        decreases: None,
        lexicographic_decreases: None,
    };
    check(at("x", 0), cycle, Formula::False, false);
}

#[test]
fn requires_constrains_the_input_and_ensures_constrains_the_output() {
    let cmd = call(None, &["x"], at("x", 0), at("x", 1));
    check(at("x", 0), cmd.clone(), at("x", 1), true);
    check(at("x", 1), cmd.clone(), at("x", 1), false);
    check(at("x", 0), cmd.clone(), at("x", 0), false);
    check(at("x", 0), save_then("x", cmd), at("saved", 0), true);
}

#[test]
fn nondeterministic_write_is_visible_to_frame_rules_and_loops() {
    let cmd = call(None, &["x"], Formula::True, Formula::True);
    check(at("x", 0), cmd.clone(), at("x", 0), false);
    let triple = HoareTriple::new(Formula::True, cmd.clone(), Formula::True);
    let calc = WPCalculator::new();
    assert!(matches!(
        FrameRule::apply(&triple, &at("x", 0), &calc),
        Err(WPError::FrameViolation { .. })
    ));
    assert!(FrameRule::apply(&triple, &at("y", 0), &calc).is_ok());
    let cycle = Command::While {
        condition: at("x", 0),
        invariant: Formula::True,
        body: Heap::new(cmd),
        decreases: None,
        lexicographic_decreases: None,
    };
    check(at("x", 0), cycle, at("x", 0), false);
}

#[test]
fn callee_result_is_local_to_the_contract() {
    for target in [Some("x"), None] {
        let cmd = call(target, &[], Formula::True, at("result", 7));
        check(at("result", 3), cmd.clone(), at("result", 3), true);
        check(at("result", 3), cmd.clone(), at("result", 7), false);
        if target.is_some() {
            check(Formula::True, cmd, at("x", 7), true);
        }
    }
    let successor = Formula::eq(
        SmtExpr::var("result"),
        SmtExpr::add(SmtExpr::var("x"), SmtExpr::int(1)),
    );
    let cmd = call(Some("x"), &[], Formula::True, successor);
    check(at("x", 2), cmd.clone(), at("x", 3), true);
    check(at("x", 2), cmd, at("x", 2), false);
}

#[test]
fn no_inconsistent_contract_can_discharge_the_continuation() {
    for target in [Some("x"), None] {
        let cmd = call(target, &[], Formula::True, Formula::False);
        check(Formula::True, cmd, Formula::True, false);
    }
}

#[test]
fn ambiguous_frames_and_inconsistent_sorts_fail_before_solving() {
    let calc = WPCalculator::new();
    for frame in [&["result"][..], &["x"], &["y", "y"]] {
        let cmd = call(Some("x"), frame, Formula::True, Formula::True);
        assert!(matches!(
            calc.wp(&cmd, &Formula::True),
            Err(WPError::InvalidCommand(_))
        ));
    }
    let cmd = Command::Havoc(Variable::typed("x", VarType::Int));
    let flag = Formula::Var(Variable::new("x"));
    assert!(matches!(calc.wp(&cmd, &flag), Err(WPError::TypeError(_))));
}

#[test]
fn ast_calls_without_a_resolved_contract_cannot_lower_to_skip() {
    let span = Span::dummy();
    let ident = || Expr::ident(Ident::new("f", span));
    let call = Expr::new(
        ExprKind::Call {
            func: Heap::new(ident()),
            type_args: List::new(),
            args: List::new(),
        },
        span,
    );
    let method = Expr::new(
        ExprKind::MethodCall {
            receiver: Heap::new(ident()),
            method: Ident::new("run", span),
            type_args: List::new(),
            args: List::new(),
        },
        span,
    );
    let nested = Expr::new(
        ExprKind::Binary {
            op: BinOp::Add,
            left: Heap::new(ident()),
            right: Heap::new(call.clone()),
        },
        span,
    );
    for body in [
        FunctionBody::Expr(call),
        FunctionBody::Expr(method),
        FunctionBody::Block([Stmt::expr(nested, true)].into_iter().collect()),
    ] {
        let func = FunctionContract {
            name: "caller".into(),
            requires: Formula::True,
            ensures: Formula::False,
            body,
            modifies: Default::default(),
        };
        assert!(matches!(HoareLogic::new().generate_function_vcs(&func),
            Err(WPError::Unsupported(message)) if message.contains("caller")));
    }
}

#[test]
fn simultaneous_writes_and_return_use_the_same_new_state() {
    let relation = Formula::eq(SmtExpr::var("result"), SmtExpr::var("x"));
    let post = Formula::and([at("x", 1), relation]);
    let cmd = call(Some("y"), &["x"], at("x", 0), post);
    check(at("x", 0), cmd.clone(), at("y", 1), true);
    check(at("x", 0), cmd, at("y", 0), false);
}
