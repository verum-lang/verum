use std::sync::Arc;
use verum_proof::proof_checker::Term;
use verum_proof::proof_checker_nbe::{Closure, Neutral, Value, def_eq};

fn branch(left: Arc<Value>, right: Arc<Value>) -> Value {
    // f : A → A → A is level zero.
    let partial = Neutral::NApp(Arc::new(Neutral::NVar(0)), left);
    Value::VNeutral(Neutral::NApp(Arc::new(partial), right))
}

fn tree(level: usize) -> Arc<Value> {
    let mut node = Arc::new(Value::VNeutral(Neutral::NVar(level)));
    for _ in 0..48 {
        node = Arc::new(branch(node.clone(), node));
    }
    node
}

#[test]
fn independent_neutral_graphs_compare_pairs_and_check_every_branch() {
    let a = tree(1);
    let b = tree(1);
    let equal = branch(a.clone(), a.clone());
    let other = branch(b.clone(), b.clone());
    assert!(def_eq(&equal, &other, 3));
    for mismatch in [branch(tree(2), b.clone()), branch(b, tree(2))] {
        assert!(!def_eq(&equal, &mismatch, 3));
        assert!(!def_eq(&mismatch, &equal, 3));
    }
}

#[test]
fn independent_captures_use_conversion_on_their_neutral_values() {
    let capture = |level| Value::VLam {
        domain: Box::new(Value::VNeutral(Neutral::NVar(3))),
        body: Closure {
            env: vec![tree(level)],
            body: Arc::new(Term::var(1)),
        },
    };
    assert!(def_eq(&capture(1), &capture(1), 4));
    assert!(!def_eq(&capture(1), &capture(2), 4));
}
