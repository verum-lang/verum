//! Approve the reference equations before reading the candidate implementations.
use super::{Law, T, apply, check, expected, v};
use verum_proof::list_append_membership::binding::{Binding, Mismatch, ORDER};

fn goals() -> [(Law, T); 9] {
    [
        (Law::RetainLeft, crate::statement(0)),
        (Law::RetainRight, expected::right_retention()),
        (Law::Split, expected::split_membership()),
        (Law::Merge, expected::merge_membership()),
        (Law::RecoverLeft, expected::inverse(0)),
        (Law::RecoverRight, expected::inverse(1)),
        (Law::RecoverJoined, expected::joined()),
        (Law::RecoverTagged, expected::tagged()),
        (Law::RecoverAddress, expected::right_address()),
    ]
}

#[test]
fn an_admissible_alternative_is_not_the_implementation_in_the_equations() {
    let approved = goals();
    let binding = Binding::new(&approved).unwrap();
    let mut items = ORDER.map(Law::produce);
    assert_eq!(binding.compare(&items), Ok(()));

    // A,s,xs,ys,m |- merge A s xs ys (left m). Keep both types exactly fixed.
    let sides = crate::choice(crate::member(1, v(2)), crate::member(1, v(1)));
    let left = crate::ctor(sides, 0, vec![v(0)]);
    let merge = items[3].certificate.term.clone();
    let domains = [
        T::universe(0),
        v(0),
        crate::list(v(1)),
        crate::list(v(2)),
        crate::member(0, v(1)),
    ];
    items[0].certificate.term = crate::lam(domains, apply(merge, [v(4), v(3), v(2), v(1), left]));
    check(&approved[0].1, &items[0], None);
    assert_eq!(
        binding.compare(&items),
        Err(Mismatch::Implementation(Law::RetainLeft))
    );
}

#[test]
fn compare_requires_every_goal_claim_and_function_in_order() {
    let approved = goals();
    let binding = Binding::new(&approved).unwrap();
    let mut items = ORDER.map(Law::produce);
    assert_eq!(binding.compare(&items[..8]), Err(Mismatch::Inventory));
    items.swap(0, 1);
    assert_eq!(
        binding.compare(&items),
        Err(Mismatch::Statement(Law::RetainLeft))
    );
    items.swap(0, 1);
    for (i, law) in ORDER.into_iter().enumerate() {
        let item = &mut items[i];
        let old = std::mem::replace(&mut item.certificate.claimed_type, T::universe(0));
        assert_eq!(binding.compare(&items), Err(Mismatch::ClaimedType(law)));
        items[i].certificate.claimed_type = old;
        let old = std::mem::replace(&mut items[i].statement, T::universe(0));
        assert_eq!(binding.compare(&items), Err(Mismatch::Statement(law)));
        items[i].statement = old;
        if i < 4 {
            let other = items[(i + 1) % 4].certificate.term.clone();
            let old = std::mem::replace(&mut items[i].certificate.term, other);
            assert_eq!(binding.compare(&items), Err(Mismatch::Implementation(law)));
            items[i].certificate.term = old;
        }
    }
    assert_eq!(binding.compare(&items), Ok(()));
    items[8].profile.push('x');
    assert_eq!(
        binding.compare(&items),
        Err(Mismatch::Profile(Law::RecoverAddress))
    );
    items[8].profile.pop();

    // The definitions and statements can all match despite a broken proof.
    let T::Induct { cases, .. } = super::body(&mut items[7].certificate.term, 5) else {
        panic!("expected a tagged witness")
    };
    cases.truncate(1);
    assert_eq!(binding.compare(&items), Ok(()));
    check(&approved[7].1, &items[7], Some("invalid_inductive"));
}

// Change an operator at its use site, keeping the complete application spine.
fn operation(mut f: &mut T, arguments: usize) -> &mut T {
    for _ in 0..arguments {
        let T::App(op, _) = f else {
            panic!("expected operation")
        };
        f = op;
    }
    f
}

fn lhs(mut root: &mut T, depth: usize) -> &mut T {
    for _ in 0..depth {
        let T::Pi(_, body) = root else {
            panic!("expected binder")
        };
        root = body;
    }
    let T::Id { lhs, .. } = root else {
        panic!("expected equation")
    };
    lhs
}

#[test]
fn independently_supplied_equations_must_share_the_same_definitions() {
    let mut roots = goals();
    roots.swap(4, 5);
    assert_eq!(Binding::new(&roots).err(), Some(Mismatch::Inventory));
    roots.swap(4, 5);
    let alternate = expected::split();
    let merge = operation(lhs(&mut roots[6].1, 5), 5);
    // Change only the left introduction *inside* Merge. Give both outer
    // equations the same changed Merge so their binary checks still agree.
    let T::Induct { cases, .. } = super::body(merge, 5) else {
        panic!("expected merge")
    };
    *operation(&mut cases[0], 4) = alternate;
    let changed = merge.clone();
    let T::App(_, joined) = lhs(&mut roots[7].1, 5) else {
        panic!("expected application")
    };
    *operation(joined, 5) = changed;
    assert_eq!(
        Binding::new(&roots).err(),
        Some(Mismatch::InconsistentDefinition(Law::Merge))
    );

    let mut roots = goals();
    let T::Induct { cases, .. } = lhs(&mut roots[8].1, 6) else {
        panic!("expected unpack")
    };
    let T::Construct { args, .. } = super::body(&mut cases[1], 1) else {
        panic!("expected tag")
    };
    *operation(&mut args[0], 5) = expected::merge();
    assert_eq!(
        Binding::new(&roots).err(),
        Some(Mismatch::InconsistentDefinition(Law::RecoverAddress))
    );
    roots[8].1 = T::universe(0);
    assert_eq!(
        Binding::new(&roots).err(),
        Some(Mismatch::UnsupportedGoal(Law::RecoverAddress))
    );
}
