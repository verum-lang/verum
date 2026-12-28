//! The independent statements of the owner and partition proofs.
use verum_proof::proof_checker::Term;

fn telescope<const N: usize>(domains: [Term; N], result: Term) -> Term {
    domains
        .into_iter()
        .rev()
        .fold(result, |b, d| Term::pi(d, b))
}

fn product(a: Term, b: Term, arrows: bool) -> Term {
    let (v, lam, pi, sigma, app) = (Term::var, Term::lam, Term::pi, Term::sigma, Term::app);
    let u = || Term::universe(0);
    let body = if arrows {
        sigma(pi(v(1), v(1)), pi(v(1), v(3)))
    } else {
        sigma(v(1), v(1))
    };
    app(app(lam(u(), lam(u(), body)), a), b)
}

pub(super) fn iff(a: Term, b: Term) -> Term {
    product(a, b, true)
}
fn both(a: Term, b: Term) -> Term {
    product(a, b, false)
}

fn owners(body: Term) -> Term {
    let (v, pi) = (Term::var, Term::pi);
    let u = || Term::universe(0);
    telescope([u(), pi(v(0), u()), pi(v(1), u()), v(2)], body)
}

fn anchor_statement(every: bool) -> Term {
    let (v, pi, sigma, app) = (Term::var, Term::pi, Term::sigma, Term::app);
    // After the first four binders the offsets are anchor 0, survives 1,
    // kept 2 and Owner 3. Each additional premise binds one proof.
    let exact = pi(v(3), iff(app(v(3), v(0)), app(v(2), v(0))));
    let pick = pi(sigma(v(4), app(v(4), v(0))), app(v(4), v(2)));
    let quantity = if every { pi } else { sigma };
    owners(telescope(
        [exact, pick],
        iff(quantity(v(5), app(v(4), v(0))), app(v(3), v(2))),
    ))
}

fn segmented_statement(wrong_witness: bool) -> Term {
    let (v, pi, sigma, app, eq) = (Term::var, Term::pi, Term::sigma, Term::app, Term::id_ty);
    let u = || Term::universe(0);
    let absurd = pi(u(), pi(v(1), v(1)));
    let clash = pi(eq(v(4), v(2), v(3)), v(2));
    let bits = telescope(
        [
            v(5),
            u(),
            pi(eq(v(7), v(1), v(6)), v(1)),
            pi(eq(v(8), v(2), v(6)), v(2)),
        ],
        v(2),
    );
    let pick = pi(sigma(v(14), app(v(14), v(0))), app(v(14), v(12)));

    // Under pick the slots are field_only 1, active 2, seen 3, no 8, yes 9,
    // B 10, full 11, anchor 12, survives 13, kept 14, Owner 15.
    let flag = |depth: usize, bit: usize, value: usize| {
        eq(v(10 + depth), v(bit + depth), v(value + depth))
    };
    let correspondence = || iff(app(v(15), v(0)), app(v(14), v(0)));
    let required = pi(eq(v(17), v(1), v(14)), app(v(16), v(2)));
    let agrees = pi(app(v(15), v(1)), app(v(14), v(2)));
    let local = pi(
        v(15),
        both(
            correspondence(),
            pi(
                flag(1, 2, 9),
                both(flag(2, 3, 9), both(flag(2, 1, 8), both(required, agrees))),
            ),
        ),
    );

    // A full-output match in any slot cannot replace a surviving owner.
    let exists = sigma(v(16), app(v(if wrong_witness { 13 } else { 15 }), v(0)));
    let all = pi(v(16), pi(app(v(15), v(0)), app(v(14), v(1))));
    let permitted = pi(flag(0, 2, 9), both(flag(1, 3, 9), both(exists, all)));
    let field_only = pi(flag(0, 1, 9), flag(1, 2, 8));
    let global = both(pi(v(15), correspondence()), both(permitted, field_only));

    owners(telescope(
        [
            pi(v(3), u()),
            u(),
            v(0),
            v(1),
            u(),
            absurd,
            clash,
            bits,
            v(6),
            v(7),
            v(8),
            pick,
        ],
        iff(local, global),
    ))
}

fn partition_statement(skip_owner: bool) -> Term {
    let (v, pi, app, sigma) = (Term::var, Term::pi, Term::app, Term::sigma);
    let u = || Term::universe(0);
    // Context after the five parameters: P 0, owner 1, K 2, J 3, Owner 4.
    // Binding o, j, k shifts owner to 4 and o to 2. A reflexivity witness
    // for o alone would not link the returned slot to the requested owner.
    let at = || app(app(v(4), v(1)), v(0));
    let path = Term::id_ty(v(7), if skip_owner { v(2) } else { at() }, v(2));
    let cover = pi(v(4), sigma(v(4), sigma(app(v(4), v(0)), path)));
    let global = pi(v(5), app(v(2), v(0)));
    let local = pi(v(4), pi(app(v(4), v(0)), app(v(3), at())));
    [
        u(),
        u(),
        pi(v(0), u()),
        pi(v(1), pi(app(v(1), v(0)), v(4))),
        pi(v(3), u()),
        cover,
    ]
    .into_iter()
    .rev()
    .fold(iff(global, local), |body, ty| pi(ty, body))
}

pub(super) fn expected(name: &str, mutate: bool) -> Term {
    match name {
        "anchor_iff" => anchor_statement(mutate),
        "segmented_iff" => segmented_statement(mutate),
        "partition_iff" => partition_statement(mutate),
        _ => panic!("unexpected owner theorem {name}"),
    }
}
