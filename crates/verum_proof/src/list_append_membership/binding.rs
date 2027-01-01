//! Structural identity of the functions named by an independently approved suite.
//! No normalization, proof checking or receipt interpretation happens here.
use super::{
    Judgment, Law, PROFILE, T, after, append, apply, choice, ctor, list, mem, member, parameters,
    split::sides, v,
};

/// Order of the independently supplied roots and the nine native judgments.
pub const ORDER: [Law; 9] = [
    Law::RetainLeft,
    Law::RetainRight,
    Law::Split,
    Law::Merge,
    Law::RecoverLeft,
    Law::RecoverRight,
    Law::RecoverJoined,
    Law::RecoverTagged,
    Law::RecoverAddress,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mismatch {
    Inventory,
    UnsupportedGoal(Law),
    InconsistentDefinition(Law),
    Profile(Law),
    Statement(Law),
    ClaimedType(Law),
    Implementation(Law),
}

/// Decode one bounded intensional packet for structural comparison. A
/// successful decode establishes syntax, scope and agreement of the two types.
/// Replay the same immutable bytes separately to establish proof validity.
pub fn decode_packet(bytes: &[u8]) -> Result<Judgment, Box<crate::admission::Report>> {
    crate::admission::decode_judgment(
        bytes,
        crate::proof_checker::Foundation::Intensional,
        crate::admission::AdmissionLimits::DEFAULT,
    )
    .map_err(Box::new)
}

/// A borrowed, verifier-owned set of bounded roots. The four implementations
/// are the actual subterms of those roots. No producer or proof term is queried.
pub struct Binding<'a> {
    goals: &'a [(Law, T)],
    functions: [&'a T; 4],
}

impl<'a> Binding<'a> {
    /// Freeze the complete, ordered approval before requesting evidence.
    /// Only the literal list folds and recovery forms of this profile are supported.
    pub fn new(goals: &'a [(Law, T)]) -> Result<Self, Mismatch> {
        use Mismatch::{InconsistentDefinition, UnsupportedGoal};
        if !goals.iter().map(|(law, _)| *law).eq(ORDER) {
            return Err(Mismatch::Inventory);
        }
        // These four types contain no implementations. The five equations
        // below supply the implementations independently of the producer.
        for (law, root) in &goals[..4] {
            if *root != law.statement() {
                return Err(UnsupportedGoal(*law));
            }
        }
        let pair = |i: usize| {
            let (law, root) = &goals[i];
            binary(*law, root).ok_or(UnsupportedGoal(*law))
        };
        let (split, left) = pair(4)?;
        let (other_split, right) = pair(5)?;
        let (merge, inner_split) = pair(6)?;
        let (outer_split, inner_merge) = pair(7)?;
        if other_split != split {
            return Err(InconsistentDefinition(Law::RecoverRight));
        }
        if inner_split != split {
            return Err(InconsistentDefinition(Law::RecoverJoined));
        }
        if (outer_split, inner_merge) != (split, merge) {
            return Err(InconsistentDefinition(Law::RecoverTagged));
        }
        if introductions(merge).ok_or(UnsupportedGoal(Law::Merge))? != (left, right) {
            return Err(InconsistentDefinition(Law::Merge));
        }
        let ops = address(&goals[8].1).ok_or(UnsupportedGoal(Law::RecoverAddress))?;
        if ops != [split, merge, split, merge] {
            return Err(InconsistentDefinition(Law::RecoverAddress));
        }
        Ok(Self {
            goals,
            functions: [left, right, split, merge],
        })
    }

    /// Compare the same admitted judgments used for independent native replay.
    /// A match establishes identity only. In particular the five equality proofs
    /// are unrestricted here and still require replay against their approved roots.
    pub fn compare(&self, judgments: &[Judgment]) -> Result<(), Mismatch> {
        if judgments.len() != ORDER.len() {
            return Err(Mismatch::Inventory);
        }
        for ((law, goal), item) in self.goals.iter().zip(judgments) {
            if item.profile != PROFILE {
                return Err(Mismatch::Profile(*law));
            }
            if item.statement != *goal {
                return Err(Mismatch::Statement(*law));
            }
            if item.certificate.claimed_type != *goal {
                return Err(Mismatch::ClaimedType(*law));
            }
        }
        for ((law, item), expected) in ORDER.into_iter().zip(judgments).zip(self.functions) {
            if item.certificate.term != *expected {
                return Err(Mismatch::Implementation(law));
            }
        }
        Ok(())
    }
}

// Match the complete telescope and both endpoints apart from the expression
// being decoded. All paths below have fixed lengths and borrow the input.
fn endpoint<'a>(root: &'a T, extra: &[T], ty: T, result: T) -> Option<&'a T> {
    let mut body = root;
    for expected in parameters().iter().chain(extra) {
        let T::Pi(domain, next) = body else {
            return None;
        };
        if **domain != *expected {
            return None;
        }
        body = next;
    }
    let T::Id {
        ty: carrier,
        lhs,
        rhs,
    } = body
    else {
        return None;
    };
    (**carrier == ty && **rhs == result).then_some(lhs.as_ref())
}

fn specialized<'a>(mut f: &'a T, args: &[T; 4]) -> Option<&'a T> {
    for expected in args.iter().rev() {
        let T::App(op, arg) = f else { return None };
        if **arg != *expected {
            return None;
        }
        f = op;
    }
    matches!(f, T::Lam(..)).then_some(f)
}

fn call<'a>(term: &'a T, args: &[T; 4]) -> Option<(&'a T, &'a T)> {
    let T::App(f, input) = term else { return None };
    Some((specialized(f, args)?, input))
}

fn binary(law: Law, root: &T) -> Option<(&T, &T)> {
    let tags = sides(1, v(2));
    let (input, ty, rhs) = match law {
        Law::RecoverLeft => (member(0, v(1)), tags.clone(), ctor(tags, 0, [v(0)])),
        Law::RecoverRight => (member(0, v(0)), tags.clone(), ctor(tags, 1, [v(0)])),
        Law::RecoverJoined => (after(0, 1), after(1, 2), v(0)),
        Law::RecoverTagged => (sides(0, v(1)), tags, v(0)),
        _ => return None,
    };
    let args = [v(4), v(3), v(2), v(1)];
    let (outer, inner) = call(endpoint(root, &[input], ty, rhs)?, &args)?;
    let (inner, witness) = call(inner, &args)?;
    (*witness == v(0)).then_some((outer, inner))
}

fn introductions(mut merge: &T) -> Option<(&T, &T)> {
    for expected in parameters().into_iter().chain([sides(0, v(1))]) {
        let T::Lam(domain, next) = merge else {
            return None;
        };
        if **domain != expected {
            return None;
        }
        merge = next;
    }
    let T::Induct {
        scrutinee,
        motive,
        cases,
    } = merge
    else {
        return None;
    };
    let [left, right] = cases.as_slice() else {
        return None;
    };
    if **scrutinee != v(0) || **motive != T::lam(sides(1, v(2)), after(2, 3)) {
        return None;
    }
    let args = [v(4), v(3), v(2), v(1)];
    Some((specialized(left, &args)?, specialized(right, &args)?))
}

// The three-list telescope has one extra binder. Each right branch binds
// its payload before specializing the inner operation to y and z.
fn at(d: usize, xs: T) -> T {
    apply(mem(), [v(d + 4), v(d + 3), xs])
}

fn suffix(d: usize) -> T {
    apply(append(), [v(d + 4), v(d + 1), v(d)])
}

fn tags(d: usize) -> T {
    choice(at(d, v(d + 2)), choice(at(d, v(d + 1)), at(d, v(d))))
}

fn mapping(term: &T, domain: T, out: T) -> Option<(&T, &T)> {
    let T::Induct {
        scrutinee,
        motive,
        cases,
    } = term
    else {
        return None;
    };
    let [left, T::Lam(input, body)] = cases.as_slice() else {
        return None;
    };
    let T::Construct {
        data,
        constructor: 1,
        args,
    } = body.as_ref()
    else {
        return None;
    };
    let [payload] = args.as_slice() else {
        return None;
    };
    if **input != domain
        || **data != out
        || **motive != T::lam(choice(at(1, v(3)), domain), out.clone())
        || *left != T::lam(at(1, v(3)), ctor(out, 0, [v(0)]))
    {
        return None;
    }
    let (op, arg) = call(payload, &[v(6), v(5), v(3), v(2)])?;
    (*arg == v(0)).then_some((op, scrutinee.as_ref()))
}

fn address(root: &T) -> Option<[&T; 4]> {
    let lhs = endpoint(root, &[list(v(3)), tags(0)], tags(1), v(0))?;
    let (inner_split, unpacked) = mapping(lhs, at(1, suffix(1)), tags(2))?;
    let outer = [v(5), v(4), v(3), suffix(1)];
    let (outer_split, joined) = call(unpacked, &outer)?;
    let (outer_merge, packed) = call(joined, &outer)?;
    let pair = choice(at(1, v(2)), at(1, v(1)));
    let compressed = choice(at(2, v(4)), at(2, suffix(2)));
    let (inner_merge, witness) = mapping(packed, pair, compressed)?;
    (*witness == v(0)).then_some([outer_split, outer_merge, inner_split, inner_merge])
}
