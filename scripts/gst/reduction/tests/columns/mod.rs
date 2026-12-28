//! Concrete dictionary checks for columns_iff. Reuse the admitted owner's
//! reads and comparisons, including their actual nominal types. The host
//! binds atoms to finite constructors. Both checkers reduce the equations.
mod proof;

use super::fixture::{owners, pair};
use proof::{carrier, prove, select, tag};
use std::{env, path::PathBuf};
use verum_common::{List, Maybe};
use verum_gst_reduction::{Event, Evidence};
use verum_proof::{admission::ReplayOutcome, proof_checker::Term as T};
use verum_source_proof::finite::boolean;

type Atom = Maybe<u64>;

// The complete comparison follows present, kept, required and projection.
// Split its left-associated conjunction without evaluating any condition.
fn comparisons(e: &Evidence, width: usize) -> (&T, List<&T>) {
    let original = e.report.judgment.as_ref().unwrap();
    assert_eq!(original.statement, original.certificate.claimed_type);
    let T::Let { value, .. } = &original.statement else {
        panic!("missing universal predicate")
    };
    let T::Lam(owner, contract) = value.as_ref() else {
        panic!("missing owner")
    };
    let T::Induct { cases, .. } = contract.as_ref() else {
        panic!("missing contract")
    };
    let [_, T::Let { value, .. }] = cases.as_slice() else {
        panic!("missing function body")
    };
    let mut locals = value.as_ref();
    for _ in 0..4 {
        let T::Let { body, .. } = locals else {
            panic!("missing table binding")
        };
        locals = body;
    }
    let T::Let { value, .. } = locals else {
        panic!("missing full-output comparison")
    };
    let mut full = value.as_ref();
    let mut columns = List::new();
    for _ in 1..width {
        let T::Induct {
            scrutinee,
            motive,
            cases,
        } = full
        else {
            panic!("missing comparison")
        };
        assert_eq!(motive.as_ref(), &T::lam(boolean(), boolean()));
        assert_eq!(cases.len(), 2);
        assert_eq!(cases[0], tag(&boolean(), 0));
        columns.push(&cases[1]);
        full = scrutinee.as_ref();
    }
    columns.push(full);
    columns.reverse();
    (owner, columns)
}

// Read the alphabet in declaration order. Unlike the input-derived set of
// supported atoms below, the decoder uses only labels emitted in the source.
fn dictionary(e: &Evidence, index: usize) -> (T, List<Atom>) {
    let prefix = format!("type Cell{index} is ");
    let source = e.request.source.as_str();
    let offset = source.find(prefix.as_str()).unwrap();
    let line = source[offset..].lines().next().unwrap();
    let alphabet: List<_> = line[prefix.len()..]
        .strip_suffix(';')
        .unwrap()
        .split(" | ")
        .map(|name| match name {
            "Gap" => None,
            _ => Some(name.strip_prefix('T').unwrap().parse::<u64>().unwrap()),
        })
        .collect();
    let name = format!("source:{}:{offset}:Cell{index}", e.segment.source_sha256);
    (carrier(&name, alphabet.len()), alphabet)
}

// Close only the two scrutinees. All arms and both motives must be exactly
// those checked for this owner and column in the original judgment.
fn tables(comparison: &T, owner: &T, cell: &T) -> (T, T, usize) {
    let T::Induct {
        scrutinee,
        motive,
        cases,
    } = comparison
    else {
        panic!("missing target table")
    };
    assert_eq!(motive.as_ref(), &T::lam(cell.clone(), boolean()));
    let yes = tag(&boolean(), 1);
    let mut selected = cases.iter().enumerate().filter(|(_, arm)| **arm == yes);
    let (target, _) = selected.next().expect("missing decision tag");
    assert!(selected.next().is_none());
    let test = select(cell, &boolean(), T::var(0), cases.iter().cloned());
    let T::Induct {
        scrutinee,
        motive,
        cases,
    } = scrutinee.as_ref()
    else {
        panic!("missing row table")
    };
    assert_eq!(scrutinee.as_ref(), &T::var(4));
    assert_eq!(motive.as_ref(), &T::lam(owner.clone(), cell.clone()));
    let read = select(owner, cell, T::var(0), cases.iter().cloned());
    (read, test, target)
}

fn check(event: &Event, evidence: &Evidence) {
    let checker = env::var_os("VERUM_LEAN_REPLAY").map(PathBuf::from);
    let output = event.decision.as_ref().unwrap();
    let rows = &event.candidates;
    let width = rows
        .iter()
        .map(|p| p.output.len())
        .fold(output.len(), usize::max);
    let (owner, columns) = comparisons(evidence, width);
    let projected = event.positions.len();
    let dictionaries: List<_> = (0..width)
        .map(|i| dictionary(evidence, projected + i))
        .collect();
    assert_eq!(width, 2);
    assert_eq!(dictionaries[0].1.len(), dictionaries[1].1.len());
    assert_ne!(dictionaries[0].1, dictionaries[1].1);

    // The event-wide alphabet is independent of the per-column order.
    // Bind its interpretation in the name of the closed finite carrier.
    let mut atoms: List<Atom> = [None, Some(0)]
        .into_iter()
        .chain(rows.iter().flat_map(|p| p.output.iter().copied().map(Some)))
        .chain(output.iter().copied().map(Some))
        .collect();
    atoms.sort_unstable();
    atoms.dedup();
    let raw = carrier(
        &format!("atoms/1:{}", serde_json::to_string(&atoms).unwrap()),
        atoms.len(),
    );
    let literal = |a: &Atom| tag(&raw, atoms.binary_search(a).unwrap());
    for (i, comparison) in columns.into_iter().enumerate() {
        let (cell, labels) = &dictionaries[i];
        let (read, test, selected) = tables(comparison, owner, cell);
        let input: List<_> = rows
            .iter()
            .enumerate()
            .map(|(o, p)| {
                assert_eq!(p.id, o as u64);
                p.output.get(i).copied()
            })
            .collect();
        let target = output.get(i).copied();
        let mut supported = input.clone();
        supported.extend([target, None, Some(0)]);
        supported.sort_unstable();
        supported.dedup();
        assert_eq!(supported.len(), labels.len());
        let known = carrier(
            &format!("known/1:{}:{i}", evidence.segment.source_sha256),
            supported.len(),
        );
        let decode =
            |index: T, names: &[Atom]| select(cell, &raw, index, names.iter().map(literal));
        let read_atom = |value: T| decode(value, labels.as_slice());
        let prefix = format!("decision-{}/column-{i}", output.len());

        // Only supported atoms are quantified. Values outside this local
        // dictionary receive an arbitrary code that never enters this law.
        let embedding = select(&known, &raw, T::var(0), supported.iter().map(literal));
        let encode = |value| {
            select(
                &raw,
                cell,
                value,
                atoms
                    .iter()
                    .map(|a| tag(cell, supported.binary_search(a).unwrap_or(0))),
            )
        };
        let encoded = encode(embedding.clone());
        let other = &dictionaries[1 - i].1;
        let changed = labels.iter().zip(other).position(|(a, b)| a != b).unwrap();
        prove(
            checker.as_deref(),
            &format!("{prefix}/inverse"),
            (&known, &raw),
            (read_atom(encoded.clone()), embedding.clone()),
            (decode(encoded, other.as_slice()), embedding),
            supported.iter().map(literal),
            changed,
        );

        // Read every owner, including incompatible rows. Substituting a
        // present zero for the empty output's gap is a false concrete claim.
        let expected = select(owner, &raw, T::var(0), input.iter().map(literal));
        let mut wrong = input.clone();
        let different = input.iter().position(|a| *a != input[0]).unwrap();
        wrong.swap(0, different);
        prove(
            checker.as_deref(),
            &format!("{prefix}/row-tag"),
            (owner, cell),
            (read.clone(), encode(expected.clone())),
            (
                read.clone(),
                encode(select(owner, &raw, T::var(0), wrong.iter().map(literal))),
            ),
            input
                .iter()
                .map(|a| tag(cell, supported.binary_search(a).unwrap())),
            different,
        );
        wrong.clone_from(&input);
        assert_eq!(wrong[0], None);
        wrong[0] = Some(0);
        prove(
            checker.as_deref(),
            &format!("{prefix}/read"),
            (owner, &raw),
            (read_atom(read.clone()), expected),
            (
                read_atom(read),
                select(owner, &raw, T::var(0), wrong.iter().map(literal)),
            ),
            input.iter().map(literal),
            0,
        );

        // Check every arm, including unused tags in the decision column.
        let bit = |yes: bool| tag(&boolean(), usize::from(yes));
        let matches = |goal: Atom| {
            select(
                &raw,
                &boolean(),
                read_atom(T::var(0)),
                atoms.iter().map(|a| bit(*a == goal)),
            )
        };
        let substitute = if target.is_none() { Some(0) } else { None };
        let chosen = tag(cell, selected);
        let choice = |value| T::id_ty(cell.clone(), chosen.clone(), encode(literal(&value)));
        proof::check(
            checker.as_deref(),
            &format!("{prefix}/decision-tag"),
            T::refl(chosen.clone()),
            choice(target),
            choice(substitute),
        );
        prove(
            checker.as_deref(),
            &format!("{prefix}/target"),
            (cell, &boolean()),
            (test.clone(), matches(target)),
            (test, matches(substitute)),
            labels.iter().map(|a| bit(*a == target)),
            selected,
        );
    }
}

#[test]
fn dictionary_inverse_reads_and_decision_on_real_columns() {
    let workers = pair();
    for full in [&[9, 0][..], &[9][..]] {
        let mut event = owners(5);
        for (row, values) in
            event
                .candidates
                .iter_mut()
                .zip([&[][..], &[0], full, &[2, 9], &[2, u64::MAX]])
        {
            row.output = values.iter().copied().collect();
        }
        event.retained = [2].into_iter().collect();
        event.decision = Some(full.iter().copied().collect());
        let plan = event.plan().unwrap();
        assert_eq!(plan.bounds().len(), 1);
        let evidence = plan.evidence(&workers, 0).unwrap();
        assert_eq!(evidence.native.outcome, ReplayOutcome::Accepted);
        assert_eq!(evidence.report.status, "verified");
        assert_eq!(evidence.segment.bounds.slots, 0..5);
        check(&event, &evidence);
    }
}
