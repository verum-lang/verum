//! GST 26c7e2af, goal:strata:incidence, tests/Incidence.lean (64922581…).
//! The checked data below are frozen transcriptions of the captures in
//! tools/check_incidence.py. GST_INCIDENCE_ROOT enables an external cross-check.
//! Rust validates literal bounds and emits source. All claims and concrete
//! counterexamples go through the ordinary finite profile and native replay.
#[path = "gst_incidence/captures.rs"]
mod captures;
#[allow(dead_code)]
mod gst_support;

use std::fmt::Write;
use verum_common::{Maybe, Text};
use verum_proof::{
    admission::{self, ReplayOutcome},
    proof_checker::Term,
};
use verum_source_proof::{SourceOutcome, finite};

const MODEL: &str = include_str!("gst_incidence/model.vr");
const PAIRS: &str = concat!(
    include_str!("gst_incidence/model.vr"),
    "\n",
    include_str!("gst_incidence/pairs.vr")
);
const POSITIONS: &[usize] = &[7, 3];

fn accepted(name: &str, source: &str, arities: &[usize]) -> admission::Judgment {
    let report = gst_support::check(finite::PROFILE, name, source, SourceOutcome::Verified);
    let binding = report.implementation.unwrap();
    assert_eq!(binding.input_cases, arities.iter().product::<usize>());
    assert_eq!((binding.requires_count, binding.ensures_count), (0, 1));
    assert_eq!(binding.obligations.len(), 1);
    assert_eq!(binding.obligations[0].owner, report.source);
    // A product count alone would also accept a different domain factorization.
    let mut ty = &binding.function_type;
    for &n in arities {
        let Term::Pi(domain, body) = ty else {
            panic!("missing parameter")
        };
        assert!(matches!(domain.as_ref(), Term::Data { constructors, .. }
            if constructors.len() == n && constructors.iter().all(|c| c.fields.is_empty())));
        ty = body;
    }
    assert_eq!(*ty, finite::boolean());
    report.judgment.unwrap()
}

fn rejected(name: &str, source: &str, at: &[&str]) {
    let report = gst_support::check(finite::PROFILE, name, source, SourceOutcome::Rejected);
    assert_eq!(report.diagnostic.unwrap().code, "type_mismatch");
    assert_eq!(report.native.unwrap().outcome, ReplayOutcome::Rejected);
    let witness = report.counterexample.expect("checked counterexample");
    assert!(
        witness
            .arguments
            .iter()
            .map(|x| x.as_str())
            .eq(at.iter().copied()),
        "{name}: {:?}",
        witness.arguments
    );
    let replay = admission::replay(&serde_json::to_vec(&witness.judgment).unwrap());
    assert_eq!(replay.outcome, ReplayOutcome::Accepted);
    assert_eq!(replay, witness.native);
}

#[test]
fn ordered_rows_and_msb_first_coordinates() {
    let mut judgment = accepted("cyclic_shifts", MODEL, POSITIONS);
    accepted("line_xor", MODEL, POSITIONS);
    accepted("recover_index", MODEL, &[7]);
    accepted("recover_nonzero", MODEL, &[2, 2, 2]);
    // Remove one induction case without changing the statement or source.
    let Term::Let { body, .. } = &mut judgment.certificate.term else {
        panic!()
    };
    let Term::Lam(_, induction) = body.as_mut() else {
        panic!()
    };
    let Term::Induct { cases, .. } = induction.as_mut() else {
        panic!()
    };
    assert_eq!(cases.len(), 7);
    cases.pop();
    let replay = admission::replay(&serde_json::to_vec(&judgment).unwrap());
    assert_eq!(replay.outcome, ReplayOutcome::Rejected);
}

#[test]
fn xor_exactly_characterizes_collinearity_on_distinct_ordered_triples() {
    accepted("membership", MODEL, &[7, 7]);
    accepted("xor_iff_collinear", MODEL, &[7, 7, 7]);
    let missing = MODEL.replace("|| (row6(i) && row6(j) && row6(k))", "");
    rejected("xor_iff_collinear", &missing, &["Ix[0]", "Ix[1]", "Ix[3]"]);
    let unguarded = MODEL.replace("same(i,j) || same(i,k) || same(j,k) || ", "");
    rejected(
        "xor_iff_collinear",
        &unguarded,
        &["Ix[0]", "Ix[0]", "Ix[0]"],
    );
}

// No modular reduction at the boundary. Word 7 (111) is legal, index 7 is not.
type Checked<T> = Result<T, &'static str>;

fn literal<const N: usize>(raw: &str) -> Checked<usize> {
    let n = raw.parse::<usize>().map_err(|_| "invalid natural")?;
    if n.to_string() != raw {
        return Err("noncanonical literal");
    }
    if n >= N {
        return Err("outside finite type");
    }
    Ok(n)
}

fn total<const N: usize, T: Copy>(rows: &[(&str, T)]) -> Checked<[T; N]> {
    let mut slots = [None; N];
    for &(key, value) in rows {
        if slots[literal::<N>(key)?].replace(value).is_some() {
            return Err("duplicate index");
        }
    }
    if N == 0 || slots.iter().any(Maybe::is_none) {
        return Err("incomplete domain");
    }
    Ok(slots.map(Maybe::unwrap))
}

// V.17 §17.3.1 in the two-column print order. Keep the row keys.
const PRINTED: &str = "001,010,100,011,110,111,101";
const TOMOGRAPHY: [(&str, &str, &str, &str); 2] = [
    ("ru", "1,2,4,3,6,7,5", "1", "3"),
    ("en", "1,2,4,3,6,7,5", "1", "3"),
];
const ROWS: [(&str, [&str; 3]); 7] = [
    ("0", ["1", "2", "4"]),
    ("4", ["5", "6", "1"]),
    ("1", ["2", "3", "5"]),
    ("5", ["6", "0", "2"]),
    ("2", ["3", "4", "6"]),
    ("6", ["0", "1", "3"]),
    ("3", ["4", "5", "0"]),
];

// Use direct matches for the observations. Sharing point/bit with MODEL
// would also permute the reference if either projection were transposed.
fn lines(rows: &[(&str, [&str; 3])]) -> Checked<Text> {
    let mut s = Text::from(MODEL);
    s.push_str(
        "\nfn printed_lines(t: Ix, k: Place) -> Bool ensures result { let seen = match t {\n",
    );
    for (i, [a, b, c]) in total::<7, _>(rows)?.into_iter().enumerate() {
        writeln!(
            s,
            "Ix.I{i} => match k {{ Place.First => Ix.I{}, Place.Second => Ix.I{}, Place.Third => Ix.I{} }},",
            literal::<7>(a)?,
            literal::<7>(b)?,
            literal::<7>(c)?
        )
        .unwrap();
    }
    s.push_str("}; same(line(t,k),seen) }");
    Ok(s)
}

fn word_table(words: &str, binary: bool) -> Checked<Text> {
    let mut s = Text::from("match i {\n");
    let mut words = words.split(',');
    for i in 0..7 {
        let word = words.next().ok_or("missing word")?;
        let n = if binary {
            if word.len() != 3 || !word.bytes().all(|c| matches!(c, b'0' | b'1')) {
                return Err("expected three bits");
            }
            usize::from_str_radix(word, 2).unwrap()
        } else {
            literal::<8>(word)?
        };
        writeln!(
            s,
            "Ix.I{i} => match k {{ Place.First => {}, Place.Second => {}, Place.Third => {} }},",
            n & 4 != 0,
            n & 2 != 0,
            n & 1 != 0
        )
        .unwrap();
    }
    if words.next().is_some() {
        return Err("extra word");
    }
    s.push_str("}");
    Ok(s)
}

fn labels(name: &str, words: &str, binary: bool) -> Checked<Text> {
    let table = word_table(words, binary)?;
    Ok(format!(
        "{MODEL}\nfn {name}(i: Ix, k: Place) -> Bool ensures result {{
        let seen = {table};
        coordinate(i,k) == seen
    }}"
    )
    .into())
}

fn offsets(name: &str, a: &str, b: &str) -> Checked<Text> {
    fn advance(n: usize) -> Text {
        (0..n).fold(Text::from("p"), |s, _| format!("step({s})").into())
    }
    let (a, b) = (literal::<7>(a)?, literal::<7>(b)?);
    Ok(format!(
        "{MODEL}\nfn {name}(p: Ix, k: Place) -> Bool ensures result {{
        let t = {};
        let seen = match k {{ Place.First => p, Place.Second => {}, Place.Third => {} }};
        same(line(t,k),seen)
    }}",
        advance(6),
        advance(a),
        advance(b)
    )
    .into())
}

#[test]
fn printed_coordinates_and_ordered_lines_are_independently_bound() {
    if let Some(root) = std::env::var_os("GST_INCIDENCE_ROOT") {
        captures::verify(std::path::Path::new(&root));
    }
    let name = "printed_coordinates";
    accepted(name, &labels(name, PRINTED, true).unwrap(), POSITIONS);
    rejected(
        name,
        &labels(name, "010,001,100,011,110,111,101", true).unwrap(),
        &["Ix[0]", "Place[1]"],
    );
    accepted("printed_lines", &lines(&ROWS).unwrap(), POSITIONS);
    let mut wrong = ROWS;
    wrong[1] = ("4", ["5", "6", "2"]);
    rejected(
        "printed_lines",
        &lines(&wrong).unwrap(),
        &["Ix[4]", "Place[2]"],
    );
}

#[test]
fn tomography_words_and_offsets_are_independent_in_each_language() {
    for (lang, words, a, b) in TOMOGRAPHY {
        let name = format!("words_{lang}");
        accepted(&name, &labels(&name, words, false).unwrap(), POSITIONS);
        rejected(
            &name,
            &labels(&name, "2,1,4,3,6,7,5", false).unwrap(),
            &["Ix[0]", "Place[1]"],
        );
        let name = format!("offsets_{lang}");
        accepted(&name, &offsets(&name, a, b).unwrap(), POSITIONS);
        rejected(
            &name,
            &offsets(&name, a, "4").unwrap(),
            &["Ix[0]", "Place[2]"],
        );
    }
}

#[test]
fn transposing_a_projection_also_changes_the_observed_result() {
    let bits = labels("printed_coordinates", PRINTED, true)
        .unwrap()
        .replace(
            "Place.First => high, Place.Second => middle",
            "Place.First => middle, Place.Second => high",
        );
    rejected("printed_coordinates", &bits, &["Ix[1]", "Place[0]"]);
    let points = lines(&ROWS).unwrap().replace(
        "Place.First => a, Place.Second => b",
        "Place.First => b, Place.Second => a",
    );
    rejected("printed_lines", &points, &["Ix[0]", "Place[0]"]);
}

#[test]
fn literal_bounds_and_coverage_precede_cyclic_arithmetic() {
    assert_eq!(literal::<8>("7"), Ok(7));
    for n in [
        "7",
        "8",
        "14",
        "-1",
        "+1",
        "03",
        " 1",
        "1.0",
        "18446744073709551616",
    ] {
        assert!(literal::<7>(n).is_err(), "{n}");
        assert!(offsets("offsets", n, "3").is_err());
        let mut bad = ROWS;
        bad[3].1[1] = n;
        assert!(lines(&bad).is_err());
    }
    assert_eq!(
        total::<3, _>(&[("2", 5), ("0", 2), ("1", 1)]),
        Ok([2, 1, 5])
    );
    assert_eq!(lines(&ROWS[..6]), Err("incomplete domain"));
    let mut duplicate = ROWS;
    duplicate[6].0 = "0";
    assert_eq!(lines(&duplicate), Err("duplicate index"));
    for words in ["1,2,4,3,6,7", "1,2,4,3,6,7,5,0", "1,2,4,3,6,8,5"] {
        assert!(word_table(words, false).is_err());
    }
    assert!(word_table("01,010,100,011,110,111,101", true).is_err());
}

#[test]
fn bypassing_the_literal_adapter_still_cannot_hide_a_missing_case() {
    let arm = "Ix.I6 => Ix.I0,";
    for (replacement, code, reason) in [
        ("", "ill_typed_source", "non-exhaustive match"),
        (
            "Ix.I5 => Ix.I0,",
            "ill_typed_source",
            "overlapping match arms",
        ),
        (
            "Ix.I6 => Ix.I7,",
            "unbound_or_duplicate_binder",
            "unknown constructor Ix.I7",
        ),
    ] {
        let report = gst_support::check(
            finite::PROFILE,
            "cyclic_shifts",
            &MODEL.replace(arm, replacement),
            SourceOutcome::Rejected,
        );
        let diagnostic = report.diagnostic.unwrap();
        assert_eq!(diagnostic.code, code);
        assert_eq!(diagnostic.message, reason);
        assert!(report.native.is_none() && report.counterexample.is_none());
    }
    let bad_wrap = MODEL.replace(arm, "Ix.I6 => Ix.I1,");
    rejected("cyclic_shifts", &bad_wrap, &["Ix[3]", "Place[2]"]);
}

#[test]
fn using_raw_indices_as_words_already_fails_on_the_first_line() {
    let raw = word_table("0,1,2,3,4,5,6", false).unwrap();
    let source = MODEL.replace("bit(k, high(i), middle(i), low(i))", &raw);
    rejected("line_xor", &source, &["Ix[0]", "Place[0]"]);
}

fn altered(name: &str, old: &str, new: &str, at: &[&str]) {
    assert_eq!(PAIRS.matches(old).count(), 1);
    rejected(name, &PAIRS.replace(old, new), at);
}

#[test]
fn count_agrees_with_binary_addition_and_detects_lost_witnesses() {
    accepted("count_bits", PAIRS, &[2; 7]);
    altered(
        "count_bits",
        "mark(y,g)",
        "y",
        &["false", "false", "false", "false", "false", "false", "true"],
    );
    accepted("unique_join", PAIRS, &[7, 7]);
    accepted("unique_intersection", PAIRS, &[7, 7]);
    altered(
        "unique_join",
        "row1(i) && row1(j),",
        "row0(i) && row0(j),",
        &["Ix[1]", "Ix[2]"],
    );
    altered(
        "unique_intersection",
        "crosses(s,t,Ix.I2)",
        "false",
        &["Ix[0]", "Ix[1]"],
    );
}

#[test]
fn cyclic_pair_representatives_cover_each_distinct_pair_once() {
    accepted("edges", PAIRS, &[7, 7]);
    accepted("pole_symmetric", PAIRS, &[7, 7, 3]);
    accepted("pole_third", PAIRS, &[7, 7]);
    accepted("one_per_distance", PAIRS, POSITIONS);
    altered(
        "edges",
        "Place.Third => step(b)",
        "Place.Third => a",
        &["Ix[0]", "Ix[1]"],
    );
    altered(
        "pole_third",
        "let k = pole_label(i,j);\n    same",
        "let k = i;\n    same",
        &["Ix[0]", "Ix[1]"],
    );
    altered(
        "one_per_distance",
        "pole_in_slot(Ix.I6,d,k)",
        "false",
        &["Ix[0]", "Place[2]"],
    );
}

#[test]
fn separators_use_the_fingerprint_position_and_exclude_the_pole() {
    for name in ["four_separators", "position_order", "distinguish_points"] {
        accepted(name, PAIRS, &[7, 7]);
    }
    accepted("separation_by_pole", PAIRS, &[7, 7, 7]);
    altered(
        "position_order",
        "step(step(step(step(step(step(p))))))",
        "step(step(step(step(step(p)))))",
        &["Ix[0]", "Ix[1]"],
    );
    altered(
        "four_separators",
        "Count.C4 => true",
        "Count.C3 => true",
        &["Ix[0]", "Ix[1]"],
    );
    altered(
        "separation_by_pole",
        "cuts == !incident",
        "cuts == incident",
        &["Ix[0]", "Ix[1]", "Ix[0]"],
    );
}

#[test]
fn separator_sets_and_pole_words_agree_on_all_21_by_21_comparisons() {
    for (name, slot, other) in [
        ("compare_one", "First", "Second"),
        ("compare_two", "Second", "First"),
        ("compare_three", "Third", "First"),
    ] {
        accepted(name, PAIRS, &[7, 7, 3]);
        // A duplicated slice would miss the changed partner at this distance.
        let changed = format!(
            "let w = match d {{ Place.{slot} => partner(i,Place.{other}), _ => j }};
             let equal_cuts = same_separators(i,w,u,v);"
        );
        altered(
            name,
            "let equal_cuts = same_separators(i,j,u,v);",
            &changed,
            &["Ix[0]", "Ix[0]", "Place[0]"],
        );
    }
}
