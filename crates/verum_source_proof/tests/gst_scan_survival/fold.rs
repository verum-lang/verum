//! Link the update of one option to the common survivor test, preserving
//! the original graph's declarations and exact dependencies.
use super::{GRAPH, Node, ROOT, SOURCE, fold_statement as law, relabel, request};
use law::Mutation;
use std::{env, path::Path};
use verum_common::{List, Maybe};
use verum_proof::admission::ReplayOutcome;
use verum_source_proof::{
    modules::{self, ModuleInput},
    sha256,
};

const FOLD: Node = Node {
    name: "gst.fold",
    symbol: "scan_fold",
    source: include_str!("scan_fold.vr"),
    imports: &[],
    statement: || law::scan(Mutation::Original),
};
const RESULT: Node = Node {
    name: "gst.result",
    symbol: "fold_survival",
    source: include_str!("fold_survival.vr"),
    imports: &["gst.fold", ROOT],
    statement: || law::combined(Mutation::Original),
};

fn bytes(changed: Maybe<(&str, &str, &str)>) -> List<u8> {
    let mut graph = request(SOURCE);
    graph.root = RESULT.name.into();
    for n in [&FOLD, &RESULT] {
        graph.modules.push(ModuleInput {
            name: n.name.into(),
            source: n.source.into(),
        });
    }
    if let Some((target, old, new)) = changed {
        let node = graph.modules.iter_mut().find(|n| n.name == target).unwrap();
        assert_eq!(node.source.matches(old).count(), 1, "{target}: {old}");
        node.source = node.source.replace(old, new).into();
    }
    serde_json::to_vec(&graph).unwrap().into()
}

#[test]
fn fold_from_vacant_selects_the_common_anchor() {
    let source = Path::new(env!("CARGO_BIN_EXE_verum-source-replay"));
    let native = env::var_os("VERUM_NATIVE_WORKER")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| source.into());
    let input = bytes(None);
    let review = modules::review(source, &input).unwrap();
    assert_eq!(review.goal.root, RESULT.name);
    assert_eq!(review.evidence.len(), GRAPH.len() + 2);
    for n in GRAPH.iter().chain([&FOLD, &RESULT]) {
        let node = review.evidence.iter().find(|v| v.name == n.name).unwrap();
        assert_eq!(node.source.declaration, n.symbol);
        assert_eq!(node.source.sha256, sha256(n.source.as_bytes()));
        assert_eq!(node.imports.len(), n.imports.len());
        for (edge, &module) in node.imports.iter().zip(n.imports) {
            let dep = review.evidence.iter().find(|v| v.name == module).unwrap();
            assert_eq!(edge.module, module);
            assert_eq!(edge.declaration.as_str(), dep.source.declaration);
            assert_eq!(edge.alias, edge.declaration);
        }
        let full = (n.statement)();
        assert_eq!(node.judgment.statement, full, "{}", n.name);
        assert_eq!(node.judgment.certificate.claimed_type, full);
    }
    let receipt = modules::replay(source, &native, &input, &review.goal);
    assert!(
        receipt.accepted_for(&input, &review.goal),
        "{:?}",
        receipt.failure()
    );
    assert_eq!(receipt.native().len(), GRAPH.len() + 2);

    // Change exactly one equation in either the generic fold or its use.
    // Keep the proof term fixed when changing both native annotations.
    for (mutation, old, new) in [
        (
            Mutation::Overwrite,
            "insert(taken(p),x),taken(p)",
            "insert(taken(p),x),taken(x)",
        ),
        (
            Mutation::NoWrite,
            "insert(vacant,x),taken(x)",
            "insert(vacant,x),vacant",
        ),
        (
            Mutation::MarkLost,
            "update(s,x),insert(s,x)",
            "update(s,x),s",
        ),
        (
            Mutation::MissWrites,
            "update(s,x),s)",
            "update(s,x),insert(s,x))",
        ),
        (
            Mutation::ReverseFold,
            "fold(xs,update(s,x))",
            "update(fold(xs,s),x)",
        ),
        (
            Mutation::Reset,
            "fold(xs,update(s,x))",
            "fold(xs,update(vacant,x))",
        ),
    ] {
        for (n, ty) in [
            (&FOLD, law::scan(mutation)),
            (&RESULT, law::combined(mutation)),
        ] {
            let changed = bytes(Some((n.name, old, new)));
            let failure = modules::review(source, &changed).expect_err("changed fold equation");
            assert_eq!(failure.module.as_deref(), Some(n.name), "{mutation:?}");
            assert_eq!(failure.outcome, ReplayOutcome::Rejected, "{mutation:?}");
            assert_eq!(failure.diagnostic.code, "ill_typed_source", "{mutation:?}");
            let node = review.evidence.iter().find(|v| v.name == n.name).unwrap();
            let proof = &node.judgment;
            if mutation == Mutation::Overwrite {
                relabel::check(n.symbol, proof, ty);
            } else {
                assert_ne!(ty, proof.statement, "{mutation:?}");
                let mut altered = proof.clone();
                altered.statement = ty.clone();
                altered.certificate.claimed_type = ty;
                relabel::assert_native(&altered, ReplayOutcome::Rejected, Some("type_mismatch"));
            }
        }
    }
}
