"""Check the two separately supplied GST examples against a reviewed Verum pair.

python3 -B scripts/gst/check_external.py "$GST" "$BIN/verum-source-replay" [--candidate T6156]

The examples were absent from the 92ffdd6b Git tree. That revision supplies
only the toolchain policy. Input attribution is by relative path and byte
digest. No GST code runs and no result is attributed to the locked corpus,
to Lean, to a deployed assignment protocol or to a concrete failed rule.
The composed reference is only a reconstructed type. The module_gst Rust
test separately checks the proof using the two original imports.
"""

import argparse
import json
from pathlib import Path
import subprocess
import sys

import check_replay as replay
from check_replay import require, same, sha


# Independent closed signatures. Integers stand for de Bruijn indices, with
# index zero referring to the nearest binder (including unnamed premises).
TYPE = {"Universe": {"Concrete": 0}}


def term(value):
    return {"Var": value} if isinstance(value, int) else value


def pi(*terms):
    result = term(terms[-1])
    for domain in reversed(terms[:-1]):
        result = {"Pi": [term(domain), result]}
    return result


def app(function, *arguments):
    result = term(function)
    for argument in arguments:
        result = {"App": [result, term(argument)]}
    return result


def binder(index, name, domain):
    return dict(id=index, name=name, role="type" if domain == TYPE else "value", domain=term(domain))


def fence():
    return [
        binder(0, "E", TYPE), binder(1, "old", 0), binder(2, "fresh", 1),
        binder(5, "before", pi(2, 3, TYPE)),
        binder(6, "advance", app(0, 2, 1)),
        binder(10, "strict", pi(4, TYPE, app(3, 1, 1), 1)),
    ], pi(TYPE, {"Id": dict(ty=term(6), lhs=term(5), rhs=term(4))}, 1)


def conflict():
    # The route closes every predicate containing the roots under each
    # rule's own premises. Soundness specializes that closure to holds.
    roots = pi(7, app(6, 0), app(2, 1))
    step = pi(7, pi(9, app(7, 1, 0), app(4, 1)), app(3, app(6, 1)))
    sound = pi(8, pi(10, app(8, 1, 0), app(6, 1)), app(5, app(7, 1)))
    return [
        binder(0, "A", TYPE), binder(1, "R", TYPE),
        binder(3, "roots", pi(1, TYPE)), binder(6, "need", pi(1, 3, TYPE)),
        binder(8, "target", pi(2, 4)), binder(9, "goal", 4),
        binder(11, "holds", pi(5, TYPE)),
        binder(22, "route", pi(pi(6, TYPE), roots, step, app(2, 4))),
        binder(25, "active", pi(7, app(6, 0), app(3, 1))),
        binder(28, "fails", pi(TYPE, app(3, 4), 1)),
    ], pi(sound, TYPE, 0)


def stale_derivation():
    """Closed type of the importing theorem, independent of the Rust test and worker."""
    # Prefix binder positions, numbered from the outside:
    # E 0, current 1, before 2, strict 3, A 4, R 5, roots 6, need 7,
    # target 8, goal 9, stamp 10, older 11, route 12, active 13.
    def current_at(depth, atom):
        # Path<E>(stamp(atom), current), including under unnamed premises.
        return {"Id": dict(ty=term(depth - 1), lhs=app(depth - 11, atom), rhs=term(depth - 2))}

    before = pi(1, 2, TYPE)
    strict = pi(2, TYPE, app(2, 1, 1), 1)
    roots, need, target = pi(1, TYPE), pi(1, 3, TYPE), pi(2, 4)
    stamp = pi(5, 10)
    older = app(8, app(0, 1), 9)
    # A route delivers P(goal) whenever P contains the roots and is
    # closed under each rule with its own dependent family of premises.
    seed = pi(8, app(7, 0), app(2, 1))
    rule = pi(8, pi(10, app(8, 1, 0), app(4, 1)), app(3, app(7, 1)))
    route = pi(pi(7, TYPE), seed, rule, app(2, 5))
    active = pi(8, app(7, 0), current_at(15, 1))
    premises = pi(10, app(8, 1, 0), current_at(17, 1))
    sound = pi(8, premises, current_at(16, app(7, 1)))
    return pi(TYPE, 0, before, strict, TYPE, TYPE, roots, need, target, 4,
              stamp, older, route, active, sound, TYPE, 0)


def composed_reference():
    digest = sha(replay.encode(stale_derivation()))
    require(digest == "efa696630f01bcf06e699f466b6a2b59c155dacb31890aeb9490f5e973bf6a7c",
            "stale_derivation reference type mismatch")
    return dict(declaration="stale_derivation", profile=replay.NATIVE, statement_sha256=digest)


# The first edit per example is GST's own control (tools/assurance/models.py
# and examples/judgment/verify.py respectively). All edits stay in memory.
EXAMPLES = {
    "excludes_prior": (
        "examples/assignment/Fence.vr",
        "3e0586181c1044421312792b58c9d7bde9c76e1ff27d3c638ddb3faf5d93edae",
        fence, [
            ("same: Path<E>(old, fresh)", "same: Path<E>(old, old)"),
            ("before(old, fresh),", "before(fresh, old),"),
            ("rewrite(eq), ", ""),
        ]),
    "judgment_conflict": (
        "examples/judgment/Judgment.vr",
        "9c192c4490ea40cd2459b713b6adabd4960ca5cd6559dc734a2ec3dfe59ec507",
        conflict, [
            ("route(holds, active, sound)", "route(holds, sound, sound)"),
            ("P(target(r)))", "P(goal))"),
            ("holds(target(r)))", "holds(goal))"),
        ]),
}


def binding(raw, name):
    start = raw.index(f"public theorem {name}(".encode())
    end = len(raw.rstrip())
    return dict(declaration=name, sha256=sha(raw),
                span=dict(start=start, end=end, sha256=sha(raw[start:end])))


def check(source, policy, candidate, name, raw, signature, mutation):
    query = dict(profile=replay.PI, declaration=name, source=raw.decode())
    status, report, digest = replay.invoke([source, "--worker"], query, replay.SOURCE_PROCESS["output_bytes"])
    require(status == 0, f"worker exited {status}")
    identity = replay.CANDIDATES[candidate]["elaborator"] if candidate else replay.GST_ELABORATOR
    expected = dict(profile=replay.PI, source=binding(raw, name), elaborator=identity,
                    universe_bindings=[], telescope=[], conclusion=None, judgment=None, native=None)
    if mutation is None:
        telescope, goal = signature()
        statement = pi(*(b["domain"] for b in telescope), goal)
        certificate = dict(metadata=dict(declaration=name, profile=replay.PI),
                           claimed_type=statement, term=report["judgment"]["certificate"]["term"])
        expected.update(status="verified", telescope=telescope, conclusion=goal, diagnostic=None,
                        native=report["native"], judgment=dict(profile=replay.NATIVE,
                                                              statement=statement, certificate=certificate))
    else:
        diagnostic, span = report["diagnostic"], report["diagnostic_span"]
        start, end = span["start"], span["end"]
        declaration = expected["source"]["span"]
        require(diagnostic["stage"] == "elaboration" and type(start) is type(end) is int
                and declaration["start"] <= start < end <= declaration["end"]
                and span["sha256"] == sha(raw[start:end]), f"invalid diagnostic for {name}")
        expected.update(status="rejected", diagnostic=diagnostic, diagnostic_span=span)
    jobs = replay.check_direct(query, report, expected, mutation is None, policy["checker"])
    case = dict(mutation=mutation, source=report["source"], request_sha256=sha(replay.encode(query)),
                direct_report_sha256=digest, status=report["status"], diagnostic=report["diagnostic"],
                diagnostic_span=report.get("diagnostic_span"))
    if candidate:
        case["supervised_source"] = replay.supervise_source(source, query, report, candidate)
    return case, jobs.get("primary")


def qualify(root, source, candidate=None):
    pinned = replay.decode(replay.read(root, "canon/verum-toolchain.json"))
    policy = replay.toolchain(pinned, candidate)
    native = replay.verify_pair(source, policy)
    results, judgments = {}, {}
    for name, (path, digest, signature, mutations) in EXAMPLES.items():
        with (root / path).open("rb") as stream:
            raw = stream.read(replay.ADMISSION["max_bytes"] + 1)
        require(sha(raw) == digest, f"external source mismatch: {path}")
        case, judgment = check(source, policy, candidate, name, raw, signature, None)
        judgments[name] = judgment
        case["native"] = replay.replay(native, policy["checker"], judgment)
        cases = [case]
        for mutation in mutations:
            changed = replay.mutate_declaration(raw.decode(), name, binding(raw, name), mutation)
            refusal, _ = check(source, policy, candidate, name, changed.encode(), signature, mutation)
            cases.append(refusal)
        results[name] = dict(path=path, cases=cases)

    # A swapped goal and a consistently re-labelled claim must still fail
    # against the actual proof term in the second, independent process.
    for name, judgment in judgments.items():
        other, = judgments.keys() - {name}
        changed = dict(judgment, statement=judgments[other]["statement"])
        changed["certificate"] = dict(judgment["certificate"], claimed_type=changed["statement"])
        results[name]["substituted_goal"] = replay.replay(
            native, policy["checker"], changed, "rejected", "type_mismatch")
    replay.verify_pair(source, policy)
    return dict(schema="verum-gst-external/1", input_origin="working-tree-sha256",
                policy_revision=replay.GST, toolchain=policy, candidate=candidate, results=results,
                composed_reference_type=composed_reference())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("gst", type=Path)
    cli.add_argument("source", type=Path)
    cli.add_argument("--candidate", choices=replay.CANDIDATES)
    args = cli.parse_args()
    try:
        result = qualify(args.gst, args.source.resolve(strict=True), args.candidate)
    except (OSError, ValueError, TypeError, KeyError, RecursionError, subprocess.SubprocessError) as error:
        sys.exit(f"External GST replay failed: {error}")
    print(json.dumps(result, allow_nan=False))
