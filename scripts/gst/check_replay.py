"""Qualify the reviewed GST V0 source/native pair on the actual wire vectors."""

import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import sys
import tempfile


# Each reviewed revision binds the policy, request sources, mutation sites and answers.
BASE_GST = "7b1d5d703d13322bfe841c62e3631bea93633962c463b0802e957314442b6ffb"
PREDICATE_GST = "c55806a38a073e6891494a1657d79ddbe65b0baf681ed721a4ea6f4defcf69bc"
TRANSPORT_GST = "6f89c0518452e578f833fa2775d688179419d1e0d89c67c862283da17b3863d0"
GST = "92ffdd6b4b53730ea2415127cbfe8442fca6f5b088e5c71399b49fb42dfc8ea0"
MODULE_GST = "f149e5eedb4a606500a895b24fdf99e83b021effbc163e0962b5133447c02481"
# The mutation sites are data. Do not import or execute a corpus checkout.
COMMON_MUTATIONS = {
    "factor_through_observed_class": ("rewrite(left_unit); exact(functorial);", "exact(functorial);"),
    "common_arrow_identifies_atom_paths": ("rewrite(factor_j); reflexivity;", "reflexivity;"),
    "comparison_transports_entire_face": ("select(i, h),", "send_arrow(p(i), witness, face(i, h)),"),
    "depth_ordered": ("))). hom(x, m(plus(l, k), z))", "))). hom(x, m(plus(k, l), z))"),
    "depth_commuted": ("intro(h); rewrite(exchange); exact", "intro(h); exact"),
    "self_consistency_collapse": ("introspect(g)),safe),", "introspect(bot)),safe),"),
    "translated_introspection": ("compile(prov(translate(p)))", "compile(p)"),
    "forced_label": ("rewrite(corrected); rewrite(corrected);", "rewrite(corrected);"),
    "balance_excess": ("rewrite(inverse);", ""),
    "reflect_pasting": ("rewrite(pasted);", ""),
    "transport_exact_depth": ("reflect(x, j, w)", "hit"),
    "joint_minimum": ("project(a, j, w)", "project(a, d, hit)"),
    "role_exclusion": ("cover(a, required)", "required"),
    "union_excludes_l2": ("minimal(n, out, w)", "minimal(n, out, hit)"),
    "singleton_obstruction": ("one(f(i), g(i))", "one(f(i), f(i))"),
    "empty_not_representable": ("eliminate(out, compare(a, ident(a)))", "eliminate(out, ident(a))"),
    "rank_path": ("smaller(b, c, e)", "smaller(a, c, e)"),
    "rank_prefix": ("bound(next(rank(f(z))),", "bound(rank(f(z)),"),
    "interval_endpoints": ("upper(v, a, ok, cover(a, required))", "upper(lo, a, ok, cover(a, required))"),
    "separated_endpoints": ("take(lo, hi, low,", "take(lo, lo, low,"),
    "mixing_fails": ("identify(c, u, v)", "identify(c, u, u)"),
    "finite_log": ("trans(n, i, j, past, step)", "trans(n, j, i, past, step)"),
    "matrix_obstruction": ("inj(i, j, same)", "inj(i, i, same)"),
    "bounded_inclusions": ("strict(n, r, fit(n, early))", "strict(k, r, fit(n, early))"),
    "inclusion_at_limit": ("strict(n, r, all(n))", "strict(n, r, all(next(n)))"),
    "first_function": ("strip(g(z), n, z, all(z), early)", "strip(g(z), n, z, all(next(z)), early)"),
    "escaping_arrow": ("rewrite(agree(n));", ""),
    "point_diagonal": ("copy(a), step", "@builtin_refl(d(a)), step"),
    "exact_profile": ("include(s, a, w, k)", "include(r, a, w, k)"),
    "exact_bounds": ("inc(a, low(a, w))", "inc(a, w)"),
    "no_finite_tail": ("ci, cj, ij", "ci, ci, ij"),
    "split_iff_em": ("apart(na, nb)", "apart(na, na)"),
    "dialogue_transport": ("mono(rank(x), b, ih)", "mono(rank(y), b, ih)"),
}
PREDICATE_MUTATIONS = {
    **COMMON_MUTATIONS,
    "missing_predicate": ("(h: entry(j, j)). out", "(h: entry(j, j)). entry(j, j)"),
}
TRANSPORT_MUTATIONS = {
    **PREDICATE_MUTATIONS,
    "transport_reaches": ("extend(x, y, h, e)", "extend(y, x, h, e)"),
}
CORPORA = {
    BASE_GST: COMMON_MUTATIONS,
    PREDICATE_GST: PREDICATE_MUTATIONS,
    TRANSPORT_GST: TRANSPORT_MUTATIONS,
    GST: {
        **TRANSPORT_MUTATIONS,
        "modal_compose": ("map_iter(n,y,it(m,z),g)", "map_iter(m,y,it(m,z),g)"),
        "modal_four": ("box(z,plus(m,n)", "box(z,plus(n,m)"),
        "modal_separation": ("eliminate(out,back(point))", "eliminate(out,point)"),
        "modal_local": ("x,unit(x),y", "x,unit(y),y"),
        "invariant_endpoint": ("sound(y, path(inv, advance, seed))", "sound(x, seed)"),
        "finite_cover_stage": ("right(i, j, x, bound(x, q))", "right(j, i, x, bound(x, q))"),
        "least_questions": ("same(a, q, yes(a, n))", "same(a, q, n)"),
        "positive_projection": ("holds(a, h), inc(a), yes(a)", "holds(a, h), inc(a), holds(a)"),
        "projection_necessary": ("exclusive(z, yes(f, p), yes(l, q))", "exclusive(z, yes(f, p), yes(f, p))"),
        "negative_projection": ("inc(a, full(a, p))", "inc(a, p)"),
        "proper_cover": ("right(a, b, transpose(b, proper(b)))", "right(a, b, transpose(a, proper(a)))"),
        "old_overlap": ("second(x, y)", "first(x, y)"),
        "schedule_cut": ("lower(i, x, h)", "h"),
        "indispensable_role": ("at_key(i, e, a)", "a"),
        "necessary_trace": ("left(ask(a), x(a), sound(", "right(ask(a), x(a), sound("),
        "orbit_boundary": ("above(i),upper(succ(i))", "above(i),upper(i)"),
        "zero_remainder": ("rev(a,c,ac)", "rev(c,a,ac)"),
        "section_transport": ("forth(z,atzero)", "forth(d,atzero)"),
        "joint_panel": ("same(a, q, yes(a, n))", "same(a, q, n)"),
        "claim_transfer_sound": ("source(f(t), pull(t, h))", "source(f(t), h)"),
        "claim_transfer_compose": ("push2(u, push1(g(u), p))", "push2(u, p)"),
        "claim_transfer_missing": ("absent(out, target(x, h))", "absent(out, h)"),
        "observation_transfer": ("before, step", "step, before"),
        "horn_preserve": ("derived(|a: A| d(f(a)),", "derived(|a: A| d(f(x)),"),
        "horn_necessity": ("preserve(|a: A| P(k, a),", "preserve(|a: A| P(k, q(k)),"),
        "horn_compose": ("second(j, e, closed, args)", "second(j, e, closed, hs)"),
        "review_clear": ("done(i, passed(i))", "none(i, passed(i))"),
        "review_union": ("accept(i, right(i, y), h)", "accept(i, left(i, y), h)"),
        "review_both": ("retain(b, ask)", "retain(a, bad)"),
        "review_revision": ("keep(i,h)", "repair(i,h)"),
        "review_coverage": ("|p: I| r,", "|p: I| p,"),
        "review_sufficient": ("same(i,cover(i,h),full(i,h))", "same(i,h,full(i,h))"),
        "review_opposed": ("transport(yes),no", "yes,no"),
        "query_necessary": ("left(b,z), full, a,n", "left(b,z), inc, a,n"),
        "query_sufficient": ("cover(x,valid,inc,full,a,n)", "cover(x,valid,inc,inc,a,n)"),
        "retained_support": ("grow(a,cover(a,n))", "grow(a,inside(a,cover(a,n)))"),
        "dialogue_divergence": ("tail(x,b,q,w)", "head(x,b,q,w)"),
        "time_read_limit": ("approx(half(k), n, right(", "approx(k, n, right("),
        "time_read_alternation": ("tail(odd(m), later_odd(m))", "tail(even(m), later_even(m))"),
    },
}
# The lock, all 189 inputs, toolchain and two finite answers are identical.
# Module and projection judgments have separate checks outside this batch.
CORPORA[MODULE_GST] = CORPORA[GST].copy()
PI = "verum-source-pi-id/1"
FINITE = "verum-source-finite/1"
NATIVE = "verum-native/1"
ADMISSION = dict(max_bytes=1048576, max_nodes=65536, max_depth=128)
PROCESS = dict(wall_time_ms=5000, cpu_seconds=3, memory_bytes=536870912,
               stack_bytes=16777216, output_bytes=65536)
EXIT = dict(accepted=0, rejected=1, unsupported=2, resource_exhausted=3, inconclusive=4)
SOURCE_PROCESS = dict(PROCESS, output_bytes=4 * 1024 * 1024)
# Explicit opt-in artifacts. Equal checker identities do not make the binaries interchangeable.
GST_ELABORATOR = "e35d1a02ee6605a21315e90f787baa87bc4bd6d198978de9eb29dcb43d6ffe3d"
CANDIDATES = {
    "T6278": dict(
        source_sha256="c2add3e4cbc0b2b3843a622719a9cd350ee425368177fe5033e8ea41074ecb79",
        native_sha256="42f114e5007a74ebe5c3396841e1dce97f004db2fffa49097ecca2d3f626f8fe",
        checker="53c3974f777420cffe589713fac26db4bf989c2329253b9a49088117f33d3869",
        elaborator="aed503003c55e55cadea8bb6be7fe7e0271d19bf18e101faa38e2f20ae31f1d6",
    ),
    "T6295": dict(
        source_sha256="73ec05a08d175c4f68fab64b64957fe8c0ca10239bfc3afe337765c6b66386a8",
        native_sha256="faa4aa7f202a7ba65bf00f0abdddd95ba1830ea695125318871ed7116f47937b",
        checker="53c3974f777420cffe589713fac26db4bf989c2329253b9a49088117f33d3869",
        elaborator="afdf3dc0b7154d69a7959518109ad46aa11bc69b15b71f6ef49198e5127681c2",
    ),
    "T6297": dict(
        source_sha256="004eb439129fddd8f87369dc25baee559d5d0ec325f72745701195a746d0fc49",
        native_sha256="faa4aa7f202a7ba65bf00f0abdddd95ba1830ea695125318871ed7116f47937b",
        checker="53c3974f777420cffe589713fac26db4bf989c2329253b9a49088117f33d3869",
        elaborator="6b992c43bd9b81d6138c047823337101405317edc7db9b9bdf9e181685e0611c",
    ),
    "T6302": dict(
        source_sha256="129342bcf47cba2553f7894632889b13ea233b48e06bdab92e230e52f74c1340",
        native_sha256="faa4aa7f202a7ba65bf00f0abdddd95ba1830ea695125318871ed7116f47937b",
        checker="53c3974f777420cffe589713fac26db4bf989c2329253b9a49088117f33d3869",
        elaborator="451c30c26491addda392eea5c197fc69a2521a83129c6922de6cd979d8eaa2c7",
    ),
    "T6156": dict(
        source_sha256="2b9a00991c67ef27bd31944fae3299dc2823326f1e6e99b9dbbb66e63b038b42",
        native_sha256="0c1c28414c9242119abd835d6b457adf521a791b8ab1976b845785f62b38738d",
        checker="53c3974f777420cffe589713fac26db4bf989c2329253b9a49088117f33d3869",
        elaborator="e0cab29387a2d62fd3cc961ef09546c1611956e5e4d1e53f5602114e04895e06",
    ),
    "T6157": dict(
        source_sha256="92eb94c5166fce55bddbc33e9c06a46097f083bf145c6853ba8e24ae41d0c0bd",
        native_sha256="0c1c28414c9242119abd835d6b457adf521a791b8ab1976b845785f62b38738d",
        checker="53c3974f777420cffe589713fac26db4bf989c2329253b9a49088117f33d3869",
        elaborator="7b60ac1ffaaf64851adc7a92e62ceeb79a2400b137f1889072287e8064e96c2b",
    ),
    "T6611": dict(
        source_sha256="ae3fd4983e3a7b2488367bd431276a39a91579da400b22bd38f2d303e12d3b78",
        native_sha256="0c1c28414c9242119abd835d6b457adf521a791b8ab1976b845785f62b38738d",
        checker="53c3974f777420cffe589713fac26db4bf989c2329253b9a49088117f33d3869",
        elaborator="92ff0990f146e2c7cd060cb14566950e9cb7b82013daade75ca574d69d7a43e2",
    ),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(value, *, sort=False):
    return json.dumps(value, separators=(",", ":"), sort_keys=sort, allow_nan=False).encode()


def same(actual, expected, label):
    # Python treats True == 1 and 0 == 0.0. The wire does not.
    require(encode(actual, sort=True) == encode(expected, sort=True), f"{label} mismatch")


def decode(data):
    def unique(pairs):
        result = dict(pairs)
        require(len(result) == len(pairs), "duplicate JSON field")
        return result

    return json.loads(data.decode("utf-8"), object_pairs_hook=unique)


def read(root, path, revision=GST):
    require(revision in CORPORA, "unreviewed GST revision")
    data = subprocess.check_output(
        ["git", "--no-replace-objects", "-C", root, "cat-file", "blob", f"{revision}:{path}"],
        timeout=10,
    )
    require(len(data) <= ADMISSION["max_bytes"], f"input too large: {path}")
    return data


def verify_pair(source, policy):
    native = source.with_name("verum-proof")
    require(set(policy) == {"schema", "profile", "source_sha256", "native_sha256", "checker"}
            and policy["schema"] == "gst-verum-toolchain/1" and policy["profile"] == NATIVE,
            "unsupported toolchain or foundation")
    for path, key in ((source, "source_sha256"), (native, "native_sha256")):
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        require(digest == policy[key], f"incompatible_toolchain: {key} expected {policy[key]}, got {digest}")
    return native


def toolchain(pinned, candidate):
    if candidate is None:
        return pinned
    policy = CANDIDATES[candidate].copy()
    del policy["elaborator"]
    return dict(policy, schema="gst-verum-toolchain/1", profile=NATIVE)


def reports(report):
    """The native roles at the reviewed wire locations, without recursive field stripping."""
    yield report
    if report.get("implementation"):
        yield report["implementation"]["requires_evidence"]
    if report.get("counterexample"):
        yield report["counterexample"]


def expected_report(fixture, pinned, candidate):
    expected = deepcopy(fixture)
    same(expected["elaborator"], GST_ELABORATOR, "fixture elaborator")
    if candidate:
        expected["elaborator"] = CANDIDATES[candidate]["elaborator"]
    for item in reports(expected):
        if item["native"] is not None:
            same(item["native"]["checker"], pinned["checker"], "fixture checker")
            if candidate:
                item["native"]["checker"] = CANDIDATES[candidate]["checker"]
    return expected


def mutate_declaration(body, name, binding, mutation):
    """Apply exactly one reviewed edit inside this declaration's byte range."""
    raw = body.encode()
    old, new = (piece.encode() for piece in mutation)
    span = binding["span"]
    start, end = span["start"], span["end"]
    require(binding["declaration"] == name and binding["sha256"] == sha(raw)
            and type(start) is int and type(end) is int and 0 <= start < end <= len(raw)
            and sha(raw[start:end]) == span["sha256"], f"invalid mutation binding in {name}")
    section = raw[start:end]
    pos = section.find(old)
    require(old and new != old and pos >= 0 and section.find(old, pos + 1) == -1,
            f"ambiguous or absent mutation in {name}")
    offset = start + pos
    return (raw[:offset] + new + raw[offset + len(old):]).decode()


def vectors(root, policy, revision=GST):
    lock = decode(read(root, "canon/replay-lock.json", revision))
    mutations = CORPORA[revision]
    job = lock["jobs"]["verum"]
    require(lock["schema"] == "gst-replay-lock/1" and job["checker"] == policy["source_sha256"]
            and job["binding"]["profile"] == PI
            and job["observed"] == {k: ["accepted", "ill_typed_source"] for k in mutations},
            "job/toolchain mismatch")
    targets = [name for names in job["binding"]["targets"].values() for name in names]
    require(sorted(targets) == sorted(mutations), "missing or duplicate replay target")
    inputs = {}
    for path, digest in job["binding"]["inputs"].items():
        inputs[path] = read(root, path, revision)
        require(sha(inputs[path]) == digest, f"replay input mismatch: {path}")
    sources = {sha(data): data.decode() for name, data in inputs.items() if name.endswith(".vr")}
    for name, mutation in mutations.items():
        prefix = f"tests/fixtures/verum/{name}."
        original = decode(inputs[prefix + "original.json"])
        body = sources[original["source"]["sha256"]]
        changed = mutate_declaration(body, name, original["source"], mutation)
        yield dict(profile=PI, declaration=name, source=body), original, True
        yield (dict(profile=PI, declaration=name, source=changed),
               decode(inputs[prefix + "mutant.json"]), False)

    for body in ("x", "false"):
        path = f"noesis/crates/noesis-core/tests/fixtures/finite-{body}.json"
        code = "fn bounded(x: Bool) -> Bool requires x ensures result { " + body + " }"
        yield dict(profile=FINITE, declaration="bounded", source=code), decode(read(root, path, revision)), body == "x"


def invoke(command, request, max_output):
    data = encode(request)
    require(len(data) <= ADMISSION["max_bytes"], "request exceeds input limit")
    with tempfile.TemporaryFile() as output:
        process = subprocess.run(command, input=data, stdout=output, timeout=15)
        require(process.returncode >= 0, f"{command[0]} interrupted by signal {-process.returncode}")
        output.seek(0)
        raw = output.read(max_output + 1)
    require(len(raw) <= max_output, "worker output limit exceeded")
    return process.returncode, decode(raw), sha(raw)


def check_direct(query, report, expected, positive, checker):
    """Return only the judgments actually produced, including auxiliary finite evidence."""
    same(report, expected, f"{query['declaration']} direct report")
    binding = report["source"]
    raw = query["source"].encode()
    span = binding["span"]
    require(report["profile"] == query["profile"] and query["profile"] in (PI, FINITE)
            and binding["declaration"] == query["declaration"]
            and binding["sha256"] == sha(raw) and 0 <= span["start"] < span["end"] <= len(raw)
            and span["sha256"] == sha(raw[span["start"]:span["end"]]), "wrong source binding")
    require(report["status"] == ("verified" if positive else "rejected"), "unexpected source outcome")
    jobs = {}
    if positive:
        require(report["diagnostic"] is None, "diagnostic on verified source")
        closed = report["conclusion"]
        for binder in reversed(report["telescope"]):
            closed = {"Pi": [binder["domain"], closed]}
        same(report["judgment"]["statement"], closed, "closed statement")
        jobs["primary"] = report
    else:
        code = "ill_typed_source" if query["profile"] == PI else "type_mismatch"
        require(report["judgment"] is None and report["diagnostic"]["code"] == code,
                "mutation did not fail semantically")
        if query["profile"] == PI:
            require(report["native"] is None, "unexpected native result before elaboration")
        else:
            check_native(report["native"], checker, "rejected", "type_mismatch", ADMISSION)
            require(report["native"]["worker"] is None, "unexpected source supervisor")
    if query["profile"] == FINITE:
        if positive:
            jobs["requires"] = report["implementation"]["requires_evidence"]
        else:
            jobs["counterexample"] = report["counterexample"]
    for role, evidence in jobs.items():
        judgment = evidence["judgment"]
        check_native(evidence["native"], checker, "accepted", None, ADMISSION)
        require(evidence["native"]["worker"] is None and judgment["profile"] == NATIVE,
                "unexpected direct worker or judgment profile")
        same(judgment["statement"], judgment["certificate"]["claimed_type"], "certificate claim")
        if role != "primary":
            require(sha(encode(judgment)) == evidence["judgment_sha256"], "auxiliary judgment digest")
    return {role: evidence["judgment"] for role, evidence in jobs.items()}


def check_native(report, checker, outcome, code, admission):
    require(set(report) == {"profile", "checker", "accepted", "outcome", "limits", "worker", "diagnostic"},
            "unexpected native fields")
    diagnostic = report["diagnostic"]
    require(report["profile"] == NATIVE and report["checker"] == checker, "checker identity mismatch")
    same(report["limits"], admission, "admission")
    accepted = outcome == "accepted"
    require(report["outcome"] == outcome and report["accepted"] is accepted
            and accepted == (diagnostic is None)
            and (accepted or (isinstance(diagnostic, dict) and diagnostic.get("code") == code)),
            f"expected {outcome}/{code}, received {report['outcome']}/{diagnostic}")


def inherited_limits(process=PROCESS):
    def bound(key, requested):
        ceilings = [value for value in resource.getrlimit(key) if value != resource.RLIM_INFINITY]
        return min([process[requested], *ceilings])

    return {
        "cpu_seconds": bound(resource.RLIMIT_CPU, "cpu_seconds"),
        "stack_bytes": bound(resource.RLIMIT_STACK, "stack_bytes"),
        "output_bytes": bound(resource.RLIMIT_FSIZE, "output_bytes"),
        "address_space_bytes": None if sys.platform == "darwin" else bound(resource.RLIMIT_AS, "memory_bytes"),
    }


def check_supervised(exit_code, report, checker, outcome, code, admission, process):
    check_native(report, checker, outcome, code, admission)
    require(exit_code == EXIT[outcome], "native exit status conflicts with outcome")
    # A zero wall budget is refused by the supervisor before worker launch.
    if not process["wall_time_ms"]:
        require(outcome == "resource_exhausted" and code == "wall_limit", "zero wall budget")
    installed = inherited_limits(process) if process["wall_time_ms"] else None
    same(report["worker"], {"requested": {"admission": admission, "process": process},
                            "installed": installed}, "supervisor receipt")


def replay(native, checker, judgment, outcome="accepted", code=None, *, nodes=None, wall=None):
    command = [native]
    admission, process = ADMISSION.copy(), PROCESS.copy()
    if nodes is not None:
        command.extend(["--max-nodes", str(nodes)])
        admission["max_nodes"] = nodes
    if wall is not None:
        command.extend(["--wall-ms", str(wall)])
        process["wall_time_ms"] = wall
    status, report, digest = invoke(command, judgment, PROCESS["output_bytes"])
    check_supervised(status, report, checker, outcome, code, admission, process)
    return {"judgment_sha256": sha(encode(judgment)), "statement_sha256": sha(encode(judgment["statement"])),
            "exit": status, "report_sha256": digest, "report": report}


def supervise_source(source, query, direct, candidate):
    check_requires = query["profile"] == FINITE
    command = [source, "--supervised"]
    if check_requires:
        command.append("--check-requires")
    status, envelope, digest = invoke(command, query, SOURCE_PROCESS["output_bytes"])
    check_source_receipt(status, envelope, query, direct, candidate)
    return {"exit": status, "report_sha256": digest, "receipt": envelope}


def check_source_receipt(status, envelope, query, direct, candidate):
    """Compare the whole parent receipt, including its nested unmodified child report."""
    require(status == 0, f"source supervisor exited {status}")
    credentials = CANDIDATES[candidate]
    supported = query["profile"] in (PI, FINITE)
    if supported:
        outcome = {"verified": "accepted", "rejected": "rejected"}[direct["status"]]
        diagnostic = direct["diagnostic"]
        installed = inherited_limits(SOURCE_PROCESS)
    else:
        # Unsupported profiles are refused by the parent before launch.
        outcome, installed = "unsupported", None
        diagnostic = dict(stage="profile", code="unsupported_profile", message="Unknown source profile.")
    expected = dict(schema="verum-source-supervised/1", request_sha256=sha(encode(query)),
                    check_requires=query["profile"] == FINITE, checker=credentials["checker"],
                    elaborator=credentials["elaborator"], outcome=outcome, diagnostic=diagnostic,
                    worker=dict(requested=dict(admission=ADMISSION, process=SOURCE_PROCESS),
                                installed=installed),
                    report=direct if supported else None)
    same(envelope, expected, "supervised source receipt")


def qualify(root, source, candidate=None, revision=GST):
    pinned = decode(read(root, "canon/verum-toolchain.json", revision))
    policy = toolchain(pinned, candidate)
    native = verify_pair(source, policy)
    checker = policy["checker"]
    cases = []
    sample = None
    for query, fixture, positive in vectors(root, pinned, revision):
        expected = expected_report(fixture, pinned, candidate)
        mode = "--worker" if query["profile"] == PI else "--check-requires"
        status, report, digest = invoke([source, mode], query, 4 * ADMISSION["max_bytes"])
        require(status == 0, f"source worker exited {status}")
        jobs = check_direct(query, report, expected, positive, checker)
        supervision = supervise_source(source, query, report, candidate) if candidate else None
        cases.append({
            "request_sha256": sha(encode(query)), "source": report["source"], "mode": mode,
            "profile": query["profile"], "status": report["status"], "diagnostic": report["diagnostic"],
            "elaborator": report["elaborator"], "direct_report_sha256": digest,
            "supervised_native": {role: replay(native, checker, judgment) for role, judgment in jobs.items()},
        })
        if supervision:
            cases[-1]["supervised_source"] = supervision
        if sample is None and "primary" in jobs:
            sample = jobs["primary"]
            unknown = dict(query, profile="verum-source-pi-id/999")
    require(sample is not None, "no positive control")
    result, unsupported, digest = invoke([source, "--worker"], unknown, 4 * ADMISSION["max_bytes"])
    require(result == 0 and unsupported["profile"] == unknown["profile"]
            and unsupported["source"]["sha256"] == sha(unknown["source"].encode())
            and unsupported["status"] == "unsupported" and unsupported["native"] is None
            and unsupported["judgment"] is None and unsupported["diagnostic"]["code"] == "unsupported_profile",
            "unknown source profile did not yield an explicit refusal")
    changed = dict(sample, statement={"Universe": {"Concrete": 0}})
    changed_claim = dict(sample["certificate"], claimed_type=changed["statement"])
    controls = [
        replay(native, checker, changed, "rejected", "statement_mismatch"),
        replay(native, checker, dict(changed, certificate=changed_claim),
               "rejected", "type_mismatch"),
        replay(native, checker, dict(sample, profile="verum-native/999"),
               "unsupported", "unsupported_profile"),
        replay(native, checker, sample, "resource_exhausted", "structural_limit", nodes=1),
        replay(native, checker, sample, "resource_exhausted", "wall_limit", wall=0),
    ]
    source_control = {"request_sha256": sha(encode(unknown)), "report_sha256": digest, "report": unsupported}
    result = {"schema": "verum-gst-qualification/1", "toolchain": policy, "gst_commit": revision,
              "source_mode": "direct", "cases": cases, "source_control": source_control, "native_controls": controls}
    if candidate:
        source_control["supervised_source"] = supervise_source(source, unknown, unsupported, candidate)
        result.update(schema="verum-gst-qualification/2", source_mode="direct_and_supervised",
                      candidate=candidate, pinned_toolchain=pinned, matches_gst_pin=policy == pinned)
    verify_pair(source, policy)
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("gst", type=Path, help="read-only GST checkout")
    cli.add_argument("source", type=Path, help="reviewed verum-source-replay beside verum-proof")
    cli.add_argument("--candidate", choices=CANDIDATES, help="explicitly check a reviewed, unpinned pair")
    cli.add_argument("--gst-revision", choices=CORPORA, default=GST)
    args = cli.parse_args()
    try:
        result = qualify(args.gst, args.source.resolve(strict=True), args.candidate, args.gst_revision)
    except (OSError, ValueError, TypeError, KeyError, RecursionError, subprocess.SubprocessError) as error:
        sys.exit(f"GST replay qualification failed: {error}")
    print(json.dumps(result, indent=None if args.candidate else 2, allow_nan=False))
