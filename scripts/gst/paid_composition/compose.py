"""Consumer-side composition of paid-attempts and paid-exposure redelivery.
No solver, Rust client, network, or BLAKE3 dependency is added. The two
existing clients recompute the BLAKE3 pins over the private input snapshot.
"""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

LIMIT = 1 << 20
PROFILE = "gst-redelivery-projected-serial/1"
ATTEMPTS = "verum-paid-attempts/1"
SOURCE = "verum-paid-redelivery/1"


class Unknown(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Unknown(message)


def reject(_):
    raise Unknown("malformed")


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate_field")
        result[key] = value
    return result


def obj(data):
    require(len(data) <= LIMIT, "resource_exhausted")
    value = json.loads(data.decode("utf8"), object_pairs_hook=unique,
                       parse_constant=reject, parse_float=reject)
    require(type(value) is dict, "expected_object")
    return value


def wire(x, *, sort_keys=True):
    return json.dumps(x, ensure_ascii=False, separators=(",", ":"), sort_keys=sort_keys).encode()


def exact(x, expected, reason):
    require(wire(x) == wire(expected), reason)


def fields(x, *names):
    require(type(x) is dict and set(x) == set(names), "fields")


def pin(x):
    require(type(x) is str and re.fullmatch("[0-9a-f]{64}", x), "pin")
    return x


def sha(data):
    return hashlib.sha256(data).hexdigest()


def snapshot(path, expected, reason):
    with path.open("rb") as f:
        raw = f.read(LIMIT + 1)
    require(len(raw) <= LIMIT, "resource_exhausted")
    require(sha(raw) == pin(expected), reason)
    return raw


def executable(path, expected):
    # The operator supplies immutable trusted tool paths. No path comes from
    # a packet, manifest, plan, or received trace.
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(LIMIT), b""):
            digest.update(block)
    require(digest.hexdigest() == pin(expected), "binary_mismatch")
    return path.resolve(strict=True)


def invoke(binary, args, stdin=b""):
    proc = subprocess.run([binary, *args], input=stdin, capture_output=True,
                          timeout=15, check=False)
    require(proc.returncode in (0, 1) and not proc.stderr, "worker_failure")
    result = obj(proc.stdout)
    if proc.returncode:
        require(result.get("outcome") == "unknown" and type(result.get("reason")) is str,
                "worker_contract")
    else:
        require(result.get("outcome") in (None, "frozen", "matched"), "worker_contract")
    return result


def source_closure(source):
    events = source["events"]
    require(type(events) is list, "journal_scope")
    require(len(events) <= 4096, "resource_exhausted")
    if source["closed_pin"] is None:
        return  # The native replay reports an explicitly open journal.

    # Use the redelivery profile's Event field order, independent of the
    # transport order in JX. Only compare to the registrar's supplied close.
    names = ("sequence", "key", "kind", "value", "exec", "destination")
    ordered = []
    for event in events:
        require(type(event) is dict and set(names[:4]) <= event.keys() <= set(names),
                "fields")
        ordered.append({name: event[name] for name in names if name in event})
    payload = wire([source["root"], "closed", ordered], sort_keys=False)
    require(len(payload) <= LIMIT, "resource_exhausted")
    require(sha(payload) == pin(source["closed_pin"]), "close_mismatch")


def bind_journals(ledger, source, prior, slots, keys, observations):
    # Join the two independently approved inventories before reading E.
    # Neither a matching row count nor repeated, equal replies identify a slot.
    fields(ledger, "profile", "checker", "prior_blake3", "run", "closed_at", "rows")
    fields(source, "profile", "checker", "root", "prior_blake3", "receiver_sha256",
           "closed_pin", "receipts", "submitted", "events")
    exact(ledger["run"], prior["run"], "run_mismatch")
    n = len(slots)
    require(all(type(items) is list and len(items) == n for items in
                (ledger["rows"], source["receipts"], source["submitted"])), "journal_scope")
    if ledger["closed_at"] is not None:
        exact(ledger["closed_at"], 5*n, "journal_horizon")
    for i, expected in enumerate(observations):
        row, receipt = ledger["rows"][i], source["receipts"][i]
        suffix, attempt = row["suffix"], prior["attempts"][i]
        exact(dict(key=row["key"], commit=row["id"], rule=suffix["rule"],
                   frame=suffix["frame"]), expected, "observation_approval")
        exact([row["read_at"], row["committed_at"]], [5*i+3, 5*i+5], "journal_horizon")
        exact(suffix["context"], attempt["context"], "context_mismatch")
        exact([row["cost"], receipt["charged"]], [attempt["cost"]]*2, "cost_mismatch")
        submitted = source["submitted"][i]
        require(receipt["ticket"] == slots[i]["ticket"] and
                receipt["key"] == submitted["key"] == submitted["execution"]["key"] ==
                submitted["tap"]["key"] == keys[i], "source_slot_mismatch")
        require(receipt["observed"] == [pin(suffix["observed_sha256"])] and
                receipt["sourcePin"] == pin(suffix["source_pin_sha256"]), "receipt_mismatch")
    source_closure(source)


def replay(tmp, report):
    mode, tool_a, tool_x, folder, register_pin, *later = sys.argv[1:]
    require((mode == "freeze" and not later) or
            (mode in ("approve", "replay") and len(later) == 1), "usage")
    report["stage"] = "registration"
    base = Path(folder)
    before = obj(snapshot(base/"REGISTER.json", register_pin, "registration_mismatch"))
    report["registration_sha256"] = register_pin
    fields(before, "profile", "attempts", "redelivery", "plan_sha256",
           "prior_sha256", "prior_blake3", "observations")
    require(before["profile"] == PROFILE, "profile_mismatch")
    root = pin(before["plan_sha256"])
    prior_sha = pin(before["prior_sha256"])
    ppin = pin(before["prior_blake3"])
    ident = []
    tools = []
    for path, role, profile, flags in ((tool_a, "attempts", ATTEMPTS, []),
                                      (tool_x, "redelivery", SOURCE, ["redelivery"])):
        spec = before[role]
        fields(spec, "checker", "binary_sha256")
        tool = executable(Path(path), spec["binary_sha256"])
        identity = dict(profile=profile, checker=pin(spec["checker"]))
        exact(invoke(tool, ["--identity", *flags]), identity, "checker_mismatch")
        ident.append(identity)
        tools.append(tool)
    a, x = tools
    planpath = tmp/"PLAN"
    ppath = tmp/"P"
    planpath.write_bytes(snapshot(base/"PLAN.json", root, "plan_mismatch"))
    ppath.write_bytes(snapshot(base/"P.json", prior_sha, "prior_mismatch"))
    plan = obj(planpath.read_bytes())
    prior = obj(ppath.read_bytes())
    slots, observations = plan["slots"], before["observations"]
    n = len(slots)
    require(type(slots) is list and type(observations) is list and
            1 <= n <= 128 and n == len(observations) == len(prior["attempts"]), "scope")
    for s, expected in zip(slots, observations):
        fields(expected, "key", "commit", "rule", "frame")
        fields(expected["frame"], "before", "after")
        require(expected["key"] == s["attempt"] and expected["commit"] == s["id"]
                and expected["rule"] == "ascii-lower-word-json/1"
                and all(type(v) is str for v in expected["frame"].values()), "scope")
    args_a = [ppath, ppin]
    args_x = ["redelivery", planpath, root, ppath, ppin]
    common = dict(prior_blake3=ppin, decision=None, payment="not_checked", execution="not_checked")
    meta_a = dict(**ident[0], **common, delivery="not_checked")
    meta_x = dict(**ident[1], **common, root=root, prior_sha256=prior_sha,
                  transfer=None, projection="not_checked")
    freeze_a = invoke(a, ["--freeze", *args_a])
    freeze_x = invoke(x, ["--freeze", *args_x])
    report["freeze"] = [freeze_a, freeze_x]
    exact(freeze_a, dict(**meta_a, stage="prior", outcome="frozen", count=n), "attempts_freeze")
    keys = freeze_x.get("keys")
    require(type(keys) is list and len(keys) == n and len(set(map(pin, keys))) == n,
            "source_keys")
    exact(freeze_x, dict(**meta_x, stage="prior", outcome="frozen", keys=keys), "source_freeze")
    if mode == "freeze":
        return "frozen"

    # Both instrument identities and all registration and journal approvals
    # are external. No evidence or archived successful verdict is used here.
    report["stage"] = "approval"
    after = obj(snapshot(base/"APPROVAL.json", later[0], "approval_mismatch"))
    report["approval_sha256"] = later[0]
    fields(after, "profile", "registration_sha256", "attempts", "redelivery", "receiver")
    require(after["profile"] == PROFILE and after["registration_sha256"] == register_pin,
            "registration_mismatch")
    for item in ("attempts", "redelivery", "receiver"):
        fields(after[item], "sha256", "blake3")
        pin(after[item]["sha256"])
        pin(after[item]["blake3"])
    ja, jx = tmp/"JA", tmp/"JX"
    for path, role, expected in [(ja, "attempts", ident[0]), (jx, "redelivery", ident[1])]:
        buf = snapshot(base/(path.name+".json"), after[role]["sha256"], "journal_mismatch")
        record = obj(buf)
        require(record["prior_blake3"] == ppin and
                all(record[k] == v for k, v in expected.items()), "journal_identity")
        path.write_bytes(buf)
    ledger = obj(ja.read_bytes())
    source = obj(jx.read_bytes())
    require(source["root"] == root and source["receiver_sha256"] == after["receiver"]["sha256"],
            "receiver_approval")
    bind_journals(ledger, source, prior, slots, keys, observations)
    if mode == "approve":
        return "approved"

    # Consume stdin exactly once, with no decode/reencode between children.
    report["stage"] = "receiver"
    evidence = sys.stdin.buffer.read(LIMIT+1)
    require(len(evidence) <= LIMIT, "resource_exhausted")
    actual = sha(evidence)
    report["receiver_sha256"] = actual
    require(actual == after["receiver"]["sha256"], "receiver_mismatch")
    obj(evidence)  # strict UTF-8 and unique member names, even in opaque fields
    report["stage"] = "replay"
    apin, xpin = after["attempts"]["blake3"], after["redelivery"]["blake3"]
    ra = invoke(a, ["--replay", *args_a, ja, apin], evidence)
    report["attempts"] = ra
    rx = invoke(x, ["--replay", *args_x, jx, xpin], evidence)
    report["redelivery"] = rx
    require(ra["outcome"] == "matched" and rx["outcome"] == "matched", "component_unknown")
    report["stage"] = "composition"
    exact(ra, dict(**meta_a, stage="verify", outcome="matched", closed_at=5*n,
                   evidence_blake3=after["receiver"]["blake3"], journal_blake3=apin,
                   rows=[dict(key=o["key"], commit=o["commit"], result="projected")
                         for o in observations]), "projection_not_confirmed")
    events = source["events"]
    deliveries = sum(t["kind"] == "delivery" for t in events)
    exact(rx, dict(**meta_x, stage="verify", outcome="matched", journal_blake3=xpin,
                   receiver_sha256=actual, executions=n, deliveries=deliveries,
                   events=len(events)), "source_not_confirmed")
    # The native source checker admits interleaved keys. In this narrower
    # serial judgment all non-delivery events must also follow receiver order.
    # A late retry to its own slot is compatible with that order.
    require([t["key"] for t in events if t["kind"] != "delivery"] ==
            [key for key in keys for _ in range(7)], "source_order")
    report["projected"] = n
    return "matched"


def main():
    report = dict(profile=PROFILE, stage="arguments", outcome="unknown", decision=None,
                  transfer=None, payment="not_checked", execution="not_checked")
    try:
        with TemporaryDirectory(prefix="paid-composition-") as root:
            outcome = replay(Path(root), report)
        report["outcome"] = outcome
    except Unknown as error:
        report["reason"] = str(error)
    except subprocess.TimeoutExpired:
        report["reason"] = "timeout"
    except OSError:
        report["reason"] = "io"
    except (ValueError, KeyError, TypeError, RecursionError, IndexError):
        report["reason"] = "malformed"
    print(wire(report).decode("utf8"))
    return int(report["outcome"] == "unknown")


if __name__ == "__main__":
    sys.exit(main())
