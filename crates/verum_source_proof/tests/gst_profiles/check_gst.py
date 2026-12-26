"""Bind the finite Verum projection to local GST inputs. No GST code is executed."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

PINS = {
    "tests/Profiles.lean": "e9032934bdd19e2d22c5990d7ebbb6b9ec083b81e12d7641b647ec8bf5263227",
    "tools/role_check.py": "b4faf3ba80d9afbd129043754ff77e9b510a818fdb0fe7d3df4ffe1e5b1e8764",
    "ontology/contexts.json": "49bd03e8636bb04e81c87965fa387fce080590537e5638836cf63d97598e7018",
    "ontology/roles.json": "f59f42c98f2392877b0b572a60b25bceffe98d5c2498ae41acbb5e092831134d",
    "ontology/role-rules.json": "3261502b2b3fc9f23a63fe4118bd7ec42dd36720073cb92ccb9b7da6297887ad",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def requirements(atoms, rules):
    """The pinned table is topologically ordered and has no disjunctions."""
    expanded = {}
    for rule in rules:
        role = rule["role"]
        base = {a["id"] for a in atoms if a["family"] == rule["family"]}
        require(base and role not in expanded, f"empty or alternative route: {role}")
        for parent in rule["also"]:
            require(parent in expanded, f"unresolved or cyclic requirement: {parent}")
            base.update(expanded[parent])
        expanded[role] = sorted(base)
    return expanded


def projection(name, rows, yes, no):
    """Regenerate the implementation only. The checked postcondition is independent."""
    args = ", ".join(f"w{i}: Bool" for i in range(len(rows)))
    header = f"fn roles_{name}({args}) -> Bool"
    atoms = {"Finite", "Lower"}.union(*rows)
    require(yes | no <= atoms, f"unrepresented observation: {name}")
    lines = []
    for atom in sorted(atoms):
        sources = ["true"] if atom in yes else []
        sources.extend(f"w{i}" for i, row in enumerate(rows) if atom in row)
        lines.append(f"    let m{atom} = {' || '.join(sources) or 'false'};")
    checks = ["!(mFinite && mLower)"] + [f"!m{atom}" for atom in sorted(no)]
    for i, row in enumerate(rows):
        checks.append(f"(w{i} || !({' && '.join('m' + atom for atom in row)}))")
    lines.append("    " + " &&\n    ".join(checks))
    return header, "\n".join(lines)


def valuation_profiles(rows, yes, no):
    # Conjunctions only inspect the conjunction of atoms with equal row support.
    # Each such block is free after observations. Keep the two incompatible
    # atoms separate, even if their supports coincide. Do not compute forced.
    blocks = {}
    for atom in {"Finite", "Lower"}.union(*rows) - yes - no:
        support = tuple(i for i, row in enumerate(rows) if atom in row)
        key = atom if atom in ("Finite", "Lower") else support
        blocks.setdefault(key, set()).add(atom)
    masks = set()
    for bits in product((False, True), repeat=len(blocks)):
        valuation = yes.union(*(group for flag, group in zip(bits, blocks.values()) if flag))
        if {"Finite", "Lower"} <= valuation:
            continue
        masks.add(tuple(set(row) <= valuation for row in rows))
    return masks


def exact_masks(post, width):
    # Closed forms stated in roles.vr. Decode this finite vocabulary only.
    laws = {
        "!(w0 && w1) && (!(w0 || w1) || w4) && (!w6 || w5)": lambda w: (
            not (w[0] and w[1]) and (not (w[0] or w[1]) or w[4])
            and (not w[6] or w[5])
        ),
        "!w0 && w1": lambda w: not w[0] and w[1],
        "w0 && !w1": lambda w: w[0] and not w[1],
        "!w0": lambda w: not w[0],
        "!w0 && !w1": lambda w: not w[0] and not w[1],
    }
    forms = {f"\n    ensures result == ({law})": predicate for law, predicate in laws.items()}
    require(post in forms, f"unrecognised contract: {post}")
    return {w for w in product((False, True), repeat=width) if forms[post](w)}


def verify(root):
    data = {}
    for path, pin in PINS.items():
        raw = (root / path).read_bytes()
        require(sha256(raw).hexdigest() == pin, f"review changed input: {path}")
        if path.endswith(".json"):
            data[path] = json.loads(raw)
    need = requirements(data["ontology/roles.json"], data["ontology/role-rules.json"])
    source = Path(__file__).with_name("roles.vr").read_text(encoding="utf-8")
    groups = {}
    contexts = data["ontology/contexts.json"]
    for ctx in contexts:
        key = tuple(tuple(ctx[f]) for f in ("roles", "yes", "assume", "no"))
        groups.setdefault(key, []).append(ctx["key"])
    require(len(groups) == source.count("\nfn roles_") == 9, "unmatched context groups")
    admitted = total = cells = unique_masks = 0
    for (roles, observations, assumptions, forbidden), keys in groups.items():
        name = keys[0]
        yes, no = set(observations + assumptions), set(forbidden)
        require(len(set(roles)) == len(roles) and not yes & no, f"ambiguous context: {name}")
        rows = [need[r] for r in roles]
        signature, body = projection(name, rows, yes, no)
        require(source.count(signature) == 1, f"incorrect domain: {name}")
        after = source.split(signature, 1)[1]
        post, definition = after.split("\n{\n", 1)
        actual = definition.split("\n}", 1)[0]
        require(actual == body, f"projection differs from inputs: {name}")
        witnesses = valuation_profiles(rows, yes, no)
        require(witnesses == exact_masks(post, len(rows)), f"wrong mask law: {name}")
        masks = 1 << len(roles)
        admitted += len(keys) * len(witnesses)
        total += len(keys) * masks
        unique_masks += masks
        cells += len(keys) * len(rows)
        print(f"roles_{name}: {len(witnesses)}/{masks} masks each for {', '.join(keys)}")
    counts = len(contexts), cells, unique_masks, total, admitted, total - admitted
    require(counts == (35, 50, 278, 340, 130, 210), f"unexpected counts: {counts}")
    print("GST profiles: 35 contexts, 50 rows, 278 distinct masks, 340 with multiplicities")
    print("Independent host valuations: 130 admitted, 210 refused")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -B check_gst.py GST_ROOT")
    verify(Path(sys.argv[1]))
