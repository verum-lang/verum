#!/usr/bin/env python3
"""Produce or independently check finite support evidence for a GST model.

The caller supplies an explicit set of assumed premises. No evidence here
grants kernel acceptance, a theory interpretation or a proof of a theorem.
"""
import argparse
from collections import defaultdict, deque
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(items):
    obj = {}
    for key, value in items:
        require(key not in obj, f"duplicate key {key!r}")
        obj[key] = value
    return obj


def read_json(data):
    def invalid(token):
        raise ValueError(f"non-finite token {token}")

    obj = json.loads(data.decode("utf-8"), object_pairs_hook=unique_object, parse_constant=invalid)
    require(isinstance(obj, dict), "expected an object")
    return obj


def name(value, prefix):
    require(isinstance(value, str) and value.startswith(prefix) and len(value) > len(prefix)
            and all(c.isprintable() and not c.isspace() for c in value),
            f"invalid {prefix} identifier {value!r}")
    return value


def array(value):
    require(isinstance(value, list), "expected a list")
    return value


@dataclass(frozen=True)
class Rule:
    conclusion: str
    premises: tuple


@dataclass(frozen=True)
class Problem:
    digest: str
    nodes: frozenset
    roots: frozenset
    rules: dict

    @classmethod
    def parse(cls, data, roots):
        model = read_json(data)
        require(model.get("schema") == "gst-canon-model/1", "unknown model version")
        nodes, premises = set(), set()
        for goal in array(model["goals"]):
            require(isinstance(goal, dict), "invalid goal")
            key = name(goal["id"], "goal:")
            require(key not in nodes, f"duplicate goal {key}")
            nodes.add(key)
            required = [name(p, "prem:") for p in array(goal["premises"])]
            require(required and len(required) == len(set(required)),
                    f"{key} needs distinct nonempty premises")
            premises.update(required)
        for key in array(model["intermediates"]):
            name(key, "claim:")
            require(key not in nodes, f"duplicate intermediate {key}")
            nodes.add(key)
        nodes.update(premises)
        roots = tuple(roots)
        require(len(set(roots)) == len(roots) and set(roots) <= premises,
                "roots must be distinct declared premises")
        rules = {}
        for row in array(model["support_rules"]):
            require(isinstance(row, dict) and row.get("kind") == "derivation",
                    "only derivation rules may supply support")
            require(set(row) <= {"id", "kind", "conclusion", "premises", "note"},
                    "unsupported rule field")
            key = name(row["id"], "rule:")
            require(key not in rules, f"duplicate rule {key}")
            needs = tuple(array(row["premises"]))
            head = row["conclusion"]
            require(isinstance(head, str) and head in nodes and needs
                    and all(isinstance(p, str) and p in nodes for p in needs)
                    and len(needs) == len(set(needs)),
                    f"{key} needs known nodes and distinct nonempty premises")
            rules[key] = Rule(head, needs)
        return cls(hashlib.sha256(data).hexdigest(), frozenset(nodes), frozenset(roots), rules)

    def header(self):
        return {"schema": "verum.relative-support/1", "model_sha256": self.digest,
                "assumed": sorted(self.roots)}

    def derive(self):
        # Each occurrence decrements its rule exactly once. One complete
        # alternative suffices. No enumeration of combinations of supports.
        pending, consumers = {}, defaultdict(list)
        for key, rule in self.rules.items():
            pending[key] = len(rule.premises)
            for p in rule.premises:
                consumers[p].append(key)
        queue = deque(sorted(self.roots))
        reached = {r: {"rank": 0, "rule": None} for r in queue}
        while queue:
            node = queue.popleft()
            for key in consumers[node]:
                pending[key] -= 1
                head = self.rules[key].conclusion
                if pending[key] or head in reached:
                    continue
                reached[head] = {"rank": reached[node]["rank"] + 1, "rule": key}
                queue.append(head)
        blocked = {k: {} for k in sorted(self.nodes.difference(reached))}
        for key, rule in self.rules.items():
            if rule.conclusion in blocked:
                blocked[rule.conclusion][key] = next(p for p in rule.premises if p in blocked)
        return dict(self.header(), reached=reached, blocked=blocked)

    def check(self, evidence):
        """Check local witnesses without trusting or rerunning the producer."""
        header = self.header()
        require(set(evidence) == set(header) | {"reached", "blocked"}
                and all(evidence[k] == v for k, v in header.items()), "wrong model, policy or schema")
        reached, blocked = evidence["reached"], evidence["blocked"]
        require(isinstance(reached, dict) and isinstance(blocked, dict)
                and reached.keys().isdisjoint(blocked) and reached.keys() | blocked.keys() == self.nodes
                and self.roots <= reached.keys(), "each node must have one status and roots must hold")
        for node, entry in reached.items():
            require(isinstance(entry, dict) and set(entry) == {"rank", "rule"}
                    and type(entry["rank"]) is int and 0 <= entry["rank"] < len(self.nodes),
                    f"invalid rank or fields for {node}")
        for node, entry in reached.items():
            key = entry["rule"]
            if node in self.roots:
                require(entry["rank"] == 0 and key is None, f"invalid root {node}")
                continue
            require(isinstance(key, str) and key in self.rules and self.rules[key].conclusion == node,
                    f"wrong supporting rule for {node}")
            for p in self.rules[key].premises:
                require(p in reached and reached[p]["rank"] < entry["rank"],
                        f"{key} lacks lower-ranked support for {p}")
        # Completeness is universal over alternatives. A blocked leaf may
        # have no rules, but no applicable rule may be silently omitted.
        alternatives = defaultdict(set)
        for key, rule in self.rules.items():
            if rule.conclusion in blocked:
                alternatives[rule.conclusion].add(key)
        for node, reasons in blocked.items():
            require(isinstance(reasons, dict) and reasons.keys() == alternatives[node],
                    f"missing or spurious alternative for {node}")
            for key, p in reasons.items():
                require(isinstance(p, str) and p in blocked and p in self.rules[key].premises,
                        f"{key} lacks a blocked premise")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("--assume", action="append", default=[], metavar="PREMISE")
    parser.add_argument("--check", type=Path, help="verify supplied evidence for the same assumptions")
    args = parser.parse_args()
    try:
        problem = Problem.parse(args.model.read_bytes(), args.assume)
        result = read_json(args.check.read_bytes()) if args.check else problem.derive()
        problem.check(result)
    except (ValueError, OSError, KeyError, RecursionError) as error:
        print(f"invalid support evidence: {error}", file=sys.stderr)
        return 1
    print(json.dumps(result, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
