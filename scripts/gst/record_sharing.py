"""Factor closed subterms of the GST record templates into native Let prefixes.

This is a size transformation on checked export syntax. Neither successful
packing nor its byte-for-byte inverse decides a judgment.
"""

import json
from typing import NamedTuple


def _wire(value) -> bytes:
    return json.dumps(value, separators=(",", ":"), ensure_ascii=False).encode()


def _fields(value, *names):
    if not isinstance(value, dict) or value.keys() != set(names):
        raise ValueError(f"expected fields {names}")


def _level(value):
    _fields(value, "Concrete")
    if type(value["Concrete"]) is not int or value["Concrete"] < 0:
        raise ValueError("expected a concrete universe level")
    return value.copy()


def _children(term, visit):
    """Map term positions in wire order. Only binder bodies enter a new scope."""
    tag, obj = next(iter(term.items()))
    if tag in ("Lam", "Pi", "Sigma", "App", "Pair"):
        left, right = obj
        return {tag: [visit(left), visit(right, int(tag in ("Lam", "Pi", "Sigma")))]}
    if tag in ("Fst", "Snd", "Refl"):
        return {tag: visit(obj)}
    if tag == "Let":
        _fields(obj, "value", "body")
        return {tag: dict(obj, value=visit(obj["value"]), body=visit(obj["body"], 1))}
    if tag in ("J", "Id"):
        fields = ("motive", "base", "scrutinee") if tag == "J" else ("ty", "lhs", "rhs")
        _fields(obj, *fields)
        return {tag: {k: visit(v) for k, v in obj.items()}}
    if tag == "Construct":
        _fields(obj, "data", "constructor", "args")
        if type(obj["constructor"]) is not int or obj["constructor"] < 0:
            raise ValueError("expected a constructor index")
        args = obj["args"]
        return {tag: dict(obj, data=visit(obj["data"]), args=[visit(a) for a in args])}
    if tag == "Induct":
        _fields(obj, "scrutinee", "motive", "cases")
        scrutinee = visit(obj["scrutinee"])
        motive = visit(obj["motive"])
        cases = [visit(a) for a in obj["cases"]]
        return {tag: dict(obj, scrutinee=scrutinee, motive=motive, cases=cases)}
    if tag == "Data":
        _fields(obj, "name", "level", "constructors")
        if not isinstance(obj["name"], str):
            raise ValueError("expected a data name")

        def field(item):
            if item == "Recursive":
                return item
            _fields(item, "Value")
            return {"Value": visit(item["Value"])}

        constructors = [[field(v) for v in ctor] for ctor in obj["constructors"]]
        return {tag: dict(obj, level=_level(obj["level"]), constructors=constructors)}
    if tag == "Universe":
        return {tag: _level(obj)}
    if tag == "Var" and type(obj) is int and obj >= 0:
        return {tag: obj}
    raise ValueError(f"unsupported record term {tag}")


class _Node(NamedTuple):
    tag: str
    frame: dict
    children: tuple[int, ...]
    required: int
    own_bytes: int


def _index(terms):
    """Intern children before parents, including the original order of object keys."""
    nodes = []
    seen = {}

    def intern(term):
        if not isinstance(term, dict) or len(term) != 1:
            raise ValueError("expected a single tagged record term")
        children = []
        required = 0

        def child(value, binders=0):
            nonlocal required
            index = intern(value)
            children.append(index)
            required = max(required, nodes[index].required - binders)
            return index

        frame = _children(term, child)
        key = _wire(frame)
        if key not in seen:
            tag = next(iter(frame))
            if tag == "Var":
                required = frame[tag] + 1
            # Each term position in the frame holds a decimal node index.
            own_bytes = len(key) - sum(len(str(k)) for k in children)
            seen[key] = len(nodes)
            nodes.append(_Node(tag, frame, tuple(children), required, own_bytes))
        return seen[key]

    roots = [intern(t) for t in terms]
    if any(nodes[i].required for i in roots):
        raise ValueError("record templates must be closed")
    return nodes, roots


def _depth(nodes, root, selected):
    """Compute syntax depth with exactly the references that _generate will emit.

    A selected child becomes a Var of depth zero. The definitions themselves
    sit at depths 1..N in topological order, outside the packed body.
    """
    # A changed target may be an earlier node than an unused definition
    # inherited from the original plan. Its prefix still contains that Let.
    heights = []
    for i in range(max(root, max(selected, default=0)) + 1):
        node = nodes[i]
        height = int(node.tag in ("Data", "Universe"))
        for k in node.children:
            height = max(height, 1 if k in selected else 1 + heights[k])
        heights.append(height)
    peak = len(selected) + heights[root]
    for depth, k in enumerate(sorted(selected), 1):
        peak = max(peak, depth + heights[k])
    return peak


def _choose(nodes, root, max_depth):
    """Greedy wire savings, with later postorder indices winning equal scores."""
    selected = set()
    while len(selected) < max_depth:
        # Rank with the original estimates of 11 bytes per Var and 27 per Let.
        # A selected definition contributes its children just once.
        costs = []
        for i in range(root + 1):
            node = nodes[i]
            costs.append(node.own_bytes + sum(11 if k in selected else costs[k] for k in node.children))
        refs = [0] * (root + 1)
        refs[root] = 1
        for i in range(root, -1, -1):
            if refs[i]:
                count = 1 if i in selected else refs[i]
                for k in nodes[i].children:
                    refs[k] += count
        candidates = (
            ((n - 1) * costs[i] - 11 * n - 27, i)
            for i, n in enumerate(refs)
            if n > 1
            and i not in selected
            and not nodes[i].required
            and nodes[i].tag in ("Data", "Lam", "App")
        )
        gain, pick = max(candidates, default=(0, None))
        if gain <= 0:
            break
        if _depth(nodes, root, selected | {pick}) > max_depth:
            break
        selected.add(pick)
    return sorted(selected)


def _generate(nodes, root, selected):
    ranks = {index: rank for rank, index in enumerate(selected)}

    def expand(index, visible, depth):
        rank = ranks.get(index)
        if rank is not None and rank < visible:
            return {"Var": visible - rank - 1 + depth}
        return _children(nodes[index].frame, lambda k, delta=0: expand(k, visible, depth + delta))

    body = expand(root, len(selected), 0)
    for index in reversed(selected):
        value = expand(index, ranks[index], 0)
        body = {"Let": {"value": value, "body": body}}
    return body


def _unshare(term, count):
    """Independently substitute only the generated prefix. Definitions are closed."""
    definitions = []

    def subst(x, depth):
        if isinstance(x, list):
            return [subst(v, depth) for v in x]
        if not isinstance(x, dict):
            return x
        if x.keys() == {"Var"} and x["Var"] >= depth:
            offset = x["Var"] - depth
            if offset >= len(definitions):
                raise ValueError("out-of-scope shared definition")
            return definitions[-1 - offset]
        if len(x) == 1 and next(iter(x)) in ("Lam", "Pi", "Sigma"):
            tag, (domain, body) = next(iter(x.items()))
            return {tag: [subst(domain, depth), subst(body, depth + 1)]}
        if x.keys() == {"Let"}:
            value = subst(x["Let"]["value"], depth)
            body = subst(x["Let"]["body"], depth + 1)
            return {"Let": dict(x["Let"], value=value, body=body)}
        return {k: subst(v, depth) for k, v in x.items()}

    for _ in range(count):
        local = term["Let"]
        definitions.append(subst(local["value"], 0))
        term = local["body"]
    return subst(term, 0)


def share(proof: dict, original: dict, *substitutions: dict, max_depth: int) -> tuple[dict, ...]:
    """Choose one plan from the original goal and reuse it for every changed goal."""
    terms = (proof, original, *substitutions)
    nodes, roots = _index(terms)
    proof_plan = _choose(nodes, roots[0], max_depth)
    goal_plan = _choose(nodes, roots[1], max_depth)
    result = []
    for i, (term, root) in enumerate(zip(terms, roots, strict=True)):
        plan = goal_plan if i else proof_plan
        if _depth(nodes, root, set(plan)) > max_depth:
            raise ValueError(f"shared term {i} exceeds depth budget")
        packed = _generate(nodes, root, plan)
        if _wire(_unshare(packed, len(plan))) != _wire(term):
            raise ValueError(f"record sharing changed input {i}")
        result.append(packed)
    return tuple(result)
