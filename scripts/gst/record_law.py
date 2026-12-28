"""Closed proof of the GST partial-event law on canonical candidate records.

The builder is outside the trusted boundary. Only the exported verum-native/1
terms and their full types reach the two independent checkers. Its binders are
a fixed finite template. Raw embeds closed definitions from reviewed exports.
"""

from dataclasses import dataclass

from check_replay import same


@dataclass(frozen=True, slots=True)
class Ref:
    name: str


@dataclass(frozen=True, slots=True)
class Binder:
    op: str
    name: str
    ty: object
    body: object


@dataclass(frozen=True, slots=True)
class Raw:
    term: object


def compile_term(x, env=()):
    """Resolve named local binders, embedding only closed exported subterms verbatim."""
    if isinstance(x, Ref):
        return {"Var": env.index(x.name)}
    if isinstance(x, Raw):
        return x.term
    if isinstance(x, Binder):
        domain = compile_term(x.ty, env)
        body = compile_term(x.body, (x.name,) + env)
        if x.op == "Let":
            return {"Let": {"value": domain, "body": body}}
        return {x.op: [domain, body]}
    if isinstance(x, dict):
        return {k: compile_term(v, env) for k, v in x.items()}
    if isinstance(x, list):
        return [compile_term(v, env) for v in x]
    return x


def bind(op):
    def make(context, body):
        for k, t in reversed(context):
            body = Binder(op, k, t, body)
        return body

    return make


lam, pi, sig, let = map(bind, ("Lam", "Pi", "Sigma", "Let"))


def app(f, *args):
    for x in args:
        f = {"App": [f, x]}
    return f


def fst(x):
    return {"Fst": x}


def snd(x):
    return {"Snd": x}


def pair(x, y):
    return {"Pair": [x, y]}


def path(t, x, y):
    return {"Id": {"ty": t, "lhs": x, "rhs": y}}


def j(m, x, h):
    return {"J": {"motive": m, "base": x, "scrutinee": h}}


def refl(x):
    return {"Refl": x}


def ctor(ty, n, *args):
    return {"Construct": {"data": ty, "constructor": n, "args": list(args)}}


def induct(x, m, *cases):
    return {"Induct": {"scrutinee": x, "motive": m, "cases": list(cases)}}


def data(name, *cases):
    return {"Data": {"name": name, "level": {"Concrete": 0}, "constructors": list(cases)}}


def both(a, b):
    return sig([("_", a)], b)


def arrow(a, b):
    return pi([("_", a)], b)


def iff(a, b):
    return both(arrow(a, b), arrow(b, a))


def typed(ty, t):
    return app(lam([("identity", ty)], Ref("identity")), t)


def refs(names):
    return [Ref(x) for x in names.split()]


U = {"Universe": {"Concrete": 0}}
Void = data("Void")
Bool = data("verum-source-finite/1:Bool", [], [])
yes, no = ctor(Bool, 1), ctor(Bool, 0)


def holds(b):
    return path(Bool, b, yes)


def D(x):
    return data("Decision", [{"Value": x}], [{"Value": arrow(x, Void)}])


def read(x, d):
    return induct(d, lam([("_", D(x))], Bool), lam([("_", x)], yes), lam([("_", arrow(x, Void))], no))


def conj(b, c):
    return induct(b, lam([("_", Bool)], Bool), no, c)


def positive(x, t):
    return ctor(D(x), 0, t)


def negative(x, n):
    return ctor(D(x), 1, n)


def flip(h):
    return pair(snd(h), fst(h))


# Given either witness or refutation, preserve the tag during transport.
def lift():
    x, y, f, d, e, p, n, z = refs("x y f d e p n z")
    binders = [("x", U), ("y", U), ("f", iff(x, y)), ("d", D(x))]

    def result(query):
        return sig([("e", D(y))], path(Bool, read(x, query), read(y, e)))

    arm1 = lam([("p", x)], pair(positive(y, app(fst(f), p)), refl(yes)))
    arm2 = lam(
        [("n", arrow(x, Void))], pair(negative(y, lam([("z", y)], app(n, app(snd(f), z)))), refl(no))
    )
    proof = lam(binders, induct(d, lam([("z", D(x))], result(z)), arm1, arm2))
    return pi(binders, result(d)), proof


# Equivalence of the joined reads from two equality paths.
def join_path():
    x, y, u, v, a, b, h, tmp = refs("x y u v a b h tmp")
    context = [
        ("x", Bool),
        ("y", Bool),
        ("u", Bool),
        ("v", Bool),
        ("a", path(Bool, x, u)),
        ("b", path(Bool, y, v)),
    ]

    def L(first, second):
        return holds(conj(first, second))

    left, right = L(x, y), L(u, v)
    start = j(lam([("tmp", Bool)], L(tmp, y)), h, a)
    forward = lam([("h", left)], j(lam([("tmp", Bool)], L(u, tmp)), start, b))
    first = j(lam([("tmp", Bool)], arrow(L(u, tmp), L(u, y))), lam([("h", L(u, y))], h), b)
    second = j(lam([("tmp", Bool)], arrow(L(tmp, y), left)), lam([("h", left)], h), a)
    reverse = lam([("h", right)], app(second, app(first, h)))
    return pi(context, iff(left, right)), lam(context, pair(forward, reverse))


def law(A, E, S):
    d, g = refs("d g")
    decision = holds(conj(read(A, d), read(S, g)))
    common = [("d", D(A)), ("g", D(S))]
    return sig(common, pi(common, iff(decision, both(E, S))))


def transfer():
    """Given A ↔ B, E ↔ F and S ↔ T, transport Law(B,F,T) to Law(A,E,S).

    The first two fields are constructive decisions. The rest is a proof
    for *all* pairs of decisions, including ones supplied by a caller.
    """
    A, E, S, B, F, T, a, e, s, q = refs("A E S B F T a e s q")
    params = [(k, U) for k in "AESBFT"] + [
        ("a", iff(A, B)),
        ("e", iff(E, F)),
        ("s", iff(S, T)),
        ("q", law(B, F, T)),
    ]
    # q.1 and q.2.1 supply the actual decisions on the keyed events.
    L, H = refs("L H")
    d0 = fst(app(L, B, A, flip(a), fst(q)))
    g0 = fst(app(L, T, S, flip(s), fst(snd(q))))
    d, g, r, u, bits, rule, h, got = refs("d g r u bits rule h got")
    vars_ = [("d", D(A)), ("g", D(S))]
    local = [
        ("r", app(L, A, B, a, d)),
        ("u", app(L, S, T, s, g)),
        ("bits", app(H, read(A, d), read(S, g), read(B, fst(r)), read(T, fst(u)), snd(r), snd(u))),
        ("rule", app(snd(snd(q)), fst(r), fst(u))),
    ]
    forward = lam(
        [("h", holds(conj(read(A, d), read(S, g))))],
        let(
            [("got", app(fst(rule), app(fst(bits), h)))],
            pair(app(snd(e), fst(got)), app(snd(s), snd(got))),
        ),
    )
    reverse = lam(
        [("h", both(E, S))],
        app(snd(bits), app(snd(rule), pair(app(fst(e), fst(h)), app(fst(s), snd(h))))),
    )
    result = pair(d0, pair(g0, lam(vars_, let(local, pair(forward, reverse)))))
    proof = let([("L", typed(*lift())), ("H", typed(*join_path()))], lam(params, result))
    return pi(params, law(A, E, S)), proof


def uncurry(t):
    args = []
    while isinstance(t, dict) and "App" in t:
        t, a = t["App"]
        args.insert(0, a)
    return t, args


def spine(t):
    args = []
    while "Pi" in t or "Let" in t:
        if "Pi" in t:
            a, t = t["Pi"]
            args.append(a)
        else:
            a, t = t["Let"]["value"], t["Let"]["body"]
            args.append(a)
    return args, t


def first_order():
    x, y, h = refs(".x .y .h")
    ctx = [(".x", Bool), (".y", Bool)]

    def rule(i):
        return arrow(holds(conj(i, y)), holds(i))

    motive = lam([(".x", Bool)], rule(x))
    left = lam([(".h", holds(no))], h)
    right = lam([(".h", holds(y))], refl(yes))
    return pi(ctx, rule(x)), lam(ctx, induct(x, motive, left, right))


def guard(B, seen, active, field):
    return both(arrow(holds(active), both(holds(seen), B)), arrow(holds(field), path(Bool, active, no)))


def abstract_law(A, E, S):
    a, e, s = refs(".a .e .s")
    return app(lam([(".a", U), (".e", U), (".s", U)], law(a, e, s)), A, E, S)


def combine(Items):
    """Rewrite the two filtered lists along the same path and lift the policy equivalence."""
    Wr, Wk, ids, Er, Ek, Br, Bk, seen, active, field, w, exact, predicate, keyLaw = refs(
        "Wr Wk ids Er Ek Br Bk seen active field w exact predicate keyLaw"
    )
    xs = Ref("X")

    def A(x):
        return path(Items, x, ids)

    def S(b):
        return guard(b, seen, active, field)

    context = [
        ("Wr", Items),
        ("Wk", Items),
        ("ids", Items),
        ("Er", U),
        ("Ek", U),
        ("Br", U),
        ("Bk", U),
        ("seen", Bool),
        ("active", Bool),
        ("field", Bool),
        ("w", path(Items, Wk, Wr)),
        ("exact", iff(Er, Ek)),
        ("predicate", iff(Br, Bk)),
        ("keyLaw", abstract_law(A(Wk), Ek, S(Bk))),
    ]
    # w : Wk=Wr. Rewrite in both directions without assuming proof irrelevance.
    x = Ref("path_value")
    to_direct = lam([("path_value", A(Wk))], j(lam([("X", Items)], A(xs)), x, w))
    backwards = lam([("X", Items)], arrow(A(xs), A(Wk)))
    to_key = j(backwards, lam([("path_value", A(Wk))], x), w)

    def permission(source, direction):
        h, b = refs("guard on")
        payload = app(fst(h), b)
        at = lam([("on", holds(active))], pair(fst(payload), app(direction, snd(payload))))
        return lam([("guard", S(source))], pair(at, snd(h)))

    gate = pair(permission(Br, fst(predicate)), permission(Bk, snd(predicate)))
    result = app(
        typed(*transfer()),
        A(Wr),
        Er,
        S(Br),
        A(Wk),
        Ek,
        S(Bk),
        pair(to_key, to_direct),
        exact,
        gate,
        keyLaw,
    )
    return pi(context, abstract_law(A(Wr), Er, S(Br))), lam(context, result)


def compose(exports, *, use_witnesses=False, mutation=""):
    """Apply four closed theorems to the same inputs, then optionally consume the returned pair.

    The input judgments are pinned before projection. In quick_iff_event,
    binder 7 defines list equality, 8 contains the projection predicate
    and 12 the two order tests. The operand slots in record_filter bind
    the key table and the order-preserving fold on the actual records.
    """
    q, r, e, s = (
        exports[k] for k in ("quick_iff_event", "record_filter", "record_exact", "record_policy")
    )
    qargs, _ = spine(q["statement"])
    rargs, rresult = spine(r["statement"])
    eargs, eresult = spine(e["statement"])
    _, sresult = spine(s["statement"])
    Rows, Nat, Items = map(Raw, [eargs[0], eargs[1], qargs[1]])
    args = uncurry(qargs[12]["Id"]["lhs"])[1]
    order, [zero, _] = uncurry(args[0])
    order, zero = Raw(order), Raw(zero)
    project = Raw(uncurry(qargs[8]["Lam"][1]["Pi"][1]["Id"]["lhs"])[0])
    indexed, inputs = uncurry(rresult["Id"]["lhs"])
    lookup, tableargs = uncurry(inputs[0])
    keysfn, keyargs = uncurry(inputs[5])
    same([tableargs[-1], keyargs[-1]], [{"Var": 5}] * 2, "common record binder")
    same(rargs[0], qargs[7], "shared output equality")
    cmpOutputs = Raw(rargs[0])
    fold, rhs = uncurry(rresult["Id"]["rhs"])
    step, directargs = uncurry(rhs[2])
    same(directargs, [{"Var": i} for i in [2, 1, 0, 6]], "filter step binders")
    same([rhs[0], rhs[3]], [qargs[1], {"Var": 5}], "direct fold")

    def projection_defs(shape):
        left, right = uncurry(shape)[1]
        return Raw(uncurry(left)[0]), Raw(uncurry(right)[0])

    Ed, Ek = projection_defs(eresult)
    Bd, Bk = projection_defs(sresult)

    def keys(rs):
        return app(Raw(keysfn), *map(Raw, keyargs[:-1]), rs)

    def table(rs):
        return app(Raw(lookup), Raw(tableargs[0]), rs)

    def key_filter(t, pos, seen, obs, ids):
        return app(Raw(indexed), t, pos, seen, obs, cmpOutputs, ids)

    def direct_filter(rs, pos, seen, obs):
        return app(Raw(fold), Items, Raw(rhs[1]), app(Raw(step), pos, seen, obs, cmpOutputs), rs)

    rs, pos, seen, obs, active, out, field, ids, c = refs("rs pos seen obs active out field ids c")
    y = Ref("y")
    owners = keys(rs)

    def sorted_(xs):
        return app(order, zero, xs)

    context = [
        ("rs", Rows),
        ("pos", Items),
        ("seen", Bool),
        ("obs", Items),
        ("active", Bool),
        ("out", Items),
        ("field", Bool),
        ("ids", Items),
        (
            "c",
            holds(
                sorted_(owners) if mutation == "unordered-ids" else conj(sorted_(owners), sorted_(ids))
            ),
        ),
    ]
    ctx = [("k", Nat), ("y", Items)]

    def P():
        return lam(ctx, arrow(holds(seen), path(Items, app(project, pos, y), app(project, pos, obs))))

    def Q(change=False):
        return lam(
            ctx,
            path(Items, app(project, pos, y), app(project, pos, out)) if change else path(Items, y, out),
        )

    # Rebuild a record-only goal. The projected mutation changes agreement only.
    direct = direct_filter(rs, pos, seen, out if mutation == "filter-output" else obs)
    valid = app(Ed, rs, ids, P())
    permitted = guard(
        app(Bd, rs, P(), Q(mutation == "projection")),
        seen,
        active,
        seen if mutation == "field" else field,
    )

    def witness_law(a, e, s):
        d, g = refs("d g")
        bit = read(a, d) if mutation == "omit-guard" else conj(read(a, d), read(s, g))
        return sig([("d", D(a)), ("g", D(s))], iff(holds(bit), both(e, s)))

    final = pi(
        context,
        (witness_law if use_witnesses else abstract_law)(path(Items, direct, ids), valid, permitted),
    )
    if mutation:
        # Keep the original proof fixed and change only its externally asserted type.
        return compile_term(final), None
    u, fil, ex, pol, h, ps, tt, fit, agree = refs(
        "root filter exact policy strict owners table fit agree"
    )
    imports = [
        (name, Raw(goal["certificate"]["term"]))
        for name, goal in zip(("root", "filter", "exact", "policy"), (q, r, e, s))
    ]
    local = [
        ("owners", owners),
        ("table", table(rs)),
        ("fit", P()),
        ("agree", Q()),
        ("strict", app(typed(*first_order()), sorted_(ps), sorted_(ids), c)),
    ]
    body = app(
        typed(*combine(Items)),
        direct,
        key_filter(tt, pos, seen, obs, ps),
        ids,
        app(Ed, rs, ids, fit),
        app(Ek, ps, tt, ids, fit),
        app(Bd, rs, fit, agree),
        app(Bk, ps, tt, fit, agree),
        seen,
        active,
        field,
        app(fil, rs, zero, h, pos, seen, obs),
        app(ex, rs, zero, h, ids, fit),
        app(pol, rs, zero, h, fit, agree),
        app(u, tt, pos, seen, obs, active, out, field, ps, ids, c),
    )
    if use_witnesses:
        current, d, g, A, E, S = refs("current d g A E S")
        env = [("A", U), ("E", U), ("S", U), ("current", law(A, E, S))]
        use = lam(
            env,
            let(
                [("d", fst(current)), ("g", fst(snd(current)))],
                pair(d, pair(g, app(snd(snd(current)), d, g))),
            ),
        )
        body = app(
            typed(pi(env, witness_law(A, E, S)), use),
            path(Items, direct, ids),
            app(Ed, rs, ids, fit),
            guard(app(Bd, rs, fit, agree), seen, active, field),
            body,
        )
    return compile_term(final), compile_term(let(imports, lam(context, let(local, body))))
