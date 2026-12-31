"""Independent encoder for the signed integer point request manifest."""
import hashlib
import json
from pathlib import Path
import sys


def compact(value):
    return json.dumps(value, separators=(",", ":"), ensure_ascii=False).encode()


def manifest(plan_stdout, pin, checker, args, selector):
    if hashlib.sha256(plan_stdout).hexdigest() != pin or not plan_stdout.endswith(b"}\n"):
        raise ValueError("wrong plan bytes")
    plan = json.loads(plan_stdout)
    if plan["schema"] != "verum-int-plan/2":
        raise ValueError("wrong schema")
    context = plan["context"]
    if (context["result_type"] != "Int" or type(args) is not list
            or len(args) != len(context["parameters"])
            or any(t != "Int" for _, t in context["parameters"])
            or any(type(x) is not int or not -(1 << 63) <= x < (1 << 63) for x in args)):
        raise ValueError("expected a complete signed integer point")
    identity = bytes.fromhex(checker)
    if len(identity) != 32 or identity.hex() != checker:
        raise ValueError("expected a checker pin")
    if selector == "domain":
        query = "Domain"
    else:
        if (type(selector) is not list or len(selector) != 2
                or any(type(i) is not int or i < 0 for i in selector)):
            raise ValueError("invalid selector")
        slot, part = selector
        if slot >= len(plan["ensures"]) or part >= len(plan["ensures"][slot]["conjuncts"]):
            raise ValueError("unknown occurrence")
        query = {"Violation": {"slot": slot, "component": part}}
    elements = [
        b'"verum-int-plan-signed-projection/1"',
        b'"verum-int-difference-branch/1"',
        compact(dict(domain="mathematical_int", encoded_min=str(-(1 << 63)),
                     encoded_max=str((1 << 63) - 1), range_failure="arithmetic_range")),
        compact(list(identity)),
        plan_stdout[:-1],
        compact(args),
        compact(query),
    ]
    return hashlib.sha256(b"[" + b",".join(elements) + b"]").hexdigest()


if __name__ == "__main__":
    path, pin, checker, args, selector = sys.argv[1:]
    print(manifest(Path(path).read_bytes(), pin, checker, json.loads(args),
                   selector if selector == "domain" else json.loads(selector)))
