"""Run each match obligation separately so one refusal cannot hide a false success."""

import argparse
import re
import subprocess
import tempfile
from pathlib import Path


def cases():
    yield "literal", True, """theorem at_zero(x: Int64)
    ensures match x { 0 => true, _ => x != 0 }
    proof by auto;"""
    yield "both_boolean_arms", True, """theorem choice(x: Bool)
    ensures match x { true => x, false => !x }
    proof by auto;"""
    yield "both_constructors", True, """type Two is First | Last;
theorem cases(x: Two)
    ensures match x { Two.First => x == Two.First, Two.Last => x == Two.Last }
    proof by auto;"""

    yield "constructor_distinct", True, """type Two is First | Last;
theorem distinct()
    ensures Two.First != Two.Last
    proof by auto;"""
    yield "constructor_switched", False, """type Two is First | Last;
theorem switched(x: Two)
    ensures match x { Two.First => x == Two.First, Two.Last => x == Two.First }
    proof by auto;"""
    yield "same_constructor_labels", True, """type Two is First | Last;
type Other is First | Last;
theorem separate(x: Two, y: Other)
    ensures match x { Two.First => x == Two.First, Two.Last => x == Two.Last }
    ensures match y { Other.First => y == Other.First, Other.Last => y == Other.Last }
    proof by auto;"""
    yield "constructor_with_payload", False, """type Choice is Done | Value(Int64);
theorem payload(x: Choice, n: Int64)
    requires n == 9
    ensures match x { Choice.Done => true, Choice.Value(n) => n == 9 }
    proof by auto;"""
    yield "constructor_guard", False, """type Two is First | Last;
theorem guard(x: Two)
    ensures match x { Two.First if false => true, Two.Last => true, _ => false }
    proof by auto;"""

    yield "variant_wrong_type", False, """type Two is First | Last;
type Other is First | Last;
theorem wrong(x: Two)
    ensures match x { Other.First => x == Two.First, Other.Last => x == Two.Last }
    proof by auto;"""
    yield "variant_unknown", False, """type Two is First | Last;
theorem unknown(x: Two)
    ensures match x { Two.Ghost => true, _ => true }
    proof by auto;"""
    yield "variant_binder", False, """type Two is First | Last;
theorem shadow<Two>(x: Two)
    ensures match x { Two.First => x == Two.First, Two.Last => x == Two.Last }
    proof by auto;"""

    # At x = 0 and value = 9 the local binder is zero in both examples.
    # Alpha-renaming a binder must not change the outcome.
    for name in ("value", "inner"):
        yield f"payload_{name}", False, f"""mount core.math.checked.{{CheckedResult, checked_sub}};
theorem payload(x: Int64, value: Int64)
    requires value == 9
    ensures match checked_sub(x, x) {{
        CheckedResult.Ok({name}) => {name} == 9,
        _ => true,
    }}
    proof by auto;"""
        yield f"reflected_{name}", False, f"""fn accepts(x: Int64, value: Int64) -> Bool {{
    match x {{ {name} => {name} == 9 }}
}}
theorem impossible()
    ensures accepts(0, 9)
    proof by auto;"""
    yield "shadow", False, """theorem alias(x: Int64, value: Int64)
    requires value == 9
    ensures match x { value => value == 9 }
    proof by auto;"""
    yield "guarded", False, """theorem guard(x: Int64)
    ensures match x { 1 if false => true, _ => false }
    proof by auto;"""
    yield "range", False, """theorem bad_range(x: Int64)
    ensures match x { 0..=2 => false, _ => true }
    proof by auto;"""


def accepted_output(command, expected, result):
    output = result.stdout
    if command == "check":
        if expected:
            return result.returncode == 0
        return result.returncode == 101 and "E0319" in output
    # Require an actual verdict. Syntax failures, timeouts, missing obligations
    # and process crashes are not evidence that verification rejected a claim.
    verdict = re.search(
        r"Summary: (\d+) proved, (\d+) tactic-checked, 0 assumed, 0 admitted, "
        r"(\d+) failed, 0 timeout, 0 skipped, \d+ without obligations", output
    )
    if not verdict:
        return False
    proved, tactics, failed = map(int, verdict.groups())
    if expected:
        return result.returncode == 0 and proved + tactics == 1 and failed == 0
    return result.returncode == 105 and proved + tactics == 0 and failed == 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verum", required=True, type=Path)
    binary = parser.parse_args().verum.resolve(strict=True)
    failures = 0
    for label, expected, source in cases():
        with tempfile.TemporaryDirectory(prefix="verum-match-") as root:
            (Path(root) / "claim.vr").write_text(source + "\n", encoding="utf-8")
            for command in ("check", "verify"):
                result = subprocess.run(
                    [binary, command, "claim.vr"], cwd=root, timeout=60, text=True,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                )
                passed = accepted_output(command, expected, result)
                print(f"{label} {command}: {'OK' if passed else 'FAILED'} ({result.returncode})")
                if not passed:
                    failures += 1
                    print(source, result.stdout, sep="\n")
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
