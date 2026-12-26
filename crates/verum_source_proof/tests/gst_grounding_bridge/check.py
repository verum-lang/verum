"""Replay Verum grounding judgments against the pinned GST Lean definitions."""
import argparse
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from gst_bridge.check import check_negative, export, lean, once, output

MODEL = "4dd4c94c14583151b4a90f2c499d790e86e8bc2c578c5bb7932f1eae7e7ee01b"
EXPORTS = (
    ("stages", "common_stage", "Bound"),
    ("stages", "least_closure", "Least"),
    ("grounding", "obstruction", "Obstruction"),
    ("grounding", "no_roots", "NoRoots"),
    ("grounding", "no_bootstrap", "Block"),
    ("grounding", "certificate", "Rank"),
)
GOALS = {
    "common_stage": (31, 32),
    "least": (48, 48),
    "no_bootstrap": (87, 88),
    "certificate": (67, 69),
    "obstruction": (116, 117),
    "no_roots": (130, 130),
}


def declarations(root):
    """Extract definitions and theorem signatures, excluding all proof bodies."""
    data = (root / "tests/Grounding.lean").read_bytes()
    if sha256(data).hexdigest() != MODEL:
        raise ValueError("unreviewed GST grounding model")
    lines = data.decode().splitlines(keepends=True)

    def take(a, b):
        return "".join(lines[a - 1:b])

    # Keep the definitions universe-polymorphic. The bridge closes the
    # section and specializes the six theorem signatures to V : Type 0.
    definitions = (take(6, 14) + "section\n" + take(15, 21) + take(44, 46)
                   + take(64, 65) + take(84, 85))
    bridge = (HERE / "Bridge.lean.in").read_text(encoding="utf-8")
    for name, span in GOALS.items():
        header = take(*span).strip()
        if not header.startswith(f"theorem {name} ") or not header.endswith(":= by"):
            raise ValueError(f"bad GST header for {name}")
        bridge = once(bridge, "{{" + name + "}}", header)
    return definitions + "\n" + bridge


def build(root, binaries):
    if output(b"", "lean", "--short-version").strip() != b"4.35.0":
        raise ValueError("use Lean 4.35.0")
    model = declarations(root)
    source = "import Init\nset_option autoImplicit false\nset_option warningAsError true\n"
    versions = set()
    for spec in EXPORTS:
        term, identity = export(binaries, *spec, source_dir=HERE.parent / "gst_grounding")
        source += term
        versions.add(identity)
    if len(versions) != 1:
        raise ValueError(f"inconsistent Verum tools across declarations: {versions}")
    print("Elaborator and checker", versions.pop())
    return source + model


def check_positive(source):
    status, messages = lean(source)
    required = {f"'{ns}.VerumCertificate.checked' does not depend on any axioms"
                for _, _, ns in EXPORTS}
    required.update(f"'GSTGrounding.{name}' depends on axioms: [propext]" for name in GOALS)
    if (status or any(m["severity"] != "information" for m in messages)
            or sorted(m["data"] for m in messages) != sorted(required)):
        raise ValueError(f"Lean proof or axiom audit failed ({status}): {messages}")
    for line in sorted(required):
        print(line)


def check_applications(source):
    """Removing the exported functions must fail at all six applications."""
    bad = source
    expected = set()
    for _, _, ns in EXPORTS:
        old = f"{ns}.VerumCertificate.checked"
        new = f"{ns}.VerumCertificate.missing"
        bad = once(bad, old, new)
        line = bad[:bad.index(new)].count("\n") + 1
        expected.add((line, f"Unknown identifier `{new}`"))
    status, messages = lean(bad)
    errors = {(m["pos"]["line"], m["data"]) for m in messages if m["severity"] == "error"}
    if status != 1 or not expected.issubset(errors):
        raise ValueError(f"missing application rejections ({status}): {expected - errors}")
    print(f"Rejected missing Verum terms at all {len(expected)} applications")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gst", type=Path)
    parser.add_argument("bin_dir", type=Path)
    args = parser.parse_args()
    source = build(args.gst.resolve(), args.bin_dir.resolve())
    print("Lean input SHA-256", sha256(source.encode()).hexdigest())
    check_positive(source)
    check_applications(source)
    check_negative(source, "∀ ps, S.rule v ps → ∃ x ∈ ps, C x",
                   "∃ ps, S.rule v ps ∧ ∃ x ∈ ps, C x",
                   "(hc x b.down).2 ps r", "Function expected")
    check_negative(source, "rule v ps → ps ≠ []", "rule v ps → True",
                   "S.inhabited r.down rfl", "Function expected")
    check_negative(source, "P x ∧ rank x < rank v", "P x ∧ rank x ≤ rank v",
                   "all z ⟨children z m⟩", "rank z ≤ rank y")
    check_negative(source, "S.rule v ps ∧ ∀ x ∈ ps, stage n x",
                   "S.rule v ps ∧ ∃ x ∈ ps, stage n x",
                   "(ih y).mp (a y m)", "Function expected")
    check_negative(source, "(dec : ∀ x, Decidable (grounded S x)) (v : V)",
                   "(dec : ∀ x, Decidable (S.root x)) (v : V)",
                   "(test S dec) v", "Decidable (grounded S x)")


if __name__ == "__main__":
    main()
