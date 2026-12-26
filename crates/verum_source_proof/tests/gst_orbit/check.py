"""Check the exact period of the concrete GST stock through the Verum export."""
import argparse
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from gst_bridge.check import check_negative, declarations, export, lean, once, output


def build(gst, binaries):
    if output(b"", "lean", "--short-version").strip() != b"4.35.0":
        raise ValueError("use Lean 4.35.0")
    # Reuse the pinned definitions and the actual Nat.rec application. Stop
    # before the first further result and import only the period certificate.
    orbit, _ = declarations(gst).split("\ntheorem reading (")
    term, (elaborator, checker) = export(binaries, "period", "period", "Orbit")
    print("Elaborator", elaborator, "checker", checker)
    reference = (gst / "tests/GSTPort.lean").read_bytes()
    if sha256(reference).hexdigest() != "9613b5aa49b930bb9ad04a23b2c606eed127688416a1d70c82c076c1ba76f464":
        raise ValueError("recheck the GSTPort signature ranges")
    lines = reference.decode().splitlines()
    proof = (HERE / "Orbit.lean.in").read_text(encoding="utf-8")
    proof = once(proof, "{{cycle}}", lines[18])
    proof = once(proof, "{{period}}", lines[23])
    header = "import Std\nset_option autoImplicit false\nset_option warningAsError true\n"
    return header + term + orbit + "\n" + proof


def check_positive(source):
    status, messages = lean(source)
    required = [
        "'Orbit.VerumCertificate.checked' does not depend on any axioms",
        "'GSTPort.Signature.cycle' does not depend on any axioms",
        "'GSTPort.Signature.period' does not depend on any axioms",
        "'GSTPort.sameStock' depends on axioms: [propext]",
        "'GSTPort.returnToSeed' depends on axioms: [propext]",
    ]
    if (status or any(m["severity"] != "information" for m in messages)
            or sorted(m["data"] for m in messages) != sorted(required)):
        raise ValueError(f"Lean proof or axiom audit failed ({status}): {messages}")
    print(*required, sep="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("gst", type=Path)
    parser.add_argument("bin_dir", type=Path)
    args = parser.parse_args()
    source = build(args.gst.resolve(), args.bin_dir.resolve())
    print("Lean input SHA-256", sha256(source.encode()).hexdigest())
    check_positive(source)
    check_negative(source, "Orbit.VerumCertificate.checked Nat 0",
                   "Orbit.VerumCertificate.missing Nat 0", "have h := Orbit.", "Unknown identifier")
    check_negative(source, "Nat.rec (motive := P) zero step n",
                   "Nat.rec (motive := P) zero (fun _ ih => ih) n", "fun _ ih => ih", "Type mismatch")
    # Taking two ticks at every step still returns after four steps. The
    # application must fail at the recurrence, before testing minimality.
    check_negative(source, "Nat.repeat tick n s", "Nat.repeat (fun x => tick (tick x)) n s",
                   "(fun i => advance i seed) .refl", "Type mismatch")
    check_negative(source, "advance (d + 4) seed", "advance (d + 3) seed",
                   "show x = y by cases p; rfl) h", "Application type mismatch")
    # A fixed point satisfies the periodicity lemma but collapses all phases.
    check_negative(source, "def seed : Stock := ⟨2, 0, 0⟩", "def seed : Stock := ⟨0, 0, 0⟩",
                   "have small :", "is false")


if __name__ == "__main__":
    main()
