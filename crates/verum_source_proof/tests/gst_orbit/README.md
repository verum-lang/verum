# Exact period of the GST stock

Use Lean 4.35.0 and a matching pair of `verum-source-replay` and `verum-proof`
binaries. Set `GST` to the local GST checkout and `BIN_DIR` to the directory
containing both binaries. Run from the Verum root.

```sh
python3 -B crates/verum_source_proof/tests/gst_orbit/check.py "$GST" "$BIN_DIR"
```

The check reuses the [pinned definitions and application](../gst_bridge/check.py)
and exports only [period](../gst_port/period.vr). Lean supplies `Nat.rec`,
the actual `advance` from the UHM driver and the initial stock `(2, 0, 0)`.
Lines 19 and 24 of GST's `tests/GSTPort.lean` supply the exact signatures of
`cycle` and `period`. Both follow from the exported proof without axioms.

For any natural steps `m` and `n`, the full stocks agree exactly when
`m % 4 = n % 4`. In particular, the orbit returns to the seed exactly at
multiples of four. The [Lean proof](Orbit.lean.in) reduces each step by
periodicity and checks the distinctness of the four remaining states.
The two additional theorems use `propext` through `Nat.mod_add_div`.

The controls remove the exported term, skip the induction step, advance
twice per step, shorten the claimed period to three and replace the seed
by a fixed point. Taking two ticks preserves the four-step return but
violates the recurrence. A fixed point satisfies the recurrence and
four-step return but fails the distinctness check.

This checks a concrete interpretation in Lean. General source induction,
source imports and a proof of correspondence across foundations remain open.
