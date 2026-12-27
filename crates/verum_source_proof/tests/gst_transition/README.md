# T6162 · labelled replay and stale assignments

This is partial coverage of `cap:V6:trace` from GST revision
`92ffdd6b4b53730ea2415127cbfe8442fca6f5b088e5c71399b49fb42dfc8ea0`.
The specification is in `docs/VERUM.ru.md` and the first integration example
in `docs/reconstruction/PLAN.ru.md` (lines 116 and 157–168). GST's
`tests/Strata.lean` uses `Replay.Issued` for evaluation steps and available
budget. The assignment index here belongs to a job and survives a change
of principal.

Run the self-contained integration gate with a private Cargo target.

```sh
cargo test --locked -j1 -p verum_source_proof --test gst_transition -- --test-threads=1
```

## General laws

The two `verum-source-pi-id/1` terms in `transition.vr` eliminate paths by
their initial and extension cases. The state space, labels and transitions
are parameters. Each term explicitly quantifies the laws it uses.

* `stale_issue` starts with a strict increase. Each subsequent labelled edge
  weakly increases the index. Mixed transitivity and irreflexivity rule out
  equality of the current and old indices, including after zero further
  steps. A store must still enforce the equality check on writes.
* `replay_labels` derives equality of the final model reading and the
  accumulated observation. It requires agreement at reset, a left inverse
  on emitted labels and commutation for each individual transition. A
  transition and the observer consume the same label in each induction step.
  Existence of such a synchronized trace for a deployed program is open.

The gate checks both conclusion types, reconstructs their closed Pi types
and replays the emitted judgments. Eight mutations change the hypotheses,
omit a step or erase the codec argument. Each must fail elaboration.

## Executable finite controls

`commit.vr` uses `verum-source-finite/1`. The four obligations cover 80
inputs in total. They are separate Boolean models with no preconditions.

| Declaration | Cases | Distinction |
|---|---:|---|
| `reassigned` | 32 | Two consecutive issues, including the same principal twice. Omitting the index check admits the old answer at `00000`. |
| `changed_context` | 32 | Hold the request fixed and change the principal, revision, import pin, observation or permission one at a time. |
| `redelivery` | 8 | A single durable slot and fixed command key. An identical retry may read the result only with permission. A different payload conflicts. |
| `ordered` | 8 | Two labels, reset and toggle. Consistent wire renaming preserves readings. Swapping inputs or changing the decoder alone fails at `001`. |

Each of 14 mutations must produce a native rejection and a separately
accepted counterexample at the expected inputs. The gate does not consume
a precomputed success flag.

## Correspondence still needed

GST's `apps/api/src/study.ts` (235–287) checks actor, task, version, atlas,
digest and repeated payloads. Noesis `crates/noesis-core/src/engine.rs`
checks permissions and imports on receipt lookup. Its store test
`correspondence_exports_its_exact_source_context_without_borrowing_current_heads`
distinguishes a changed import from a historical snapshot. These checks
alone do not supply the model's monotonically issued job identifier.

Further work needs an explicit mapping of real inputs, actions and replies
to ordered labels, evidence for each transition and reset, and the full
dependency and observation identity including the latest event. Persistence,
failure between stores, scheduling progress, and an end-to-end proof of
one current result per revision remain open. No equivalence to a Lean
declaration or complete common-witness classification is asserted.
