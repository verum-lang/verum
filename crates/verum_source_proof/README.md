# Source replay and process receipts

Build the source producer and native checker from the same checkout.

```sh
cargo build --locked -p verum_source_proof --bin verum-source-replay
cargo build --locked -p verum_proof --features process --bin verum-proof
printf '%s' '{"profile":"verum-source-finite/1","source":"fn bounded(x: Bool) -> Bool requires x ensures result { x }","declaration":"bounded"}' > request.json
target/debug/verum-source-replay --check-requires < request.json > direct.json
target/debug/verum-source-replay --supervised --check-requires < request.json > supervised.json
```

A request contains exactly the strings `profile`, `source` and `declaration`.
Use `--worker` or `--supervised` for `verum-source-pi-id/1` and for ordinary
`verum-source-finite/1` contracts. The two commands above also check the
finite entry condition. The direct commands install OS limits and return
a `SourceReport`. Only the supervised commands monitor a child, including
wall time and resident memory. The executable and policy are fixed by
the supervisor. Supply the request on stdin and capture stdout through
a pipe. When redirecting stdout to a regular file, allow enough space
under the caller's file size limit for the entire receipt. A stricter
limit can interrupt the caller even while writing a short diagnostic.
A successful CLI exit indicates a completed exchange. Inspect
the JSON outcome for the proof result.

## verum-source-supervised/1

| Field | Meaning |
| --- | --- |
| `schema` | Exact version string `verum-source-supervised/1` |
| `request_sha256` | Lowercase SHA-256 of the exact request bytes, including whitespace. Null on input overflow because reading stops after one excess byte |
| `check_requires` | Whether the caller asked for the finite entry check |
| `elaborator`, `checker` | Identities of the configured source producer and embedded native checker. The same values appear inside a complete successful report |
| `worker.requested` | Fixed source admission and process budgets |
| `worker.installed` | OS ceilings reported by the child and matched to inherited ceilings. Null if the child never ran or no trustworthy installation record arrived |
| `outcome` | `accepted`, `rejected`, `unsupported`, `resource_exhausted` or `inconclusive` |
| `diagnostic` | Null on success. Otherwise inspect `stage`, `code` and `message` for the failing operation |
| `report` | Direct source report when available. Null on early input or profile failure, process failure, invalid worker protocol or receipt overflow |

In the example, compare `direct.json` to `supervised.json`'s `report` as JSON
values. Expect `outcome` = `accepted`, `report.status` = `verified` and
`report.implementation.requires_evidence.status` = `inhabited`. Changing
the body to `{ false }` produces `rejected` with `type_mismatch` and
a separately checked `report.counterexample`. An `empty` result proves
that no input satisfies the entry condition. It cannot serve as an input
witness. An `inconclusive` entry check prevents overall acceptance even
when the implication itself is verified.

The input limit is 1 MiB. The entire supervised receipt and the private
worker response each have a 4 MiB ceiling. Direct mode may omit optional
counterexample evidence to fit. Supervised mode reports `output_limit`
instead of silently dropping it. Stricter inherited limits apply.
`byte_limit` at decode means the request exceeded admission. A lower
inherited file ceiling can prevent staging a valid request in the parent
(`input_file_limit`). A malformed or truncated response yields
`worker_protocol` and an inconclusive outcome. An incomplete outer
receipt or failed process must always be treated as inconclusive.
The wall budget covers worker execution through process exit. The parent
samples resident memory. On macOS `address_space_bytes` is null.

The source supervisor validates the request binding, process ceilings,
mode, report structure, embedded checker status and closure of the displayed
goal under its telescope. The configured executable remains trusted for
parsing the exact declaration, elaboration and native admission. These
receipts carry no signature. Pin approved builds and verify the expected
profile, source, declaration, assumptions and judgment independently.
All native checks within a source report run in the child process, so their
`worker` field is null. To obtain a separate native process receipt, submit
the complete `report.judgment` to `verum-proof` on stdin, verify its checker
identity, outcome and installed limits, and repeat for every required
auxiliary judgment. The source receipt alone cannot establish independent
native replay, theorem equivalence across systems or executable behavior.

## Closed replay for GST and Noesis

Use the Rust API in `verum_source_proof::supervised` with a trusted, immutable
`verum-source-replay` executable built from the same revision as the library.
The host authenticates its binary digest independently of the submission.

1. `ClosedGoal::candidate(&request, &direct_report_bytes)` extracts a
   `verum-closed-goal/1` candidate. Review the declaration, context, closed
   statement, assumptions and dependencies against the intended goal. Store
   the approved target separately. Never take approval from submitted data.
2. `replay_closed(worker_path, &request_bytes, &approved_goal)` runs the source
   worker and checks the fresh target against the approved one. Only a match
   permits a second process to check the exact native judgment. The same
   executable supplies both workers under distinct limits.
3. Require `receipt.outcome()` to equal `ReplayOutcome::Accepted`. The
   `verum-closed-replay/1` record includes the two worker reports, applied
   limits, request digest and judgment digest on success. A saved receipt is
   unsigned. Rerun verification before reuse.

A rejected submission has no closed judgment to compare. Its refusal stays
in `source.outcome` and `receipt.source_diagnostic()`. The reviewed goal
remains `inconclusive` with `closed_goal_mismatch`. Only native replay of a
matched judgment can yield an outer `rejected`. Unsupported inputs and
resource exhaustion retain their distinct outcomes.

This version admits local logical declarations under `verum-native/1` and
single-file finite contracts including their transitive local dependencies.
Imports, module attributes and external axioms are unsupported. For finite
input existence or counterexamples use the separate `--check-requires` path.
Earlier builds lacking the closed-worker protocol require a new build and
reviewed pin. Existing CLI report formats are unchanged.
