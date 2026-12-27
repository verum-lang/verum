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

## Closed proofs across modules

The Rust [modules API](src/modules.rs) has its own strict request format.
It leaves the single-file source commands unchanged. A minimal request is

```json
{
  "schema": "verum-source-modules/1",
  "profile": "verum-source-pi-id/1",
  "root": "example.claim",
  "modules": [
    {"name": "example.claim", "source": "mount example.base.copy_value as keep; public theorem use_value(A:Type,x:A):A proof=keep(A,x);"},
    {"name": "example.base", "source": "public theorem copy_value(A:Type,x:A):A proof=x;"}
  ]
}
```

Only the supplied UTF-8 strings participate. Each module has a dotted ASCII
identifier, zero or more private mounts of individual qualified symbols and
one public theorem, lemma or corollary with a proof. The production parser
reads each file separately. Mounts precede the declaration. Each target must
exist, be reachable from the root and actually occur in the elaborated proof.
A dependency is checked before use. Its closed term is reintroduced with
fresh binder identities and a typed local definition inside the consumer's
proof. This adds no premise to the consumer's statement. Shared dependencies
are admitted once per graph. Their terms can occur in multiple descendant
certificates because each certificate must stand alone.

1. A trusted host calls `modules::review(source_worker, request)`. Inspect
   `evidence` and compare **all** full statements, assumptions, source spans,
   names and edges with the intended application. The resulting
   `verum-module-goal/1` is a proposal. Retain an independently approved
   goal outside the submission. A certificate digest alone cannot establish
   what was intended.
2. Call `modules::replay(source_worker, native_worker, request, approved)`.
   Both immutable executable paths and their trusted build digests come from
   the host. The producer runs again with enforced process limits. The host
   compares the whole closure before sending any judgment to a separate
   native process. Each native invocation checks the exact typed judgment.
3. Require `receipt.outcome() == ReplayOutcome::Accepted`. In the serialized
   `verum-module-replay/1` result, `native[i]` checks `review.evidence[i]`,
   bound by `review.goal.nodes[i]`. The root comes last. Partial reports,
   the private producer frame, the proposal and saved unsigned receipts
   cannot authorize reuse.

The goal binds the schema, both profiles, elaborator and checker identities,
root, topological order, local aliases and qualified targets, source hashes,
half-open declaration byte ranges and digests of each closed statement and
judgment. Typed digests use compact Rust serde JSON. Equal-ready nodes sort
by module name and imports by alias. The canonical file hash sorts the exact
mount byte slices lexicographically in their original slots, preserving
every intervening byte. This admits reordering independent mounts and
request files. The request digest and raw source hashes in the evidence
still identify the original bytes. A changed proof with the same signature,
a redirected alias or changed trivia elsewhere needs new approval.

The source failure and the reviewed goal have different scopes. An invalid
submission can produce `failure.outcome = rejected` while the unbound goal
remains `inconclusive`. Examples include `missing_module`, `missing_symbol`,
`module_cycle` and `ill_typed_source`. A well-typed change reports
`module_goal_mismatch`. Exhaustion and unsupported features retain their
own outcomes. A rejected native judgment after successful binding can
reject the reviewed certificate.

Limits include 32 modules, 128 edges, 64 KiB per file, 256 KiB of total
source and 1 MiB of request JSON. Native admission applies its depth,
node and byte limits to every expanded judgment. Each supervised process
gets its own time and memory budgets. The source frame is capped at 4 MiB,
each native report at 64 KiB, subject to inherited ceilings. Bound total
wall time and serialized receipt storage separately in the application.
No filesystem resolution, re-exports, external axioms, level-polymorphic
imports, use of imported terms inside statements, or cross-module finite
contracts are admitted. Concrete universe levels are checked. The native
checker verifies terms while the producer remains trusted for mapping
source syntax to those terms.

### Running the example host

Save the request above as `modules.json`. With the worker binaries built
as above and a private Cargo target directory, run

```sh
cargo build --locked -p verum_source_proof --example module_replay
BIN="$CARGO_TARGET_DIR/debug"
"$BIN/examples/module_replay" review "$BIN/verum-source-replay" < modules.json > proposal.json
```

Inspect the independent specification and the proposal. After approval
store the object at `Ok.goal` as `approved.json` under host control.
Use the same immutable executables on the replay path.

```sh
"$BIN/examples/module_replay" replay "$BIN/verum-source-replay" "$BIN/verum-proof" approved.json < modules.json > receipt.json
```

The example exits successfully on a produced proposal in review mode or an
accepted replay in replay mode. See the [GST exchange](../../scripts/gst/README.md)
for the external composition and negative controls.
