# GST V0 replay qualification

Run from the Verum checkout with Python 3.11 or newer. The offline tests
exercise the validator with wire doubles. The second command needs the GST
Git object database and the reviewed macOS arm64 binaries. Set `GST` to the
GST checkout and `BIN` to the directory containing both executables.

```sh
python3 -B scripts/ci/tests/test_check_gst_replay.py
python3 -B scripts/gst/check_replay.py "$GST" "$BIN/verum-source-replay"
```

The command reads blobs at GST
`279c56f8a410b6dffebd0e93d9bed243ab52bd25ad6cda011e131b0407010608`.
It ignores working tree edits and Git replacement objects. The Verum job
in `canon/replay-lock.json` binds the Pi/Id sources and expected answers.
The finite fixtures come from the same revision of
`noesis/crates/noesis-core/tests/fixtures`. A revision upgrade requires
reviewing the request data in `tools/check_verum.py` and
`tools/check_consumer.py`, the expected reports and the toolchain together.
No corpus code runs in this check.

Use the installed pair from that revision's `canon/verum-toolchain.json`.
The command checks both file digests before and after replay.

| Identity | Value |
| --- | --- |
| `verum-source-replay` SHA-256 | `b9b2931572596961802ec7d17eed41b6432ff08c09f4ca5c741689a2784d06f1` |
| `verum-proof` SHA-256 | `46efa0259a3ad77ec6fb534a29595e746a0f9680f16a9b2f6ed8e1cf5730a3f7` |
| `verum-native/1` checker | `f9e53c77fa9bc89d610120c938ac9bd58f68b54e0fe00f7bdb98130157d63a86` |

The GST consumer reported `inconclusive / checker_identity_mismatch` when
mixing this source worker with its embedded `verum_proof` revision
`4e9f7c3f23d1b74fa25d945602162d1c8ee127a2`. Keep the two installed
executables together. This check only qualifies the identified artifacts.
It does not establish a reproducible source revision for them or run Noesis.

## Reading the result

Success prints one `verum-gst-qualification/1` JSON object. A refused
control is expected. Any disagreement, timeout, signal or incomplete reply
fails the command without emitting a successful qualification.

* The 22 direct source reports must match the reviewed JSON fixtures,
  including byte spans, context and elaborator. Ten Pi/Id proofs pass and
  ten mutations fail with `ill_typed_source`. The two finite requests use
  `--check-requires`. The first verifies and the second fails with
  `type_mismatch`.
* Each verified conclusion and telescope must reconstruct the exact closed
  statement. The ordinary `verum-proof` command then replays 11 primary
  judgments, one precondition witness and one counterexample. Accepting
  that counterexample leaves its source contract rejected.
* The validator compares each native receipt with the requested policy
  and the process ceilings inherited from the host. On macOS
  `address_space_bytes: null` means the worker installed no address-space
  ceiling. A zero wall budget is refused before worker launch.
* The extra controls exercise a changed statement, simultaneous replacement
  of the statement and certificate claim, unsupported source and native
  profiles, node exhaustion and wall exhaustion.

Request and report digests cover the bytes sent and received. The statement
digest covers compact JSON in the submitted field order. Direct source
reports contain `worker: null` in their embedded native results. Only the
separate native replays provide supervisor receipts. Source supervision,
independent AST extraction, transitive imports, used axioms and authenticated
provenance remain open under T6156. The report carries no authority beyond
this fixture set.
