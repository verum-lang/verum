# GST V0 replay qualification

Run from the Verum checkout with Python 3.11 or newer. The offline tests
exercise the validators with wire doubles. Live corpus checks need the GST Git
object database and the reviewed macOS arm64 binaries. Set `GST` to the
GST checkout and `BIN` to the directory containing the pinned executables.
The [Linux pair check](#checking-the-linux-x86_64-gnu-pair) runs separately.

```sh
python3 -B scripts/ci/tests/test_check_gst_replay.py
python3 -B scripts/gst/check_replay.py "$GST" "$BIN/verum-source-replay"
```

Both live scripts select the same 150 cases by default. To repeat an
earlier set, pass `--gst-revision` with the full revision to both
`check_replay.py` and `check_noesis.py`. Use the same toolchain for both reports.

| Cases | GST revision | Last added proof and its mutation |
| ---: | --- | --- |
| 150 | `f149e5eedb4a606500a895b24fdf99e83b021effbc163e0962b5133447c02481` | Same locked set, separate module and projection checks below |
| 150 | `92ffdd6b4b53730ea2415127cbfe8442fca6f5b088e5c71399b49fb42dfc8ea0` | `time_read_alternation` |
| 72 | `6f89c0518452e578f833fa2775d688179419d1e0d89c67c862283da17b3863d0` | `transport_reaches` |
| 70 | `c55806a38a073e6891494a1657d79ddbe65b0baf681ed721a4ea6f4defcf69bc` | `missing_predicate` |
| 68 | `7b1d5d703d13322bfe841c62e3631bea93633962c463b0802e957314442b6ffb` | `dialogue_transport` |

The revision selects the inputs, the pair policy and the list of mutations.
The scripts ignore working tree edits and Git replacement objects. The Verum job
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
executables together. No source revision has been established for the
original pair. A mismatched executable produces `incompatible_toolchain`
on stderr, a nonzero exit and no successful qualification.

## Checking a candidate before changing the pin

Set `CANDIDATE` to a directory containing both reviewed candidate binaries.
Select the corresponding label explicitly. T6156 identifies the closed-goal
implementation at `d374d1a16` on the same host. Its executable hashes
are specific to that build. Its native checker identity matches T6302,
while its elaborator identity and the two file digests differ.
T6157 identifies the bounded module producer at `c44e03429` on the same host.
It shares T6156's native executable and needs its own source identity.
T6611 adds module review and replay to the source executable. The native
executable is unchanged. Each entry identifies an exact macOS arm64 build.
The installed GST policy remains the default. Each binary must match
the selected digest. T6295, T6297 and T6302 share a native binary and
require different source executables.

```sh
python3 -B scripts/gst/check_replay.py "$GST" "$CANDIDATE/verum-source-replay" --candidate T6302
```

| Candidate | Artifact | SHA-256 |
| --- | --- | --- |
| T6278 | verum-source-replay | `c2add3e4cbc0b2b3843a622719a9cd350ee425368177fe5033e8ea41074ecb79` |
| T6278 | verum-proof | `42f114e5007a74ebe5c3396841e1dce97f004db2fffa49097ecca2d3f626f8fe` |
| T6295 | verum-source-replay | `73ec05a08d175c4f68fab64b64957fe8c0ca10239bfc3afe337765c6b66386a8` |
| T6295 | verum-proof | `faa4aa7f202a7ba65bf00f0abdddd95ba1830ea695125318871ed7116f47937b` |
| T6297 | verum-source-replay | `004eb439129fddd8f87369dc25baee559d5d0ec325f72745701195a746d0fc49` |
| T6297 | verum-proof | `faa4aa7f202a7ba65bf00f0abdddd95ba1830ea695125318871ed7116f47937b` |
| T6302 | verum-source-replay | `129342bcf47cba2553f7894632889b13ea233b48e06bdab92e230e52f74c1340` |
| T6302 | verum-proof | `faa4aa7f202a7ba65bf00f0abdddd95ba1830ea695125318871ed7116f47937b` |
| T6156 | verum-source-replay | `2b9a00991c67ef27bd31944fae3299dc2823326f1e6e99b9dbbb66e63b038b42` |
| T6156 | verum-proof | `0c1c28414c9242119abd835d6b457adf521a791b8ab1976b845785f62b38738d` |
| T6157 | verum-source-replay | `92eb94c5166fce55bddbc33e9c06a46097f083bf145c6853ba8e24ae41d0c0bd` |
| T6157 | verum-proof | `0c1c28414c9242119abd835d6b457adf521a791b8ab1976b845785f62b38738d` |
| T6611 | verum-source-replay | `ae3fd4983e3a7b2488367bd431276a39a91579da400b22bd38f2d303e12d3b78` |
| T6611 | verum-proof | `0c1c28414c9242119abd835d6b457adf521a791b8ab1976b845785f62b38738d` |

T6278 uses Verum `525be1b24ae0ee01680b28545d41c13ed08ef249`.
T6295 was built from `14c895bcdcb8e5022434ec0ec063fff7979e676c` with
the three scoped proof source files in the manifest whose SHA-256 is
`4976c0b2676d76e6593eb6bd7ae2709fddb628189e708b7c944c82e9986b7d5d`.
The three source blobs match commit
`1c2555ed610be533c57f981fad60321ef9cb1929`. To reproduce this source
comparison on macOS, run the following from the Verum root.

```sh
for file in scoped.rs scoped/structured.rs scoped/tactics.rs; do
  source_file="crates/verum_source_proof/src/$file"
  git --no-replace-objects cat-file blob "1c2555ed610be533c57f981fad60321ef9cb1929:$source_file" |
    shasum -a 256 | sed "s|  -$|  $source_file|"
done | shasum -a 256
```

This comparison covers those three files only. It does not establish a
byte-reproducible rebuild of the two executable artifacts.
Their shared native checker is
`53c3974f777420cffe589713fac26db4bf989c2329253b9a49088117f33d3869`.
The validator checks the pinned elaborator and checker before replacing
only their reviewed identity fields with the candidate values. Every other
field must remain equal, including terms and auxiliary evidence.

T6297 has source elaborator identity
`6b992c43bd9b81d6138c047823337101405317edc7db9b9bdf9e181685e0611c`.
The direct and supervised decoders both check the displayed context against
the Pi and lambda domains, the remaining conclusion, the increasing binder
IDs and the logical certificate's profile and declaration tags. A finite
report displays its entire statement with an empty telescope and no universe
bindings. Run `cargo test --locked -p verum_source_proof --test report_goal`
to exercise these checks. They detect inconsistent fields. A party able to
replace the entire judgment, tags and context coherently can still present
a different goal. Bind the expected goal and source independently before
trusting a retained record.

Candidate success prints `verum-gst-qualification/2` with both policies
and `matches_gst_pin: false`. For each direct request the validator sends
the same bytes to `--supervised`, including `--check-requires` for finite
contracts. It checks the `verum-source-supervised/1` envelope against the
exact request hash, mode, identities, installed and requested limits,
outcome, diagnostic and full direct report. An unknown profile must be
refused before launch, with no child output or installed limits.

## Rechecking a retained source report

T6302 has source elaborator identity
`451c30c26491addda392eea5c197fc69a2521a83129c6922de6cd979d8eaa2c7`.
Of the 152 identity inputs from Verum
`8ac2ab0de4dda6cb70251e712182fa72324e8a1c`, only
`crates/verum_source_proof/src/profile.rs` changes, to SHA-256
`170b48dbd81231679dfd8ca8cc6025018e67a30233dfccdff82257790e541402`.
Check the executable digests separately from these source identities.

Call `SourceReport::recheck_retained(executable, request_bytes, retained, check_requires)`
with an independently trusted worker path, the original request bytes,
the stored direct report bytes and the original evidence mode. Keep the
expected source, declaration, profile and mode outside the stored report.
The method replays the request in a bounded worker, which selects the
declaration with the production parser, elaborates it and checks its native
judgments. The comparison covers the complete typed result, including
source ranges, binder names, certificates, dependencies and optional evidence.
JSON whitespace and object key order may differ.

On success inspect the **fresh** outcome. A correctly reproduced refusal
also returns `Ok`. Treat an error as a failure to establish correspondence.
Keep the original report and its pin intact across upgrades. Reissue
reports under the reviewed new pair. This call cannot authenticate an
earlier process, an enclosing supervisor receipt or an independent
mathematical interpretation of the source.

```sh
cargo test --locked -p verum_source_proof --test retained_report
```

## Reading the result

The pinned check prints one `verum-gst-qualification/1` JSON object. A refused
control is expected. Any disagreement, timeout, signal or incomplete reply
fails the command without emitting a successful qualification.

* All 150 direct source reports must match the reviewed JSON fixtures,
  including byte spans, context and expected elaborator. Seventy-four Pi/Id
  proofs pass and 74 mutations fail with `ill_typed_source`. These include
  `exact_profile`, `matrix_obstruction`, `point_diagonal` and
  `dialogue_transport`, `missing_predicate` and `transport_reaches`.
  In `tests/Axes.vr`, the last proof applies universal transport to a
  relation closed under a single step. Swapping `x` and `y` in
  `extend(x, y, h, e)` must fail during elaboration. The witness covers
  one implication. The equivalence with walks remains a separate goal.
  A mutation is applied once inside the declared UTF-8 byte span. The
  source and span digests must match before the edit. A duplicate in
  another declaration stays intact. An ambiguous edit within this
  declaration, an absent target or a no-op fails qualification.
  The two finite requests use
  `--check-requires`. The first verifies and the second fails with
  `type_mismatch`.
* Each verified conclusion and telescope must reconstruct the exact closed
  statement. The ordinary `verum-proof` command then replays 75 primary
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
reports contain `worker: null` in their embedded native results. A source
supervisor receipt does not cover the separate native subprocess.

## Local Noesis exchange

Set `NOESIS` to a trusted local CLI. Use a private copy with a verified
digest if a concurrent build can replace the executable. The exchange
invokes it once per draft and rejects a changed final digest. The
following commands use a fresh embedded store and a temporary five-field
toolchain policy. They leave the GST policy intact and work offline.

```sh
python3 -B scripts/gst/check_noesis.py "$GST" "$BIN/verum-source-replay" "$NOESIS"
python3 -B scripts/gst/check_noesis.py "$GST" "$CANDIDATE/verum-source-replay" "$NOESIS" --candidate T6302
```

The exchange checks a mismatched policy before interpreting any success
as compatible. It binds each `noesis/1` draft to the corpus, object,
candidate revision and hash of the exact submitted source request. Both
the elaboration and formal verdict must match the fixture. An admissible
draft can contain a rejected proof. The finite precondition witness and
counterexample each require a separate supervised native receipt.
Noesis can reorder JSON fields and omit null worker fields. The validator
checks every decoded value and verifies auxiliary hashes in the original
producer's field order. The output identifies the Noesis executable by hash.
Compare each case's `subject.blob`, `status` and `roles` with
`request_sha256`, `status` and the keys of `supervised_native` in the
qualification for the same pair. The local reference Noesis CLI had SHA-256
`06c1c6e68960903532c94998a1bb09b2319fa30c0bbf9d62743d72b837c75d1d`.
On the earlier corpus all 68 draft bindings matched for the installed
pair and for T6295 and T6297 under their separate temporary policies.
On revision `c55806a38a07` all 70 matched for T6302, including 37 separate
native judgments. On `6f89c0518452` all 72 matched for T6302, including 38
native judgments. The 70 shared cases retained their full Verum reports.
The installed pair also reproduced both `transport_reaches` outcomes and
the same accepted judgment in a separate check of the two new cases.
The original policy refused each candidate.

At `92ffdd6b4b53`, the reviewed T6302 pair matched all 150 inputs
in the direct and supervised runs. The pinned pair matched the direct
source reports. The Noesis draft check with T6302 agreed on all request
digests, result statuses and 77 native roles, including the finite
counterexample. A mismatched policy failed before dispatch. Neither the
toolchain pin in GST nor the consumer changed in this check.
The T6156 pair matched the same 150 direct and supervised source cases
and 77 native roles with the same Noesis executable. Its separate
[`replay_closed` API](../../crates/verum_source_proof/README.md) checked all
74 positive Pi/Id declarations against goals projected from the reviewed
fixtures after the identity update. Substituting a zero context digest in
each case refused the goal before the second process. This additional
control exercises the Rust API. The Noesis draft operation still uses
the direct source protocol.

These checks cover individual declarations. They do not establish a
correspondence between an observer and a deployed scheduler.

Noesis uses direct source replay and the installed native supervisor.
The consumer must opt into retained-report rechecking separately.
Its embedded process adapter at `4e9f7c3f` has a 64 KiB response ceiling.
The candidate source supervisor requests 4 MiB. This exchange tests
only the reviewed drafts, not adoption of the new envelope, durable
storage or arbitrary larger replies. Require separate review of the
consumer decoder, release artifacts and fixture identity changes before
updating the GST pin. The producer still owns AST extraction. General package import
resolution, external axiom accounting, authenticated provenance and
adoption of the new envelopes by Noesis require separate review.

## External examples and module closure

The T6157 pair reproduced all 150 pinned inputs at `92ffdd6b4b53` directly
and under supervision, with the same source bindings and statuses. The Noesis
draft agreed on all inputs and 77 native roles. This checks the existing
single-file protocol. For multi-file replay use the separate
[host contract](../../crates/verum_source_proof/README.md#closed-proofs-across-modules).

The following files were supplied separately from the pinned Git tree.
They do not contribute to the 150. The external gate requires their exact
working-tree bytes.

| File under the supplied GST root | Declaration | SHA-256 |
| --- | --- | --- |
| `examples/assignment/Fence.vr` | `excludes_prior` | `3e0586181c1044421312792b58c9d7bde9c76e1ff27d3c638ddb3faf5d93edae` |
| `examples/judgment/Judgment.vr` | `judgment_conflict` | `9c192c4490ea40cd2459b713b6adabd4960ca5cd6559dc734a2ec3dfe59ec507` |

Use an absolute GST path, the approved pair directory and a private
`CARGO_TARGET_DIR`. Run from the Verum checkout matching the producer.

```sh
python3 -B scripts/gst/check_external.py "$GST" "$CANDIDATE/verum-source-replay" --candidate T6157
VERUM_GST_ROOT="$GST" VERUM_NATIVE_WORKER="$CANDIDATE/verum-proof" \
  cargo test --locked -p verum_source_proof --test module_gst -- --ignored --test-threads=1
```

The Python check constructs all three closed types independently, exercises
six source mutations and swaps both input claims in the native checker.
Its `composed_reference_type` is a reference for the Rust check. The Rust
test builds a three-module graph with both original files unchanged.
It specializes the rule interpretation to equality with the current epoch.
If every active root is current and the goal has an earlier epoch, a
derivation of that goal contradicts preservation by every rule. This is
the conditional theorem `stale_derivation`. Its full statement digest is
`efa696630f01bcf06e699f466b6a2b59c155dacb31890aeb9490f5e973bf6a7c`.
Reversing the epoch order fails fresh elaboration. Reordering independent
mounts and files succeeds on one approval. Even a newline added to the
dependency needs new review. No scheduling or deployment guarantee follows.

## Qualifying the two-executable module supervisor

Use a read-only GST Git database containing `f149e5ee`. The 189 inputs of
the Verum job, its lock, toolchain and both finite answers match `92ffdd6b`.
The module and projection examples are additional obligations outside
those 150 cases. Point `BIN` at a reviewed T6611 pair.

```sh
REV=f149e5eedb4a606500a895b24fdf99e83b021effbc163e0962b5133447c02481
python3 -B scripts/gst/check_replay.py "$GST" "$BIN/verum-source-replay" --candidate T6611 --gst-revision "$REV"
python3 -B scripts/gst/check_modules.py "$GST" "$BIN/verum-source-replay"
python3 -B scripts/gst/check_projection.py "$GST" "$BIN/verum-source-replay" --candidate T6611
```

The reviewed GST graph has three independent reference signatures for
`excludes_prior`, `judgment_conflict` and `stale_derivation`. The test
reads the old goal (SHA-256 `2fd0f3c8d01a5ce631900875e971ea4a08d7fddf70347319ba5ece938b9e41a3`)
from the pinned revision. It explicitly changes only the producer identity
to `92ff0990f146e2c7cd060cb14566950e9cb7b82013daade75ca574d69d7a43e2`.
The native checker identity remains
`53c3974f777420cffe589713fac26db4bf989c2329253b9a49088117f33d3869`.
This migration rule applies only to the reviewed fixture. In a deployment,
approve each new producer and graph independently.

The gate compares the entire goal, raw source, declaration ranges, ordered
dependencies, terms and complete closed types. It repeats every native
check on both valid orders. The previous approval, a missing module, a cycle,
a changed file and reversed epochs must fail before native admission.
Pass `--lean-checker "$VERUM_LEAN_REPLAY"` to `check_modules.py` to require
the [external checker](../../verification/external/lean/VerumExternalReplay/ReplayChecker.lean).
This must be a trusted executable accepting a path to a JSON certificate
batch. Only the three diagonal term/type pairs may succeed. Each of the other
six must return `TypeMismatch`. This checks the exported terms against the
reference signatures under the supported translation. General soundness
of that translation remains a separate obligation.

For a Noesis consumer, migrate the old standalone example invocation to
`verum-source-replay --modules-replay approved.json` with the same request
bytes on stdin and the pinned `verum-proof` beside it. See the
[CLI and size limits](../../crates/verum_source_proof/README.md#running-the-module-supervisor).
Record the two binary digests, approved goal and exact input digest. A
review proposal has no admission authority. Require a fresh complete
replay before accepting a saved record. Preserve the outer goal outcome
and inner input failure separately. An incomplete transport or a caller
deadline cannot establish a refutation. A batch can use one source process
and up to 32 sequential native processes, each with its own deadline.

## Checking the Linux x86_64 GNU pair

The fixed GST policy uses the direct source protocol. Its preparation and
acceptance run separately. The [supervised and module check](#checking-a-newer-supervised-pair)
covers newer workers. Keep the compiler and standard library on their own
release path.

Run the following offline checks from the Verum checkout containing the
scripts. They use synthetic data and process doubles. They neither build
nor execute the workers.

```sh
python3 -B scripts/ci/tests/test_prepare_linux_pair.py
python3 -B scripts/ci/tests/test_gst_linux_pair.py
python3 -B scripts/ci/tests/test_gst_linux_evidence.py
python3 -B scripts/ci/tests/test_gst_linux_attestation.py
python3 -B scripts/ci/tests/test_check_gst_replay.py
```

### Preparing the direct pair

Run [Prepare GST Linux proof workers](../../.github/workflows/gst-linux-pair.yml)
manually with `workflow_dispatch` on `ubuntu-24.04`. The workflow checks out
the selected Verum revision containing both scripts under `tools/` and the
fixed worker revision under `workers/`. Preparation requires no GST checkout
or GST credentials. The debug workers in `audit-gates.yml` and the CLI in
`build-verum.yml` have separate build inputs.

The artifact `gst-linux-pair-x86_64` retains `gst-linux-pair-x86_64.tar` for
seven days. The tar preserves the executable modes. Its root contains
`bin/verum-source-replay`, `bin/verum-proof`, `gst-verum-toolchain.json`
and `preparation.json`. The job prints the SHA-256 digests of the tar,
manifest and preparation record. The archive digest covers transport.
The Linux gate requires independently approved digests of both JSON
files and the worker source revision. The Noesis client consumes the
approved manifest digest.
After review, extract the tar into a fresh directory and set `CANDIDATE`
to its absolute path. Skip the local build instructions when using this
artifact.

| Input | Required value |
| --- | --- |
| Worker source revision | `0333c7d8bf7847030f13027bf9653339e95ec214` |
| `Cargo.lock` SHA-256 | `9e969675b39849937f7208ef806189b8a47704c019763ed065c0a59f95c1536e` |
| Host | Ubuntu 24.04 x86_64, glibc 2.39 |
| Installed rustup toolchain | `nightly-2026-08-20`, rustc `f7d782a3b`, Cargo `514c56dd7` |
| Checker | `f9e53c77fa9bc89d610120c938ac9bd58f68b54e0fe00f7bdb98130157d63a86` |
| Elaborator | `e35d1a02ee6605a21315e90f787baa87bc4bd6d198978de9eb29dcb43d6ffe3d` |

The source revision reproduces the reviewed checker inputs and elaborator
digest. Several revisions can share those inputs. They do not identify the
original build flags or establish compatibility of a new binary on Linux.

For a local run, provide Git, Python 3.11+, GNU `readelf`, a host C toolchain
and the installed Rust toolchain. From the checkout containing the scripts,
set `LEGACY_CHECKOUT` to the absolute path of a second clean Verum checkout
at the worker revision. Keep the full workspace, including its manifests.
Untracked and ignored files also fail the cleanliness check. Set `CANDIDATE`
to a **new** absolute directory outside the checkout with an existing writable
parent. That parent also hosts the temporary private Cargo target and must
allow execution.

Prepare a private Cargo cache outside both checkouts. It must include the
registry index and packages for the pinned lockfile and Linux host. On a
runner allowed to fetch dependencies, the cache preparation step can use

```sh
(cd "$LEGACY_CHECKOUT" && cargo +nightly-2026-08-20 fetch --locked --target x86_64-unknown-linux-gnu)
```

This may fetch dependencies for other workspace members. Keep the same
`CARGO_HOME` for the build. With a prefilled cache, skip the fetch. The
workflow installs the pinned toolchain and fills the cache before invoking
the script. The script disables Cargo network access and automatic toolchain
installation. It runs two sequential `--frozen --release -j 1` builds.
Missing cached dependencies stop preparation. For a completely disconnected
build, isolate the runner's network after staging all inputs.

```sh
python3 -B scripts/gst/prepare_linux_pair.py "$LEGACY_CHECKOUT" --output "$CANDIDATE"
```

Inspect the resulting files before requesting approval.

| Output under `CANDIDATE` | Scope |
| --- | --- |
| `bin/verum-source-replay`, `bin/verum-proof` | Two regular executable files, at most 32 MiB each |
| `gst-verum-toolchain.json` | Candidate Linux manifest, at most 64 KiB |
| `preparation.json` | `verum-linux-pair-preparation/1` with source, tool versions, commands, ABI, digests, `qualification=pending` and `workers_executed=false` |

### Independent approval

The generated manifest contains exactly five fields. Verify that `schema`
is `gst-verum-toolchain/1`, `profile` is `verum-native/1`, `checker` matches
the reviewed native checker identity, and `source_sha256` and `native_sha256`
match the two executable digests. Each digest uses lowercase hexadecimal.
An independent reviewer must confirm the sources, toolchain, ABI, worker
digests and exact manifest bytes, including the final newline.

On the receiving host obtain `PIN_SHA256`, `PREPARATION_SHA256`,
`SOURCE_REVISION` and `ELABORATOR` from that review. Check the source
revision, toolchain, commands and ABI in the preparation record against
the build inputs. The manifest alone only identifies the two executables
and the checker profile. Never derive the approved values from the incoming
JSON files. Keep the GST installation and its canonical manifest unchanged.

The direct gate also accepts a reviewed cross-build record with schema
`verum-linux-cross-preparation/1` and status `cross_pending`. Static
ELF inspection on the build host leaves execution on Ubuntu outstanding.
The same Linux checks and consumer replay apply to both build routes.

### Checking the fixed GST worker policy

Run the gate on a clean Ubuntu 24.04 x86_64 host with an executable temporary
filesystem and the approved candidate. Set `GST` to a separate GST checkout
with `canon/verum-toolchain.json` on disk and the reviewed revision below
available as Git objects. A shallow checkout of a later revision may lack
these objects. Make the required history available before offline replay.

```sh
set -eu
BIN="$CANDIDATE/bin"
PIN="$CANDIDATE/gst-verum-toolchain.json"
git -C "$GST" --no-replace-objects cat-file -e 'f149e5eedb4a606500a895b24fdf99e83b021effbc163e0962b5133447c02481^{commit}'
python3 -B scripts/gst/check_linux_pair.py "$BIN" --pin "$PIN" \
  --pin-sha256 "${PIN_SHA256:?independently approved digest required}" \
  --preparation "$CANDIDATE/preparation.json" \
  --preparation-sha256 "${PREPARATION_SHA256:?approved preparation digest required}" \
  --source-revision "${SOURCE_REVISION:?approved worker revision required}" \
  --elaborator "${ELABORATOR:?approved source identity required}" \
  --require-gst-policy "$GST" > linux-gst-direct.json
```

The gate checks both approved JSON digests before parsing and again
before retaining the pair. Both executables must pass SHA-256, ELF, loader,
dependency and versioned-import checks before either runs. Missing ABI
evidence or a glibc requirement above 2.39 stops the check.

Require exit zero, schema `verum-linux-pair-smoke/1`, the approved
`manifest_sha256`, `preparation_sha256` and `source_revision`, the expected
`preparation_schema`, `scope=gst-direct-controls` and `gst_revision` equal to
`f149e5eedb4a606500a895b24fdf99e83b021effbc163e0962b5133447c02481`.
The command reads the policy, `Bridges.vr` and four expected reports from
those Git objects. It compares the complete `balance_excess` original and
mutation under `--worker`, and the finite `x` and `false` cases under
`--check-requires`. The native process rechecks the two positive judgments,
the requires witness and the counterexample. The direct protocol has no
module check, so this report carries `modules=null`.

For independent review, extract the two `source[].supervised_native.primary`
entries from the actual Linux output. Each entry contains the exact
`judgment` sent to the native process. Compare its `statement` to the
independently expected closed type and inspect `certificate.term`. Verify
`judgment_sha256`, `statement_sha256` and `term_sha256` over each respective
value using `check_replay.encode` in wire order. Keep the `requires` and
`counterexample` roles separate. The raw source worker output digest
`receipt_sha256` covers the entire response, including its serialization.

The reviewer can run this comparison offline on another host. Obtain
`REPORT_SHA256` from the approved Linux run through an independent channel.
Use the same pinned inputs as the runner and a checkout containing the
specified GST objects.

```sh
python3 -B scripts/gst/check_linux_evidence.py linux-gst-direct.json \
  --report-sha256 "${REPORT_SHA256:?approved report digest required}" \
  --gst "$GST" --pin "$PIN" --pin-sha256 "$PIN_SHA256" \
  --preparation "$CANDIDATE/preparation.json" \
  --preparation-sha256 "$PREPARATION_SHA256" \
  --source-revision "$SOURCE_REVISION" --elaborator "$ELABORATOR"
```

Require exit zero and `scope=offline-gst-direct-comparison`. The comparison
reconstructs the expected closed types, checks the exact pinned terms and
compares each role and consumer-visible result, including negative controls.
It cannot establish that processes ran or that the host enforced the reported
limits. Keep the Linux run and GST consumer acceptance as separate evidence.

### GST consumer acceptance

The four probes cover this pair on this host. Complete GST acceptance uses
the GST consumer and its own registered inputs. For GST revision
`ed38edc492beb38aabfd35239de90108e249be3bc43e4ccfe845078a5f9f0275`,
set `GST` to that checkout and `GST_NOESIS_BIN` to the absolute path of
its independently checked Noesis executable. Linux isolation requires
`/usr/bin/bwrap` without setuid and permission to create its namespaces.
Use absolute paths for the candidate directory and manifest.

```sh
(cd "$GST" && python3 -B tools/check_consumer.py "$GST_NOESIS_BIN" \
  --candidate-dir "$BIN" --candidate-manifest "$PIN" \
  --candidate-manifest-sha256 "$PIN_SHA256")
```

Require exit zero and `scope=noesis-source-and-native-replay`. Compare the
manifest, binary, checker, input and snapshot identities. This roster expects
156 drafts and 78 stored replays. Recheck the roster when changing the GST
revision. The client reports `sourceAlignment=not_checked`,
`independentKernel=unknown`, `fullVerumCli=not_run` and `certification=unknown`.

### Checking a newer supervised pair

For a separate review of newer workers that implement `--supervised` and
`--modules-replay`, use the selected source revision and a private absolute
`CARGO_TARGET_DIR`. The worker revision used for the direct protocol
predates these commands.

```sh
cargo build --locked --release -p verum_proof --features process --bin verum-proof
cargo build --locked --release -p verum_source_proof --bin verum-source-replay
BIN="$CARGO_TARGET_DIR/release"
```

After independent review of this separate build, use its own `PIN`,
`PIN_SHA256` and `ELABORATOR`.

```sh
python3 -B scripts/gst/check_linux_pair.py "$BIN" --pin "$PIN" \
  --pin-sha256 "$PIN_SHA256" --elaborator "$ELABORATOR" \
  --stage "$NEW_DIR" > linux-pair.json
```

Require exit zero, `verum-linux-pair-smoke/1`, the approved manifest digest
and `scope=supervised-and-modules`. This checks a closed identity proof, an
imported proof and the reported process limits, including address space.
It requires separate refusals for a changed term or statement, unsupported
Int input, missing import, unavailable worker and zero deadline. Optional
`--stage` retains the checked pair in a new directory under an existing
writable parent. Changed checker and elaborator identities need separate
GST review.
