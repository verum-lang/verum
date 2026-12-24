# Host CLI transport dependencies

The distributed host CLI may use baseline operating-system libraries. This is
separate from the no-libc contract of generated AOT programs. The full host
release acceptance remains execution of each exact asset on a clean, oldest
supported OS image, with its dependency closure available without extra user
installations.

## Qualifying a versioned download

The release matrix lives in `.github/verum-hosts.json`. Each versioned
build must identify itself with the version in the tag. For example,
`v1.2.3-rc.1` requires the CLI to print `verum 1.2.3-rc.1`. A rolling
`dev` build does not carry a version tag.

On each host the packaging job runs the executable from the finished
archive with an empty working directory, a fresh home and no SDK overrides.
For a versioned build it checks the extracted CLI's version again.
It checks a script that uses the standard library, then introduces an error
in the same file and requires the expected diagnostic and source position.
It matches the target and archive ID in the bake receipt against the asset
and build log, finds the complete baked archive in the executable and uses
that executable to scan all archive members for panic stubs and explicit
runtime gaps. Each search report includes `archive_blake3` over the complete
on-disk archive. Both scans must identify the archive named by the build log
and receipt. A partial decode fails the job.

The resulting `<filename>.stdlib.json` records a SHA-256 digest for each
of the package, executable and embedded archive. The collector rechecks the
archive range in the executable and the host dependency report. Both checks
reject direct imports of external Z3, cvc5, LLVM and MLIR libraries. Only after
every target passes does it emit `SHA256SUMS` and `downloads.json`.
The latter lists the filename, size in bytes, package and stdlib digests,
target triple and experimental status for each download. Its `channel` is
`stable` for a three-component version or `prerelease` for a version with
a prerelease suffix. Prereleases cannot become Latest. Publishing a new
version requires a new tag to avoid replacing an existing set of assets.

Before publication the tag must still resolve to the built commit. Its
latest push CI run on `main` must have completed successfully. Stable builds
also require a complete source scan and proof checks on the Linux x86-64
runner. Reproduce that part locally with an absolute path to the release
CLI in `VERUM_BIN` and an empty directory in `REPORTS`.

```sh
python3 -B scripts/ci/check_stdlib_sources.py --verum "$VERUM_BIN" --output "$REPORTS/sources.json"
python3 -B scripts/ci/proof_gate.py --strict --bin "$VERUM_BIN" --output "$REPORTS/proofs.json"
python3 -B scripts/ci/check_math_obligations.py --verum "$VERUM_BIN" --evidence-dir "$REPORTS/math"
```

All three commands must succeed. The historical comparison alone allows
existing failures. Strict verification checks the named goals against
fresh CLI exports and rejects missing, skipped or unverified goals. The
math checks include mutations that must fail with a counterexample.

In the strict proof report (schema 2), each file has a verifier `status`
and a separate `accepted` verdict. A `clean` summary can still omit a
required method or fall below a recorded proof count. Read `problems` for
the reasons. Release validation checks the per-file verdicts, named goals
and counts against the source inventory and manifest.

After a stable release is published, use the website's
`scripts/sync-downloads.py` with the published release metadata,
`downloads.json` and `SHA256SUMS`. Review the generated guides and run
the website checks before deploying them. The site builds offline from
the recorded release and keeps every link pinned to that tag.

These checks establish the identity and contents of each tested package.
They do not prove the contracts of every library function or qualify the
oldest supported OS. Keep those results separate when assessing a release.

## Git and TLS packaging boundary

The CLI keeps the default HTTPS and SSH capabilities of `git2`, but explicitly
requests `vendored-libgit2` and `vendored-openssl`. Cargo unifies the vendored
`openssl-sys` feature across the CLI's Git/SSH dependencies and the Linux
`reqwest`/`native-tls` dependency. This packages the transport implementation
instead of finding the builder's OpenSSL installation.

`reqwest` keeps its native TLS backend. Darwin still uses Security.framework;
Windows still uses Schannel. Linux keeps native-tls/OpenSSL and its existing
certificate-location probing. No certificate verification bypass, custom
production trust store, or TLS/SSH feature removal is introduced.

The release workflow selects static OpenSSL and vendored libgit2 and clears the
opt-in system-libssh2 probe. Environment overrides can still affect developer
builds, so source feature selection is not a substitute for inspecting the
resulting executable.

`scripts/ci/check_host_tls_dependencies.py` reads the **packaged executable**
from the actual tar/zip asset and records both asset and executable SHA-256.
It shares executable-format inspection with the AOT checker but does not use
its import allowlist. The host gate rejects direct OpenSSL/libgit2/libssh2
imports; macOS also rejects non-system dylib paths because these archives do
not ship a dylib bundle. Unknown formats and inspection failures are errors.
The report is uploaded with the archive and accompanies the release assets.

```sh
python3 scripts/ci/check_host_tls_dependencies.py --asset verum-example-aarch64-apple-darwin.tar.gz --report host-dependencies.json
python3 -m unittest discover -s scripts/ci/tests -p 'test_host_tls_dependencies.py'
```

A gate PASS has a narrow meaning: direct transport imports satisfy this rule.
It is **not** proof of clean-OS compatibility. In particular, Linux GLIBC and
GLIBCXX symbol versions, the complete transitive closure, Windows VC runtime
availability and representative service launches on clean images remain
separate, required release checks. The report lists these outstanding checks;
OS libc/framework imports are not rejected by applying an AOT policy to the
host.

## Measured boundary, 5 October 2026

The locked default-feature CLI graphs for all six release triples were
inspected. Both Darwin graphs reach OpenSSL through libgit2/libssh2, not
reqwest's native TLS backend. Both Linux graphs additionally reach the same
OpenSSL package through native-tls. Neither MSVC graph activates openssl-sys.

An isolated program using the CLI's locked reqwest/git2 versions and features
was compiled on arm64 macOS. With the original Git features its executable
imports Homebrew libssl/libcrypto and the gate rejects it. With the vendored
features the same source imports only macOS system libraries and passes the
transport gate. A localhost HTTPS request with a CA-signed serverAuth certificate
succeeds with the explicitly trusted test CA and fails with an unrelated CA;
Git reports both HTTPS and SSH capabilities enabled. SSH authentication and
remote repository operations were not exercised by this small probe. It is a
transport probe, not a rebuilt Verum release asset.

Re-inspection of all six previously audited release archives reproduces the
four macOS/Linux OpenSSL failures with matching archive/executable digests.
The two Windows assets pass this transport-only rule; their previously
observed VC runtime dependencies remain unresolved full-release acceptance.
The recorded old artifacts were not replaced by the probe results.
