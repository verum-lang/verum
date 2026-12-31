# Signed integer point requests

The `int_occurrences --request` example projects an independently approved
function plan onto one argument tuple. The profile is
`verum-int-difference-branch/1`. The projection version is
`verum-int-plan-signed-projection/1`. This contract covers the domain and
single-component violation selectors. It provides no symbolic result for
the whole function. The Boolean guard needs a separate profile. Treat both
of those requests as **unsupported** here.

## Three independent values

1. Approve the source bytes and the exact stdout of `int_plan NAME` before
   receiving evidence. The SHA-256 of stdout includes its single final LF.
   The function plan has schema `verum-int-plan/2`. A file inventory has
   different bytes even when it selects just one declaration.
2. Compute `source_manifest_sha256` as SHA-256 of the preimage below. The
   request represents it as 32 decimal octets in digest order. The
   occurrence report uses lowercase hex for the same bytes.
3. Compute `request_sha256` over the entire compact request emitted by
   `--request` without a trailing LF. This additionally commits to variables
   and ordered rows. Recompute those rows independently before accepting
   an untrusted request. A manifest alone does not authenticate them.

## Preimage in byte order

Write one compact UTF-8 JSON array with the seven elements below, joined
by ASCII commas and surrounded by square brackets. There is no whitespace
between tokens, BOM, trailing comma, newline, length prefix or extra hash.
Use the field order shown. Preserve UTF-8 without Unicode normalization.

| Index | JSON value |
| --- | --- |
| 0 | `"verum-int-plan-signed-projection/1"` |
| 1 | `"verum-int-difference-branch/1"` |
| 2 | `{"domain":"mathematical_int","encoded_min":"-9223372036854775808","encoded_max":"9223372036854775807","range_failure":"arithmetic_range"}` |
| 3 | The 32 octets of the approved branch checker as a JSON array. Decode the hex field `checker` from a pinned `--identity` response. The separate reader and executable digests are outside this tuple. |
| 4 | Embed the entire approved function plan object verbatim, dropping only the final LF from the approved stdout. Do not quote the object or sort its keys. |
| 5 | Array of signed decimal integers in original parameter order, one per parameter. Encode zero as `0`. All inputs must fit i64. |
| 6 | The string `"Domain"` or the object `{"Violation":{"slot":0,"component":1}}` with the actual zero-based indices in the original plan. |

The domain query binds the arguments and requires. The violation query
also adds the body equation, the selected branch condition if present,
and the negation of exactly one component. Sibling postconditions are
excluded. Check domain evidence separately before drawing a conclusion
about a point. An unavailable query, missing packet, truncated prefix or
arithmetic range failure establishes no proof of absence.

## Reference

The streaming implementation is `Manifest::prefix` and `Manifest::finish`
in `crates/verum_source_proof/src/guard_intent/plan/difference.rs`.
An independent byte encoder is in
`crates/verum_source_proof/tests/occurrences/manifest.py`. It takes a
reviewed plan file, its independently approved SHA-256, checker hex,
arguments JSON and selector. It prints the expected manifest hex without
running the client. It cannot establish that a formula is supported or
that a proof exists. It never reads a submitted request or evidence.

For the reviewed `release_keeps_fence` plan with SHA-256
`0dbfd3006c661c41210a82f86d2c08a106efeca417dda0b5e4da450fce556fe8`,
the second conjunct at argument 7 gives
`db2eafe7e95c7169e18e3e623288060da075a1fcca3edab4b173d2101a72ec33`.

```sh
python3 -IB crates/verum_source_proof/tests/occurrences/manifest.py \
  release-plan.json 0dbfd3006c661c41210a82f86d2c08a106efeca417dda0b5e4da450fce556fe8 \
  98660e24da6c8ed991fb0846a204e9986cd54b3c03311c45f4977b437ad44fdb '[7]' '[0,1]'
```
