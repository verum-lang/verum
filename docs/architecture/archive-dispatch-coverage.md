# Dispatch coverage for a projected VBC archive

**T6236 · Source audit and proposed acceptance contract.** The current
[archive loader](../../crates/verum_compiler/src/archive_ctx_loader.rs)
merges a conservative set of bodies. This document describes which guarantees
a smaller [program image](vbc-execution-and-startup.md) would have to preserve.
It introduces no new wire format or dispatch rules.

## What makes two imports expensive

The packaged [script fixture](../../scripts/ci/check_packaged_script.py)
reads `args()`, evaluates `gcd(54, 24)`, indexes a list and formats the
result. It exercises the real library, including the call and formatting
paths that a literal print misses.

The macOS arm64 package 76 trace recorded the following counts before
`d6595862c`. The executable SHA-256 starts with `4a6c5ff2f8d794fe`, the
runtime archive with `6b7830769333d100` and its symbol graph with
`314a5c3ea4d71b3e`. To capture the same stages, point `VERUM` at the
packaged executable and `SCRATCH` at an existing private directory.
The [measurement script](../../scripts/ci/measure_script_runtime.py)
runs the fixture in its own fresh home, verifies the cold and cached
routes and checks for the exact output `hello, script 6` plus a newline.
Use the fixture's `check_script` separately for the invalid source edit.

```sh
python3 scripts/ci/measure_script_runtime.py --verum "$VERUM" \
  --work-dir "$SCRATCH" --cold 1 --warm 1 --loops 1 --trace-packaged-script
```

Nine harvested names became 31 seeds through module calls, formatting
and carrier types. The symbol graph reached 778 names in 12 entries.
Formatting also requested `Text` from the return-type directory. The
registration filter admitted 756 functions across primary entries.

| Loaded entries | Retained bodies | Newly required owners |
| ---: | ---: | --- |
| 12 | 11,307 | Memory, time, synchronization, async, network and runtime |
| 18 | 12,633 | Random, four TLS groups and X.509 |
| 24 | 12,872 | Encoding, KDF and AEAD |
| 27 | 13,008 | MAC, cipher and constant-time utilities |
| 30 | 13,043 | Hash functions |
| 31 | 13,074 | None |

One traced CLI invocation spent 786.8 ms in six keep-set passes, 276.9 ms
decoding primary entries, 455.0 ms decoding extra owners and 485.2 ms
merging bodies. These are parts of the same 2,442.2 ms archive-loading
interval. They are host-specific measurements. They do not predict a
speedup from removing a given number of functions.

### Which rule retained the bodies

An isolated replay extracted the closure and registration predicate from
`63cda137b`. It supplied the observed harvested names, formatting demand,
display type and 12 primary entries. It expanded the baked graphs and
recomputed auxiliary owners at each pass. It matched all six CLI counts.
Individual IDs below were compared **between replay passes**. The CLI
trace supplied aggregate counts only.

* The replay visited 75,937 pairs of entry and local function ID, 13,074
  distinct. Every one of the first 11,307 pairs recurred in all six passes.
  This monotonicity is an observation on one archive. Adding an exact
  owner can change a previously provisional suffix match.
* `keep_type_surface!` found 10,015 distinct methods by name. For 8,581 of
  them, the only reason to expand the owning type was construction in a
  retained body. Of 8,302 protocol slot visits, 6,917 belonged to
  `Iterator`. All 8,294 distinct slot bodies also occurred in the name
  index. This input produced no blanket-row visits in that rule.
* An open `Clone.clone` request included `PermissionSet.clone`. Constructing
  the result expanded the whole `PermissionSet` surface, including
  `check_net`. Its `host_matches` helper reached `ipv6_matches` and
  `cidr_matches`. Those two functions accounted for all nine requests
  for `core.net` in the first pass, four and five respectively. Later,
  an open `Future.poll` could reach TLS futures. In the last pass
  `core.base` contributed 5,094 functions, `core.collections` 3,974 and
  `core.net` 331. Retention does not imply that the script used the network.

The following experiments deliberately omitted individual actions in the
replay. Each recomputed the owner sequence, preserving separate lifecycle
traversal. They measure overlap and propagation. None proves that execution
with the smaller set would be valid.

| Omitted action | Entries | Bodies |
| --- | ---: | ---: |
| None | 31 | 13,074 |
| Type surface's protocol row expansion alone | 31 | 13,074 |
| Name-derived methods on a type surface | 16 | 9,109 |
| Open protocol member expansion | 15 | 9,018 |
| Full type surface on a concrete method receiver alone | 31 | 13,074 |
| Full type surface on `New`, `NewG`, `MakeVariantTyped` | 16 | 3,368 |
| Full type surface on both construction and concrete receiver | 16 | 2,553 |

Suppressing an action that happens to insert a body first may save nothing.
The method and protocol paths overlap. Removing either safety net without
an independent coverage proof risks dispatching to a different definition.

## Where coverage comes from

Archive selection happens before the complete program is available.
`register_module_filtered` assigns IDs for remapping even to unadmitted
functions. `compute_merge_keep_sets_with_graph` closes the admitted roots,
reached spellings, initializer names, wanted descriptors, scalar methods
and dependencies of retained instructions. Auxiliary entries supply bodies
without exposing a new source-level namespace. The supplemental merge can
reopen earlier entries.

After merging, [VBC reachability](../../crates/verum_vbc/src/reachability.rs)
serves [monomorphization](../../crates/verum_vbc/src/mono/discovery.rs)
and [native lowering](../../crates/verum_codegen/src/llvm/vbc_lowering.rs).
Those passes can only select definitions still present. A post-merge
root alone cannot justify discarding an archive body.

In the tables, VM paths are relative to the
[instruction handlers](../../crates/verum_vbc/src/interpreter/dispatch_table/handlers/).
Method locations refer to `method_dispatch.rs`. Native locations refer to
[LLVM instruction lowering](../../crates/verum_codegen/src/llvm/instruction.rs)
unless stated otherwise. The source locations anchor this audit. The final
column describes the required evidence for narrowing.

### Callable identity and indirect calls

| Consumer | Current coverage | Evidence required before narrowing |
| --- | --- | --- |
| Entry, host lookup, startup and shutdown | The loader seeds registered names and primary `__tls_init_*` functions. Auxiliary TLS access can add initializers. `analyze_body_roots_with_sites` adds global constructors and destructors, function constants and mount aliases. Native lowering supplies the entry and thread statics. The [script engine](../../crates/verum_vbc/src/interpreter/script_engine.rs) can also select a function by name. | Preserve externally callable exports and startup order for the chosen image kind. A library without a closed entry cannot use the executable's root set. Test a side-effecting initializer with no call site and an alias-only export. |
| Direct calls, tail calls, generics, generators, spawn and closures | [`direct_callable_operands`](../../crates/verum_vbc/src/instruction.rs) includes six direct forms and context table IDs. `calls.rs` resolves carried IDs and enters indirect and closure bodies. Ranked closure sites and call witnesses participate in later specialization. | Preserve local IDs with their entry, full external spellings, alias chains, source signature, captures and type substitutions. Exercise same-leaf foreign functions, a closure escaping its defining body and a missing specialization. |
| Structural context providers | `ProvideContextMethods` contributes each ordinal. `context.rs` validates the selected table, resolves witnesses and enters the selected body. Reachability records specialized context targets. Native `lower_call_method` also consults context candidates. | Retain declaration order, context identity, receiver, member and implementation. Swap two same-arity slots, shadow a provider, remove the selected body and check rejection or the correct alternate selection. |
| Virtual calls | `calls.rs::resolve_vtable_method` and VBC reachability use `virtual_dispatch_indices` to select a protocol and member. Archive selection relies on retained type surfaces. LLVM's `CallV` arm indexes a native table with the whole operand. | T6238 must establish that the native layout agrees with the packed slot or reject unsupported layouts. Extend the [two-protocol fixture](../../crates/verum_vbc/tests/reachability_materialization.rs) with native layout checks and invalid indices. Register checks alone cannot prove slot coverage. |
| FFI callback formation | Reachability decodes the function ID from `FfiExtended(CreateCallback)`. The direct operand visitor does not include this encoding. LLVM also checks callback representation. | Account for the encoded operand and signature before remapping. Reject truncated operands, a foreign ID collision or unsupported representation. Preserve the existing failure path. |

### Implicit method and lifecycle requests

| Consumer | Current coverage | Evidence required before narrowing |
| --- | --- | --- |
| Bound, applied and static methods | `visit_witness_owners` requests implementation owners and members. VM `execute_method_call` and native `lower_call_method` consume receiver, protocol and call witnesses. `closed_method_bodies_with_defer` can defer concrete resolution during specialization. | Include declaration origin, implementation scope, receiver arguments, protocol application, arity and call witnesses. Test two implementations with the same spelling, defaults, an unsatisfied witness and a branch entering after the binding instruction. |
| Open, erased and unit receivers | The archive expands open `dyn:` members by qualified selector across primary and auxiliary entries. VM `resolve_unit_receiver_protocol_impl` checks slots, qualified names and defaults. Later reachability tries nominal candidates and otherwise uses a name and arity queue. | Keep every eligible implementation until the set is provably closed. Retain default bodies and ambiguity. Test a provider loaded in a later wave, two equal leaves from distinct protocols, a unit receiver and an erased generic. |
| Inherent methods, wrappers and dereference | VM method lookup at 4221 and 4439 can try the receiver and its inner type. `memory_collections.rs::deref_wrapper_once` probes `deref`. The archive falls back to suffix or bare candidates when concrete narrowing cannot apply. | Preserve wrapper precedence, receiver mode, arity, visibility and default parameters. Test an overriding wrapper, an inner-only method and colliding promoted names. A missing definition must not turn a probe into a different successful call. |
| Operators and equality | `integer_arith.rs` and `bitwise.rs` delegate to `object_dispatch.rs`. `comparison.rs::handle_eqg` can look up `T.eq` from a type-name string or runtime type. Native `lower_binary_generic` can interpret a positive `BinaryG.protocol_id` as a function ID, also followed by VBC reachability. | Distinguish operand kinds by opcode. Preserve declared overloads and numeric fast paths. Test custom equality and arithmetic without a named `CallM`, plus two owners with a matching operator suffix. |
| Iteration, collection access and sorting | VM method code probes `next` at 2822, `Map.iter` at 5232 and list and deque declarations at 6899 and 9163. It can select record `cmp` at 11287. Native lowering also probes `cmp` at 16894. Reachability adds `next` for `collect` and `from_iter` in its unresolved method path. | Record derived requests, including presence checks that select a built-in path. Test custom iterators, sorting with a declared comparator and the absence of a declared cursor. |
| Formatting and primitive methods | Formatting seeds, return-type display lookup and primitive hooks cover implicit selectors. VM method code probes `Formatter.write_str` at 3260 and consults declared numeric methods. Native routing includes a [method table](../../crates/verum_codegen/src/llvm/register_types.rs) and declaration lookup. | Preserve declared formatting and built-in routing for both display and debug. Test identical suffixes on unrelated types, an inferred result type and a missing formatter method. |
| Copy, destruction and heap slots | `keep_type_lifecycle!` follows nominal components and local or external glue. `cbgr.rs` executes [drop plans](../../crates/verum_vbc/src/drop_plan.rs). VM method code also resolves clone at 1919. LLVM uses typed copy, retain, heap-slot and [drop lowering](../../crates/verum_codegen/src/llvm/instruction/drop_typed.rs). | Keep hooks independently of explicit calls, including generic glue, nested fields and variant payloads. Check drop counts on success and unwind, clone identity, missing external glue, invalid values and budget exhaustion. |

## Contract for the next archive format

1. **Validate declarations independently of body selection.** Bind a
   versioned index to one archive generation, its target and its symbol
   graph. Scope every local function, string and type ID to its entry.
   Preserve the complete ordered descriptor tables. [Strict validation](../../crates/verum_vbc/src/validate.rs)
   checks lifetime hooks and every protocol and blanket method slot against
   concrete functions or verified external bindings. A missing slot cannot
   become valid because the current script never calls it.
2. **Separate construction from invocation.** Construction records a live
   type, its components and lifetime obligations. Each consumer above
   records its possible selectors or slots, required receiver evidence,
   argument count, generic substitutions and originating site. Reconsider
   pending requests when new types, implementations or aliases arrive.
   Keep the conservative surface for an unproven dispatch class. A damaged
   index, inconsistent witness or undecodable required body is an error.
3. **Reuse only facts that survive an owner change.** The first experiment
   can cache decoded direct operands, call sites, binding instructions,
   type operations and initializer accesses once per immutable body during
   a load. Replay resolution against each wave's owners. Never freeze a
   provisional suffix hit, a negative lookup, a chosen overload or a
   specialized ID across waves. Preserve control-flow entry information,
   validation order, bounded work, cancellation and source diagnostics.
4. **Prove equivalence before pruning.** First compare every wave's
   retained IDs, remaps, external requests and supplemental additions
   against the current closure. For a deliberately smaller projection,
   compare selected declaration identities, specialization arguments,
   provider ordinals, initialization, effects on owned values, return
   values and diagnostics against full retention. Run cold and cached
   interpreter cases, native execution on supported hosts and cross-target
   lowering separately. Two failures alone never establish equivalence.

Start with [archive budget tests](../../crates/verum_compiler/tests/archive_closure_budget.rs),
[bootstrap glue](../../crates/verum_compiler/tests/archive/bootstrap_glue.rs)
and [supplemental identity](../../crates/verum_compiler/tests/archive/supplemental_function_identity.rs).
Include the adverse cases in each table row, a corrupt index with a valid
body, a valid index with a corrupt body and an exhausted traversal budget.
Record bytes read, peak memory, bodies decoded, bodies merged, cold and
warm elapsed time and CPU separately. Lower counts alone are insufficient
to accept a format change.
