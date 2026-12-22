# Intrinsic Dispatch Contract

Pinned architectural rules for stdlib intrinsic dispatch, `static mut`
backing storage, and CBGR reference encoding. Each rule below has at
least one regression test in `core-tests/` or `crates/verum_*/tests/`
and is load-bearing for production semantics.

A re-introduction of any forbidden pattern is a regression. The pin
tests are the canary; this document explains *why*.

Linux signal observation uses the same VBC instruction for a direct call and a
call through a function value. `SysExtended.LinuxSignalWatch` checks process
permission for the signal number and operates on the kernel disposition. A
registration ticket cannot drain or restore a later registration. The kernel
callback only increments an atomic counter; neither the VM nor the AOT path
calls a C shim. The public API and its concurrency contract live in
[`SignalWatch`](../../core/sys/linux/signal_watch.vr).

Stack capture uses the registry operation `backtrace_frames`. The source body of
`core.base.error.Backtrace.capture` constructs a `Backtrace` from its result.
From VBC 2.83, `SysExtended.BacktraceFrames` records the live interpreter
stack in caller order and the native lowering creates an owned empty list.
The interpreter resolves the frame record in `core.base.error`. Source calls
and calls through function values execute the same body. For earlier VBC
images, the interpreter recognizes the exact qualified standard method.
The public contract is exercised by
`vcs/specs/L2-standard/errors/backtrace_capture_identity.vr`.

### VBC instruction observations

VBC 2.152 assigns `SysExtended` suboperations `0x23` and `0x24` to
`DEBUG_INSTRUCTION_COUNT` and `DEBUG_RESET_INSTRUCTION_COUNT`. Both carry
one destination register and no source registers. The read returns a
`U64` count including the read itself. Reset writes unit and starts the
next measurement immediately after that instruction. A call through the
`core.math.internal` wrappers also executes their call and return code.

The interpreter keeps a measurement origin in each VM. Resetting it cannot
extend the instruction budget or delay cancellation checks. Within a native
image each thread has its own counter, shared by nested VBC calls. LLVM
emits accounting only for images with a selected observer. The measured
units are executed VBC instructions. Specialization and dead-code removal
can change counts between builds and tiers. The count cannot be used to
infer CPU cycles or elapsed time.

### x86_64 timestamp observation

The x86_64 target exposes `core.intrinsics.platform.rdtscp()`,
`core.intrinsics.lowlevel.x86_64.rdtscp()` and the Linux time re-export.
The source body and `llvm.x86.rdtscp` alias select the same registry operation.
VBC 2.141 encodes `TimeExtended.Rdtscp` with exactly one tuple destination.
It returns `(UInt64, UInt32)` containing the TSC and the OS-defined
`IA32_TSC_AUX` from the same instruction. The tag may be zero or repeat
across CPUs. Counter synchronization across cores and full memory ordering
are outside this contract.

Both execution tiers check that the maximum extended CPUID leaf includes
`0x80000001` and that EDX bit 27 is set before running RDTSCP. The calling
environment must permit CPUID and timestamp reads. A CPU without the feature
raises a runtime error. Native lowering rejects a reachable operation on
other targets. The interpreter checks the configured target when supplied
and always requires a supporting local CPU. Tests in `verum_vbc/tests/rdtscp.rs`
and `verum_codegen/tests/rdtscp.rs` cover target selection, archive validation,
runtime checks and native lowering.

## 1. Body `@intrinsic` macro authority

### Declaration queries

`T.id`, `@intrinsic("type_id", T)` and `@vbc(TYPE_ID, T)` carry the
same resolved `TypeRef` into `TypeIdentity`. Linking remaps nominal IDs and
specialization substitutes the complete argument list before either execution
tier answers. Aliases normalize to their targets; nominal identity never comes
from display spelling. Reference capability, array extent and argument order
remain part of the key.

The compact identifier is local to one linked program. Every observation is
checked against its complete canonical key in a program-owned collision scope;
a conflicting key fails. Archives retain the query, not a pre-link number.
Cloning or deserializing a module creates a fresh scope. Unresolved projections,
missing declarations, excessive nesting, and callable metadata lacking a full
computational contract cannot yield an identifier.

`T.name` and the internal name/drop queries carry the same complete witness
through `TypeInspect`. Names use declaration owners and normalized arguments;
`needs_drop` reads the actual destruction plan. An unavailable plan is an error.
The legacy `MetaReflect` encoding cannot establish these facts and is refused
by both execution tiers.

Staged layout/name properties execute the ordinary VBC query in their source
scope. Standalone syntax cannot materialize a program-local type identity; the
meta evaluator refuses it instead of hashing a display name. Public layout and
identity APIs use type properties; there are no parallel deprecated wrappers.

Gates: `verum_vbc/tests/type_identity.rs`,
`verum_compiler/tests/stdlib_future_declarations.rs::actual_identity_query_survives_archive_bootstrap_and_generic_calls`
and `verum_codegen/tests/target_capabilities.rs` exercise both intrinsic surfaces,
archive replay, actual standard-library declarations and VM/native agreement.

> **Every public stdlib function whose body is a single `@intrinsic("...",
> args)` macro call MUST NOT also appear in `register_stdlib_intrinsics`'s
> table at `crates/verum_vbc/src/codegen/mod.rs:2422`.**

The body's macro form is the authoritative dispatch declaration. The
table is reserved for non-body-bearing aliases (Duration / Instant /
time / Stopwatch / PerfCounter / DeadlineTimer impl methods) where
there is no parallel Verum body.

### Why

Pre-fix the table pre-registered a stub-shape `FunctionInfo` with
`id = next_func_id++`, empty body, and `intrinsic_name = "<bare>"`.
The user-side intercept — `expressions.rs`, the sites that read `func_info.intrinsic_name`; the line number this document carried had drifted onto an unrelated tuple-index arm — resolved
`func_info.intrinsic_name` and dispatched the inline emit, but the
collision with the body-decl produced register corruption in some
cases (most visibly: `clz(1 as UInt64) = ()` instead of 63 — see
[E3 closure note](#references)).

### Pin

- `core-tests/intrinsics/bitwise/regression_test.vr` —
  `regression_clz_u64_*`, `regression_ctz_u64_*`, `regression_popcnt_u64_*`,
  `regression_rotl_u64_*`, `regression_rotr_u64_*`.

## 2. LLVM-canonical alias requirement

> **Every bodyless `@intrinsic("llvm.<name>.<width>")` declaration in
> stdlib MUST have a matching alias in `lookup_intrinsic`** so user-side
> dispatch resolves the LLVM-canonical name to the correct registry
> entry.

Current alias map covers `ctlz` / `cttz` / `ctpop` / `bswap` /
`bitreverse` at i16/i32/i64 widths in
`crates/verum_vbc/src/intrinsics/mod.rs::lookup_intrinsic`'s alias
table.

### Why

`core/math/bits.vr` declares bodyless wrappers like
`@intrinsic("llvm.ctlz.i64") public fn clz(x: UInt64) -> UInt32;`.
Without an alias, `lookup_intrinsic("llvm.ctlz.i64")` returned `None`
and the user-side `compile_call` fell through to a raw `Call` to the
bodyless function → executed an empty body → returned
`Value::default() = Unit`. The bare-name `clz` slot won by
first-wins, shadowing the bitwise.vr generic wrapper.

### Pin

- Same regression-test set as Rule 1.

Callable declaration identity comes from `intrinsic_name`; executable source
ownership comes from `has_source_body`. An intrinsic annotation does not make
a function a constant-on-read value. Generated declaration returns are not
implementations. Direct calls and function values retain the same identity,
arity and permission requirements.

Native implementations bind through the current emitter's canonical registry
identity and checked ABI. A matching symbol name does not grant that binding.
Runtime queries remain calls rather than constants captured from the compiler
host. Unsupported declarations fail explicitly instead of returning fabricated
values.

## 3. Call-site arity matches intrinsic param_count

> **Every `@intrinsic("...", args)` macro call site MUST have arity
> matching the registry's `param_count`.**

The arity-mismatch silent r0-padding in `emit_arith_extended_*` helpers
is a latent miscompile for any future intrinsic that lands in the
registry with non-default arity.

### Why

Pre-fix `core/intrinsics/bitwise.vr::rotl` body was
`@intrinsic("fshl", x, x, n)` — 3-arg funnel-shift call. The
user-side `compile_imported_intrinsic_call` saw `args.len() = 2` at
the wrapper call site, but the intrinsic's `param_count = 3` and the
`emit_arith_extended_ternary` helper padded the missing operand with
`r0` (an uninitialised function-local), silently producing garbage.

### Pin

- `core-tests/intrinsics/bitwise/regression_test.vr::regression_rotl_u64_*`
  / `regression_rotr_u64_*` — these would silently pass with garbage
  results pre-fix; the assertion `assert_eq(rotl(1, 3), 8)` is the
  drift gate.

## 4. `static mut` backing-cell architecture

An ordinary static declaration owns a cell for the life of the program. An
`@thread_local static` owns a cell on each native OS thread. Both supply a stable
address for the declared value. A managed borrow carries the permissions of
the source reference. The raw pointer cast selects `MemSubOpcode::StaticMutAddr`
(0x40) or `StaticMutAddrSized` (0x41) for a wider flat allocation.

### Why

Pre-fix `static mut CAP_AUDIT_ENABLED: UInt8 = 0;` was lowered to a
TLS slot holding an 8-byte NaN-boxed `Value`. Taking
`&CAP_AUDIT_ENABLED as *mut UInt8` fell through `compile_cast`'s
generic catch-all, producing a register-encoded CBGR-Ref bit-pattern.
The Tier-0 `handle_atomic_store` then extracted `ptr_val.as_i64() as
usize` from the bit-pattern → `0xFFFF_FFFD_FFFF_FFFD` garbage
address → SIGSEGV at `stlrb` (ARM64 store-release byte).

### Storage and initialization

`MemSubOpcode::StaticMutAddr` (0x40) encodes a variable-length destination
register followed by a little-endian 16-bit declaration slot.
`StaticMutAddrSized` (0x41) adds the inline byte width. VBC code generation
selects these operations for a raw cast of a named static. The final store in
its source initializer identifies the declaration's storage class and slot,
including after an initializer expression assigns another static.

The VBC constructor records the relocated slot, program or thread scope, and
declared result type. For native scalars the interpreter gives managed loads,
assignments, borrowed references and raw pointers the same aligned cell. It
reads and writes that cell at the declared width. This preserves signed narrow
integers, the byte representation of `Bool`, and the IEEE encoding of `Float32`
and `Float64` when a caller inspects their bytes. An ordinary program instance
owns its scalar cells independently of other interpreter instances.

Native lowering uses the same declaration to select the storage width and the
program or thread-local address. A dynamic TLS access to a declared key uses
the layout of that key. Flat wide raw storage has the declared byte extent and
storage class. The compiler rejects a raw array address if it cannot establish
its initialized flat layout.

Program startup executes constructors in declaration order after runtime
initialization. A later thread first entering a declared TLS slot runs its
own thread-local constructors in order. A completed initializer retains its
value on repeated entry. A failed initializer can be retried after unwinding.

The VBC source and archive checks live in
`crates/verum_vbc/tests/static_borrow_storage.rs`. The native gate
`crates/verum_codegen/tests/persistent_static_reference.rs` links and calls the
compiled accessors on independent OS threads.

## 5. CBGR-ref tag decode-bound-check

> **`is_cbgr_ref(val)` MUST validate the decoded `abs_index` against a
> register-file ceiling.** A bare value-range check
> (`val.as_i64() < -2^32`) collides with large negative user-code
> integers — those values decode to garbage abs_index that overflows
> `Registers::get_absolute`.

### Why

The CBGR-ref encoding packs `(abs_index, generation)` into a negative
inline-Int payload. The negative-int range `(-2^47, -2^32)` overlaps
with legitimate user-code values like `-10_000_000_000`. Pre-fix
`is_cbgr_ref` returned `true` for any such value, and downstream
`decode_cbgr_ref` extracted a garbage abs_index that crashed
`Registers::get_absolute` (`index out of bounds: the len is 1024 but
the index is 1420103679`).

### Implementation

- `CBGR_REF_ABS_INDEX_MAX = 1 << 24` in
  `crates/verum_vbc/src/interpreter/dispatch_table/handlers/cbgr_helpers.rs`.
- `is_cbgr_ref` decodes the abs_index and rejects values above the
  ceiling.

### Architectural follow-up

The value-range "tag" is fundamentally a workaround. A future revision
should allocate a true NaN-box tag (`TAG_CBGR_REF`) in
`verum_vbc::value::nanbox` and remove the range overlap entirely.
Tracked as Task F4.

## 6. Three-tier reference model dispatch

> **Every reference-shape unwrap site MUST handle all THREE shapes**:
> CBGR-register-ref (negative inline-Int payload), ThinRef (heap
> 16-byte struct), heap-interior-pointer (`Value::from_ptr` for
> `cbgr_mutable_ptrs`).

### Implementation

Inheritance from CBGR architecture docs:

| Tier | Syntax | Overhead | Use Case |
|------|--------|----------|----------|
| 0 | `&T` | ~15ns | Default, full CBGR protection |
| 1 | `&checked T` | 0ns | Compiler-proven safe |
| 2 | `&unsafe T` | 0ns | Manual safety proof |

### Pin

- `dispatch_method_call`, `handle_get_index`, `handle_set_index` —
  each has three parallel arms for the three shapes (Task #24 fix).

### Preserved reference snapshots

In the interpreter, an intrinsic declaration invoked through a function value
requires implemented runtime dispatch for its registered identity. Otherwise the common
`UnsupportedIntrinsic` diagnostic applies. Legacy CBGR names do not authorize
successful no-ops. Ordinary functions without an intrinsic attribute execute
their declared body regardless of a matching name.

`CBGR_GET_EPOCH_CAPS` reads the saved 32-bit `epoch_caps` word: epoch in
bits 16–31, capabilities in bits 0–15. Reading this metadata does not
validate the pointee, confer capabilities or dereference its address.
The VM reads saved ThinRef/FatRef entries or an issuing managed-object
projection ticket. A managed allocation records its interpreter heap's epoch
at creation. A slice or field projection keeps that allocation's epoch when
the guest advances its clock. The native instruction extracts the same word from a
canonical ThinRef/FatRef value. It does not dispatch to a function by name.

An ordinary address, integer, register reference or raw projection ticket
cannot supply an absent snapshot. These carriers are refused explicitly;
current allocation metadata and the current execution epoch are not
substitutes. Ordinary-reference snapshot transport is not yet available on
all source/native paths. The intrinsic is therefore not a universal
introspection API for arbitrary `&T`, and no tensor-specific wrapper claims
that guarantee or truncates the result to 16 bits.

Gates: `verum_vbc/tests/cbgr_epoch_caps.rs` checks actual source slices and
managed fields through serialized bytecode, invalid carriers and exact bits.
`verum_codegen/tests/cbgr_epoch_caps.rs` applies the source-emitted instruction
to the real native snapshot producer, including changed allocation headers;
it also pins the refusal of ordinary source-reference carriers without a
saved snapshot.

## 7. A slice's canonical dispatch key is `Slice`, not its spelling

> **`implement<T> [T]` registers under the prefix `Slice`.** Every layer
> that resolves a method name MUST normalise a slice spelling — `[T]`,
> `&[T]`, `&mut [T]`, `&checked [T]`, `&unsafe [T]` — to that key before
> it resolves. A layer that skips the normalisation asks for a name no
> layer has ever defined.

### What is true

`core/collections/slice.vr` declares 27 methods in `implement<T> [T]`,
and `extract_impl_type_name_from_type` registers them under `Slice`. The
emitted module has the bodies — `@Slice.len`, `@Slice.get`,
`@Slice.is_empty`, `@Slice.iter`, `@Slice.fmt_debug`, … — and has
**nothing** under the bracket spelling: measured over one whole-stdlib
compile, 4801 `define`s, 273 of them with quoted names (so a quoted name
is visible to the search), and **zero** with a `[` in the name.
`vbc.types` likewise holds no descriptor spelled `[Byte]`.

Two tier-0 layers do the normalisation:

| layer | file | accepts |
|---|---|---|
| VBC codegen | `codegen/expressions.rs` | `[T].m` only — a name STARTING with the bracket |
| interpreter | `interpreter/dispatch_table/handlers/method_dispatch.rs` | `[T].m` **and** the reference spellings |

The interpreter's site carries the reason verbatim: *"Every line-oriented
read went down with it, since `BufRead.read_until` iterates the subslice
`fill_buf` returns."*

### The defect this pins (T1447)

The AOT had no mirror. A receiver whose declared type is spelled
`&[Byte]` keeps that spelling all the way into `lower_call_method`,
where:

- `method_type_prefix` requires the prefix's first character to be
  UPPERCASE, so `&[Byte]` is refused and the receiver's type reads as
  `None`;
- the unresolved-`CallM` fallback builds a runtime type-id switch by
  walking `vbc.types` for named `Type.method` bodies, and a slice has no
  descriptor there, so the receiver matches **no arm at any type id**;
- the default arm aborts by design:

```
PANIC: AOT dispatch fault: no runtime candidate for method
'&[Byte].is_empty' — the receiver's runtime type id matched none of
the arms built from declared implementations.
```

That abort is correct behaviour for the switch. The defect is upstream:
the switch was asked a question no arm set could answer.

### Why it hid for so long

A slice taken from a `List` is ALSO marked a list register, so the
List/Channel/Map intercept answers `len`/`is_empty` for the common
spelling — sub-ranges included, whose length it gets right. Measured at
Tier 1 on a pre-fix binary, `&xs[..]` and `&xs[1..3]` passed to a
`&[Int]` parameter all answer correctly.

Only a slice arriving WITHOUT that mark falls through, and the canonical
such shape is the payload a `?` unwrapped out of a `Result`:

```verum
let available = self.fill_buf()?;   // IoResult<&[Byte]>
if available.is_empty() { … }       // aborted at Tier 1, read at Tier 0
for (i, b) in available.iter().enumerate() { … }   // the next one along
```

A census of one whole-stdlib compile finds exactly three method names
called on a slice receiver — `iter` (7), `is_empty` (7), `len` (4) — and
`read_until` calls two of them one line apart, so a fix that routes some
of them only moves the abort.

### The second leg: the body has to exist

Resolving the name correctly is not enough, and the measurement says so
plainly. With the normalisation alone:

```
tier 0:          1 3  2 0  3 2  4 20  5 3  6 0  7 3  8 0   rc=0
tier 1 (leg 1):  1 3  2 0  3 2  4 20  5 0  …               rc=255
```

The abort is gone — the name resolved and the programme linked — and
rung 5 answers **0** where it must answer 3. A silent zero, because the
call reached a function that has no body.

Body lowering is scoped to the reachable set (`scoped_lowering_enabled`,
the 82GB → 5GB saving), and the by-name closure in
`crates/verum_vbc/src/reachability.rs` previously dropped a candidate whose
parent type was a `Record` that reachable code never constructed. `Slice`'s
descriptor IS a `Record` — but only by synthesis:
`ensure_structural_impl_target_type` materialises it for
`implement<T> [T]`, which has no named type decl, and hard-codes the
kind. A slice is never built by `New`/`NewG` (it comes from `RefSlice`),
so "no construction found" proves nothing about it, and every `Slice.*`
method was pruned.

The IR says it before the programme runs: `@Slice.len`, `@Slice.iter`
and `@Slice.is_empty` are `declare`s, and 268 calls to `@Slice.len` sit
in the module — dead only because their callers were pruned too. The
linked binary carries no `Slice` symbol at all.

The same limitation applies to nominal records supplied by parameters,
foreign calls or stored values. The function-level walk records called method
names, without a selected receiver proof at each `CallM`. It therefore keeps
all matching candidates. A method's declared parent identifies its owner;
absence of `New`/`NewG` is not evidence that no receiver of that type can exist.
Uncalled method names and unrelated functions do not become roots.

### Pin

- Normalisation: `lower_call_method`, immediately after `method_name_str`
  is read from the string table — the one point where every producer of a
  qualified name converges, which is where the interpreter does it too.
  `type_name_is_slice` strips all three CBGR reference spellings (`&mut`,
  `&checked`, `&unsafe`; stripping `&` alone leaves `mut [Byte]`, which
  names nothing) and excludes `[T; N]`, a different value shape with its
  own length authority.
- `receiver_type_name` is normalised the same way, so every strategy
  that builds `format!("{type}.{method}")` asks a question the module can
  answer.
- Consequence: all 27 declared slice methods dispatch, not the three that
  happen to be called today.
- Reachability: `crates/verum_vbc/src/reachability.rs`, the by-name candidate
  closure. Unknown receivers keep matching methods without a type-name
  exemption. `crates/verum_vbc/tests/reachability_materialization.rs` preserves
  the no-local-construction and declared-return controls, including exclusion
  of unrelated functions. These are analysis controls, not native ABI tests.
- Cost of that inclusion, measured on one probe back-to-back with the
  pre-fix binary: **87s → 75s**. Un-pruning `Slice`/`Array`/`Tuple`
  methods did not cost AOT compile time here; the difference is load
  noise, and it runs in the favourable direction.
- Spec: `vcs/specs/L0-critical/stdlib-runtime/`
  `a_method_on_a_slice_dispatches_at_both_tiers.vr` — eight rungs at both
  tiers; rungs 5 and 6 are the `?` shape, the only pair that fails
  pre-fix. Every assertion adds `+ 0` so the front end's constant model
  cannot answer it.
- Trace: `VERUM_AOT_TRACE_CALLM=1` prints the dispatch decision per
  `CallM`, including the resolved target.

## 8. `RefSlice` must ask the same authority as its neighbours

> **A sub-view producer that classifies its source with its OWN switch
> will meet a shape the switch does not list.** `emit_container_view` is
> the one classifier; `Unslice` (0x04), `SliceLen` (0x05), `Subslice`
> (0x08) and `SplitAt` (0x09) all use it. `RefSlice` kept a bespoke
> four-arm switch, and both of its gaps were live defects.

### The arms it had, and the two shapes missing from them

From its own comment:

```
header.type_id == LIST        -> data = *(src+24), elem 8
header.type_id == BYTE_LIST   -> data = *(src+24), elem 1
header.type_id == U8/16/32/64 -> data = src+HDR,   elem 1/2/4/8
implausible ptr / other       -> LEGACY IDENTITY: data = src, elem 8
```

**Gap 1 — the stamped PACK.** `Text.as_bytes()` produces the ARCH-P5
pack: a 24-byte header stamped `BYTE_SLICE`, the data pointer at +24,
the length at +32. That form exists precisely so both tiers stamp one
cross-tier byte view — and neither `BYTE_SLICE` (528) nor `TUPLE` (521)
was a case here, so every `&text_bytes[a..b]` took the legacy arm.

**Gap 2 — the canonical CELL.** A sub-view is emitted as
`{data@0, len@8, elem@16}`, so its word 0 is a POINTER. This switch keys
on `word0 & 0xFFFFFFFF` as a type id, and the low half of a heap address
matches no case — so a subslice OF A SUBSLICE took the legacy arm too.
`write_all`'s loop reaches that shape on its second iteration, and
`BufRead.read_until` slices `available` again.

### Measured

On a 32-byte text where reading THROUGH the pack is already correct
(`b[0]`=65, `b[16]`=81), at Tier 1:

| read | before | after |
|---|---|---|
| `(&b[0..16])[0]` | **528** — the stamp itself | 65 |
| `(&b[0..16])[1]` | **2³⁶** — the header word at +8 | 66 |
| `(&b[1..5])[0]` | **2³⁶** — stride 8, not 1 | 66 |
| `(&b[16..32])[0]` | **0** — 16·8 past a 32-byte text | 81 |
| `(&(&b[16..32])[4..8])[0]` | **0** — gap 2 | 85 |

Downstream, `write_all`'s inner `self.write(&buf[written..])` handed the
syscall a descriptor whose data field was its own address, so the
written file carried the RIGHT LENGTH and the WRONG BYTES — it began
`10 02 00 00`, which is 528. **A byte COUNT is not evidence that those
bytes were written**; measure the artefact.

### Pin

- `RefSlice` now probes for a cell FIRST (RS-CELL-SOURCE-1), with the
  same threshold and the same `elem_width` (offset 16, normalised to
  {1,2,4,8}) that `emit_container_view` uses, and routes both stamped
  pack ids into the arm already written for them (RS-STAMPED-PACK-1).
- Spec: `vcs/specs/L0-critical/stdlib-runtime/`
  `a_subslice_of_a_texts_bytes_reads_its_own_elements.vr` — six rungs at
  both tiers. Rungs 1-4 fail without the pack cases; rung 5 fails
  without the cell probe. The letters are chosen so a stride error, an
  offset error and a base error each give a DIFFERENT recognisable
  number.
- The static-stride early return (SLICE-STATIC-ELEM-1) still wins when
  the frontend knew the width, and is why a packed `[Byte; N]` local —
  whose `src` IS the data pointer — never reaches the classifier.

## 9. A representation intercept owns the CONSTRUCTOR and the METHODS, or neither

An interpreter intercept that substitutes its own heap layout for a
stdlib type is a REPRESENTATION, not a shortcut. A representation has
two halves — where the object is built, and where it is read — and the
two halves have to be keyed on the same thing. When they are keyed on
different things, one half can miss while the other still fires, and
the surviving half then reads a shape it was not written for.

### What is true

`TypeId::CHANNEL`, like `LIST` / `MAP` / `SET` / `DEQUE`, is stamped by
NAME: `codegen/mod.rs` inserts `"Channel" -> TypeId::CHANNEL`, so the
stdlib's own `Channel<T>` record carries a well-known type id purely
by being called `Channel`. The id therefore does NOT mean "this object
has the builtin layout". It means "this object's type is spelled
`Channel`".

Everything that keys on such an id has to prove the shape some other
way — by the constructor it came from, or by measuring the object.

### The defect this pins

`core/async/channel.vr` declares eight fields:

    { len, cap, head, tail, data, closed, notify_seq, lock }

The interpreter carried a five-slot channel behind the same id:

    [ len, cap, head, buffer_ptr, closed ]

The two halves were keyed differently:

| half        | key                                    | fired? |
|-------------|----------------------------------------|--------|
| constructor | receiver-NAME string `"Channel"`       | no     |
| methods     | `header.type_id == TypeId::CHANNEL`    | yes    |

So every channel in a Tier-0 program was built by the stdlib and read
by the builtin. The overlap in the first three slots (`len`, `cap`,
`head`) is what made it look plausible; the divergence began at slot 3:

    send  read slot 4 — the stdlib's `data`  — as `closed`
    recv  read slot 3 — the stdlib's `tail`  — as the buffer pointer

`send` therefore refused on a fresh channel whenever `data` happened to
be non-zero, and `recv` dereferenced an Int as a pointer. Which of the
three outcomes a program got — a wrong answer, an interpreter panic in
`Value::as_i64`, or a SIGSEGV — depended only on what the misread slot
held: `ch.send(7)` on a fresh channel gave the first two, and
`1049_barrier_sync.vr`, whose spawned tasks call `recv`, gave exit 139
and no report for the whole L0-critical level.

### Measured

The control that settled it: the same stdlib body, pasted into a probe
under a different TYPE NAME so no well-known id is stamped and no
intercept fires. Nothing else changed.

    MyChan<Int>.new(3)   data=36740031712  cap=3 len=0
                         s41=true s42=true s43=true s44=false
                         got=41,42,43 drained=-1 len=0

    Channel<Int>.new(1)  send -> interpreter panic,
                         "Expected int, got Some(0)"
                         — `as_i64` on slot 4, which held a `Maybe`
                         and not the `0` the builtin writes there

### What this does NOT fix, measured

The 88 specs in the tree that use a channel were swept at Tier 0 before
and after, same binary shape, same 20 s timeout: **65 TIMEOUT, 21 exit
1, 2 ok — and the two sweeps are identical, file for file, zero
differences.** The fix moves none of them.

That number therefore says nothing about this defect, and it is kept
here because it is the kind of number that reads like evidence and is
not. What those specs die of is elsewhere:

* **A `spawn` that captures a channel falls off a COMPILE-TIME cliff.**
  Bisected, each step one `verum run` in a one-file directory, wall
  clock:

      spawn alone, no channel        0 s
      channel alone, no spawn        6 s
      spawn CAPTURING a channel     37 s   <- same program, exit 0

  It is not a deadlock (the program does run, and prints) and not an
  infinite loop (it terminates). `verum check` on that file passes in
  2.1 s, so the cost is after type-checking. Sampled at 12 s and 22 s:
  99% CPU, RSS FLAT at 1.5 GiB, state R. The stack names the frame —
  `phase_interpret` → `compile_ast_to_vbc` →
  `ArchiveCtxCache::apply_lazy_supplemental` →
  `register_module_filtered`, inside the per-(wanted × descriptor)
  prefix comparison that allocates two `format!` strings per pair
  (`archive_ctx_loader.rs:6352-6353`).
  CONTROLS, all one-file directories: capturing a LOCAL record with the
  same shape is instant; capturing an `Int` is instant; capturing an
  archive `Mutex` is instant. So it is neither "any capture" nor "any
  archive type".
* **The real specs are worse than that, and the sweep's budget is not
  what failed them.** Ten of the 65 were re-run with a 200 s budget
  instead of 20 s, and ALL TEN still hit 200 s — `348_interp_channel_sim`, `349_interp_csp_sim`,
  `606_interp_channel_ops`, `1001_nursery_structured_concurrency`,
  `1049_barrier_sync`, `1050_condvar_producer_consumer`,
  `1051_waitgroup`, `1057_select_timeout`, `1102_nursery_basic`,
  `1103_nursery_error`. So
  "TIMEOUT" is a statement about those specs, not only about the
  20 s. Whether they are unbounded or merely past 200 s is NOT
  established here, and the difference does not matter to a suite.
* The exit-1 group includes type errors that never reach the runtime,
  e.g. `let ch = Channel.new(16)` with no element type in sight —
  `error<E404>: Ambiguous type for 'ch'`, which the 31 August binary
  reports identically.

This paragraph was wrong twice before it was right, and both errors
came from the same place — reading a TIMEOUT as if it described the
program. The first draft said the specs deadlock on deferred `spawn`;
refuted, because `main`'s first `print` never appeared. The second said
they spin in an infinite loop; refuted by giving the same program 600 s,
after which it finished in 31 s with exit 0.

    A TIMEOUT VERDICT IS A STATEMENT ABOUT THE TIMEOUT UNTIL THE
    BUDGET IS RAISED AND THE VERDICT SURVIVES.

Here it did survive, at ten times the budget — which is why the row
above can say "these do not finish" and not merely "these were cut off".

The evidence for the representation defect is the direct one: the
program above, and the panic backtrace naming
`method_dispatch.rs:9487` — the `(*header_ptr.add(4)).as_i64()` that
read `data` as `closed`.

The stdlib body is correct; being read through the wrong representation
is what broke it. Note which direction the evidence runs: the probe
carries its own program, so it can be re-run. "Channel is broken at
Tier 0" without that probe is a claim about a moving tree.

### Pin

- Tier 0 has NO builtin channel. `core/async/channel.vr` owns
  `Channel` end to end — a real `tail`, a lock around the ring,
  futex-blocking `recv`, and a `close` that wakes waiters, none of
  which the five-slot object had.
- `WellKnownType::has_builtin_constructor_intercept` no longer lists
  `Channel`. That predicate is the single source of truth for the
  codegen side, so the two halves cannot drift apart again by an edit
  to one of them.
- TWO MORE name-keyed predicates said "builtin" for `Channel` and had
  to move with it, and they are the reason the fix is not one line:
  `len_type_hint` answered 6, and `is_builtin_method_type` answered
  true. Between them they made `ch.len()` and `ch.is_empty()` lower to
  the `Len` opcode instead of the declared body — against a record
  whose slot 0 is an `AtomicInt`, not an i64. The 6 was read by nobody:
  Tier 1's `lower_len` carries arms for 1..=5 only. A hint no consumer
  uses is not inert; it still decides which body gets the call.
- The set is pinned by
  `crates/verum_common/tests/builtin_constructor_intercept_pin.rs`,
  which asserts all three predicates together, with the reason each
  type is in or out. That test is the "ONE predicate" the closing
  question asks for.
- `Opcode::NewChannel` (0xDD) has no emission site anywhere in
  `codegen/` or `verum_codegen/`. The opcode byte stays reserved — the
  wire format is not changed — but the handler now refuses with a
  message naming the cause instead of returning a five-slot object no
  reader recognises. Same for `Len` reaching a channel: a plausible
  wrong number is worse than a stop.
- Tier 1 is unchanged and remains internally consistent: it routes
  `Channel.new` to `verum_chan_new` AND the methods to `verum_chan_*`,
  at the LLVM layer, for both the `Call` and the `CallM` emission
  shapes. That pairing is the property Tier 0 lacked.
- Spec: `vcs/specs/L0-critical/stdlib-runtime/`
  `a_channel_returns_the_values_it_was_given.vr` — capacity 3 against
  values 41/42/43, chosen so that reading `cap` where a value belongs,
  or a value where `cap` belongs, or a null buffer, each prints a
  DIFFERENT recognisable number.

### The other four are not clean either — measured

`LIST` / `MAP` / `SET` / `DEQUE` keep both halves for the methods they
intercept, and `has_builtin_constructor_intercept` is what pairs those.
It does NOT follow that every method is covered, and `Map` is the
counter-example:

    let mut counts: Map<Text, Int> = Map.new();
    let e = counts.entry("k").or_insert_with(|| 5);

    field access out of bounds: field index 2 (offset 16+8 = 24)
    exceeds object data size 0 type_id=0 type='?'
    backtrace=[Map.entry@pc=84 <- main@pc=45]
    — NO type descriptor for that id, so this object was never CONSTRUCTED

`Map.new` is intercepted and builds `[count, capacity, entries_ptr,
tombstones]`; `insert` / `get` / `len` / `iter` are intercepted and read
it. `entry` is NOT, so it falls through to the compiled stdlib body,
which does `&*self.entries.offset(idx)` and then `slot.hash` — the
builtin's `entries` addresses an array of `Value`, not of `Slot<K,V>`,
so the read lands on something that was never constructed. Filed as
T1196, whose original symptom was a null dereference at the same opcode.

The Channel resolution — retire the builtin — does not transfer: the
stdlib channel body was complete, while `Map`'s builtin carries
insert/get/len/iter on hot paths across the tree. So the repair is
either to intercept `entry` and the `MapEntry` methods against the
builtin layout, or to refuse where the two representations meet. What
is NOT available is leaving it as an out-of-bounds read.

### The question to ask of the next one

The check that generalises is not "is this type intercepted?" but:

    for this type id, does the CONSTRUCTOR that produced the object and
    the METHOD that reads it agree on the layout — and is that
    agreement enforced by ONE predicate, or by two lists that happen to
    match today?

## Generic-arithmetic object arm (T0499)

The integer arithmetic opcodes (`AddI`/`SubI`/`MulI`/`DivI`/`ModI`/
`NegI`) are POLYMORPHIC over erased operands. Arm order is pinned:

1. both-inline-int fast path (zero-cost);
2. reference resolve (CBGR refs);
3. float arm (T0497 — either operand a real NaN-box float);
4. 128-bit arm (T0272 — boxed Int128/UInt128 full width);
5. string-concat arm (`AddI` only — small OR heap Texts);
6. **object arm** — a heap-record operand dispatches to its type's
   operator method (`Complex.add`) resolved through the guarded
   header probe in
   `interpreter/dispatch_table/handlers/object_dispatch.rs` (the ONE
   runtime-type-resolution authority; the Eq/Ord fallback delegates
   to it). Dispatch pushes the method's call frame in-loop (the
   `handle_eqg` shape — no nested execution), memoised per
   `(type_id, method)` including negative results;
7. integer-extract fallback (legacy tag-robust arm — unchanged).

Codegen counterpart: `compile_binary`'s operator-method route
normalises the receiver type with `strip_generic_args` (function keys
are generic-stripped — `Complex.add`, never `Complex<Float>.add`),
same for unary `neg`.

Static-call witness chain: a bare-path static call carries generic
witnesses derived (in priority order) from an explicit TypeExpr
receiver, an alias instantiation target, the binding-annotation hint
(`let m: Matrix<Complex<Float>> = Matrix.zeros(…)`), or the
enclosing-impl identity relay (`Matrix.zeros(n, n)` inside
`implement<T> Matrix<T>` stages `[Generic(0..k)]`, resolved through
the caller frame's witness table at runtime). Without a witness the
callee's `LoadT Generic` loads nil — the "zeros() matrix full of
nils" class.

Tier-1 (AOT) parity: the object arm is interpreter-side; the AOT
`AddI` lowering keeps integer semantics for erased operands. Mono
specialization is the intended Tier-1 route for generic user-type
arithmetic; until it covers this shape, generic `+` on user records
under `--aot` remains a known gap (tracked with T0499's residuals).

## Source-defined Once storage

`core.sync.once.Once` stores an `AtomicInt` field. Native construction and
method calls use those declared source bodies; the LLVM atomic lowering
operates on the field's `AtomicInt` value. There is no separate native
`Once` layout or name-based method override. Treating the field slot as a
raw state would compare the nested object's pointer with `0`, skipping the
first initializer. User types named `Once` keep their declared methods.

`once_declared_storage` runs the actual library method bodies through native
JIT for initial and repeated initialization, including named and captured
callbacks. `closure_callback_abi` covers the separate callable carrier and a
user-defined same-name type. These focused checks do not establish native
panic-poisoning or destructor unwinding; those require ownership and unwind
validation beyond successful initialization.

## References

- Task #25 [E3] — body @intrinsic vs table authority, LLVM-canonical
  alias coverage. Closed 2026-05-17.
- Task #26 [E2] — `static mut` backing cell + `StaticMutAddr` opcode.
  Closed 2026-05-17.
- Task #13 [A1] — `is_cbgr_ref` bound-check tightening. Closed
  2026-05-17.
- Task #17 [B2] — funnel-shift 3-operand opcode (FunnelShiftLeft 0x57,
  FunnelShiftRight 0x58).
- Task #24 — interior-field-ref auto-deref across fn boundaries (the
  three-shape unwrap rule).

## Performance budget

Per the CBGR spec, these dispatch paths target:

| Operation | Budget |
|---|---|
| CBGR check | <15 ns |
| Intrinsic dispatch | 1 cycle (DirectOpcode) — 20 cycles (InlineSequence) |
| `StaticMutAddr` lookup | 1 HashMap probe (~30 ns) lazy-allocate on first call; stable thereafter |
| Atomic load/store via cell | <30 ns (1 hash + 1 atomic op) |

Drift here is a regression. Re-run `cargo bench -p verum_vbc --bench
production_targets` after any change to the dispatch path.

## Atomic retained-handle copying

`retain_copy` is a declaration-carrying operation, encoded as `RetainCopy`
(extended opcode `0x12`, VBC minor 56). The registry selects the operation;
the interpreter executes it and the native backend emits LLVM allocation,
validation and atomic instructions. Neither backend calls a C interlayer.

The unsafe caller supplies a borrowed handle and a mutable `UInt32` counter.
The handle and counter must belong to the same release contract, remain live
through the operation, and use the same atomic width for concurrent updates.
The exact record declaration must describe a fixed shallow wrapper containing
only scalar or reference fields. An unknown declaration or an owning aggregate
field cannot authorize a bitwise wrapper copy.

Both backends validate the selected nominal owner and allocation extent, then
allocate and initialize a fresh wrapper before changing the counter. A compare
and exchange adds one unit for ordinary retained handles. The canonical
`Weak<T>` observer adds two units to its allocation counter, preserving the
strong group's low bit. Acquisition requires at least one original owner's
units and enough room for the addition. A refused acquisition releases its
unpublished wrapper while preserving the original count. Transaction rollback
subtracts the same units contributed by that copy. There is no allocation,
user callback or ledger extension after a successful increment and before the
new wrapper is returned. Borrowed fields remain references to their original
storage.

This primitive establishes one retained-handle transition. It does not itself
establish recursive value copying or cleanup of an unused owned parameter.
The source `Shared.clone` integration and its complete release lifecycle must
be qualified separately; a successful primitive test cannot stand in for them.
The `retain_copy` and `retain_copy_wire` VBC tests cover source declarations,
revoked/readonly counters, failure cleanup, serialization and specialization.
The matching type-checker and native tests check computational properties,
explicit unsafe admission and actual generated execution.

## Initializing a vacant Map bucket

`map_storage_init` transfers an owned `Slot<K, V>` into the allocation of
an exclusively borrowed `core.collections.map.Map<K, V>`. The type checker
resolves the slot through the table's declared `entries` field. References
inside either payload retain their original lifetime obligations when stored.
The unsafe caller must establish that the destination bucket is vacant.

The VBC sequence checks the signed index against the table's capacity before
computing an address. The instantiated slot declaration supplies the stride
and the complete record consumed by `PtrWriteRecord`. During displacement,
the caller retires the old bucket's control fields before filling the gap.

## Volatile scalar blocks

The unsafe declarations `core.intrinsics.memory.volatile_copy` and
`volatile_set` count elements. Concrete callers must establish an exact raw
pointer type, a mutable destination, matching scalar types, and an unsigned
pointer-sized count. Supported elements are native 8, 16, 32 and 64 bit
integers, Float32, Float64, Bool and Char. A record with the same layout
cannot supply this evidence. An open generic call lacks a concrete element
witness and is rejected. The generic intrinsic declaration itself uses the
same checked scalar dispatch as a single volatile access.

VBC 2.143 carries three registers in source order and the scalar width.
`VolatileCopy` preserves bit patterns and copies backwards only for an
overlapping destination above the source. A self-copy still performs the
accesses. `VolatileSet` repeats the native scalar bits. Both operations accept
null addresses for a zero count, check alignment, count and address overflow
before accessing storage, and reject a short known extent. The VM checks
tracked bridge and backing storage. LLVM uses the selected target address
width and `llvm.objectsize`. For external addresses without a known extent,
the caller must guarantee readable initialized source bytes, writable
destination storage and valid lifetimes. Volatile operations provide no
atomicity or synchronization.

## Cubical graphs and projection

VBC 2.151 adds two operations under `CubicalExtended`. `GlueEmpty` (0x34)
consumes an interval endpoint and a base value. `Unglue` (0x35) projects
the base of a live graph. Validation checks the revision and operand counts.
An older interval operation still accepts its original module revision.

The source checker requires the primitive empty face, a family over the
interval and evidence indexed by that family. The evidence fixes the base
type independently of the requested result. A persistent graph cannot
store an exclusive borrow or an affine value. Construction uses ordinary
value handoff. Projection copies structural values so mutating a projected
record cannot change the next projection. The type indices are erased,
while the graph handle survives across calls and archive loading.

The interpreter checks the packet kind, heap membership and generation.
Native lowering checks the allocation descriptor and size under the
heap registry lock before copying the payload and width. An integer,
an ordinary allocation and an ownership packet all fail as graph inputs.
There is no wall evaluation on the empty face. Neither operation provides
an introduction rule for nonempty faces or a kernel proof of univalence.

The integration tests in `verum_vbc/tests/cubical_interval.rs` cover
the published projection and mutation of record values. The native tests
in `verum_codegen/tests/cubical_interval.rs` exercise invalid handles,
endpoint checks and the high half of a wide register.
