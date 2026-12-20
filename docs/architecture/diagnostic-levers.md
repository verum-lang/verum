# Diagnostic levers: the ones whose VALUE is a pattern

Most `VERUM_*` environment variables enable a diagnostic whenever they
are present. The variables below also use their value to select names.
For some filters, `=1` selects only names containing the digit one.

```
VERUM_DUMP_VBC=1      # functions whose name contains "1" — usually none
VERUM_DUMP_VBC=       # EVERY function
VERUM_DUMP_VBC=make_  # the ones you meant
```

An empty substring matches every name, but some diagnostics explicitly
reject empty filters. Check the table before interpreting an empty trace.

## Why the silence is the expensive part

A filter that matches nothing prints nothing, and nothing is exactly
what a probe that never ran prints. The reading "the mechanism does not
fire" and the reading "I asked for names containing the digit one"
produce identical evidence, and only one of them is about the program.

`VERUM_TRACE_WANTED` is worse than silent: `=1` is rewritten to the
literal `format_debug`, so it prints a real trace about a name you did
not ask for. Output that is confidently about the wrong subject beats
no output as a way to lose an afternoon.

## The levers

`shows everything` is the value — or values — that disable the filter.

| lever | match | shows everything | filters on |
|---|---|---|---|
| `VERUM_DUMP_FN` | comma-separated substrings | empty | function name in the adapter descriptor test |
| `VERUM_DUMP_VBC` | substring | empty or `*` | function name |
| `VERUM_REPORT_AMBIENT` | substring | empty or `1` | module path |
| `VERUM_TRACE_ASSOC_WHERE` | substring | empty | receiver type text |
| `VERUM_TRACE_BARE_VARIANT` | substring | **nothing does** | variant name |
| `VERUM_TRACE_CALLBIND` | substring | empty | callee name |
| `VERUM_TRACE_CALLRES` | substring | **nothing does** | callee name |
| `VERUM_TRACE_CANON` | substring | empty, `*`, `1`, `true`, `all` | canonical path |
| `VERUM_TRACE_CONST_RESOLVE` | substring | empty or `*` | function name |
| `VERUM_TRACE_DEFTYPE` | **exact** | `1` | type key being defined |
| `VERUM_TRACE_DEREF` | substring | empty or `1` | value/type shape |
| `VERUM_TRACE_EXPORTS` | substring | empty | submodule path |
| `VERUM_TRACE_FFI_WRITEBACK` | **exact** | empty or `1` | FFI symbol index |
| `VERUM_TRACE_GETFIELD` | substring | empty or `1` | function name |
| `VERUM_TRACE_FNREG` | substring | empty | function name |
| `VERUM_TRACE_FNSCHEME` | substring | empty | declared function name |
| `VERUM_TRACE_FNTABLE` | substring | empty | function name |
| `VERUM_TRACE_FN_RESOLVE` | substring | empty or `1` | function name |
| `VERUM_TRACE_INSTANTIATE` | substring | **nothing does** | method name |
| `VERUM_TRACE_INTERNAL_ERR` | substring | empty | error text |
| `VERUM_TRACE_MOUNT_AUTH` | **exact** | `1` | bare type name |
| `VERUM_TRACE_MOUNT_SCOPED` | **exact** | `1` | bare type name |
| `VERUM_TRACE_NAMEDNORM` | substring | empty | type name or rendered type arguments |
| `VERUM_TRACE_OBJSAFE` | **exact** | `1` | protocol name |
| `VERUM_TRACE_PARAMMARK` | substring | empty or `1` | function name |
| `VERUM_TRACE_QCALL` | substring | empty or `1` | dotted call path |
| `VERUM_TRACE_PROTOCOL_DISPATCH` | substring | empty | base type name in the detailed dump (`1` selects only the summary) |
| `VERUM_TRACE_REACH_PATH` | substring | **one chain only** | first matching reachable function in name order |
| `VERUM_TRACE_REF` | substring | empty or `1` | function name |
| `VERUM_TRACE_REGISTER` | substring | empty or `1` | base or qualified function name |
| `VERUM_TRACE_RETNAME` | substring | empty | function name in the loaded archive |
| `VERUM_TRACE_SELFMUT` | substring | empty | resolved method name |
| `VERUM_TRACE_STATIC_ALIAS` | substring | **nothing does** | alias name |
| `VERUM_TRACE_STRDICE` | substring | **nothing does** | string content |
| `VERUM_TRACE_STUB` | substring | empty | type name |
| `VERUM_TRACE_TYPE_CLAIM` | **exact** | `*` only | type name |
| `VERUM_TRACE_UNDEF_FN` | substring | empty | function name |
| `VERUM_TRACE_UNDEF_VAR` | substring | **nothing does** | variable name |
| `VERUM_TRACE_UNIFY` | substring | empty | either type's shape |
| `VERUM_TRACE_UNIFY_ENTRY` | substring | empty | either type's shape |
| `VERUM_TRACE_VARIADIC_ARITY` | substring | empty or `1` | callee name |
| `VERUM_TRACE_WANTED` | substring | empty | wanted name |

Two further notes the column cannot carry:

* `VERUM_TRACE_STUB` and `VERUM_TRACE_WANTED` treat `1` as **not a
  filter** on their per-name path, while their summary lines are
  presence-gated and still print. `=1` therefore yields a PARTIAL trace
  that reads as a complete one.
* `VERUM_TRACE_TYPE_CLAIM` compares for **equality**, not containment
  (`w == "*" || w == name`). A prefix will not do; the name must match
  exactly, and an empty value matches nothing at all.

## Reading a lever's own site

The column above is derived and spot-checked, not authoritative — the
site is. Three shapes tell you which convention you are in:

```rust
name.contains(&v)              // substring; empty matches every name
v == "*" || v == name          // exact; empty matches nothing
!v.is_empty() && name.contains(&v)   // substring, and empty is REFUSED
```

## Checking the list

Run `make check-diagnostic-levers` after changing a filter. The check
reports missing entries and stale rows separately.

The scanner looks for direct environment reads and `env_var_cached!`.
It follows local bindings, match arms and closure parameters, including
borrowed strings and comma-separated lists tested with `iter().any()`.
Its search window is limited to 60 lines after the read. When a filter
passes through another function or uses a new pattern, inspect the
comparison itself and add a regression case to the scanner.
