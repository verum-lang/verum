# Verum API documentation and source navigation

## What a successful check means

A build can enforce the presence of an API description, validate local links and check parameter names. None of those operations proves that prose is true. A parser pass over an example says nothing about its result. A verification annotation records a request. Only a successful verifier with evidence tied to the same source, compiler, library and assumptions can establish a proof claim.

| Evidence | Producer | Meaning |
| --- | --- | --- |
| Declaration and location | Parser and module projection | The name and byte span belong to this source revision. |
| Coverage | Documentation collector | A public declaration has visible descriptive text outside example blocks and parameter tags. |
| Integrity | Compiler diagnostics | Local symbol links and declared parameter tags agree with the indexed API. |
| Example syntax | Explicit `verum,check` fence | The script parser accepts the example. |
| Execution | Separate test run | The test ran on the named target under its declared permissions. |
| Proof | Verification pipeline | Inspect the bound evidence and remaining assumptions. |

The last two rows require separate evidence. Documentation generation never grants either status.

## Decisions informed by other toolchains

[Rust's missing_docs lint](https://doc.rust-lang.org/rustc/lints/listing/allowed-by-default.html#missing-docs) makes public coverage a policy choice. [Rustdoc's link checks](https://doc.rust-lang.org/rustdoc/lints.html) and [item paths](https://doc.rust-lang.org/rustdoc/write-documentation/linking-to-items-by-name.html) demonstrate why a link needs declaration identity and visibility. Verum uses one collector for the compiler, API generator, linter and language server. This lets a project reject a bad local symbol reference during a build.

[C# compiler documentation checks](https://learn.microsoft.com/en-us/dotnet/csharp/language-reference/xmldoc/recommended-tags) relate parameter tags to actual names and distinguish a reference to a code element from prose. Verum separates stale tags from the decision to document every parameter. [Rust documentation tests](https://doc.rust-lang.org/rustdoc/write-documentation/documentation-tests.html) and [Zig doctests](https://ziglang.org/documentation/master/#Doctests) motivate scoped, executable examples with distinct outcomes. A developer browsing an untrusted repository must be able to inspect documentation without running examples.

## Authoring and policy

Use `//!` at the start of a module. Put `///` immediately before a declaration and its attributes. A textual `@doc` attribute is also recognized. Start with what the operation does, then give the inputs, units, error or empty cases and relevant ownership, context and target requirements. State how callers can observe failures. Describe a guarantee only if the declaration or implementation supports it. Include a small example with an observable result. Use a counterexample for a subtle precondition.

Link an unambiguous declaration in the same source file with `[visible name](#Symbol)`, or enclose the code-formatted symbol in square brackets. Members use the owner's name followed by a dot and the member name. List named inputs as `@param name description`, one per line. The Markdown parser distinguishes prose and code. A link inside a code block cannot create a reference or satisfy a documentation requirement. The syntax check applies only to a fenced block whose info string is exactly `verum,check`. No package installation, macro execution, program execution or remote link checking is part of this check.

| Scope | Default | Diagnostic | What to change |
| --- | --- | --- | --- |
| `missing_docs` | Allow | DOC001 | Add a meaningful summary above the public declaration. |
| `doc_integrity` | Warn | DOC002 | Fix an absent, private or ambiguous local link. |
| `doc_integrity` | Warn | DOC003 | Correct an unknown, repeated or malformed parameter name. |
| `missing_param_docs` | Allow | DOC004 | Describe each named parameter. |
| `doc_integrity` | Warn | DOC005 | Correct the syntax of an explicitly checked example. |
| `doc_integrity` | Warn | DOC006 | Disambiguate the canonical documentation key. |

For release CI, use `verum build -D missing_docs -D missing_param_docs -D doc_integrity`. A project can start with warnings and then deny each group independently. A stricter setting wins when a group appears at more than one severity. Keep the three effective levels in the check cache identity. Reusing a previous successful, less strict check would be a false acceptance. The compiler skips documentation policy during its own standard-library bootstrap. Qualify that source corpus separately.

## Auditing the standard library

Run the inventory from the checkout root. Use a dedicated Cargo target directory and keep the report outside the source tree.

```sh
cargo run --locked --release -p verum_compiler --example stdlib_documentation > "$OUT/stdlib-documentation.json"
```

The report records the host configuration, each source hash, the public declaration and named parameter counts, and the location of every public finding. Locations use one-based line numbers and byte columns. The standard library uses conditional declarations. Compare reports with the same configuration and inspect changes to the list of files. The inventory includes every regular `.vr` file under `core`, including files outside the default runtime archive. It counts source declarations. Re-exports and the exact surface of an installed SDK require a separate export check.

The command fails on incomplete inputs and public integrity findings. Append `-- --require-complete` before the redirect to reject missing descriptions and parameter tags as well. For either policy the report is flushed before the command reports a policy failure. Require a successful exit and a complete JSON document for a passing check. Coverage counts do not establish that an example runs or a theorem holds.

## Shared index and readers

1. The compiler supplies the parsed module, selected configuration and corresponding source. The lossless lexer identifies comment trivia. Source spans attach a block to a declaration. Ordinary comments, string literals, examples and function bodies cannot introduce extra declarations.
2. The collector retains the name span and source spelling, owner, visibility, kind, signature, named inputs, Markdown and requested verification annotations. It builds a module-local table before checking links so forward references work. A public reference cannot name a private declaration. A duplicate cannot silently select the first item.
3. The compiler maps issues back to the session's file identity and diagnostic spans. The CLI can deny issues early enough to stop object emission. The linter uses the same collector. The selected declarations can differ when a file contains conditional definitions.
4. `verum doc` reads ordinary `src/**/*.vr` files as modules. HTML, Markdown and JSON are projections of that index. The public root is `target/doc`. The private root is `target/doc-private`. A partial parse produces a failure status. DOC001 through DOC006 can appear in a successful report. Enforce the diagnostic policy with `verum build` and inspect the JSON report separately. Use an empty output directory for publication, verify the current manifest of pages and publish only a successful run with no partial pages.
5. The language server converts source byte offsets to UTF-16 only at the editor boundary. Local shadowing and explicit import identity take priority. The editor requests immutable source text from the compiler that supplied the metadata. An SDK document has a `verum-stdlib` URI with the SHA-256 of the compressed source archive as its authority. No URL in a comment grants access to the filesystem. Clients opt in, reject wrong revisions and handle the virtual document as read-only. A missing source has no invented target. Editor hovers preserve semantic information and add documentation when a unique declaration matches the source span.

## Reading coverage and links

The collector, the compiler and the cross-file lint use the same Markdown tree to recognize descriptions. A link definition, an HTML comment, a code block or a list of parameter tags alone leaves a declaration undocumented. A parameter tag starts at the beginning of a top-level paragraph line. Writing `@param` inside a link or inline example cannot document an argument. A private backing field has a separate anchor when it shares a name with a public accessor.

The JSON index and each JSON module page report the same `source_blake3` and `coverage`. The hash identifies the exact input bytes including comments and line endings. A report covers public source declarations, including members of public inline modules and methods on recognized primitive types. Adding private items to the rendering does not change that denominator. A partial parse has `coverage: null`. Always inspect the process exit status, partial flag and diagnostics before aggregating. Keep the raw counts when the denominator is zero.

Within a method, a Markdown code-reference shorthand searches its owner first. It accepts letters, digits, underscores and dots. Explicit fragments address module anchors directly. Colliding kinds receive distinct suffixes. Multiple specializations of the same kind receive a digest of their source signatures. Copy the actual anchor from the page or JSON. A key containing a hyphen needs an explicit link such as `[method](#Ticket.code-method)`. A change to the signature can change that anchor. The compiler selects conditional declarations before checking. A source inventory may include mutually exclusive definitions.

## Boundaries and release criteria

The source inventory covers named source declarations and supported members. An index of source files cannot by itself measure every effective export of a configured program. In particular, treat conditional declarations, generated APIs, inline namespaces, re-exports, extensions in separate files, overloads and declarations with no source as separate reconciliation cases. Do not infer support for a target from a host SDK's source inventory. The current local-link policy does not check arbitrary external URLs, cross-package documentation paths or free-form prose.

Before making a completeness claim for a distributed SDK, require the following evidence for **each** target and profile.

- Join the compiler's resolved public export graph to source records using package identity, canonical owner, declaration kind, monomorphization-independent signature and origin span. Keep aliases as edges. Count each declaration once and audit all exposed names separately. Compare both directions and explicitly account for omitted and synthetic records.
- Record the compiler, grammar, API schema, source archive, declaration sidecar, target features and dependency identities. Invalidate inbound links and examples when a visible signature changes. Report missing sources, stale pages, orphaned links, collisions and excluded profiles separately. Caches must agree with clean results.
- Run selected examples through an isolated test entry point. Typecheck without execution by default. Permit execution only in an explicit test job with declared capabilities, bounded CPU, memory and output, and isolated storage. Negative examples must reject with the expected diagnostic at the intended expression. A timeout, missing tool or unrelated parser error never passes a negative example.
- Keep a machine-readable coverage report with the eligible denominator, unresolved records, checks performed and exclusions. Gate newly introduced gaps against stable symbol identities and require an explicit review of exclusions. A decreasing denominator is not evidence of improvement.
- Exercise live editor navigation in a directory with no source checkout, wrong-SDK rejection, edits changing the same-length source, Unicode ranges, broken links, duplicate declarations and a missing-source SDK. Compare the bytes opened by both clients with the producing archive. Validate keyboard navigation, history, narrow views and untrusted markup. Retain rejected cases alongside successes.

Track prose quality separately through API review. A useful review asks whether a caller can choose the right operation, predict an error and understand the scope of any verification guarantee.
