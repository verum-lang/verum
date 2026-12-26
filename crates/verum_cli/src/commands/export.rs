// `verum export`: typed IR and ontology export remain available. Historical
// foreign proof renderers below are retained for rendering regression tests,
// but are not certificate generators: their collected Declaration loses the
// original statement and cannot be admitted as proof evidence (T1773).
// Foreign proof export is fail-closed before discovering or creating files.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use crate::config::Manifest;
use crate::error::{CliError, Result};
use crate::ui;
use colored::Colorize;
use verum_ast::Item;
use verum_ast::attr::{Attribute, FrameworkAttr};
use verum_ast::decl::ItemKind;
use verum_common::{List, Maybe, Text};
use verum_compiler::CompilerOptions;
use verum_compiler::pipeline::CompilationPipeline;
use verum_compiler::session::Session;

/// The target format a user can request.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExportFormat {
    Dedukti,
    Coq,
    Lean,
    /// Agda — statement-only `postulate` scaffold in `.agda` format.
    /// Each Verum declaration emits as a single-entry postulate block
    /// so per-declaration framework citations stay attached. Mirrors
    /// the admitted-proof semantics of Coq / Lean / Dedukti / Metamath.
    Agda,
    /// Metamath — statement-only axiom scaffold in `.mm` format.
    /// Proof bodies are left as proof-step placeholders
    /// (`$= ? $.`), mirroring the admitted-proof semantics of the
    /// Coq / Lean / Dedukti targets.
    Metamath,
    /// OWL 2 Functional Syntax — emits a Pellet/HermiT/Protégé-
    /// compatible `.ofn` file from the project's `@owl2_*` attribute
    /// markers (Phase 3 B5). Walks the same `Owl2Graph`
    /// shared with `audit --owl2-classify` and emits Declaration /
    /// SubClassOf / EquivalentClasses / DisjointClasses / HasKey /
    /// ObjectPropertyDomain / ObjectPropertyRange / per-characteristic
    /// flag axioms / InverseObjectProperties. BTreeMap-sorted output
    /// for byte-deterministic round-trip.
    Owl2Fs,
    /// Canonical versioned typed-AST artefact — the general
    /// external-backend seam (T0675; design:
    /// `docs/architecture/deterministic-profile-and-typed-export.md`
    /// §4). Single-file, checked-before-export, byte-deterministic.
    TypedIr,
}

impl ExportFormat {
    /// Parse the `--to <format>` CLI argument.
    pub fn parse(s: &str) -> Result<Self> {
        match s {
            "dedukti" | "dk" => Ok(Self::Dedukti),
            "coq" | "v" => Ok(Self::Coq),
            "lean" | "lean4" => Ok(Self::Lean),
            "agda" => Ok(Self::Agda),
            "metamath" | "mm" => Ok(Self::Metamath),
            "owl2-fs" | "owl2_fs" | "ofn" => Ok(Self::Owl2Fs),
            "typed-ir" | "typed_ir" | "vtir" => Ok(Self::TypedIr),
            other => Err(CliError::InvalidArgument(
                format!(
                    "unknown export format: `{}` (expected `dedukti`, \
                     `coq`, `lean`, `agda`, `metamath`, `owl2-fs`, or `typed-ir`)",
                    other
                )
                .into(),
            )),
        }
    }

    /// Canonical short name.
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Dedukti => "dedukti",
            Self::Coq => "coq",
            Self::Lean => "lean",
            Self::Agda => "agda",
            Self::Metamath => "metamath",
            Self::Owl2Fs => "owl2-fs",
            Self::TypedIr => "typed-ir",
        }
    }

    /// The file extension the emitted certificate uses.
    pub fn extension(&self) -> &'static str {
        match self {
            Self::Dedukti => "dk",
            Self::Coq => "v",
            Self::Lean => "lean",
            Self::Agda => "agda",
            Self::Metamath => "mm",
            Self::Owl2Fs => "ofn",
            Self::TypedIr => "vtir",
        }
    }
}

/// A simplified representation of a Verum-side proof body that the
/// per-target emitters can lower without re-walking the full AST.
/// Currently the M0.A pattern is the only shape recognised:
///
///  `proof { apply <name>(<args>); }`
///
/// is captured as `SimpleApply { lemma, args }` with the args rendered
/// to source-form text. Other tactic shapes (induction, cases, calc, …)
/// are recorded as `Other` so the emitters keep falling through to
/// the per-target admitted scaffold (sorry / Admitted / `?`).
#[derive(Debug, Clone)]
enum SimpleProofBody {
    /// `apply <name>(<args>);` — a single-tactic proof body. Recognised
    /// as the M0.A canonical shape. Each emitter translates this to
    /// its target syntax (`exact <name> <args>` for Lean,
    /// `apply <name>(<args>); reflexivity.` for Coq, etc.).
    SimpleApply { lemma: Text, args: Vec<Text> },
    /// Any other tactic shape — preserved as a verbatim source-form
    /// string for downstream comment / fallback rendering. Currently
    /// stored but not used by the emitters; reserved for richer
    /// translation in a future pass.
    Other,
}

/// A single declaration collected from the project's AST.
#[derive(Debug, Clone)]
struct Declaration {
    /// Keyword that introduced it — `axiom`, `theorem`, `lemma`, `corollary`.
    kind: &'static str,
    /// Declared name.
    name: Text,
    /// Relative path of the source file it came from.
    source: PathBuf,
    /// Framework attribution if the declaration carries
    /// `@framework(name, "citation")`.
    framework: Maybe<FrameworkAttr>,
    /// proof certificate, when
    /// available. Drives `ProofReplayBackend.lower(...)` so the
    /// emitted target file carries a real proof instead of
    /// `Admitted` / `sorry` / `?`. `None` when no certificate is
    /// loaded for this declaration (axioms; theorems whose proof
    /// isn't yet on-disk; bare statement-only export); the per-
    /// target emitter then falls through to the V1 admitted
    /// scaffold so the export remains compilable.
    ///
    /// V4.2 lays the wiring; V4.3+ plumbs actual certificate
    /// loading from the kernel's certificate store. Until then
    /// this field is always `None` in production paths and the
    /// behaviour matches V1 exactly.
    #[allow(dead_code)]
    certificate: Option<verum_kernel::SmtCertificate>,
    /// Captured Verum-side proof body — `None` for axioms (no proof)
    /// and for theorems whose proof shape isn't recognised. M0.A's
    /// `proof { apply X(c); }` lifts to `SimpleApply { lemma: "X",
    /// args: ["c"] }` via `extract_simple_proof_body` so the
    /// emitters can produce real per-target tactic invocations
    /// rather than `:= sorry`.
    proof_body: Option<SimpleProofBody>,
    /// V2 (M-EXPORT V2): structural CoreTerm lifted from the AST
    /// proof body via `verum_verification::lift_expr_to_core`. When
    /// present, the per-target emitters lower this through the V1
    /// `verum_codegen::proof_export::<format>::lower_term` pipeline,
    /// producing a real Lean / Coq / Agda / Dedukti / Metamath term
    /// instead of the static admitted scaffold.
    ///
    /// Populated whenever the proof body is `ProofBody::Term(expr)`
    /// or a structured proof with an extractable conclusion expression.
    /// `None` for axioms, for `ProofBody::Tactic(Apply{...})` (the
    /// SimpleApply path takes precedence — its lemma-name dispatch is
    /// closer to the user's intent than a structural CoreTerm lift),
    /// and for tactic shapes the lifter doesn't yet handle.
    core_proof: Option<verum_kernel::CoreTerm>,
}

/// Options for the `verum export` command.
pub struct ExportOptions {
    pub format: ExportFormat,
    /// Source file for single-file formats (`typed-ir`).
    pub input: Maybe<PathBuf>,
    pub output: Maybe<PathBuf>,
    /// Emit per-declaration attribution alongside the OWL 2 ontology.
    pub with_provenance: bool,
}

/// `verum export --to typed-ir <file> [-o out.vtir]` — emit the
/// canonical versioned typed-AST artefact (T0675).
///
/// The source is parsed and TYPE-CHECKED first — the artefact's
/// contract is "the checked program", so a file that does not check
/// does not export. Conversion and canonical-bytes discipline live
/// in `verum_compiler::typed_export` (the schema is the stability
/// boundary; see that module's header).
fn run_typed_ir(options: ExportOptions) -> Result<()> {
    use verum_compiler::options::VerifyMode;
    use verum_compiler::typed_export;

    let input = match &options.input {
        Maybe::Some(p) => p.clone(),
        Maybe::None => {
            return Err(CliError::InvalidArgument(
                "`--to typed-ir` exports one file: `verum export --to typed-ir <file.vr>`"
                    .into(),
            ));
        }
    };

    ui::step(&format!("Exporting typed IR for {}", input.display()));

    // 1. Check. `run_check_only` runs the full front end (parse,
    //    registration, type inference) and fails on any diagnostic.
    let check_options = CompilerOptions {
        input: input.clone(),
        verify_mode: VerifyMode::Runtime,
        check_only: true,
        ..Default::default()
    };
    let mut session = Session::new(check_options);
    let mut pipeline = CompilationPipeline::new(&mut session);
    pipeline.run_check_only().map_err(|e| {
        CliError::Custom(format!("typed-IR export requires a checking program: {}", e).into())
    })?;

    // 2. Parse again for the conversion walk (the checked module's
    //    AST; the check above guarantees it is well-typed).
    let source = std::fs::read_to_string(&input)
        .map_err(|e| CliError::Custom(format!("reading {}: {}", input.display(), e).into()))?;
    let module = verum_fast_parser::FastParser::new()
        .parse_module_str(&source, verum_common::FileId::new(0))
        .map_err(|e| CliError::Custom(format!("parse {}: {:?}", input.display(), e).into()))?;

    // 3. Convert + canonical bytes.
    let artifact = typed_export::build_typed_ir(&module);
    let bytes = typed_export::to_canonical_bytes(&artifact);

    let output_path = match options.output {
        Maybe::Some(p) => p,
        Maybe::None => input.with_extension("vtir"),
    };
    if let Some(parent) = output_path.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent).map_err(|e| {
                CliError::Custom(
                    format!("creating output directory {}: {}", parent.display(), e).into(),
                )
            })?;
        }
    }
    std::fs::write(&output_path, &bytes)
        .map_err(|e| CliError::Custom(format!("writing {}: {}", output_path.display(), e).into()))?;

    ui::success(&format!(
        "typed IR ({} v{}) → {} ({} bytes)",
        typed_export::TYPED_IR_SCHEMA,
        typed_export::TYPED_IR_VERSION,
        output_path.display(),
        bytes.len()
    ));
    Ok(())
}

/// Entry point for `verum export --to <format> [--output <path>]`.
pub fn run(options: ExportOptions) -> Result<()> {
    // The typed-IR artefact is a different pipeline entirely:
    // single file, CHECKED before export, canonical bytes. It does
    // not walk the proof-declaration surface below.
    if options.format == ExportFormat::TypedIr {
        return run_typed_ir(options);
    }
    if options.format != ExportFormat::Owl2Fs {
        return Err(CliError::FeatureNotImplemented {
            feature: Text::from(format!("source-faithful {} proof certificate export", options.format.as_str())),
            planned_version: Text::from("unassigned"),
            workaround: Text::from("The legacy renderer does not preserve the exact source statement. No output was written. Use the explicit verum-source-pi-id/1 source replay profile for supported native judgments."),
        });
    }
    ui::step("Exporting OWL 2 ontology");

    let manifest_dir = Manifest::find_manifest_dir()?;
    let vr_files = discover_vr_files(&manifest_dir, options.with_provenance)?;

    if vr_files.is_empty() {
        ui::warn("no .vr files found under the current project");
        return Ok(());
    }

    let mut declarations = Vec::new();
    let mut provenance = List::new();
    let mut owl2_graph = crate::commands::owl2::Owl2Graph::default();
    let mut skipped_files = 0usize;

    // Persistent certificate store rooted at the project's
    // `.verum/cache/certificates/` directory. Each declaration's
    // cert is loaded lazily during `collect_declaration` and stuffed
    // into Declaration.certificate so the per-target emit can hand it
    // to the proof-replay backend. Missing certs ⇒ Maybe::None ⇒
    // admitted-fallback.
    let cert_store = verum_smt::cert_store::FileSystemCertificateStore::for_project(&manifest_dir);

    for abs_path in &vr_files {
        let rel_path = abs_path
            .strip_prefix(&manifest_dir)
            .unwrap_or(abs_path)
            .to_path_buf();
        let module = match parse_file_for_export(abs_path) {
            Ok(m) => m,
            Err(error) if options.with_provenance => {
                return Err(CliError::Custom(format!(
                    "cannot collect provenance from {}: {error}",
                    rel_path.display()
                )));
            }
            Err(_) => {
                skipped_files += 1;
                continue;
            }
        };

        for item in &module.items {
            if options.with_provenance {
                if let Some((kind, name, attrs)) = declaration_header(item) {
                    // Ontology attribution needs neither an SMT certificate nor
                    // a lossy projection through a foreign proof renderer.
                    provenance.push(ProvenanceEntry {
                        kind,
                        frameworks: source_frameworks(&item.attributes, attrs, &rel_path, &name)?,
                        name,
                        source: rel_path.clone(),
                    });
                }
            } else if let Some(decl) = collect_declaration(item, &rel_path, &cert_store) {
                declarations.push(decl);
            }
            // The Owl2Fs target consumes the same parse pass — single
            // walk, two collectors. Other targets can ignore the
            // resulting graph.
            crate::commands::owl2::collect_owl2_attrs(item, &rel_path, &mut owl2_graph);
        }
    }

    let manifest_name = read_manifest_name(&manifest_dir);

    // proof-replay registry,
    // pre-populated with all 5 concrete backends per V6–V10. Each
    // emit_<target> consults this to lower SmtCertificate traces
    // into target-language tactic chains; falls back to the V1
    // admitted scaffold when no certificate is loaded.
    let replay_registry = verum_smt::proof_replay::default_registry();

    let body = match options.format {
        ExportFormat::Dedukti => emit_dedukti(&declarations, &replay_registry),
        ExportFormat::Coq => emit_coq(&declarations, &replay_registry),
        ExportFormat::Lean => emit_lean(&declarations, &replay_registry),
        ExportFormat::Agda => emit_agda(&declarations, &replay_registry),
        ExportFormat::Metamath => emit_metamath(&declarations, &replay_registry),
        ExportFormat::Owl2Fs => emit_owl2_fs(&owl2_graph, &manifest_name),
        // Handled by the early `run_typed_ir` return at the top of `run` —
        // typed-IR export consumes the type-checked module, not the
        // declaration walk above.
        ExportFormat::TypedIr => unreachable!("typed-ir handled by run_typed_ir"),
    };

    let output_path = match options.output {
        Maybe::Some(p) => p,
        Maybe::None => default_output_path(&manifest_dir, options.format),
    };

    if let Some(parent) = output_path.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent).map_err(|e| {
                CliError::Custom(
                    format!("creating output directory {}: {}", parent.display(), e).into(),
                )
            })?;
        }
    }

    std::fs::write(&output_path, &body).map_err(|e| {
        CliError::Custom(format!("writing certificate to {}: {}", output_path.display(), e).into())
    })?;

    if options.with_provenance {
        let sidecar = emit_provenance_sidecar(&provenance, options.format);
        let sidecar_path = sidecar_path_for(&output_path);
        std::fs::write(&sidecar_path, &sidecar).map_err(|e| {
            CliError::Custom(
                format!(
                    "writing provenance sidecar to {}: {}",
                    sidecar_path.display(),
                    e
                )
                .into(),
            )
        })?;
        ui::success(&format!(
            "OWL 2 ontology → {}, attribution for {} declaration(s) → {}",
            output_path.display(),
            provenance.len(),
            sidecar_path.display()
        ));
    } else {
        print_summary(options.format, &declarations, &output_path, skipped_files);
    }

    Ok(())
}

/// derive `<output>.provenance.json` from
/// `<output>` so the sidecar lands next to the ontology.
fn sidecar_path_for(main: &Path) -> PathBuf {
    let mut p = main.to_path_buf();
    let stem = p
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| "export".to_string());
    p.set_file_name(format!("{}.provenance.json", stem));
    p
}

struct ProvenanceEntry {
    kind: &'static str,
    name: Text,
    source: PathBuf,
    frameworks: List<FrameworkAttr>,
}

/// Follow the same two AST locations as `audit --coord`. A mirrored
/// attribute has the same file, byte range and payload. Identical citations
/// written twice at different offsets are two separate occurrences.
fn source_frameworks(
    outer: &[Attribute],
    inner: &[Attribute],
    file: &Path,
    name: &str,
) -> Result<List<FrameworkAttr>> {
    let mut markers = List::new();
    for (is_outer, attrs) in [(true, outer), (false, inner)] {
        for attr in attrs.iter().filter(|a| a.is_named("framework")) {
            let fw = FrameworkAttr::from_attribute(attr).ok_or_else(|| {
                CliError::Custom(format!(
                    "{} bytes {}..{}: invalid @framework on {name}, expected @framework(identifier, \"citation\")",
                    file.display(), attr.span.start, attr.span.end
                ))
            })?;
            if fw.span.is_dummy() || fw.span.start >= fw.span.end {
                return Err(CliError::Custom(format!(
                    "{}: missing @framework source range on {name}",
                    file.display()
                )));
            }
            markers.push((is_outer, fw));
        }
    }
    markers.sort_by_key(|(_, fw)| (fw.span.start, fw.span.end));
    for pair in markers.windows(2) {
        let (left, a) = &pair[0];
        let (right, b) = &pair[1];
        if a.span.file_id != b.span.file_id
            || (a.span.overlaps(b.span) && (left == right || a != b))
        {
            return Err(CliError::Custom(format!(
                "{} bytes {}..{}: ambiguous @framework source range on {name}",
                file.display(),
                b.span.start,
                b.span.end
            )));
        }
    }
    markers.dedup_by(|a, b| a.1 == b.1);
    Ok(markers.into_iter().map(|(_, fw)| fw).collect())
}

#[cfg(test)]
#[path = "../../tests/export_provenance_sidecar/mirrors.rs"]
mod provenance_mirrors;

/// Preserve the v1 wire format whenever it can represent the whole document.
/// In v2 every declaration has a list, and the singular fields are populated
/// only when the declaration has exactly one citation.
fn emit_provenance_sidecar(decls: &[ProvenanceEntry], format: ExportFormat) -> String {
    let multiple = decls.iter().any(|d| d.frameworks.len() > 1);
    let version = if multiple { 2 } else { 1 };
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"schema_version\": {version},\n"));
    out.push_str(&format!("  \"target_format\": \"{}\",\n", format.as_str()));
    out.push_str(&format!("  \"declaration_count\": {},\n", decls.len()));
    out.push_str("  \"declarations\": [\n");
    let total = decls.len();
    for (i, d) in decls.iter().enumerate() {
        out.push_str("    {\n");
        out.push_str(&format!(
            "      \"name\": \"{}\",\n",
            json_escape_export(d.name.as_str())
        ));
        out.push_str(&format!("      \"kind\": \"{}\",\n", d.kind));
        out.push_str(&format!(
            "      \"source_file\": \"{}\",\n",
            json_escape_export(&d.source.display().to_string())
        ));
        if let [fw] = d.frameworks.as_slice() {
            out.push_str(&format!(
                "      \"framework_name\": \"{}\",\n",
                json_escape_export(fw.name.as_str())
            ));
            out.push_str(&format!(
                "      \"framework_citation\": \"{}\",\n",
                json_escape_export(fw.citation.as_str())
            ));
        } else {
            out.push_str("      \"framework_name\": null,\n");
            out.push_str("      \"framework_citation\": null,\n");
        }
        if multiple {
            out.push_str("      \"frameworks\": [");
            for (index, fw) in d.frameworks.iter().enumerate() {
                if index > 0 {
                    out.push_str(", ");
                }
                out.push_str(&format!(
                    "{{\"name\": \"{}\", \"citation\": \"{}\"}}",
                    json_escape_export(fw.name.as_str()),
                    json_escape_export(fw.citation.as_str())
                ));
            }
            out.push_str("],\n");
        }
        out.push_str("      \"discharge_strategy\": \"statement_only\",\n");
        out.push_str("      \"obligation_hash\": null,\n");
        out.push_str("      \"proof_term\": null\n");
        out.push_str(if i + 1 == total {
            "    }\n"
        } else {
            "    },\n"
        });
    }
    out.push_str("  ]\n");
    out.push_str("}\n");
    out
}

fn json_escape_export(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out
}

// -----------------------------------------------------------------------------
// Walking the project AST
// -----------------------------------------------------------------------------

fn discover_vr_files(root: &Path, with_provenance: bool) -> Result<List<PathBuf>> {
    let mut out = List::new();
    for entry in walkdir::WalkDir::new(root)
        .follow_links(false)
        .into_iter()
        .filter_entry(|e| {
            // Like audit --coord, filter descendants, never the manifest root.
            if e.depth() == 0 {
                return true;
            }
            let name = e.file_name().to_string_lossy();
            !name.starts_with('.') && name != "target" && name != "node_modules"
        })
    {
        let entry = match entry {
            Ok(e) => e,
            Err(error) if with_provenance => {
                return Err(CliError::Custom(format!(
                    "cannot discover sources for provenance: {error}"
                )));
            }
            Err(_) => continue,
        };
        if entry.file_type().is_file() && entry.path().extension().map_or(false, |e| e == "vr") {
            out.push(entry.into_path());
        }
    }
    Ok(out)
}

fn parse_file_for_export(path: &Path) -> std::result::Result<verum_ast::Module, String> {
    let mut options = CompilerOptions::default();
    options.input = path.to_path_buf();
    let mut session = Session::new(options);
    let file_id = session
        .load_file(path)
        .map_err(|e| format!("load: {}", e))?;
    let mut pipeline = CompilationPipeline::new_check(&mut session);
    pipeline
        .phase_parse(file_id)
        .map_err(|e| format!("parse: {}", e))
}

fn declaration_header(item: &Item) -> Maybe<(&'static str, Text, &List<Attribute>)> {
    Some(match &item.kind {
        ItemKind::Theorem(decl) => ("theorem", decl.name.name.clone(), &decl.attributes),
        ItemKind::Lemma(decl) => ("lemma", decl.name.name.clone(), &decl.attributes),
        ItemKind::Corollary(decl) => ("corollary", decl.name.name.clone(), &decl.attributes),
        ItemKind::Axiom(decl) => ("axiom", decl.name.name.clone(), &decl.attributes),
        _ => return None,
    })
}

fn collect_declaration(
    item: &Item,
    rel_path: &Path,
    cert_store: &dyn verum_smt::cert_store::CertificateStore,
) -> Option<Declaration> {
    let (kind, name, decl_attrs) = declaration_header(item)?;

    // Framework attribution: check both the item's outer attributes
    // and the inner decl.attributes — the parser can place the
    // marker on either.
    let framework = first_framework(&item.attributes).or_else(|| first_framework(decl_attrs));

    // Try to load a persisted SmtCertificate for this declaration.
    // Missing certs surface as `None`; the per-target emit then falls
    // through to the admitted scaffold via `replay_or_admitted`.
    // Axioms never have certs (they're postulates, not derivations);
    // theorems/lemmas/corollaries opt into proof-replay by having a
    // cert on disk.
    let certificate = match cert_store.load(name.as_str()) {
        verum_common::Maybe::Some(c) => Some(c),
        verum_common::Maybe::None => None,
    };

    // Try to capture the verum-side proof body in a shape the per-
    // target emitters can lower (M0.D). Currently only the M0.A
    // single-`apply` form is recognised; richer shapes fall through
    // to the per-target admitted scaffold.
    let proof_body = match &item.kind {
        ItemKind::Theorem(decl) | ItemKind::Lemma(decl) | ItemKind::Corollary(decl) => {
            extract_simple_proof_body(&decl.proof)
        }
        _ => None,
    };

    // V2 (M-EXPORT V2): structurally lift the proof body to a
    // CoreTerm so the per-target emitters can call into the V1
    // proof_export lowerers. The SimpleApply path above takes
    // precedence on tactic-shaped proofs because its lemma-name
    // dispatch matches the user's source intent; CoreTerm lifting
    // catches Term-shaped proofs and structured-proof conclusions
    // that the simple-apply matcher doesn't recognise.
    let core_proof = match &item.kind {
        ItemKind::Theorem(decl) | ItemKind::Lemma(decl) | ItemKind::Corollary(decl) => {
            extract_core_proof_term(&decl.proof)
        }
        _ => None,
    };

    Some(Declaration {
        kind,
        name,
        source: rel_path.to_path_buf(),
        framework,
        certificate,
        proof_body,
        core_proof,
    })
}

/// V2: lift a Verum-side proof body to a `verum_kernel::CoreTerm`
/// via `verum_verification::lift_expr_to_core`. Returns `None` for
/// axioms / missing proof bodies, and falls through structured
/// proofs that don't have an extractable conclusion expression.
///
/// The lift is conservative: variants the lifter doesn't recognise
/// surface as `CoreTerm::Var("<unsupported-expr>")`, which the
/// proof_export lowerers in turn render as `sorry` / `Admitted` /
/// `?` — i.e. a graceful degradation, not a panic.
fn extract_core_proof_term(body: &Maybe<verum_ast::ProofBody>) -> Option<verum_kernel::CoreTerm> {
    use verum_ast::ProofBody;
    let body = match body {
        Maybe::Some(b) => b,
        Maybe::None => return None,
    };
    match body {
        ProofBody::Term(expr) => Some(verum_verification::kernel_recheck::lift_expr_to_core(
            expr.as_ref(),
        )),
        ProofBody::Structured(s) => {
            // Try the conclusion's tactic-target if it's a Have / Show /
            // Suffices step — those carry an Expr proposition that
            // represents the conclusion. We pick the LAST step's
            // proposition as the closest to the structural conclusion.
            use verum_ast::ProofStepKind;
            let last_step_expr = s.steps.iter().rev().find_map(|step| match &step.kind {
                ProofStepKind::Have { proposition, .. }
                | ProofStepKind::Show { proposition, .. }
                | ProofStepKind::Suffices { proposition, .. } => Some(proposition.as_ref()),
                _ => None,
            });
            last_step_expr.map(verum_verification::kernel_recheck::lift_expr_to_core)
        }
        // Tactic-only and ByMethod proofs don't carry a structural
        // CoreTerm — they're imperative scripts. The SimpleApply
        // path in extract_simple_proof_body already handles the
        // `apply X(args)` case; everything else falls through to
        // the admitted scaffold.
        _ => None,
    }
}

/// Recognise the M0.A `proof { apply <name>(<args>); }` shape and
/// lift it to a `SimpleProofBody::SimpleApply { lemma, args }`. Any
/// other tactic shape returns `Some(SimpleProofBody::Other)` so the
/// per-target emitter can decide whether to render it as a comment
/// or fall back to the admitted scaffold; absent proof bodies (axioms,
/// missing `proof { ... }` block) return `None`.
fn extract_simple_proof_body(body: &Maybe<verum_ast::ProofBody>) -> Option<SimpleProofBody> {
    use verum_ast::pretty::format_expr;
    use verum_ast::{ProofBody, ProofStepKind, TacticExpr};
    let body = match body {
        Maybe::Some(b) => b,
        Maybe::None => return None,
    };
    let tactic = match body {
        ProofBody::Tactic(t) => t,
        ProofBody::Structured(s) => {
            // M0.A canonical shape: structured proof with one Tactic
            // step (the `apply ...;` line) and no conclusion. Anything
            // else is recorded as Other.
            let mut iter = s.steps.iter();
            let only_step = iter.next();
            let extra = iter.next();
            if extra.is_some() || matches!(s.conclusion, Maybe::Some(_)) {
                return Some(SimpleProofBody::Other);
            }
            match only_step {
                Some(step) => match &step.kind {
                    ProofStepKind::Tactic(t) => t,
                    _ => return Some(SimpleProofBody::Other),
                },
                None => return Some(SimpleProofBody::Other),
            }
        }
        _ => return Some(SimpleProofBody::Other),
    };
    match tactic {
        TacticExpr::Apply { lemma, args } => {
            // Strip Verum's relative-mount prefix (e.g.
            // `super.super.super.msfs.five_axis.msfs_theorem_7_1_horizontal`
            // → `msfs_theorem_7_1_horizontal`). External proof
            // assistants don't understand `super.` qualifiers; the
            // basename suffices because the corpus uses globally
            // unique theorem names.
            //
            // The lemma expression may pretty-print as a full call —
            // `msfs_theorem_5_1_afnt_alpha(candidate)` — when the AST
            // models `apply f(x)` as Apply{lemma: Call(f, x)}. Verum
            // call syntax is not valid in any target assistant, so
            // truncate at the first '(' and keep only the name; the
            // argument identifiers are Verum-side witnesses that do
            // not exist in the statement-level certificate anyway.
            let lemma_raw = format_expr(lemma);
            let lemma_name = lemma_raw
                .as_str()
                .split('(')
                .next()
                .unwrap_or(lemma_raw.as_str())
                .trim();
            let lemma_text = Text::from(strip_module_qualifier(lemma_name));
            let arg_texts: Vec<Text> = args
                .iter()
                .map(|a| Text::from(strip_module_qualifier(format_expr(a).as_str())))
                .collect();
            Some(SimpleProofBody::SimpleApply {
                lemma: lemma_text,
                args: arg_texts,
            })
        }
        _ => Some(SimpleProofBody::Other),
    }
}


/// Comment-safe rendering of interpolated metadata (theorem names,
/// framework citations, paths) for block-comment formats. A citation
/// like `T-2f**)` contains `*)` and closes a Coq comment early
/// (observed: "illegal begin of vernac" on the Diakrisis 136.T
/// citation); Dedukti's `(; … ;)` has the same failure mode with
/// `;)`. Newlines are flattened for the line-comment formats too.
fn comment_safe_coq(s: &str) -> String {
    s.replace("*)", "* )").replace("(*", "( *").replace('\n', " ")
}

fn comment_safe_dedukti(s: &str) -> String {
    s.replace(";)", "; )").replace("(;", "( ;").replace('\n', " ")
}

fn comment_safe_line(s: &str) -> String {
    s.replace('\n', " ")
}

/// Strip a Verum relative-mount qualifier from a name expression so
/// it lands in target-assistant-acceptable form. Verum's
/// `super.<segment>.<segment>.X` lifts X out of a parent module; the
/// translation drops every `super.<segment>.` prefix because external
/// assistants don't have an equivalent of relative mount paths and
/// the corpus's theorem names are globally unique by convention.
fn strip_module_qualifier(s: &str) -> String {
    if let Some(idx) = s.rfind('.') {
        s[idx + 1..].to_string()
    } else {
        s.to_string()
    }
}

/// Lower a `SimpleProofBody` to a Lean-syntax body following
/// `theorem X : Prop ` (the prefix is appended by the caller). For
/// the `SimpleApply` form, emit `:= <lemma> <args>` (term-style
/// application); for `Other` / `None` fall through to `:= sorry`.
fn lean_body_for_proof(proof: &Option<SimpleProofBody>) -> String {
    match proof {
        Some(SimpleProofBody::SimpleApply { lemma, args }) => {
            let mut s = String::from(":= ");
            s.push_str(lemma.as_str());
            for a in args {
                s.push(' ');
                s.push_str(a.as_str());
            }
            s
        }
        _ => String::from(":= sorry"),
    }
}

/// Lower a `SimpleProofBody` to a Coq-syntax body following
/// `Theorem X : Prop.` (the prefix is appended by the caller). For
/// the `SimpleApply` form, emit `Proof. apply <lemma>; reflexivity. Qed.`;
/// for `Other` / `None` fall through to `Admitted.`.
fn coq_body_for_proof(proof: &Option<SimpleProofBody>) -> String {
    match proof {
        Some(SimpleProofBody::SimpleApply { lemma, args }) => {
            let mut s = String::from("Proof. apply ");
            s.push_str(lemma.as_str());
            for a in args {
                s.push(' ');
                s.push_str(a.as_str());
            }
            s.push_str(". Qed.");
            s
        }
        _ => String::from("Admitted."),
    }
}

// -----------------------------------------------------------------------------
// V2 (M-EXPORT V2): CoreTerm-driven body emitters. Each per-target helper
// runs the V1 `verum_codegen::proof_export::<format>::lower_term` on the
// captured proof CoreTerm, returning a target-specific body string. The
// `_for_decl` family is the canonical surface called by emit_<format> —
// it consults SimpleApply first (M0.D shape; closer to user intent),
// then the CoreTerm path , then admitted fallback.
// -----------------------------------------------------------------------------

fn lean_body_for_decl(d: &Declaration, emitted: &std::collections::HashSet<String>) -> String {
    if let Some(body) = lean_body_from_simple(&d.proof_body, emitted) {
        return body;
    }
    #[cfg(feature = "embedded-aot")]
    if let Some(t) = &d.core_proof {
        let lowered = verum_codegen::proof_export::lean::lower_term(t);
        // CoreTerm lifter returns `<unsupported-expr>` / `<lit>` /
        // `<empty-block>` / `<empty-match>` for unrecognised AST
        // shapes; fall through to sorry rather than emit those.
        if !is_lifter_placeholder(&lowered) {
            return format!(":= {}", lowered);
        }
    }
    String::from(":= sorry")
}

fn coq_body_for_decl(d: &Declaration, emitted: &std::collections::HashSet<String>) -> String {
    if let Some(body) = coq_body_from_simple(&d.proof_body, emitted) {
        return body;
    }
    #[cfg(feature = "embedded-aot")]
    if let Some(t) = &d.core_proof {
        let lowered = verum_codegen::proof_export::coq::lower_term(t);
        if !is_lifter_placeholder(&lowered) {
            // Coq term-mode definition — fits the Theorem/Definition surface.
            return format!("Proof. exact ({}). Qed.", lowered);
        }
    }
    String::from("Admitted.")
}

fn agda_body_for_decl(d: &Declaration) -> String {
    if let Some(body) = agda_body_from_simple(&d.proof_body) {
        return body;
    }
    #[cfg(feature = "embedded-aot")]
    if let Some(t) = &d.core_proof {
        let lowered = verum_codegen::proof_export::agda::lower_term(t);
        if !is_lifter_placeholder(&lowered) {
            return format!("= {}", lowered);
        }
    }
    String::from("= ?")
}

fn dedukti_body_for_decl(d: &Declaration, emitted: &std::collections::HashSet<String>) -> String {
    if let Some(body) = dedukti_body_from_simple(&d.proof_body, emitted) {
        return body;
    }
    #[cfg(feature = "embedded-aot")]
    if let Some(t) = &d.core_proof {
        let lowered = verum_codegen::proof_export::dedukti::lower_term(t);
        if !is_lifter_placeholder(&lowered) {
            // Dedukti uses `:=` for definitions ending with `.`.
            return format!(":= {}", lowered);
        }
    }
    // No body — caller emits the bare statement form `<name> : <ty>.`
    String::new()
}

fn metamath_body_for_decl(d: &Declaration) -> String {
    if let Some(body) = metamath_body_from_simple(&d.proof_body) {
        return body;
    }
    #[cfg(feature = "embedded-aot")]
    if let Some(t) = &d.core_proof {
        let lowered = verum_codegen::proof_export::metamath::lower_term(t);
        if !is_lifter_placeholder(&lowered) {
            // Metamath proof block: comment-form pinning the
            // label-form CoreTerm body. V2: full $p ... $. proof
            // chains land via the substitution-graph emitter.
            return format!("$( label-form: {} $)", lowered);
        }
    }
    String::new()
}

/// SimpleApply → Lean body (extracted from `lean_body_for_proof` so
/// it can be composed with the V2 CoreTerm path). Returns `None`
/// when SimpleApply isn't applicable.
fn lean_body_from_simple(
    proof: &Option<SimpleProofBody>,
    emitted: &std::collections::HashSet<String>,
) -> Option<String> {
    if let Some(SimpleProofBody::SimpleApply { lemma, args: _ }) = proof {
        // Statement-level Prop scaffold: the referenced lemma is
        // itself `: Prop`, so a bare term reference discharges the
        // goal. Verum argument identifiers don't exist in the
        // certificate and are dropped. Lean 4 also rejects forward
        // references, so a not-yet-emitted lemma degrades to `sorry`
        // with the provenance kept in a comment.
        let target = mangle(lemma);
        if emitted.contains(&target) {
            return Some(format!(":= {}", target));
        }
        return Some(format!(
            ":= sorry -- via {} (forward reference at statement level)",
            target
        ));
    }
    None
}

/// SimpleApply → Coq body. Every exported statement is the `Prop`
/// scaffold `Theorem X : Prop.`, so the referenced lemma (itself of
/// type `Prop`) discharges the goal by `exact` — `apply` with Verum
/// argument identifiers is neither valid Coq nor meaningful at
/// statement level. `emitted` guards declaration order: Coq rejects
/// forward references, so a lemma not yet emitted in this file
/// degrades to an `Admitted.` scaffold that keeps the provenance in
/// a comment instead of failing `coqc` outright.
fn coq_body_from_simple(
    proof: &Option<SimpleProofBody>,
    emitted: &std::collections::HashSet<String>,
) -> Option<String> {
    if let Some(SimpleProofBody::SimpleApply { lemma, args: _ }) = proof {
        let target = mangle(lemma);
        if emitted.contains(&target) {
            return Some(format!("Proof. exact {}. Qed.", target));
        }
        return Some(format!(
            "(* via {} — forward reference at statement level *)\nAdmitted.",
            target
        ));
    }
    None
}

fn agda_body_from_simple(proof: &Option<SimpleProofBody>) -> Option<String> {
    if let Some(SimpleProofBody::SimpleApply { lemma, args }) = proof {
        let mut s = String::from("= ");
        s.push_str(lemma.as_str());
        for a in args {
            s.push(' ');
            s.push_str(a.as_str());
        }
        return Some(s);
    }
    None
}

fn dedukti_body_from_simple(
    proof: &Option<SimpleProofBody>,
    emitted: &std::collections::HashSet<String>,
) -> Option<String> {
    if let Some(SimpleProofBody::SimpleApply { lemma, args: _ }) = proof {
        // Dedukti is strictly declare-before-use and the certificate
        // carries only this corpus's declarations — a lemma that is
        // not (yet) in the file (stdlib-side name or forward
        // reference) cannot be referenced; the caller then emits the
        // bare statement form. Verum argument identifiers do not
        // exist in the certificate and are dropped (statement-level
        // Prop scaffold, same as the Coq/Lean lowerings).
        let target = mangle(lemma);
        if emitted.contains(&target) {
            return Some(format!(":= {}", target));
        }
        return None;
    }
    None
}

fn metamath_body_from_simple(proof: &Option<SimpleProofBody>) -> Option<String> {
    if let Some(SimpleProofBody::SimpleApply { lemma, args }) = proof {
        let mut s = String::from("$( apply: ");
        s.push_str(lemma.as_str());
        for a in args {
            s.push(' ');
            s.push_str(a.as_str());
        }
        s.push_str(" $)");
        return Some(s);
    }
    None
}

/// `lift_expr_to_core` returns `<unsupported-expr>` etc. as a
/// placeholder Var when the AST shape isn't recognised. Detecting
/// these lets the V2 CoreTerm path fall through to the admitted
/// scaffold rather than emit a meaningless term.
fn is_lifter_placeholder(s: &str) -> bool {
    s.contains("<unsupported")
        || s.contains("<empty-")
        || s.contains("<lit>")
        || s.contains("<path>")
}

/// apply the proof-replay
/// registry to a declaration. Returns the lowered tactic source on
/// success; falls back to the per-target admitted shape when no
/// certificate is loaded for the declaration.
fn replay_or_admitted(
    registry: &verum_smt::proof_replay::ProofReplayRegistry,
    target: &str,
    decl: &Declaration,
    admitted_default: &str,
) -> String {
    let cert = match &decl.certificate {
        Some(c) => c,
        None => return admitted_default.to_string(),
    };
    let backend = match registry.get(target) {
        Some(b) => b,
        None => return admitted_default.to_string(),
    };
    let header = verum_smt::proof_replay::DeclarationHeader {
        name: decl.name.clone(),
        kind: verum_smt::proof_replay::DeclKind::from_str(decl.kind)
            .unwrap_or(verum_smt::proof_replay::DeclKind::Theorem),
        framework: match &decl.framework {
            Maybe::Some(fw) => Some(verum_smt::proof_replay::FrameworkRef {
                name: fw.name.clone(),
                citation: fw.citation.clone(),
            }),
            Maybe::None => None,
        },
    };
    match backend.lower(cert, &header) {
        Ok(tactic) => tactic.source,
        Err(_) => admitted_default.to_string(),
    }
}

fn first_framework(attrs: &List<verum_ast::attr::Attribute>) -> Maybe<FrameworkAttr> {
    for attr in attrs.iter() {
        if !attr.is_named("framework") {
            continue;
        }
        if let Maybe::Some(fw) = FrameworkAttr::from_attribute(attr) {
            return Maybe::Some(fw);
        }
    }
    Maybe::None
}

// -----------------------------------------------------------------------------
// Framework-lineage → target-library mapping
//

// When a `@framework(<lineage>, "...")` marker has a known mapping in a
// target ecosystem, the exporter emits the corresponding `import` /
// `Require` / dependency stanza so the resulting file is ready to check
// against the target assistant's standard library. Unmapped lineages
// fall through to the plain-axiom scaffolding (current MVP behaviour)
// and are flagged in the output as comments so reviewers see the
// missing hook.
//

// The table is intentionally small and curated — stdlib "standard
// six-pack" plus a handful of widely-cited foundations.
// User-authored packages extend this by shipping a `@lineage_map`
// attribute on their `@framework` declarations (Phase 3 work).
// -----------------------------------------------------------------------------

/// Dependency stanza for a specific exporter target.
#[derive(Debug, Clone, Copy)]
struct LineageImport {
    lean: Option<&'static str>,
    coq: Option<&'static str>,
    dedukti: Option<&'static str>,
    metamath: Option<&'static str>,
    agda: Option<&'static str>,
}

/// Curated map from Verum framework lineage slug → target-ecosystem
/// dependency stanza. Ordering: lineage slug alphabetical for
/// deterministic output.
const LINEAGE_IMPORTS: &[(&str, LineageImport)] = &[
    (
        "arnold_mather",
        LineageImport {
            // Not yet mapped to any mainstream library; emitted as
            // plain axiom with citation comment.
            lean: None,
            coq: None,
            dedukti: None,
            metamath: None,
            agda: None,
        },
    ),
    (
        "baez_dolan",
        LineageImport {
            lean: Some("import Mathlib.CategoryTheory.Monoidal.Category"),
            coq: Some("Require Import Category.Category.CategoryTheory."),
            dedukti: None,
            metamath: None,
            agda: Some("open import Categories.Category"),
        },
    ),
    (
        "connes_reconstruction",
        LineageImport {
            lean: Some("import Mathlib.Analysis.NormedSpace.OperatorNorm"),
            coq: None,
            dedukti: None,
            metamath: None,
            agda: None,
        },
    ),
    (
        // meta-classifier framework. The Diakrisis
        // package fixes the canonical-primitive coordinate system
        // (Articulation/Enactment Morita-duality, dual no-go,
        // dual gauge-surjection kernel, dual-primitive initial-
        // object). It does not have a single mainstream Coq /
        // Agda / Lean / Dedukti / Metamath analogue: it's a
        // metaclassification framework, not a theorem library.
        // We emit citation comments only — downstream auditors
        // recognise `diakrisis` as the meta-classifier and don't
        // expect a target-library import.
        "diakrisis",
        LineageImport {
            lean: None,
            coq: None,
            dedukti: None,
            metamath: None,
            agda: None,
        },
    ),
    (
        "lurie_htt",
        LineageImport {
            lean: Some("import Mathlib.CategoryTheory.Category.Basic"),
            coq: Some("Require Import Category.Theory.Category."),
            dedukti: None,
            metamath: None,
            agda: Some("open import Categories.Category"),
        },
    ),
    (
        // OWL 2 Functional Syntax. Coq HOL-Light has
        // an OWL 2 fragment via the Coq-DL workspace; Lean 4 has
        // an experimental DescriptionLogic library; mainstream
        // Agda / Dedukti / Metamath have no DL libraries.
        "owl2_fs",
        LineageImport {
            lean: None,
            coq: None,
            dedukti: None,
            metamath: None,
            agda: None,
        },
    ),
    (
        "petz_classification",
        LineageImport {
            lean: Some("import Mathlib.Analysis.InnerProductSpace.Basic"),
            coq: None,
            dedukti: None,
            metamath: None,
            agda: None,
        },
    ),
    (
        "schreiber_dcct",
        LineageImport {
            // added Coq HoTT modality + Agda cubical
            // for the cohesive triple-adjunction ∫ ⊣ ♭ ⊣ ♯.
            lean: Some("import Mathlib.CategoryTheory.Sites.Sheaf"),
            coq: Some("Require Import HoTT.Modalities.Modality."),
            dedukti: None,
            metamath: None,
            agda: Some("open import Cubical.Modalities.Everything"),
        },
    ),
    (
        "univalence",
        LineageImport {
            lean: Some("import Mathlib.Logic.Equiv.Defs"),
            coq: Some("Require Import HoTT.Univalence."),
            dedukti: None,
            metamath: None,
            agda: Some("open import Cubical.Foundations.Univalence"),
        },
    ),
];

/// Look up a lineage's target-library dependency stanza, if any.
fn lineage_import(lineage: &str) -> Option<&'static LineageImport> {
    LINEAGE_IMPORTS
        .iter()
        .find(|(slug, _)| *slug == lineage)
        .map(|(_, li)| li)
}

/// Collect every distinct framework lineage appearing in `decls` —
/// used to emit the per-file import header.
fn distinct_lineages(decls: &[Declaration]) -> Vec<Text> {
    let mut seen = std::collections::BTreeSet::new();
    for d in decls {
        if let Maybe::Some(fw) = &d.framework {
            seen.insert(fw.name.clone());
        }
    }
    seen.into_iter().collect()
}

// -----------------------------------------------------------------------------
// Dedukti emitter
// -----------------------------------------------------------------------------

fn emit_dedukti(
    decls: &[Declaration],
    replay_registry: &verum_smt::proof_replay::ProofReplayRegistry,
) -> String {
    let mut out = String::new();
    out.push_str("(; Exported by `verum export --to dedukti`. ;)\n");
    out.push_str(
        "(; .1: theorem proofs lowered via DeduktiProofReplay\n\
        when SmtCertificates are loaded; otherwise admitted comment marker. ;)\n\n",
    );
    out.push_str("Prop : Type.\n\n");

    let by_framework = group_by_framework(decls);
    // Declare-before-use tracking (same as emit_coq/emit_lean):
    // Dedukti rejects references to names not yet declared in the
    // file, and stdlib-side lemma names are not in the certificate
    // at all — such theorems fall back to the bare statement form.
    let mut emitted: std::collections::HashSet<String> = std::collections::HashSet::new();
    for (framework_key, group) in &by_framework {
        if let Some(fw) = framework_key {
            out.push_str(&format!("(; ---- framework: {} ---- ;)\n", fw.as_str()));
        } else {
            out.push_str("(; ---- no framework attribution ---- ;)\n");
        }
        for d in group {
            if let Maybe::Some(fw) = &d.framework {
                out.push_str(&format!(
                    "(; {} — {} — {} :: {} ;)\n",
                    d.kind,
                    comment_safe_dedukti(fw.name.as_str()),
                    comment_safe_dedukti(fw.citation.as_str()),
                    d.source.display(),
                ));
            } else {
                out.push_str(&format!("(; {} :: {} ;)\n", d.kind, d.source.display(),));
            }
            // Dedukti uses term-style proof
            // assignment: `def name : Prop := <term>.` for theorems
            // with a lowered body, `name : Prop.` (axiom form) for
            // postulates without a body.
            match d.kind {
                "axiom" => {
                    out.push_str(&format!("{} : Prop.\n\n", mangle(&d.name)));
                    emitted.insert(mangle(&d.name));
                }
                _ => {
                    // V2 decision tree:
                    //  1. SMT-replay via DeduktiProofReplay (cert-loaded)
                    //  2. SimpleApply (M0.D) → CoreTerm lower (M-EXPORT V2)
                    //  3. Admitted comment marker.
                    let proof = replay_or_admitted(replay_registry, "dedukti", d, "(; admitted ;)");
                    if proof.starts_with("(;") {
                        // No replay hit; try V2 decl-aware path.
                        let v2_body = dedukti_body_for_decl(d, &emitted);
                        if v2_body.is_empty() {
                            out.push_str(&format!("{} : Prop. {}\n\n", mangle(&d.name), proof));
                        } else {
                            out.push_str(&format!(
                                "def {} : Prop {}.\n\n",
                                mangle(&d.name),
                                v2_body
                            ));
                        }
                        emitted.insert(mangle(&d.name));
                    } else {
                        // Lowered λΠ-term — emit as a `def`.
                        out.push_str(&format!("def {} : Prop := {}.\n\n", mangle(&d.name), proof));
                        emitted.insert(mangle(&d.name));
                    }
                }
            }
        }
    }
    out
}

// -----------------------------------------------------------------------------
// Coq emitter
// -----------------------------------------------------------------------------

fn emit_coq_imports(decls: &[Declaration], out: &mut String) {
    let lineages = distinct_lineages(decls);
    if lineages.is_empty() {
        return;
    }
    let mut import_lines: Vec<&'static str> = Vec::new();
    let mut unmapped: Vec<&str> = Vec::new();
    for l in &lineages {
        match lineage_import(l.as_str()).and_then(|li| li.coq) {
            Some(stanza) if !import_lines.contains(&stanza) => import_lines.push(stanza),
            Some(_) => {}
            None => unmapped.push(l.as_str()),
        }
    }
    for line in &import_lines {
        out.push_str(line);
        out.push('\n');
    }
    if !import_lines.is_empty() {
        out.push('\n');
    }
    for u in &unmapped {
        out.push_str(&format!(
            "(* note: framework lineage `{u}` has no Coq-library mapping \
             yet; emitted as opaque axiom. *)\n"
        ));
    }
    if !unmapped.is_empty() {
        out.push('\n');
    }
}

fn emit_coq(
    decls: &[Declaration],
    replay_registry: &verum_smt::proof_replay::ProofReplayRegistry,
) -> String {
    let mut out = String::new();
    out.push_str("(* Exported by `verum export --to coq`. *)\n");
    out.push_str(
        "(* theorem proofs lowered via CoqProofReplay\n\
        when SmtCertificates are loaded; otherwise admitted scaffold. *)\n\n",
    );

    // framework-lineage → Coq-library mapping.
    emit_coq_imports(decls, &mut out);

    let by_framework = group_by_framework(decls);
    // Declaration-order tracking for the SimpleApply lowering: Coq
    // rejects forward references, so `exact <lemma>` is emitted only
    // for lemmas already present earlier in this file.
    let mut emitted: std::collections::HashSet<String> = std::collections::HashSet::new();
    for (framework_key, group) in &by_framework {
        if let Some(fw) = framework_key {
            out.push_str(&format!("(* ==== framework: {} ==== *)\n", fw.as_str()));
        } else {
            out.push_str("(* ==== no framework attribution ==== *)\n");
        }
        for d in group {
            if let Maybe::Some(fw) = &d.framework {
                out.push_str(&format!(
                    "(* {} — {} — {} :: {} *)\n",
                    d.kind,
                    comment_safe_coq(fw.name.as_str()),
                    comment_safe_coq(fw.citation.as_str()),
                    d.source.display(),
                ));
            }
            match d.kind {
                "axiom" => {
                    out.push_str(&format!("Axiom {} : Prop.\n\n", mangle(&d.name)));
                    emitted.insert(mangle(&d.name));
                }
                _ => {
                    // Three-step decision (M0.D Phase 1.5, mirror of
                    // emit_lean): cert replay first, then verum-side
                    // M0.A simple-apply translation, then admitted
                    // scaffold.
                    let replayed =
                        replay_or_admitted(replay_registry, "coq", d, "Proof. Admitted.");
                    let proof_body = if replayed != "Proof. Admitted." {
                        replayed
                    } else {
                        coq_body_for_decl(d, &emitted)
                    };
                    out.push_str(&format!(
                        "Theorem {} : Prop.\n{}\n\n",
                        mangle(&d.name),
                        proof_body
                    ));
                    emitted.insert(mangle(&d.name));
                }
            }
        }
    }
    out
}

// -----------------------------------------------------------------------------
// Lean emitter
// -----------------------------------------------------------------------------

/// Emit a Metamath (.mm) certificate.
///
/// Metamath is "axiom system + proof step language". Statements are
/// declared with `$a` (axiom) / `$p ... $.` (provable), and every
/// statement must name its free variables in a `$v` line and provide
/// a constant-typing header. For a Verum export that carries only
/// statements (proofs admitted), we emit:
///
///  $c wff |- $. — constant declarations
///  $v x y z $. — placeholder variables
///  ax-<name> $a wff <stmt> $. — for axioms
///  th-<name> $p wff <stmt> $= ? $. — for theorems (proof placeholder `?`)
///
/// Framework citations ride along as `$( comment $)` blocks so the
/// trusted boundary is visible. The `?` proof-step token is
/// Metamath's own placeholder for "proof not yet supplied" — tools
/// like `mmverify.py` accept it as an unchecked scaffold. This
/// mirrors the admitted-proof semantics of the Coq / Lean / Dedukti
/// emitters: the statement is authoritative, the proof step is a
/// follow-up that per-backend SMT replay will fill in.
fn emit_metamath(
    decls: &[Declaration],
    replay_registry: &verum_smt::proof_replay::ProofReplayRegistry,
) -> String {
    let mut out = String::new();
    out.push_str("$( Exported by `verum export --to metamath`. $)\n");
    out.push_str(
        "$( .1: theorem proof steps lowered via\n\
         MetamathProofReplay when SmtCertificates are loaded; otherwise\n\
         `?` placeholder accepted by mmverify.py as unchecked scaffold. $)\n\n",
    );

    // Constant + variable declarations. Kept minimal — Verum's
    // richer dependent statements lower to `wff` here; a faithful
    // type-preserving encoding is a follow-up that needs a Metamath
    // metatheory shared across the whole project.
    out.push_str("$c wff |- $.\n");
    out.push_str("$v x y z $.\n\n");

    let by_framework = group_by_framework(decls);
    for (framework_key, group) in &by_framework {
        if let Some(fw) = framework_key {
            out.push_str(&format!("$( ==== framework: {} ==== $)\n", fw.as_str()));
        } else {
            out.push_str("$( ==== no framework attribution ==== $)\n");
        }
        for d in group {
            if let Maybe::Some(fw) = &d.framework {
                out.push_str(&format!(
                    "$( {} — {} — {} :: {} $)\n",
                    d.kind,
                    fw.name.as_str(),
                    fw.citation.as_str(),
                    d.source.display(),
                ));
            }
            match d.kind {
                "axiom" => {
                    out.push_str(&format!(
                        "ax-{} $a wff {} $.\n\n",
                        mangle(&d.name),
                        mangle(&d.name)
                    ));
                }
                _ => {
                    // Metamath theorem-step body. Decision tree:
                    //  1. SMT-replay via MetamathProofReplay (cert-loaded)
                    //  2. SimpleApply (M0.D) / CoreTerm (M-EXPORT V2)
                    //  3. `$= ? $.` placeholder accepted by mmverify.py.
                    let proof = replay_or_admitted(replay_registry, "metamath", d, "$= ? $.");
                    let body = if proof != "$= ? $." {
                        proof
                    } else {
                        let v2_body = metamath_body_for_decl(d);
                        if v2_body.is_empty() {
                            String::from("$= ? $.")
                        } else {
                            // Append the $= ? $. proof-step placeholder
                            // after the V2 label-form comment so the
                            // file remains valid for `metamath verify`.
                            format!("{} $= ? $.", v2_body)
                        }
                    };
                    out.push_str(&format!(
                        "th-{} $p wff {} {}\n\n",
                        mangle(&d.name),
                        mangle(&d.name),
                        body
                    ));
                }
            }
        }
    }
    out
}

fn emit_lean(
    decls: &[Declaration],
    replay_registry: &verum_smt::proof_replay::ProofReplayRegistry,
) -> String {
    let mut out = String::new();
    out.push_str("-- Exported by `verum export --to lean`.\n");
    out.push_str(
        "-- theorem proofs lowered via LeanProofReplay\n\
         -- when SmtCertificates are loaded; otherwise sorry scaffold.\n\n",
    );

    // Emit `import` stanzas for known framework-lineage mappings
    // so the file is ready to check against Mathlib without
    // manual editing. Unmapped lineages fall through with a comment.
    let lineages = distinct_lineages(decls);
    if !lineages.is_empty() {
        let mut import_lines: Vec<&'static str> = Vec::new();
        let mut unmapped: Vec<&str> = Vec::new();
        for l in &lineages {
            match lineage_import(l.as_str()).and_then(|li| li.lean) {
                Some(stanza) if !import_lines.contains(&stanza) => import_lines.push(stanza),
                Some(_) => {}
                None => unmapped.push(l.as_str()),
            }
        }
        for line in &import_lines {
            out.push_str(line);
            out.push('\n');
        }
        if !import_lines.is_empty() {
            out.push('\n');
        }
        for u in &unmapped {
            out.push_str(&format!(
                "-- note: framework lineage `{u}` has no Lean-library \
                 mapping yet; emitted as opaque axiom.\n"
            ));
        }
        if !unmapped.is_empty() {
            out.push('\n');
        }
    }

    let by_framework = group_by_framework(decls);
    // Same declaration-order tracking as emit_coq: Lean 4 rejects
    // forward references at term level.
    let mut emitted: std::collections::HashSet<String> = std::collections::HashSet::new();
    for (framework_key, group) in &by_framework {
        if let Some(fw) = framework_key {
            out.push_str(&format!("-- ==== framework: {} ====\n", fw.as_str()));
        } else {
            out.push_str("-- ==== no framework attribution ====\n");
        }
        for d in group {
            if let Maybe::Some(fw) = &d.framework {
                out.push_str(&format!(
                    "-- {} — {} — {} :: {}\n",
                    d.kind,
                    comment_safe_line(fw.name.as_str()),
                    comment_safe_line(fw.citation.as_str()),
                    d.source.display(),
                ));
            }
            match d.kind {
                "axiom" => {
                    out.push_str(&format!("axiom {} : Prop\n\n", mangle(&d.name)));
                    emitted.insert(mangle(&d.name));
                }
                _ => {
                    // Three-step decision (M0.D Phase 1.5):
                    //  1. SmtCertificate replay via LeanProofReplay
                    //  when a cert is loaded (V-stage state).
                    //  2. Verum-side `proof { apply X(c); }` body
                    //  when the AST captured a M0.A simple-apply
                    //  shape — emit `:= X c` term-style.
                    //  3. Fall through to `:= sorry` scaffold.
                    let proof = replay_or_admitted(replay_registry, "lean", d, ":= sorry");
                    let body = if proof.starts_with("by") {
                        // SMT-replay produced a `by ...` tactic block.
                        format!(":= {}", proof)
                    } else if proof != ":= sorry" {
                        // Replay produced a non-default term — use as-is.
                        proof
                    } else {
                        // No cert; route through the V2 decl-aware
                        // body emitter — SimpleApply (M0.D) → CoreTerm
                        // lower (M-EXPORT V2) → `:= sorry`.
                        lean_body_for_decl(d, &emitted)
                    };
                    // Lean 4 rejects `theorem X : Prop := …` — a theorem's
                    // TYPE must itself be a proposition, and `Prop` is a
                    // Sort. Statement-level scaffolds therefore emit `def`.
                    out.push_str(&format!("def {} : Prop {}\n\n", mangle(&d.name), body));
                    emitted.insert(mangle(&d.name));
                }
            }
        }
    }
    out
}

// -----------------------------------------------------------------------------
// Agda emitter
// -----------------------------------------------------------------------------

/// Mangle a Verum identifier into an Agda-safe one. Agda accepts most
/// Unicode in identifiers, but mixed dashes and dots in pathnames are
/// not legal — Verum stdlib names already fit, so the MVP is a pass-
/// through that callers can tighten later.
fn agda_mangle(name: &Text) -> String {
    name.as_str().to_string()
}

/// Emit an Agda (.agda) certificate.
///
/// Each declaration becomes a single-entry `postulate` block:
///
///  -- theorem — lurie_htt — Lurie 2009 :: src/foo.vr
///  postulate
///  yoneda_full : Set
///
/// The postulate-per-decl shape (rather than one big block) keeps each
/// declaration's framework citation directly above its statement, which
/// matches the per-decl comment placement of the Coq / Lean / Dedukti
/// emitters and makes per-declaration grep / diff tractable. Agda
/// accepts arbitrarily many `postulate` blocks per module.
///
/// As with the other backends, statements are opaque (`: Set`) at the
/// MVP level. Type-preserving export through verum_kernel lands when
/// per-backend SMT proof-replay is wired in.
fn emit_agda(
    decls: &[Declaration],
    replay_registry: &verum_smt::proof_replay::ProofReplayRegistry,
) -> String {
    let mut out = String::new();
    out.push_str("-- Exported by `verum export --to agda`.\n");
    out.push_str(
        "-- .1: theorem proofs lowered via AgdaProofReplay\n\
         -- when SmtCertificates are loaded; otherwise postulated\n\
         -- (proof terms become Agda holes `{!!}` for interactive fill).\n\n",
    );
    out.push_str("module Verum.Export where\n\n");

    // framework-lineage → Agda-library mapping. Unknown
    // lineages fall through with a comment so reviewers see the gap.
    let lineages = distinct_lineages(decls);
    if !lineages.is_empty() {
        let mut import_lines: Vec<&'static str> = Vec::new();
        let mut unmapped: Vec<&str> = Vec::new();
        for l in &lineages {
            match lineage_import(l.as_str()).and_then(|li| li.agda) {
                Some(stanza) if !import_lines.contains(&stanza) => import_lines.push(stanza),
                Some(_) => {}
                None => unmapped.push(l.as_str()),
            }
        }
        for line in &import_lines {
            out.push_str(line);
            out.push('\n');
        }
        if !import_lines.is_empty() {
            out.push('\n');
        }
        for u in &unmapped {
            out.push_str(&format!(
                "-- note: framework lineage `{u}` has no Agda-library \
                 mapping yet; emitted as opaque postulate.\n"
            ));
        }
        if !unmapped.is_empty() {
            out.push('\n');
        }
    }

    let by_framework = group_by_framework(decls);
    for (framework_key, group) in &by_framework {
        if let Some(fw) = framework_key {
            out.push_str(&format!("-- ==== framework: {} ====\n", fw.as_str()));
        } else {
            out.push_str("-- ==== no framework attribution ====\n");
        }
        for d in group {
            if let Maybe::Some(fw) = &d.framework {
                out.push_str(&format!(
                    "-- {} — {} — {} :: {}\n",
                    d.kind,
                    comment_safe_line(fw.name.as_str()),
                    comment_safe_line(fw.citation.as_str()),
                    d.source.display(),
                ));
            }
            // Agda is term-style: a proof IS
            // a value of the goal type. Axioms emit as a `postulate`
            // block; theorems emit as a definition `name : Set =
            // <term>` when a cert is loaded, falling back to the
            // hole `{!!}` (still legal Agda — interactive checker
            // accepts) when no cert is loaded.
            match d.kind {
                "axiom" => {
                    out.push_str("postulate\n");
                    out.push_str(&format!("  {} : Set\n\n", agda_mangle(&d.name)));
                }
                _ => {
                    let proof = replay_or_admitted(replay_registry, "agda", d, "{!!}");
                    let body = if proof != "{!!}" {
                        // Replay produced a real term; use as-is.
                        format!("= {}", proof)
                    } else {
                        // V2 decl-aware: SimpleApply (M0.D) → CoreTerm
                        // lower (M-EXPORT V2) → `= ?` hole fallback.
                        agda_body_for_decl(d)
                    };
                    // Term-style definition. The `: Set` annotation
                    // is the placeholder type — the V12.1 elaborator
                    // hand-off (§8.6) replaces it with the real type
                    // once the proof-term layer surfaces lifted Verum
                    // types.
                    out.push_str(&format!(
                        "{} : Set\n{} {}\n\n",
                        agda_mangle(&d.name),
                        agda_mangle(&d.name),
                        body
                    ));
                }
            }
        }
    }
    out
}

// -----------------------------------------------------------------------------
// Summary + helpers
// -----------------------------------------------------------------------------

fn group_by_framework(decls: &[Declaration]) -> BTreeMap<Option<Text>, Vec<&Declaration>> {
    let mut map: BTreeMap<Option<Text>, Vec<&Declaration>> = BTreeMap::new();
    for d in decls {
        let key = match &d.framework {
            Maybe::Some(fw) => Some(fw.name.clone()),
            Maybe::None => None,
        };
        map.entry(key).or_default().push(d);
    }
    map
}

fn mangle(name: &Text) -> String {
    // Dedukti/Coq/Lean identifiers are ASCII-latin plus digits and
    // underscore. Stdlib names already fit this shape; nothing more
    // is needed at the MVP level.
    name.as_str().to_string()
}

fn default_output_path(manifest_dir: &Path, format: ExportFormat) -> PathBuf {
    let mut path = manifest_dir.join("certificates");
    path.push(format.as_str());
    std::fs::create_dir_all(&path).ok();
    let mut file = path.clone();
    file.push(format!("export.{}", format.extension()));
    file
}

fn print_summary(
    format: ExportFormat,
    decls: &[Declaration],
    output_path: &Path,
    skipped_files: usize,
) {
    println!();
    println!(
        "{}",
        format!(
            "Exported {} declaration(s) to {} ({})",
            decls.len(),
            output_path.display(),
            format.as_str(),
        )
        .bold()
    );

    let framework_count = decls
        .iter()
        .filter(|d| matches!(d.framework, Maybe::Some(_)))
        .count();

    if framework_count > 0 {
        println!(
            "  {} framework-axiom marker(s) carried into the certificate",
            framework_count.to_string().cyan()
        );
    }

    // Proof-replay coverage counts. `with_cert` = decls that had
    // an SmtCertificate loaded from the cert store and went
    // through the proof-replay backend; `admitted` = decls that
    // fell through to the admitted scaffold (no cert on disk).
    let theorem_kinds = ["theorem", "lemma", "corollary"];
    let theorem_count = decls
        .iter()
        .filter(|d| theorem_kinds.contains(&d.kind))
        .count();
    let with_cert_count = decls
        .iter()
        .filter(|d| theorem_kinds.contains(&d.kind) && d.certificate.is_some())
        .count();
    if theorem_count > 0 {
        let admitted_count = theorem_count - with_cert_count;
        println!(
            "  {} of {} theorem proof(s) replayed via SmtCertificate ({} admitted)",
            with_cert_count.to_string().green(),
            theorem_count.to_string().cyan(),
            admitted_count.to_string().yellow(),
        );
    }

    if skipped_files > 0 {
        println!(
            "  {} .vr file(s) skipped (parse errors)",
            skipped_files.to_string().yellow()
        );
    }

    println!();
    if theorem_count > 0 && with_cert_count == 0 {
        println!(
            "{} No SmtCertificates loaded from `.verum/cache/certificates/`. Run",
            "note:".dimmed()
        );
        println!("      `verum verify` first to populate the cert store, then re-export");
        println!("      to splice real proof-term tactic chains.");
    } else if with_cert_count < theorem_count {
        println!(
            "{} {} theorem(s) had no on-disk SmtCertificate — admitted scaffold used.",
            "note:".dimmed(),
            theorem_count - with_cert_count
        );
    }
}

// -----------------------------------------------------------------------------
// OWL 2 Functional Syntax emitter (Phase 3 B5)
// -----------------------------------------------------------------------------
//

// Walks the Owl2Graph populated during the project parse and emits
// W3C-compliant OWL 2 Functional Syntax (`.ofn`). Output is byte-
// deterministic — every collection that contributes to the body is
// already a BTreeMap or BTreeSet from `commands::owl2`, so iteration
// order is alphabetical and the same project produces the same bytes
// across runs and platforms.
//

// W3C OWL 2 FS Recommendation (Second Edition, 11 December 2012):
//  https://www.w3.org/TR/owl2-syntax/
//

// Output sections, in order:
//  Prefix(:=<base>#)
//  Ontology(<base>
//  Declaration(Class(:Name)) — one per class
//  Declaration(ObjectProperty(:Name)) — one per property
//  SubClassOf(:Sub :Sup) — per direct subclass edge
//  EquivalentClasses(:A :B :C) — per equivalence partition (≥2)
//  DisjointClasses(:A :B) — per disjointness pair
//  HasKey(:Class () (:p1 :p2)) — per @owl2_has_key
//  ObjectPropertyDomain(:p :C)
//  ObjectPropertyRange(:p :C)
//  <Char>ObjectProperty(:p) — per characteristic flag
//  InverseObjectProperties(:p :q) — per @owl2_property(inverse_of)
//  )

/// Read the project's `[package].name` from `verum.toml` to derive a
/// default ontology IRI. Falls back to `verum-export` when the manifest
/// is unreadable.
fn read_manifest_name(manifest_dir: &Path) -> String {
    let path = Manifest::manifest_path(manifest_dir);
    let content = match std::fs::read_to_string(&path) {
        Ok(c) => c,
        Err(_) => return "verum-export".to_string(),
    };
    // Lightweight key-extraction; we don't pull a TOML parser just for this.
    for line in content.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("name") {
            let after_eq = rest.trim_start().strip_prefix('=').unwrap_or("").trim();
            let unquoted = after_eq.trim_matches('"').trim_matches('\'');
            if !unquoted.is_empty() {
                return unquoted.to_string();
            }
        }
    }
    "verum-export".to_string()
}

/// Render an OWL 2 IRI fragment for a local name, using the project's
/// default `:` prefix. Names containing characters outside the OWL 2
/// FS local-name production are wrapped in `<…>` (full IRI form).
fn owl2_local(name: &str) -> String {
    let safe = name
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-');
    if safe {
        format!(":{}", name)
    } else {
        format!("<#{}>", name)
    }
}

/// Map a Verum `Owl2Characteristic` to its OWL 2 FS axiom name per
/// Shkotin 2019 Table 6 / W3C OWL 2 FS §9.2.
fn characteristic_axiom_name(c: verum_ast::attr::Owl2Characteristic) -> &'static str {
    use verum_ast::attr::Owl2Characteristic::*;
    match c {
        Transitive => "TransitiveObjectProperty",
        Symmetric => "SymmetricObjectProperty",
        Asymmetric => "AsymmetricObjectProperty",
        Reflexive => "ReflexiveObjectProperty",
        Irreflexive => "IrreflexiveObjectProperty",
        Functional => "FunctionalObjectProperty",
        InverseFunctional => "InverseFunctionalObjectProperty",
    }
}

fn emit_owl2_fs(graph: &crate::commands::owl2::Owl2Graph, manifest_name: &str) -> String {
    use crate::commands::owl2::Owl2EntityKind;

    let mut out = String::new();
    out.push_str("# Exported by `verum export --to owl2-fs` (/ B5).\n");
    out.push_str("# OWL 2 Functional-Style Syntax — round-trips through Pellet, HermiT,\n");
    out.push_str("# Protégé, FaCT++, ELK, Konclude. BTreeMap-sorted output for byte-\n");
    out.push_str("# deterministic CI diffs.\n\n");

    let base_iri = format!("http://verum-lang.org/ontology/{}", manifest_name);
    out.push_str(&format!("Prefix(:=<{}#>)\n", base_iri));
    out.push_str("Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n");
    out.push_str("Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)\n");
    out.push_str("Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n");
    out.push_str("Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)\n\n");
    out.push_str(&format!("Ontology(<{}>\n", base_iri));

    // Section 1 — Declarations (Class + ObjectProperty), alphabetical.
    for (name, e) in &graph.entities {
        match e.kind {
            Owl2EntityKind::Class => {
                out.push_str(&format!(
                    "  Declaration(Class({}))\n",
                    owl2_local(name.as_str())
                ));
            }
            Owl2EntityKind::Property => {
                out.push_str(&format!(
                    "  Declaration(ObjectProperty({}))\n",
                    owl2_local(name.as_str())
                ));
            }
        }
    }
    if !graph.entities.is_empty() {
        out.push('\n');
    }

    // Section 2 — Class hierarchy: SubClassOf edges, alphabetical
    // by (child, parent).
    for (child, parent) in &graph.subclass_edges {
        out.push_str(&format!(
            "  SubClassOf({} {})\n",
            owl2_local(child.as_str()),
            owl2_local(parent.as_str()),
        ));
    }
    if !graph.subclass_edges.is_empty() {
        out.push('\n');
    }

    // Section 3 — EquivalentClasses, one axiom per partition (≥ 2
    // classes). Equivalence pairs in graph are symmetrised; we use the
    // partition projection for clean OWL 2 FS output.
    for partition in graph.equivalence_partition() {
        if partition.len() < 2 {
            continue;
        }
        let mut group: Vec<String> = partition.iter().map(|n| owl2_local(n.as_str())).collect();
        group.sort();
        out.push_str(&format!("  EquivalentClasses({})\n", group.join(" "),));
    }

    // Section 4 — DisjointClasses, one axiom per disjoint pair. We
    // de-symmetrise: only emit (a, b) with a < b lexicographically.
    let mut disjoint_seen: std::collections::BTreeSet<(Text, Text)> =
        std::collections::BTreeSet::new();
    for (a, b) in &graph.disjoint_pairs {
        if a >= b {
            continue;
        }
        if !disjoint_seen.insert((a.clone(), b.clone())) {
            continue;
        }
        out.push_str(&format!(
            "  DisjointClasses({} {})\n",
            owl2_local(a.as_str()),
            owl2_local(b.as_str()),
        ));
    }

    // Section 5 — HasKey for every class with a key constraint. OWL 2 FS
    // splits keys into ObjectProperty and DataProperty parenthesised
    // groups; V1 emits all key properties as ObjectProperty (the most
    // common case); Future work will route DataProperty-typed keys correctly.
    for (name, e) in &graph.entities {
        if !matches!(e.kind, Owl2EntityKind::Class) {
            continue;
        }
        for key in &e.keys {
            let props: Vec<String> = key.iter().map(|p| owl2_local(p.as_str())).collect();
            out.push_str(&format!(
                "  HasKey({} ({}) ())\n",
                owl2_local(name.as_str()),
                props.join(" "),
            ));
        }
    }

    // Section 6 — Property domain / range / characteristics / inverse.
    for (name, e) in &graph.entities {
        if !matches!(e.kind, Owl2EntityKind::Property) {
            continue;
        }
        let prop_iri = owl2_local(name.as_str());
        if let Some(d) = &e.property_domain {
            out.push_str(&format!(
                "  ObjectPropertyDomain({} {})\n",
                prop_iri,
                owl2_local(d.as_str()),
            ));
        }
        if let Some(r) = &e.property_range {
            out.push_str(&format!(
                "  ObjectPropertyRange({} {})\n",
                prop_iri,
                owl2_local(r.as_str()),
            ));
        }
        for c in &e.property_characteristics {
            out.push_str(&format!(
                "  {}({})\n",
                characteristic_axiom_name(*c),
                prop_iri,
            ));
        }
        if let Some(inv) = &e.property_inverse_of {
            out.push_str(&format!(
                "  InverseObjectProperties({} {})\n",
                prop_iri,
                owl2_local(inv.as_str()),
            ));
        }
    }

    out.push_str(")\n");
    out
}

#[cfg(test)]
mod format_tests {
    use super::*;

    #[test]
    fn metamath_parses_from_mm_and_metamath() {
        assert_eq!(
            ExportFormat::parse("metamath").unwrap(),
            ExportFormat::Metamath
        );
        assert_eq!(ExportFormat::parse("mm").unwrap(), ExportFormat::Metamath);
    }

    #[test]
    fn metamath_extension_is_mm() {
        assert_eq!(ExportFormat::Metamath.extension(), "mm");
        assert_eq!(ExportFormat::Metamath.as_str(), "metamath");
    }

    #[test]
    fn all_six_formats_parse_from_canonical_names() {
        assert_eq!(
            ExportFormat::parse("dedukti").unwrap(),
            ExportFormat::Dedukti
        );
        assert_eq!(ExportFormat::parse("coq").unwrap(), ExportFormat::Coq);
        assert_eq!(ExportFormat::parse("lean").unwrap(), ExportFormat::Lean);
        assert_eq!(ExportFormat::parse("agda").unwrap(), ExportFormat::Agda);
        assert_eq!(
            ExportFormat::parse("metamath").unwrap(),
            ExportFormat::Metamath
        );
        assert_eq!(
            ExportFormat::parse("owl2-fs").unwrap(),
            ExportFormat::Owl2Fs
        );
        assert_eq!(
            ExportFormat::parse("owl2_fs").unwrap(),
            ExportFormat::Owl2Fs
        );
        assert_eq!(ExportFormat::parse("ofn").unwrap(), ExportFormat::Owl2Fs);
    }

    #[test]
    fn unknown_format_error_message_lists_all_six() {
        let err = ExportFormat::parse("isabelle").unwrap_err();
        let msg = format!("{}", err);
        assert!(msg.contains("dedukti"));
        assert!(msg.contains("coq"));
        assert!(msg.contains("lean"));
        assert!(msg.contains("agda"));
        assert!(msg.contains("metamath"));
        assert!(msg.contains("owl2-fs"));
    }

    #[test]
    fn owl2_fs_extension_and_canonical_name() {
        assert_eq!(ExportFormat::Owl2Fs.extension(), "ofn");
        assert_eq!(ExportFormat::Owl2Fs.as_str(), "owl2-fs");
    }

    #[test]
    fn owl2_fs_emitter_produces_ontology_header_and_declarations() {
        use crate::commands::owl2::{Owl2Entity, Owl2Graph};
        let mut graph = Owl2Graph::default();
        graph.add_entity(Owl2Entity::new_class(
            Text::from("Animal"),
            PathBuf::from("src/lib.vr"),
        ));
        graph.add_entity(Owl2Entity::new_class(
            Text::from("Mammal"),
            PathBuf::from("src/lib.vr"),
        ));
        graph
            .subclass_edges
            .insert((Text::from("Mammal"), Text::from("Animal")));

        let out = emit_owl2_fs(&graph, "test-pkg");
        // Mandatory header per W3C OWL 2 FS Recommendation.
        assert!(out.contains("Prefix(:=<http://verum-lang.org/ontology/test-pkg#>)"));
        assert!(out.contains("Ontology(<http://verum-lang.org/ontology/test-pkg>"));
        assert!(out.contains("Declaration(Class(:Animal))"));
        assert!(out.contains("Declaration(Class(:Mammal))"));
        assert!(out.contains("SubClassOf(:Mammal :Animal)"));
        // Provenance comment
        assert!(out.contains("`verum export --to owl2-fs`"));
    }

    #[test]
    fn owl2_fs_emitter_handles_property_with_characteristics() {
        use crate::commands::owl2::{Owl2Entity, Owl2Graph};
        use std::collections::BTreeSet;
        use verum_ast::attr::Owl2Characteristic;
        let mut graph = Owl2Graph::default();
        let mut chars: BTreeSet<Owl2Characteristic> = BTreeSet::new();
        chars.insert(Owl2Characteristic::Symmetric);
        chars.insert(Owl2Characteristic::Transitive);
        graph.add_entity(Owl2Entity::new_property(
            Text::from("knows"),
            PathBuf::from("src/lib.vr"),
            Some(Text::from("Person")),
            Some(Text::from("Person")),
            Some(Text::from("knownBy")),
            chars,
        ));

        let out = emit_owl2_fs(&graph, "test-pkg");
        assert!(out.contains("Declaration(ObjectProperty(:knows))"));
        assert!(out.contains("ObjectPropertyDomain(:knows :Person)"));
        assert!(out.contains("ObjectPropertyRange(:knows :Person)"));
        assert!(out.contains("SymmetricObjectProperty(:knows)"));
        assert!(out.contains("TransitiveObjectProperty(:knows)"));
        assert!(out.contains("InverseObjectProperties(:knows :knownBy)"));
    }

    #[test]
    fn owl2_fs_emitter_deterministic_disjoint_pair_dedup() {
        use crate::commands::owl2::{Owl2Entity, Owl2Graph};
        let mut graph = Owl2Graph::default();
        graph.add_entity(Owl2Entity::new_class(
            Text::from("Pizza"),
            PathBuf::new(),
        ));
        graph.add_entity(Owl2Entity::new_class(
            Text::from("IceCream"),
            PathBuf::new(),
        ));
        // Symmetrised pair — both orientations stored, but emitter
        // emits exactly one DisjointClasses axiom.
        graph
            .disjoint_pairs
            .insert((Text::from("Pizza"), Text::from("IceCream")));
        graph
            .disjoint_pairs
            .insert((Text::from("IceCream"), Text::from("Pizza")));

        let out = emit_owl2_fs(&graph, "test-pkg");
        let count = out.matches("DisjointClasses(").count();
        assert_eq!(count, 1, "symmetric pair must emit exactly one axiom");
        // Lex-min order in the emitted axiom.
        assert!(out.contains("DisjointClasses(:IceCream :Pizza)"));
    }

    #[test]
    fn agda_extension_and_canonical_name() {
        assert_eq!(ExportFormat::Agda.extension(), "agda");
        assert_eq!(ExportFormat::Agda.as_str(), "agda");
    }

    #[test]
    fn agda_emitter_produces_module_header_and_postulate() {
        let decls = vec![Declaration {
            kind: "theorem",
            name: Text::from("yoneda_full"),
            source: PathBuf::from("src/lib.vr"),
            framework: Maybe::None,
            certificate: None,
            proof_body: None,
            core_proof: None,
        }];
        let registry = verum_smt::proof_replay::default_registry();
        let out = emit_agda(&decls, &registry);
        // Agda module declaration is mandatory for `agda --type-check`.
        assert!(out.contains("module Verum.Export where"));
        // Each declaration must appear as a postulate of type Set.
        assert!(out.contains("postulate"));
        assert!(out.contains("yoneda_full : Set"));
        // The `verum export --to agda` provenance comment must ride along.
        assert!(out.contains("`verum export --to agda`"));
    }

    #[test]
    fn metamath_emitter_produces_valid_preamble() {
        let decls: Vec<Declaration> = Vec::new();
        let registry = verum_smt::proof_replay::default_registry();
        let out = emit_metamath(&decls, &registry);
        // Metamath verifiers require the constant/variable
        // declarations; the preamble must always be emitted.
        assert!(out.contains("$c wff |- $."));
        assert!(out.contains("$v x y z $."));
        assert!(out.contains("`verum export --to metamath`"));
    }

    // -------------------------------------------------------------
    // lineage-import table contract.
    //

    // The LINEAGE_IMPORTS table is a curated map. The `lineage_import`
    // lookup is `O(n)` linear-scan but n is fixed and small; the
    // ordering invariant (alphabetical-by-slug) is what makes the
    // export deterministic across runs. These tests pin both the
    // membership of the entries we ship today AND the alphabetical
    // ordering — any new entry MUST land in lex-sorted position.
    // -------------------------------------------------------------

    #[test]
    fn lineage_import_table_is_alphabetically_sorted() {
        // Iterate the static slice in declaration order and confirm
        // each entry's slug is lex-greater than its predecessor.
        let mut last: Option<&str> = None;
        for (slug, _) in LINEAGE_IMPORTS {
            if let Some(prev) = last {
                assert!(
                    *slug > prev,
                    "LINEAGE_IMPORTS must be alphabetical: {prev} >= {slug}"
                );
            }
            last = Some(slug);
        }
    }

    #[test]
    fn lineage_import_resolves_diakrisis_metaclassifier() {
        // Diakrisis has no target-library mapping (it's the
        // coordinate-system-defining framework, not a theorem
        // library). The entry exists but every column is None —
        // emitters should fall through to the "unmapped" comment
        // path without panicking.
        let li = lineage_import("diakrisis").expect("diakrisis must be in table");
        assert!(li.coq.is_none());
        assert!(li.lean.is_none());
        assert!(li.agda.is_none());
        assert!(li.dedukti.is_none());
        assert!(li.metamath.is_none());
    }

    #[test]
    fn lineage_import_owl2_fs_resolves_with_no_mappings() {
        // OWL 2 FS doesn't have mainstream Coq/Lean/Agda/Dedukti/
        // Metamath libraries — the entry exists for table-coverage
        // completeness; emitters fall through.
        let li = lineage_import("owl2_fs").expect("owl2_fs must be in table");
        assert!(li.coq.is_none());
        assert!(li.lean.is_none());
        assert!(li.agda.is_none());
    }

    #[test]
    fn lineage_import_schreiber_dcct_now_maps_coq_and_agda() {
        // added Coq HoTT.Modalities.Modality + Agda
        // Cubical.Modalities.Everything for the cohesive triple-
        // adjunction ∫ ⊣ ♭ ⊣ ♯. Unmapped column comments must
        // clear when any column populates.
        let li = lineage_import("schreiber_dcct").expect("schreiber_dcct must be in table");
        assert!(li.lean.is_some(), "schreiber_dcct.lean was already mapped");
        assert!(
            li.coq
                .is_some_and(|s| s.contains("HoTT.Modalities.Modality")),
            "schreiber_dcct.coq must now reference HoTT.Modalities.Modality"
        );
        assert!(
            li.agda.is_some_and(|s| s.contains("Cubical.Modalities")),
            "schreiber_dcct.agda must now reference Cubical.Modalities"
        );
    }

    #[test]
    fn lineage_import_unknown_slug_returns_none() {
        // Defensive: lookup of an unknown lineage must return None,
        // not panic. Emitters rely on this for fall-through.
        assert!(lineage_import("does_not_exist").is_none());
        assert!(lineage_import("").is_none());
    }

    // -------------------------------------------------------------------------
    // M-EXPORT V2: CoreTerm-driven body emit
    // -------------------------------------------------------------------------

    fn id_lam_core() -> verum_kernel::CoreTerm {
        use verum_common::{Heap, Text as KText};
        verum_kernel::CoreTerm::Lam {
            binder: KText::from("x"),
            domain: Heap::new(verum_kernel::CoreTerm::Var(KText::from("Nat"))),
            body: Heap::new(verum_kernel::CoreTerm::Var(KText::from("x"))),
        }
    }

    fn decl_with_core_proof() -> Declaration {
        Declaration {
            kind: "theorem",
            name: Text::from("vm_id_nat"),
            source: PathBuf::from("src/lib.vr"),
            framework: Maybe::None,
            certificate: None,
            proof_body: None,
            core_proof: Some(id_lam_core()),
        }
    }

    #[cfg(feature = "embedded-aot")]
    #[test]
    fn lean_body_for_decl_uses_core_proof_when_simple_apply_absent() {
        let d = decl_with_core_proof();
        let body = lean_body_for_decl(&d, &std::collections::HashSet::new());
        // V2 path: lower the CoreTerm via proof_export::lean.
        assert!(
            body.contains("fun (x : Nat) => x"),
            "lean V2 body must contain lowered lambda; got {body:?}"
        );
        assert!(body.starts_with(":= "));
    }

    #[cfg(feature = "embedded-aot")]
    #[test]
    fn coq_body_for_decl_uses_core_proof_when_simple_apply_absent() {
        let d = decl_with_core_proof();
        let body = coq_body_for_decl(&d, &std::collections::HashSet::new());
        assert!(
            body.contains("fun (x : Nat) => x"),
            "coq V2 body must contain lowered lambda; got {body:?}"
        );
        assert!(body.starts_with("Proof. exact"));
        assert!(body.ends_with(". Qed."));
    }

    #[cfg(feature = "embedded-aot")]
    #[test]
    fn agda_body_for_decl_uses_core_proof_when_simple_apply_absent() {
        let d = decl_with_core_proof();
        let body = agda_body_for_decl(&d);
        // Agda uses the unicode lambda symbol.
        assert!(
            body.contains("λ (x : Nat) → x"),
            "agda V2 body must contain unicode-lambda lowered term; got {body:?}"
        );
        assert!(body.starts_with("= "));
    }

    #[cfg(feature = "embedded-aot")]
    #[test]
    fn dedukti_body_for_decl_uses_core_proof_when_simple_apply_absent() {
        let d = decl_with_core_proof();
        let body = dedukti_body_for_decl(&d, &std::collections::HashSet::new());
        assert!(
            body.contains("x : Nat => x"),
            "dedukti V2 body must contain λΠ-form lowered term; got {body:?}"
        );
        assert!(body.starts_with(":= "));
    }

    #[cfg(feature = "embedded-aot")]
    #[test]
    fn metamath_body_for_decl_uses_core_proof_when_simple_apply_absent() {
        let d = decl_with_core_proof();
        let body = metamath_body_for_decl(&d);
        assert!(
            body.contains("( wlam x Nat x )"),
            "metamath V2 body must contain wlam label-form; got {body:?}"
        );
        // The body is wrapped in a metamath comment marker so the
        // surrounding $p ... $. block stays valid.
        assert!(body.starts_with("$( label-form:"));
        assert!(body.ends_with("$)"));
    }

    #[test]
    fn lean_body_for_decl_falls_back_when_no_proof() {
        let d = Declaration {
            kind: "theorem",
            name: Text::from("foo"),
            source: PathBuf::from("src/lib.vr"),
            framework: Maybe::None,
            certificate: None,
            proof_body: None,
            core_proof: None,
        };
        assert_eq!(lean_body_for_decl(&d, &std::collections::HashSet::new()), ":= sorry");
        assert_eq!(coq_body_for_decl(&d, &std::collections::HashSet::new()), "Admitted.");
        assert_eq!(agda_body_for_decl(&d), "= ?");
        assert_eq!(
            dedukti_body_for_decl(&d, &std::collections::HashSet::new()),
            ""
        );
        assert_eq!(metamath_body_for_decl(&d), "");
    }

    #[test]
    fn simple_apply_takes_precedence_over_core_proof() {
        // M0.D path matches user intent better than V2 structural lift —
        // when BOTH are populated, SimpleApply wins. Lean 4 rejects
        // forward references, so precedence is observable only when
        // the referenced lemma is ALREADY EMITTED in this file — the
        // pre-e9f7850d1 fixture used an empty emitted set and pinned
        // an output that would not typecheck under Lean (T0233).
        let d = Declaration {
            kind: "theorem",
            name: Text::from("foo"),
            source: PathBuf::from("src/lib.vr"),
            framework: Maybe::None,
            certificate: None,
            proof_body: Some(SimpleProofBody::SimpleApply {
                lemma: Text::from("trivial"),
                args: vec![],
            }),
            core_proof: Some(id_lam_core()),
        };
        let mut emitted = std::collections::HashSet::new();
        emitted.insert("trivial".to_string());
        let body = lean_body_for_decl(&d, &emitted);
        assert_eq!(body, ":= trivial");
        // Make sure the V2 lambda did NOT leak through.
        assert!(!body.contains("fun"));

        // Forward-reference discipline: the SAME decl against an
        // empty emitted set must degrade to sorry-with-provenance —
        // never a bare forward reference (invalid Lean), and still
        // never the V2 lambda (SimpleApply owns the decision).
        let fwd = lean_body_for_decl(&d, &std::collections::HashSet::new());
        assert_eq!(
            fwd,
            ":= sorry -- via trivial (forward reference at statement level)"
        );
        assert!(!fwd.contains("fun"));
    }

    #[test]
    fn lifter_placeholder_falls_through_to_admit() {
        // CoreTerm::Var("<unsupported-expr>") (the lifter's catch-all)
        // must NOT reach the target file as a literal — it would
        // typecheck as a free variable. Detected by is_lifter_placeholder.
        use verum_common::Text as KText;
        let d = Declaration {
            kind: "theorem",
            name: Text::from("foo"),
            source: PathBuf::from("src/lib.vr"),
            framework: Maybe::None,
            certificate: None,
            proof_body: None,
            core_proof: Some(verum_kernel::CoreTerm::Var(KText::from(
                "<unsupported-expr>",
            ))),
        };
        assert_eq!(lean_body_for_decl(&d, &std::collections::HashSet::new()), ":= sorry");
        assert_eq!(coq_body_for_decl(&d, &std::collections::HashSet::new()), "Admitted.");
        assert_eq!(agda_body_for_decl(&d), "= ?");
        assert_eq!(
            dedukti_body_for_decl(&d, &std::collections::HashSet::new()),
            ""
        );
        assert_eq!(metamath_body_for_decl(&d), "");
    }
}
