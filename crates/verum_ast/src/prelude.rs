//! The implicit prelude, as an AST fact.
//!
//! Every Verum module implicitly mounts `core.prelude.*` unless it
//! opts out (`@no_implicit_prelude module …;`). That sentence is LANGUAGE
//! semantics, so the injector that makes it true lives here, next to
//! the AST it rewrites — not in any one consumer. The compiler
//! pipeline injects it for user compiles, and the VBC test harness
//! injects the SAME mount so a stdlib file compiles under the same
//! ambient vocabulary it sees in production (measured: btree.vr,
//! mount-free by design, called the prelude's `List.from` and the
//! harness — which skipped injection — died "undefined function").
//!
//! `VERUM_NO_IMPLICIT_PRELUDE=1` is the process-level escape hatch
//! (diagnostics + A/B isolation): treat every module as opted out.

use crate::decl::{MountDecl, Visibility};
use crate::span::Span;
use crate::{Ident, Item, ItemKind, MountTree, MountTreeKind, Path, PathSegment};
use verum_common::{Maybe, Text};

/// Canonical module mounted by the implicit prelude policy.
pub const IMPLICIT_PRELUDE: &str = "core.prelude";

/// Select the implicit `mount core.prelude.*;` unless the module
/// opted out, the process opted out, or the module already mounts
/// `core.prelude` itself (idempotence — the explicit declaration
/// stays the single import site).
pub fn implicit_prelude_path(module: &crate::Module) -> Option<&'static str> {
    if module.has_no_implicit_prelude() {
        return None;
    }
    if std::env::var_os("VERUM_NO_IMPLICIT_PRELUDE").is_some() {
        return None;
    }
    let already_mounted = module.items.iter().any(|item| {
        let ItemKind::Mount(decl) = &item.kind else {
            return false;
        };
        let path = match &decl.tree.kind {
            MountTreeKind::Glob(p) | MountTreeKind::Path(p) => p,
            MountTreeKind::Nested { prefix, .. } => prefix,
            MountTreeKind::File { .. } => return false,
        };
        let mut names = path.segments.iter().filter_map(|s| match s {
            PathSegment::Name(id) => Some(id.name.as_str()),
            _ => None,
        });
        names.next() == Some("core") && names.next() == Some("prelude")
    });
    (!already_mounted).then_some(IMPLICIT_PRELUDE)
}

/// Insert the selected mount for consumers that walk syntax directly.
///
/// For script-tagged modules (`CogKind::Script`), additionally injects
/// demand-driven selective mounts for standard scripting vocabulary
/// (`args`, `env`, `exit`, `read_file`, `write_file`, `fs`, `json`, `toml`,
/// `Regex`, `sh`, `ShellCommand`, `glob`, `Duration`, `Instant`, etc.) ONLY
/// when those identifiers are actually referenced unbound in the script AST —
/// delivering zero-boilerplate scripting with zero cold-start overhead when
/// unused and zero pollution of library `core.prelude`.
pub fn inject_implicit_prelude_mount(module: &mut crate::Module) {
    let Some(path) = implicit_prelude_path(module) else {
        return;
    };

    let span = Span::new(0, 0, module.file_id);
    if module.is_script() {
        inject_demand_script_prelude_mounts(module, span);
    }

    let decl = prelude_mount(path, span);
    module
        .items
        .insert(0, Item::new(ItemKind::Mount(decl), span));
}

/// Recognize only the declaration inserted by this module. A source glob,
/// an alias, or a longer path under the prelude is still an ordinary import.
/// This check deliberately does not consult the current process environment.
pub fn is_injected_prelude_mount(item: &Item, file_id: crate::FileId) -> bool {
    let ItemKind::Mount(decl) = &item.kind else {
        return false;
    };
    let span = Span::new(0, 0, file_id);
    item.span == span
        && item.attributes.is_empty()
        && decl == &prelude_mount(IMPLICIT_PRELUDE, span)
}

fn prelude_mount(path: &str, span: Span) -> MountDecl {
    let segments = path
        .split('.')
        .map(|part| PathSegment::Name(Ident::new(Text::from(part), span)))
        .collect();
    let tree = MountTree {
        kind: MountTreeKind::Glob(Path::new(segments, span)),
        alias: Maybe::None,
        span,
    };
    MountDecl {
        visibility: Visibility::Private,
        tree,
        alias: Maybe::None,
        span,
    }
}

/// Curated demand-driven script prelude mapping:
/// `(script_ident, module_path, imported_item_opt)`
/// - `imported_item_opt == None` => `mount <module_path>;` (module-level alias, e.g. `env`, `fs`, `json`, `toml`)
/// - `imported_item_opt == Some(item)` => `mount <module_path>.<item> [as <script_ident>];`
const SCRIPT_PRELUDE_ENTRIES: &[(&str, &str, Option<&str>)] = &[
    // Process / CLI arguments / Environment
    ("args", "core.base.env", Some("args")),
    ("arg", "core.base.env", Some("arg")),
    ("args_count", "core.base.env", Some("args_count")),
    ("env", "core.base.env", None),
    ("env_var", "core.base.env", Some("var")),
    ("var", "core.base.env", Some("var")),
    ("var_opt", "core.base.env", Some("var_opt")),
    ("set_var", "core.base.env", Some("set_var")),
    ("remove_var", "core.base.env", Some("remove_var")),
    ("exit", "core.base.env", Some("exit")),
    ("die", "core.shell.script", Some("die")),
    // Filesystem & Paths
    ("read_to_string", "core.io.file", Some("read_to_string")),
    ("read_file", "core.io.file", Some("read_to_string")),
    ("write_file", "core.io.file", Some("write")),
    ("read_bytes", "core.io.file", Some("read")),
    ("write_bytes", "core.io.file", Some("write_bytes")),
    ("File", "core.io.file", Some("File")),
    ("Path", "core.io.path", Some("Path")),
    ("PathBuf", "core.io.path", Some("PathBuf")),
    ("fs", "core.io.fs", None),
    // Data formats, Regex, Shell, Glob, Time, HTTP
    ("json", "core.encoding.json", None),
    ("JsonValue", "core.encoding.json", Some("JsonValue")),
    ("toml", "core.configuration.toml", None),
    ("Regex", "core.text.regex", Some("Regex")),
    ("sh", "core.shell.exec", Some("sh")),
    ("sh_check", "core.shell.exec", Some("sh_check")),
    ("ShellCommand", "core.shell.command", Some("ShellCommand")),
    ("Escaper", "core.shell.escape", Some("Escaper")),
    ("glob", "core.shell.glob", Some("glob")),
    ("glob_files", "core.shell.glob", Some("glob_files")),
    ("glob_dirs", "core.shell.glob", Some("glob_dirs")),
    ("Duration", "core.time.duration", Some("Duration")),
    ("Instant", "core.time.instant", Some("Instant")),
    ("Http1Client", "core.net.http1_client", Some("Http1Client")),
];

struct ScriptRefCollector {
    referenced: std::collections::HashSet<String>,
    has_sh_literal: bool,
    depth: usize,
}

impl ScriptRefCollector {
    const MAX_DEPTH: usize = 256;

    /// Scan `${expr}` / `$unsafe{expr}` interpolation slots inside `sh#"..."`
    /// literals so script-prelude names referenced inside interpolations
    /// (e.g. `sh#"cat ${args()[1]}"`) are also mounted on demand.
    fn scan_sh_interpolations(&mut self, content: &str) {
        let bytes = content.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b'$' {
                let open = if bytes[i..].starts_with(b"${") {
                    Some(i + 2)
                } else if bytes[i..].starts_with(b"$unsafe{") {
                    Some(i + 8)
                } else {
                    None
                };
                if let Some(start) = open {
                    let mut depth = 1usize;
                    let mut j = start;
                    while j < bytes.len() && depth > 0 {
                        match bytes[j] {
                            b'{' => depth += 1,
                            b'}' => depth -= 1,
                            _ => {}
                        }
                        if depth > 0 {
                            j += 1;
                        }
                    }
                    if depth == 0 {
                        let snippet = &content[start..j];
                        for token in snippet.split(|c: char| !c.is_alphanumeric() && c != '_') {
                            if !token.is_empty() {
                                self.referenced.insert(token.to_string());
                            }
                        }
                        i = j + 1;
                        continue;
                    }
                }
            }
            i += 1;
        }
    }
}

impl crate::visitor::Visitor for ScriptRefCollector {
    fn visit_item(&mut self, item: &Item) {
        if self.depth >= Self::MAX_DEPTH {
            return;
        }
        self.depth += 1;
        crate::visitor::walk_item(self, item);
        self.depth -= 1;
    }

    fn visit_stmt(&mut self, stmt: &crate::Stmt) {
        if self.depth >= Self::MAX_DEPTH {
            return;
        }
        self.depth += 1;
        crate::visitor::walk_stmt(self, stmt);
        self.depth -= 1;
    }

    fn visit_expr(&mut self, expr: &crate::Expr) {
        if self.depth >= Self::MAX_DEPTH {
            return;
        }
        match &expr.kind {
            crate::ExprKind::Path(path) => {
                if let Some(PathSegment::Name(id)) = path.segments.first() {
                    self.referenced.insert(id.name.to_string());
                }
            }
            crate::ExprKind::Literal(lit) => match &lit.kind {
                crate::literal::LiteralKind::Tagged { tag, content }
                    if matches!(tag.as_str(), "sh" | "shell" | "bash") =>
                {
                    self.has_sh_literal = true;
                    self.scan_sh_interpolations(content.as_str());
                }
                crate::literal::LiteralKind::Composite(comp)
                    if matches!(comp.tag.as_str(), "sh" | "shell" | "bash") =>
                {
                    self.has_sh_literal = true;
                    self.scan_sh_interpolations(comp.content.as_str());
                }
                _ => {}
            },
            _ => {}
        }
        self.depth += 1;
        crate::visitor::walk_expr(self, expr);
        self.depth -= 1;
    }

    fn visit_type(&mut self, ty: &crate::Type) {
        if self.depth >= Self::MAX_DEPTH {
            return;
        }
        if let crate::TypeKind::Path(path) = &ty.kind
            && let Some(PathSegment::Name(id)) = path.segments.first()
        {
            self.referenced.insert(id.name.to_string());
        }
        self.depth += 1;
        crate::visitor::walk_type(self, ty);
        self.depth -= 1;
    }
}

fn collect_bound_mount_names(tree: &MountTree, out: &mut std::collections::HashSet<String>) {
    if let Maybe::Some(alias) = &tree.alias {
        out.insert(alias.name.to_string());
        return;
    }
    match &tree.kind {
        MountTreeKind::Path(path) => {
            if let Some(PathSegment::Name(id)) = path.segments.last() {
                out.insert(id.name.to_string());
            }
        }
        MountTreeKind::Nested { trees, .. } => {
            for sub in trees.iter() {
                collect_bound_mount_names(sub, out);
            }
        }
        MountTreeKind::Glob(_) | MountTreeKind::File { .. } => {}
    }
}

fn inject_demand_script_prelude_mounts(module: &mut crate::Module, span: Span) {
    use std::collections::HashSet;

    // 1. Collect all top-level locally declared or explicitly mounted names so
    //    user bindings and explicit mounts ALWAYS take precedence.
    let mut bound: HashSet<String> = HashSet::new();
    for item in module.items.iter() {
        match &item.kind {
            ItemKind::Function(f) => {
                bound.insert(f.name.name.to_string());
            }
            ItemKind::Type(t) => {
                bound.insert(t.name.name.to_string());
            }
            ItemKind::Const(c) => {
                bound.insert(c.name.name.to_string());
            }
            ItemKind::Static(s) => {
                bound.insert(s.name.name.to_string());
            }
            ItemKind::Protocol(p) => {
                bound.insert(p.name.name.to_string());
            }
            ItemKind::Mount(m) => {
                if let Maybe::Some(alias) = &m.alias {
                    bound.insert(alias.name.to_string());
                } else {
                    collect_bound_mount_names(&m.tree, &mut bound);
                }
            }
            _ => {}
        }
    }
    // Also check top-level `let` bindings inside `__verum_script_main` so
    // `let json = "...";` or `let args = [1, 2];` shadows cleanly.
    for item in module.items.iter() {
        if let ItemKind::Function(f) = &item.kind
            && f.name.name.as_str() == "__verum_script_main"
            && let Maybe::Some(crate::decl::FunctionBody::Block(block)) = &f.body
        {
            for stmt in block.stmts.iter() {
                if let crate::stmt::StmtKind::Let { pattern, .. } = &stmt.kind
                    && let crate::pattern::PatternKind::Ident { name, .. } = &pattern.kind
                {
                    bound.insert(name.name.to_string());
                }
            }
        }
    }

    // 2. Depth-bounded AST walk to find referenced root identifiers.
    use crate::visitor::Visitor;
    let mut collector = ScriptRefCollector {
        referenced: HashSet::new(),
        has_sh_literal: false,
        depth: 0,
    };
    for item in module.items.iter() {
        collector.visit_item(item);
    }
    if collector.has_sh_literal {
        collector.referenced.insert("ShellCommand".to_string());
        collector.referenced.insert("Escaper".to_string());
    }

    // 3. Inject only the exact selective mounts referenced by the script.
    let mut mounts_to_insert: Vec<Item> = Vec::new();
    for &(script_ident, mod_path, item_opt) in SCRIPT_PRELUDE_ENTRIES {
        if bound.contains(script_ident) || !collector.referenced.contains(script_ident) {
            continue;
        }
        let mut segments: verum_common::List<PathSegment> = mod_path
            .split('.')
            .map(|part| PathSegment::Name(Ident::new(Text::from(part), span)))
            .collect();
        let alias = match item_opt {
            Some(item_name) => {
                segments.push(PathSegment::Name(Ident::new(Text::from(item_name), span)));
                if item_name != script_ident {
                    Maybe::Some(Ident::new(Text::from(script_ident), span))
                } else {
                    Maybe::None
                }
            }
            None => Maybe::None,
        };
        let tree = MountTree {
            kind: MountTreeKind::Path(Path::new(segments, span)),
            alias: alias.clone(),
            span,
        };
        let decl = MountDecl {
            visibility: Visibility::Private,
            tree,
            alias,
            span,
        };
        mounts_to_insert.push(Item::new(ItemKind::Mount(decl), span));
    }

    for mount_item in mounts_to_insert.into_iter().rev() {
        module.items.insert(0, mount_item);
    }
}
