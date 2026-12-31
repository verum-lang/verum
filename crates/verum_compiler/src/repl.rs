//! Interactive REPL (Read-Eval-Print Loop)
//!
//! Full-pipeline VBC-backed interactive session with:
//! - Full `CompilationPipeline` type checking, embedded stdlib `.vbca` linking,
//!   demand-driven script prelude (`args`, `read_file`, `json`, `toml`, `Regex`,
//!   `sh#"..."`, `glob`, `Duration`, `Instant`, etc.), and `run_global_ctors()`.
//! - Automatic result printing for bare expressions (while keeping explicit
//!   `print(...)` / `println(...)` / control-flow / assignments clean).
//! - Ordered session bindings (`let x = expr`) supporting arbitrary runtime
//!   expressions (`List`, `Map`, `Text`, `Result` with `?`, closures, records)
//!   and clean shadowing/re-binding across prompts, plus redefinable top-level
//!   items (`fn`, `type`, `protocol`, `implement`, `const`, `static`, `mount`).
//! - Rich meta-commands: `:type`/`:t`, `:load`/`:l`, `:time`, `:bindings`/`:b`,
//!   `:history`, `:source`, `:status`, `:clear`/`:c`, `:reset`/`:r`, `:help`/`:h`,
//!   `:quit`/`:q`.
//! - Pure-Rust Unix `termios` line editing (cursor movement, persistent history
//!   at `~/.verum/repl_history`, Tab completion for commands/keywords/prelude/
//!   session bindings, Ctrl-C line cancel) with automatic plain-line fallback
//!   when stdin is non-interactive (pipes, tests, CI).

use anyhow::Result;
use colored::Colorize;
use indexmap::IndexMap;
use is_terminal::IsTerminal;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;
use tracing::debug;
use verum_ast::{FileId, ItemKind};
use verum_common::Text;
use verum_lexer::Lexer;
use verum_vbc::interpreter::{Interpreter, InterpreterConfig, InterpreterImage};

use crate::options::CompilerOptions;
use crate::pipeline::CompilationPipeline;
use crate::session::Session;

#[cfg(test)]
#[path = "../tests/unit/repl_image.rs"]
mod image_tests;

const MAX_HISTORY_ENTRIES: usize = 500;

/// Interactive REPL backed by the full Verum compilation pipeline and VBC interpreter.
pub struct Repl {
    session: Session,
    line_number: usize,
    multiline_buffer: Text,
    /// Accumulated `mount ...;` declarations (deduplicated).
    mounts: Vec<String>,
    /// Named top-level items (`fn`, `type`, `protocol`, `const`, `static`)
    /// keyed by declaration name so re-entering `fn foo(...)` replaces the
    /// previous definition cleanly instead of causing duplicate-symbol errors.
    named_decls: IndexMap<String, String>,
    /// Unnamed top-level items (`implement ...`, `context ...`, etc.).
    other_decls: Vec<String>,
    /// Ordered session `let` statements executed inside `__verum_script_main`
    /// so arbitrary runtime values (`List`, `Map`, `Text`, `?`, closures) work
    /// and re-binding (`let x = 1` then `let x = x + 1`) shadows naturally.
    let_bindings: Vec<(String, String)>,
    /// Monotonic counter used to isolate per-cell stdout via a unique sentinel.
    eval_counter: usize,
    /// Interactive command history (loaded from and saved to `~/.verum/repl_history`).
    history: Vec<String>,
    history_path: Option<PathBuf>,
}

impl Repl {
    /// Create a new REPL instance.
    pub fn new(session: Session) -> Self {
        let history_path = default_history_path();
        let history = history_path
            .as_deref()
            .map(load_history_file)
            .unwrap_or_default();
        Self {
            session,
            line_number: 1,
            multiline_buffer: Text::new(),
            mounts: Vec::new(),
            named_decls: IndexMap::new(),
            other_decls: Vec::new(),
            let_bindings: Vec::new(),
            eval_counter: 0,
            history,
            history_path,
        }
    }

    /// Preload a `.vr` source file by parsing and validating its declarations
    /// and committing them into the session.
    pub fn preload(&mut self, path: &Path) -> Result<()> {
        let source = std::fs::read_to_string(path)
            .map_err(|e| anyhow::anyhow!("failed to read `{}`: {e}", path.display()))?;
        let trimmed = strip_shebang_and_bom(&source).trim().to_string();
        if trimmed.is_empty() {
            println!("{} Preloaded (empty): {}", "✓".green(), path.display());
            return Ok(());
        }

        let prev_mounts = self.mounts.clone();
        let prev_named = self.named_decls.clone();
        let prev_other = self.other_decls.clone();
        let prev_lets = self.let_bindings.clone();

        let file_id = FileId::new(0);
        let parser = verum_fast_parser::VerumParser::new();
        let lexer = Lexer::new(&trimmed, file_id);
        if let Ok(module) = parser.parse_module(lexer, file_id)
            && !module.items.is_empty()
            && module.items.iter().all(is_top_level_item)
        {
            self.ingest_top_level_items(&trimmed, &module);
        } else {
            self.other_decls.push(trimmed);
        }

        if let Err(e) = self.validate_session_source() {
            self.mounts = prev_mounts;
            self.named_decls = prev_named;
            self.other_decls = prev_other;
            self.let_bindings = prev_lets;
            return Err(e);
        }

        println!("{} Preloaded: {}", "✓".green(), path.display());
        Ok(())
    }

    /// Run the interactive REPL loop.
    pub fn run(&mut self) -> Result<()> {
        let interactive = io::stdin().is_terminal();
        if interactive {
            self.print_welcome();
        }

        loop {
            let prompt = if self.multiline_buffer.is_empty() {
                format!("verum[{}]> ", self.line_number)
            } else {
                "       ... ".to_string()
            };

            let read_res = if interactive {
                let completions = self.completion_candidates();
                read_line_interactive(&prompt, &self.history, &completions)?
            } else {
                read_line_plain(&prompt)?
            };

            let input = match read_res {
                LineInput::Eof => {
                    if interactive {
                        println!();
                    }
                    break;
                }
                LineInput::Interrupted => {
                    self.multiline_buffer.clear();
                    continue;
                }
                LineInput::Line(line) => line,
            };

            let trimmed = input.trim();
            if trimmed.is_empty() && self.multiline_buffer.is_empty() {
                continue;
            }

            if self.multiline_buffer.is_empty() {
                if let Some(cmd_action) = self.try_handle_command(trimmed)? {
                    match cmd_action {
                        CommandAction::Quit => break,
                        CommandAction::Continue => {
                            self.record_history(trimmed);
                            continue;
                        }
                    }
                }
            }

            if !self.multiline_buffer.is_empty() {
                self.multiline_buffer.push('\n');
            }
            self.multiline_buffer.push_str(&input);

            if self.is_complete(&self.multiline_buffer) {
                let buffer_to_eval = self.multiline_buffer.clone();
                self.multiline_buffer.clear();
                self.record_history(buffer_to_eval.as_str().trim());

                match self.evaluate(&buffer_to_eval) {
                    Ok(output) => {
                        if !output.is_empty() {
                            print!("{}", output);
                            if !output.as_str().ends_with('\n') {
                                println!();
                            }
                        }
                    }
                    Err(e) => {
                        println!("{}: {}", "error".red().bold(), e);
                    }
                }

                self.line_number += 1;
            }
        }

        self.save_history();
        Ok(())
    }

    fn record_history(&mut self, entry: &str) {
        let entry = entry.trim();
        if entry.is_empty() {
            return;
        }
        if self.history.last().map(String::as_str) != Some(entry) {
            self.history.push(entry.to_string());
            if self.history.len() > MAX_HISTORY_ENTRIES {
                let overflow = self.history.len() - MAX_HISTORY_ENTRIES;
                self.history.drain(0..overflow);
            }
        }
    }

    fn save_history(&self) {
        if let Some(path) = &self.history_path {
            let _ = save_history_file(path, &self.history);
        }
    }

    fn try_handle_command(&mut self, trimmed: &str) -> Result<Option<CommandAction>> {
        if !trimmed.starts_with(':') {
            return Ok(None);
        }
        let (cmd, rest) = match trimmed.split_once(char::is_whitespace) {
            Some((c, r)) => (c, r.trim()),
            None => (trimmed, ""),
        };
        match cmd {
            ":quit" | ":q" | ":exit" => {
                println!("Goodbye!");
                return Ok(Some(CommandAction::Quit));
            }
            ":help" | ":h" => self.print_help(),
            ":clear" | ":c" => {
                self.multiline_buffer.clear();
                println!("Buffer cleared");
            }
            ":reset" | ":r" => {
                self.mounts.clear();
                self.named_decls.clear();
                self.other_decls.clear();
                self.let_bindings.clear();
                self.eval_counter = 0;
                self.multiline_buffer.clear();
                println!("REPL reset");
            }
            ":source" => self.print_session_source(),
            ":status" => self.print_status(),
            ":bindings" | ":b" => self.print_bindings(),
            ":history" => self.print_history(),
            ":load" | ":l" => {
                if rest.is_empty() {
                    println!("{}: usage: :load <path/to/file.vr>", "error".red());
                } else if let Err(e) = self.preload(Path::new(rest)) {
                    println!("{}: {}", "error".red(), e);
                }
            }
            ":type" | ":t" => {
                if rest.is_empty() {
                    println!("{}: usage: :type <expr>", "error".red());
                } else {
                    match self.infer_type(rest) {
                        Ok(ty) => println!("{} : {}", rest, ty.cyan()),
                        Err(e) => println!("{}: {}", "error".red(), e),
                    }
                }
            }
            ":time" => {
                if rest.is_empty() {
                    println!("{}: usage: :time <expr>", "error".red());
                } else {
                    match self.evaluate_timed(rest) {
                        Ok((output, compile_ms, run_ms)) => {
                            if !output.is_empty() {
                                print!("{}", output);
                                if !output.ends_with('\n') {
                                    println!();
                                }
                            }
                            println!(
                                "{}",
                                format!("(compile: {compile_ms:.1}ms, exec: {run_ms:.2}ms)")
                                    .dimmed()
                            );
                        }
                        Err(e) => println!("{}: {}", "error".red(), e),
                    }
                }
            }
            _ => {
                println!(
                    "{}: unknown command `{}` (type :help for available commands)",
                    "error".red(),
                    cmd
                );
            }
        }
        Ok(Some(CommandAction::Continue))
    }

    fn print_welcome(&self) {
        println!("{}", "Verum REPL".bold());
        println!(
            "Version: {}  (full stdlib + type checker + script prelude)",
            env!("CARGO_PKG_VERSION")
        );
        println!("Type :help for commands, :quit or Ctrl-D to exit\n");
    }

    fn print_help(&self) {
        println!("{}", "\nREPL Commands:".bold());
        println!("  :help, :h          Show this help");
        println!("  :quit, :q, :exit   Exit REPL");
        println!("  :type, :t <expr>   Show inferred type of an expression");
        println!("  :load, :l <file>   Load declarations from a .vr file");
        println!("  :time <expr>       Evaluate and show compile + execution timings");
        println!("  :bindings, :b      List active session bindings and declarations");
        println!("  :history           Show recent command history");
        println!("  :source            Show assembled session source");
        println!("  :status            Show pipeline and session status");
        println!("  :clear, :c         Clear pending multiline input");
        println!("  :reset, :r         Reset all session state");
        println!();
        println!("{}", "Examples:".bold());
        println!("  1 + 2 * 3                              (auto-prints 7)");
        println!("  let xs = [1, 2, 3]                     (runtime binding, persists)");
        println!("  xs.len() * 10                          (auto-prints 30)");
        println!("  :type xs                               (shows List<Int>)");
        println!("  fn twice(n: Int) -> Int {{ n * 2 }}");
        println!("  twice(21)                              (auto-prints 42)");
        println!();
    }

    fn print_status(&self) {
        println!();
        println!("{}", "REPL Pipeline".bold());
        println!("{}", "═".repeat(48).cyan());
        println!("{} Parser & script mode (verum_fast_parser)", "✓".green());
        println!("{} Type checker & embedded stdlib archive", "✓".green());
        println!("{} Demand-driven script prelude", "✓".green());
        println!("{} VBC codegen + interpreter (with global ctors)", "✓".green());
        println!(
            "{} Session: {} mount(s), {} decl(s), {} binding(s)",
            "✓".green(),
            self.mounts.len(),
            self.named_decls.len() + self.other_decls.len(),
            self.let_bindings.len()
        );
        println!();
    }

    fn print_bindings(&self) {
        if self.named_decls.is_empty() && self.let_bindings.is_empty() && self.mounts.is_empty() {
            println!("{}", "No session bindings or declarations.".dimmed());
            return;
        }
        if !self.mounts.is_empty() {
            println!("{}", "Mounts:".bold());
            for m in &self.mounts {
                println!("  {}", m.trim());
            }
        }
        if !self.named_decls.is_empty() {
            println!("{}", "Declarations:".bold());
            for name in self.named_decls.keys() {
                println!("  {}", name.cyan());
            }
        }
        if !self.let_bindings.is_empty() {
            println!("{}", "Bindings:".bold());
            for (name, stmt) in &self.let_bindings {
                println!("  {} ({})", name.cyan(), stmt.trim().dimmed());
            }
        }
    }

    fn print_history(&self) {
        if self.history.is_empty() {
            println!("{}", "History is empty.".dimmed());
            return;
        }
        for (idx, item) in self.history.iter().enumerate() {
            println!("{:>4}  {}", idx + 1, item.replace('\n', " ⏎ "));
        }
    }

    fn print_session_source(&self) {
        let src = self.assemble_source(None);
        if self.mounts.is_empty()
            && self.named_decls.is_empty()
            && self.other_decls.is_empty()
            && self.let_bindings.is_empty()
        {
            println!("{}", "Session source is empty.".dimmed());
        } else {
            println!("{}", "Session source:".bold());
            println!("{}", src);
        }
    }

    /// String- and comment-aware delimiter balance check across `()`, `[]`, `{}`.
    pub fn is_complete(&self, input: &str) -> bool {
        let bytes = input.as_bytes();
        let mut parens = 0i32;
        let mut brackets = 0i32;
        let mut braces = 0i32;
        let mut i = 0usize;
        while i < bytes.len() {
            let b = bytes[i];
            // Line comment `// ... \n`
            if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                i += 2;
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            // Block comment `/* ... */` (supports nesting)
            if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                let mut depth = 1usize;
                i += 2;
                while i < bytes.len() && depth > 0 {
                    if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                        depth += 1;
                        i += 2;
                    } else if bytes[i] == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                        depth -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                if depth > 0 {
                    return false;
                }
                continue;
            }
            // Triple-quoted string `"""..."""`
            if b == b'"'
                && i + 2 < bytes.len()
                && bytes[i + 1] == b'"'
                && bytes[i + 2] == b'"'
            {
                i += 3;
                let mut closed = false;
                while i + 2 < bytes.len() {
                    if bytes[i] == b'"' && bytes[i + 1] == b'"' && bytes[i + 2] == b'"' {
                        i += 3;
                        closed = true;
                        break;
                    }
                    i += 1;
                }
                if !closed {
                    return false;
                }
                continue;
            }
            // Quoted string `"..."` or char literal `'...'`
            if b == b'"' || b == b'\'' {
                let quote = b;
                i += 1;
                let mut closed = false;
                while i < bytes.len() {
                    if bytes[i] == b'\\' {
                        i += 2;
                        continue;
                    }
                    if bytes[i] == quote {
                        i += 1;
                        closed = true;
                        break;
                    }
                    i += 1;
                }
                if !closed {
                    return false;
                }
                continue;
            }
            match b {
                b'(' => parens += 1,
                b')' => parens -= 1,
                b'[' => brackets += 1,
                b']' => brackets -= 1,
                b'{' => braces += 1,
                b'}' => braces -= 1,
                _ => {}
            }
            i += 1;
        }
        parens <= 0 && brackets <= 0 && braces <= 0
    }

    /// Evaluate a complete REPL input cell.
    pub fn evaluate(&mut self, input: &str) -> Result<Text> {
        debug!("Evaluating: {}", input);
        let trimmed = input.trim();
        if trimmed.is_empty() {
            return Ok(Text::new());
        }

        let file_id = FileId::new(u32::MAX - self.line_number as u32);
        let parser = verum_fast_parser::VerumParser::new();

        // 1. Multi-statement cell starting with `let NAME [: T] = EXPR; <residual>`:
        //    persist the leading binding cleanly, then evaluate `<residual>`.
        if let Some((leading_let, residual)) = split_leading_let(trimmed) {
            let residual_trimmed = residual.trim();
            if !residual_trimmed.is_empty() {
                let _ = self.evaluate(leading_let.trim_end_matches(';'))?;
                return self.evaluate(residual_trimmed);
            }
        }

        // 2. Standalone `let [mut] NAME [: TYPE] = EXPR[;]` → persist inside
        //    the script wrapper's ordered `let_bindings` so any runtime value
        //    (`List`, `Map`, `Text`, `?`, closures, structs) works AND re-binding
        //    the same name shadows naturally.
        if let Some((name, _ty_opt, _expr_src)) = parse_repl_let(trimmed) {
            let stmt = if trimmed.ends_with(';') {
                trimmed.to_string()
            } else {
                format!("{trimmed};")
            };
            let name_owned = name.to_string();

            // Validate & execute BEFORE committing so compile/runtime errors
            // never poison the session and initializer output is shown once.
            let cell = format!("{stmt}\nlet _ = &{name_owned};");
            let (stdout, _, _) = self.compile_and_run_cell(&cell)?;
            self.let_bindings.push((name_owned.clone(), stmt));
            let mut out = stdout;
            if !out.is_empty() && !out.ends_with('\n') {
                out.push('\n');
            }
            out.push_str(&format!("{} bound {}", "✓".green(), name_owned.cyan()));
            return Ok(out.into());
        }

        // 3. Top-level items (`fn`, `type`, `protocol`, `implement`, `const`,
        //    `static`, `mount`, `context`). Checked before expressions so
        //    `mount core.io;` or `fn foo() -> Int { 1 }` persist cleanly.
        let lexer = Lexer::new(trimmed, file_id);
        if let Ok(module) = parser.parse_module(lexer, file_id)
            && !module.items.is_empty()
            && module.items.iter().all(is_top_level_item)
        {
            let prev_mounts = self.mounts.clone();
            let prev_named = self.named_decls.clone();
            let prev_other = self.other_decls.clone();

            self.ingest_top_level_items(trimmed, &module);
            if let Err(e) = self.validate_session_source() {
                self.mounts = prev_mounts;
                self.named_decls = prev_named;
                self.other_decls = prev_other;
                return Err(e);
            }
            let count = module.items.len();
            return Ok(format!("{} {} item(s) defined", "✓".green(), count).into());
        }

        // 4. Bare expression (checked BEFORE script statements so `1 + 2`,
        //    `twice(21)`, `"hi".len()`, `[1, 2, 3]` auto-print their value!).
        if !trimmed.ends_with(';')
            && let Ok(expr) = parser.parse_expr_str(trimmed, file_id)
        {
            let cell = if should_suppress_auto_print(&expr) {
                format!("{trimmed};")
            } else {
                format!("println({trimmed});")
            };
            let (stdout, _, _) = self.compile_and_run_cell(&cell)?;
            return Ok(stdout.into());
        }

        // 5. General script-mode statements (`print(x);`, `for i in 0..3 { ... }`,
        //    `defer ...;`, multi-statement blocks, etc.).
        if parser.parse_module_script_str(trimmed, file_id).is_ok() {
            let (stdout, _, _) = self.compile_and_run_cell(trimmed)?;
            return Ok(stdout.into());
        }

        Err(anyhow::anyhow!("could not parse input"))
    }

    fn evaluate_timed(&mut self, expr_src: &str) -> Result<(String, f64, f64)> {
        let trimmed = expr_src.trim();
        let file_id = FileId::new(u32::MAX - self.line_number as u32);
        let parser = verum_fast_parser::VerumParser::new();
        let cell = if !trimmed.ends_with(';')
            && let Ok(expr) = parser.parse_expr_str(trimmed, file_id)
            && !should_suppress_auto_print(&expr)
        {
            format!("println({trimmed});")
        } else {
            trimmed.to_string()
        };
        self.compile_and_run_cell(&cell)
    }

    /// Infer the Verum type of `expr_src` in the active REPL session.
    pub fn infer_type(&self, expr_src: &str) -> Result<Text> {
        let trimmed = expr_src.trim().trim_end_matches(';').trim();
        let parser = verum_fast_parser::VerumParser::new();
        let mut block_src = String::from("{\n");
        for (_, stmt) in &self.let_bindings {
            block_src.push_str("    ");
            block_src.push_str(stmt);
            block_src.push('\n');
        }
        block_src.push_str("    ");
        block_src.push_str(trimmed);
        block_src.push_str("\n}\n");

        let probe_expr = parser
            .parse_expr_str(&block_src, FileId::new(0))
            .map_err(|errs| {
                let first = errs
                    .iter()
                    .next()
                    .map(|e| e.to_string())
                    .unwrap_or_else(|| "parse error".to_string());
                anyhow::anyhow!("parse error: {first}")
            })?;

        let source = self.assemble_source(Some(&format!("let __repl_type_keep__ = ({trimmed});")));
        let mut session = Session::new(self.repl_compiler_options());
        let mut pipeline = CompilationPipeline::new_interpreter(&mut session);
        match pipeline.infer_script_expr_type(&source, probe_expr) {
            Ok(ty) => Ok(ty),
            Err(e) => Err(anyhow::anyhow!("{}", format_session_errors(&session, e))),
        }
    }

    fn ingest_top_level_items(&mut self, raw_source: &str, module: &verum_ast::Module) {
        if module.items.len() == 1 {
            let item = &module.items[0];
            match &item.kind {
                ItemKind::Mount(_) => {
                    let s = raw_source.trim().to_string();
                    if !self.mounts.contains(&s) {
                        self.mounts.push(s);
                    }
                    return;
                }
                ItemKind::Function(f) => {
                    self.named_decls
                        .insert(format!("fn:{}", f.name.name), raw_source.trim().to_string());
                    return;
                }
                ItemKind::Type(t) => {
                    self.named_decls
                        .insert(format!("type:{}", t.name.name), raw_source.trim().to_string());
                    return;
                }
                ItemKind::Protocol(p) => {
                    self.named_decls.insert(
                        format!("protocol:{}", p.name.name),
                        raw_source.trim().to_string(),
                    );
                    return;
                }
                ItemKind::Const(c) => {
                    self.named_decls.insert(
                        format!("const:{}", c.name.name),
                        raw_source.trim().to_string(),
                    );
                    return;
                }
                ItemKind::Static(s) => {
                    self.named_decls.insert(
                        format!("static:{}", s.name.name),
                        raw_source.trim().to_string(),
                    );
                    return;
                }
                _ => {}
            }
        }
        self.other_decls.push(raw_source.trim().to_string());
    }

    fn assemble_source(&self, cell_code: Option<&str>) -> String {
        let mut src = String::from("#!/usr/bin/env verum\n");
        for m in &self.mounts {
            src.push_str(m);
            src.push('\n');
        }
        for d in self.named_decls.values() {
            src.push_str(d);
            src.push('\n');
        }
        for d in &self.other_decls {
            src.push_str(d);
            src.push('\n');
        }
        for (_, stmt) in &self.let_bindings {
            src.push_str(stmt);
            src.push('\n');
        }
        if let Some(code) = cell_code {
            src.push_str(code);
            src.push('\n');
        } else if self.let_bindings.is_empty() {
            src.push_str("();\n");
        }
        src
    }

    fn repl_compiler_options(&self) -> CompilerOptions {
        let mut opts = self.session.options().clone();
        opts.input = PathBuf::from("<repl>");
        opts.script_mode = true;
        opts
    }

    fn compile_session_source(&self, source: &str) -> Result<std::sync::Arc<verum_vbc::VbcModule>> {
        // Drop the private session's recorded Arc before image admission
        // needs exclusive access to the finalized module.
        let mut session = Session::new(self.repl_compiler_options());
        let mut pipeline = CompilationPipeline::new_interpreter(&mut session);
        pipeline
            .compile_string_to_vbc(source)
            .map_err(|e| anyhow::anyhow!("{}", format_session_errors(&session, e)))
    }

    fn validate_session_source(&self) -> Result<()> {
        self.compile_session_source(&self.assemble_source(None)).map(drop)
    }

    fn compile_cell_image(&self, source: &str) -> Result<InterpreterImage> {
        let mut image = InterpreterImage::from_linked(self.compile_session_source(source)?)?;
        image.prepare_dispatch();
        Ok(image)
    }

    fn start_cell_vm(&self, image: InterpreterImage) -> Result<Interpreter> {
        let config = InterpreterConfig {
            timeout_ms: 0,
            max_instructions: 0,
            cancel_flag: self.session.options().cancel_flag.clone(),
            target_capabilities: self.session.execution_target()?,
            ..InterpreterConfig::default()
        };
        let mut interpreter = self.session.instantiate_interpreter(image, config)?;
        interpreter.state.enable_output_capture();
        self.session.configure_interpreter_diagnostics(&mut interpreter)?;
        self.session.check_execution_cancelled()?;
        interpreter
            .run_global_ctors()
            .map_err(|e| anyhow::anyhow!("runtime init error: {e:?}"))?;
        self.session.check_execution_cancelled()?;
        Ok(interpreter)
    }

    fn compile_and_run_cell(&mut self, cell_code: &str) -> Result<(String, f64, f64)> {
        self.eval_counter += 1;
        let marker = format!("__VERUM_REPL_CELL_START_{}__", self.eval_counter);
        let wrapped_cell = if self.let_bindings.is_empty() {
            cell_code.to_string()
        } else {
            format!("print(\"{marker}\");\n{cell_code}")
        };
        let source = self.assemble_source(Some(&wrapped_cell));

        let t_compile = Instant::now();
        let image = self.compile_cell_image(&source)?;
        let compile_ms = t_compile.elapsed().as_secs_f64() * 1e3;

        let vbc_module = image.module();
        let entry_id = match vbc_module.entry_main_for(None) {
            verum_vbc::module::EntryMain::Unique { index } => vbc_module.functions[index].id,
            verum_vbc::module::EntryMain::None => {
                return Err(anyhow::anyhow!("internal: REPL entry function not found"));
            }
            verum_vbc::module::EntryMain::Ambiguous { candidates } => {
                return Err(anyhow::anyhow!(
                    "internal: ambiguous REPL entry point: {}",
                    candidates.join(", ")
                ));
            }
        };

        let t_run = Instant::now();
        let mut interpreter = self.start_cell_vm(image)?;
        interpreter
            .execute_function(entry_id)
            .map_err(|e| anyhow::anyhow!("runtime error: {e:?}"))?;
        let run_ms = t_run.elapsed().as_secs_f64() * 1e3;

        let raw_stdout = interpreter.state.get_stdout().to_string();
        let cell_stdout = if self.let_bindings.is_empty() {
            raw_stdout
        } else {
            let needle = format!("{marker}\n");
            match raw_stdout.find(&needle) {
                Some(idx) => raw_stdout[idx + needle.len()..].to_string(),
                None => raw_stdout,
            }
        };
        Ok((cell_stdout, compile_ms, run_ms))
    }

    fn completion_candidates(&self) -> Vec<String> {
        let mut out: Vec<String> = vec![
            ":help", ":quit", ":type", ":load", ":time", ":bindings", ":history", ":source",
            ":status", ":clear", ":reset",
            "let", "fn", "type", "implement", "protocol", "mount", "match", "if", "else",
            "for", "while", "loop", "return", "async", "await", "defer", "unsafe",
            "print", "println", "assert", "assert_eq",
            "args", "env", "var", "var_opt", "set_var", "exit", "die",
            "read_file", "write_file", "read_bytes", "write_bytes", "fs", "Path", "PathBuf",
            "json", "JsonValue", "toml", "Regex", "sh", "sh_check", "ShellCommand",
            "glob", "glob_files", "glob_dirs", "Duration", "Instant", "Http1Client",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        for key in self.named_decls.keys() {
            if let Some((_, name)) = key.split_once(':') {
                out.push(name.to_string());
            }
        }
        for (name, _) in &self.let_bindings {
            if !out.contains(name) {
                out.push(name.clone());
            }
        }
        out.sort();
        out.dedup();
        out
    }
}

enum CommandAction {
    Quit,
    Continue,
}

enum LineInput {
    Line(String),
    Interrupted,
    Eof,
}

fn format_session_errors(session: &Session, fallback: anyhow::Error) -> String {
    let diags = session.diagnostics();
    let msgs: Vec<String> = diags
        .iter()
        .filter(|d| d.is_error())
        .map(|d| d.message().to_string())
        .collect();
    if msgs.is_empty() {
        fallback.to_string()
    } else {
        msgs.join("\n")
    }
}

fn strip_shebang_and_bom(source: &str) -> &str {
    let s = source.strip_prefix('\u{FEFF}').unwrap_or(source);
    if s.starts_with("#!") {
        match s.find('\n') {
            Some(pos) => &s[pos + 1..],
            None => "",
        }
    } else {
        s
    }
}

fn should_suppress_auto_print(expr: &verum_ast::Expr) -> bool {
    use verum_ast::expr::{BinOp, ExprKind};
    use verum_ast::ty::PathSegment;
    match &expr.kind {
        ExprKind::Call { func, .. } => matches!(
            &func.kind,
            ExprKind::Path(p)
                if p.segments.len() == 1
                    && matches!(
                        p.segments.first(),
                        Some(PathSegment::Name(id))
                            if matches!(
                                id.name.as_str(),
                                "print"
                                    | "println"
                                    | "eprint"
                                    | "eprintln"
                                    | "exit"
                                    | "die"
                                    | "panic"
                                    | "assert"
                                    | "assert_eq"
                            )
                    )
        ),
        ExprKind::Return(_)
        | ExprKind::Break { .. }
        | ExprKind::Continue { .. }
        | ExprKind::Loop { .. }
        | ExprKind::While { .. }
        | ExprKind::For { .. }
        | ExprKind::ForAwait { .. } => true,
        ExprKind::Binary { op, .. } => matches!(
            op,
            BinOp::Assign
                | BinOp::AddAssign
                | BinOp::SubAssign
                | BinOp::MulAssign
                | BinOp::DivAssign
                | BinOp::RemAssign
        ),
        _ => false,
    }
}

fn default_history_path() -> Option<PathBuf> {
    let home = std::env::var_os("HOME")
        .or_else(|| std::env::var_os("USERPROFILE"))?;
    Some(PathBuf::from(home).join(".verum").join("repl_history"))
}

fn load_history_file(path: &Path) -> Vec<String> {
    let Ok(text) = std::fs::read_to_string(path) else {
        return Vec::new();
    };
    text.lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.replace("\\n", "\n"))
        .rev()
        .take(MAX_HISTORY_ENTRIES)
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect()
}

fn save_history_file(path: &Path, history: &[String]) -> io::Result<()> {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)?;
    }
    let mut out = String::new();
    for entry in history {
        out.push_str(&entry.replace('\n', "\\n"));
        out.push('\n');
    }
    std::fs::write(path, out)
}

fn read_line_plain(prompt: &str) -> io::Result<LineInput> {
    if io::stdout().is_terminal() {
        print!("{}", prompt.cyan());
        io::stdout().flush()?;
    }
    let mut input = String::new();
    if io::stdin().read_line(&mut input)? == 0 {
        return Ok(LineInput::Eof);
    }
    while input.ends_with('\n') || input.ends_with('\r') {
        input.pop();
    }
    Ok(LineInput::Line(input))
}

#[cfg(not(unix))]
fn read_line_interactive(
    prompt: &str,
    _history: &[String],
    _completions: &[String],
) -> io::Result<LineInput> {
    read_line_plain(prompt)
}

#[cfg(unix)]
fn read_line_interactive(
    prompt: &str,
    history: &[String],
    completions: &[String],
) -> io::Result<LineInput> {
    use std::io::Read;
    use std::os::fd::AsRawFd;

    struct RawGuard {
        fd: libc::c_int,
        orig: libc::termios,
    }
    impl Drop for RawGuard {
        fn drop(&mut self) {
            // SAFETY: restoring previously captured termios struct on the same valid fd.
            unsafe {
                libc::tcsetattr(self.fd, libc::TCSADRAIN, &self.orig);
            }
        }
    }

    let stdin = io::stdin();
    let fd = stdin.as_raw_fd();
    let mut orig: libc::termios = unsafe { std::mem::zeroed() };
    // SAFETY: valid stdin fd and properly aligned termios output buffer.
    if unsafe { libc::tcgetattr(fd, &mut orig) } != 0 {
        return read_line_plain(prompt);
    }
    let mut raw = orig;
    raw.c_lflag &= !(libc::ICANON | libc::ECHO | libc::ISIG);
    raw.c_iflag &= !(libc::IXON | libc::ICRNL);
    raw.c_cc[libc::VMIN] = 1;
    raw.c_cc[libc::VTIME] = 0;
    // SAFETY: enabling raw input mode; restored unconditionally by `_guard` on drop.
    if unsafe { libc::tcsetattr(fd, libc::TCSADRAIN, &raw) } != 0 {
        return read_line_plain(prompt);
    }
    let _guard = RawGuard { fd, orig };

    let mut chars: Vec<char> = Vec::new();
    let mut cursor: usize = 0;
    let mut hist_idx: Option<usize> = None;
    let mut saved_draft = String::new();

    let redraw = |chars: &[char], cursor: usize| -> io::Result<()> {
        let mut out = io::stdout();
        let line: String = chars.iter().collect();
        write!(out, "\r\x1b[2K{}{}", prompt.cyan(), line)?;
        let tail = chars.len().saturating_sub(cursor);
        if tail > 0 {
            write!(out, "\x1b[{}D", tail)?;
        }
        out.flush()
    };

    redraw(&chars, cursor)?;

    let mut lock = stdin.lock();
    let mut byte = [0u8; 1];
    loop {
        if lock.read(&mut byte)? == 0 {
            return Ok(LineInput::Eof);
        }
        match byte[0] {
            b'\r' | b'\n' => {
                print!("\r\n");
                io::stdout().flush()?;
                return Ok(LineInput::Line(chars.into_iter().collect()));
            }
            3 => {
                // Ctrl-C: cancel current line cleanly.
                print!("^C\r\n");
                io::stdout().flush()?;
                return Ok(LineInput::Interrupted);
            }
            4 => {
                // Ctrl-D: EOF on empty line, forward-delete otherwise.
                if chars.is_empty() {
                    return Ok(LineInput::Eof);
                }
                if cursor < chars.len() {
                    chars.remove(cursor);
                    redraw(&chars, cursor)?;
                }
            }
            1 => {
                // Ctrl-A: Home
                cursor = 0;
                redraw(&chars, cursor)?;
            }
            5 => {
                // Ctrl-E: End
                cursor = chars.len();
                redraw(&chars, cursor)?;
            }
            11 => {
                // Ctrl-K: kill to end of line
                chars.truncate(cursor);
                redraw(&chars, cursor)?;
            }
            21 => {
                // Ctrl-U: kill to start of line
                chars.drain(0..cursor);
                cursor = 0;
                redraw(&chars, cursor)?;
            }
            23 => {
                // Ctrl-W: delete previous word
                while cursor > 0 && chars[cursor - 1].is_whitespace() {
                    cursor -= 1;
                    chars.remove(cursor);
                }
                while cursor > 0 && !chars[cursor - 1].is_whitespace() {
                    cursor -= 1;
                    chars.remove(cursor);
                }
                redraw(&chars, cursor)?;
            }
            12 => {
                // Ctrl-L: clear screen
                print!("\x1b[2J\x1b[H");
                redraw(&chars, cursor)?;
            }
            9 => {
                // Tab: prefix completion on current word
                let mut start = cursor;
                while start > 0 {
                    let c = chars[start - 1];
                    if c.is_alphanumeric() || c == '_' || c == ':' {
                        start -= 1;
                    } else {
                        break;
                    }
                }
                let prefix: String = chars[start..cursor].iter().collect();
                if !prefix.is_empty() {
                    let matches: Vec<&str> = completions
                        .iter()
                        .map(String::as_str)
                        .filter(|cand| cand.starts_with(&prefix))
                        .collect();
                    if matches.len() == 1 {
                        let replacement: Vec<char> = matches[0].chars().collect();
                        chars.splice(start..cursor, replacement.iter().copied());
                        cursor = start + replacement.len();
                        redraw(&chars, cursor)?;
                    } else if matches.len() > 1 {
                        let common = longest_common_prefix(&matches);
                        if common.len() > prefix.len() {
                            let replacement: Vec<char> = common.chars().collect();
                            chars.splice(start..cursor, replacement.iter().copied());
                            cursor = start + replacement.len();
                            redraw(&chars, cursor)?;
                        } else {
                            print!("\r\n{}\r\n", matches.join("  ").dimmed());
                            redraw(&chars, cursor)?;
                        }
                    }
                }
            }
            8 | 127 => {
                // Backspace
                if cursor > 0 {
                    cursor -= 1;
                    chars.remove(cursor);
                    redraw(&chars, cursor)?;
                }
            }
            27 => {
                // Escape sequence (arrows, Home/End, Delete)
                let mut seq = [0u8; 2];
                if lock.read(&mut seq[0..1])? == 0 {
                    continue;
                }
                if seq[0] == b'[' {
                    if lock.read(&mut seq[1..2])? == 0 {
                        continue;
                    }
                    match seq[1] {
                        b'A' => {
                            // Up arrow: previous history entry
                            if !history.is_empty() {
                                let next_idx = match hist_idx {
                                    None => {
                                        saved_draft = chars.iter().collect();
                                        history.len() - 1
                                    }
                                    Some(i) => i.saturating_sub(1),
                                };
                                hist_idx = Some(next_idx);
                                chars = history[next_idx].chars().collect();
                                cursor = chars.len();
                                redraw(&chars, cursor)?;
                            }
                        }
                        b'B' => {
                            // Down arrow: next history entry or restore draft
                            if let Some(i) = hist_idx {
                                if i + 1 < history.len() {
                                    hist_idx = Some(i + 1);
                                    chars = history[i + 1].chars().collect();
                                } else {
                                    hist_idx = None;
                                    chars = saved_draft.chars().collect();
                                }
                                cursor = chars.len();
                                redraw(&chars, cursor)?;
                            }
                        }
                        b'C' => {
                            // Right arrow
                            if cursor < chars.len() {
                                cursor += 1;
                                redraw(&chars, cursor)?;
                            }
                        }
                        b'D' => {
                            // Left arrow
                            if cursor > 0 {
                                cursor -= 1;
                                redraw(&chars, cursor)?;
                            }
                        }
                        b'H' => {
                            cursor = 0;
                            redraw(&chars, cursor)?;
                        }
                        b'F' => {
                            cursor = chars.len();
                            redraw(&chars, cursor)?;
                        }
                        b'3' => {
                            // Delete key: ESC [ 3 ~
                            let mut tilde = [0u8; 1];
                            let _ = lock.read(&mut tilde);
                            if tilde[0] == b'~' && cursor < chars.len() {
                                chars.remove(cursor);
                                redraw(&chars, cursor)?;
                            }
                        }
                        _ => {}
                    }
                }
            }
            b if b >= 0x20 => {
                // UTF-8 character input (1..4 bytes)
                let width = utf8_char_width(b);
                let mut buf = [0u8; 4];
                buf[0] = b;
                let mut ok = true;
                for slot in buf.iter_mut().take(width).skip(1) {
                    if lock.read(std::slice::from_mut(slot))? == 0 {
                        ok = false;
                        break;
                    }
                }
                if ok && let Ok(s) = std::str::from_utf8(&buf[..width]) {
                    for ch in s.chars() {
                        chars.insert(cursor, ch);
                        cursor += 1;
                    }
                    redraw(&chars, cursor)?;
                }
            }
            _ => {}
        }
    }
}

#[cfg(unix)]
fn utf8_char_width(first: u8) -> usize {
    if first < 0x80 {
        1
    } else if (first & 0xE0) == 0xC0 {
        2
    } else if (first & 0xF0) == 0xE0 {
        3
    } else if (first & 0xF8) == 0xF0 {
        4
    } else {
        1
    }
}

#[cfg(unix)]
fn longest_common_prefix(items: &[&str]) -> String {
    let Some(first) = items.first() else {
        return String::new();
    };
    let mut prefix: Vec<char> = first.chars().collect();
    for item in items.iter().skip(1) {
        let mut matched = 0;
        for (a, b) in prefix.iter().zip(item.chars()) {
            if *a == b {
                matched += 1;
            } else {
                break;
            }
        }
        prefix.truncate(matched);
    }
    prefix.into_iter().collect()
}

fn parse_repl_let(input: &str) -> Option<(&str, Option<&str>, &str)> {
    let trimmed = input.trim().trim_end_matches(';').trim();
    let rest = trimmed.strip_prefix("let ")?;
    let rest = rest.strip_prefix("mut ").unwrap_or(rest);
    let eq = rest.find('=')?;
    let lhs = rest[..eq].trim();
    let expr = rest[eq + 1..].trim();
    if lhs.is_empty() || expr.is_empty() {
        return None;
    }
    if let Some(colon) = lhs.find(':') {
        let name = lhs[..colon].trim();
        let ty = lhs[colon + 1..].trim();
        if !is_simple_ident(name) || ty.is_empty() {
            return None;
        }
        Some((name, Some(ty), expr))
    } else {
        if !is_simple_ident(lhs) {
            return None;
        }
        Some((lhs, None, expr))
    }
}

fn is_simple_ident(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_alphabetic() || c == '_' => {}
        _ => return false,
    }
    chars.all(|c| c.is_alphanumeric() || c == '_')
}

/// Split `let NAME [: TYPE] = EXPR; <residual>` into the leading `let`
/// statement and the residual text after the top-level `;`.
fn split_leading_let(input: &str) -> Option<(String, String)> {
    let trimmed = input.trim_start();
    if !trimmed.starts_with("let ") && !trimmed.starts_with("let\t") {
        return None;
    }
    let bytes = trimmed.as_bytes();
    let mut depth_paren = 0i32;
    let mut depth_brace = 0i32;
    let mut depth_brack = 0i32;
    let mut in_string: Option<u8> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_string {
            if b == b'\\' {
                i = i.saturating_add(2);
                continue;
            }
            if b == q {
                in_string = None;
            }
        } else {
            match b {
                b'"' | b'\'' => in_string = Some(b),
                b'(' => depth_paren += 1,
                b')' => depth_paren -= 1,
                b'{' => depth_brace += 1,
                b'}' => depth_brace -= 1,
                b'[' => depth_brack += 1,
                b']' => depth_brack -= 1,
                b';' if depth_paren == 0 && depth_brace == 0 && depth_brack == 0 => {
                    let leading = trimmed[..=i].to_string();
                    let residual = trimmed[i + 1..].to_string();
                    return Some((leading, residual));
                }
                _ => {}
            }
        }
        i += 1;
    }
    None
}

fn is_top_level_item(item: &verum_ast::Item) -> bool {
    matches!(
        &item.kind,
        ItemKind::Function(_)
            | ItemKind::Type(_)
            | ItemKind::Protocol(_)
            | ItemKind::Impl(_)
            | ItemKind::Static(_)
            | ItemKind::Const(_)
            | ItemKind::Mount(_)
            | ItemKind::Context(_)
    )
}
