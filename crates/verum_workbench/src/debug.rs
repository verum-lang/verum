//! Interactive VBC Tier-0 Debugger for Verum Studio (Milestone S3).
//!
//! Compiles a `.vr` source unit to VBC bytecode with debug metadata and drives
//! execution through the cold [`dispatch_loop_debug`] loop so normal Tier-0
//! interpretation pays zero overhead.
//!
//! Capabilities:
//! - Source-line breakpoints (resolved against the VBC source map or AST function/statement map)
//! - Stop-on-entry, Continue, Step Over, Step Into, Step Out
//! - Live call stack with source locations
//! - Live local & parameter variable inspection (plus non-unit register fallback)
//! - Live CBGR runtime counters (`tier0_refs`, `tier1_refs`, `tier2_refs`, `cbgr_checks`, `cbgr_violations`)
//! - Strict safety ceilings (`MAX_STEP_INSTRUCTIONS` + `STEP_TIMEOUT_MS`) to prevent runaway loops

use anyhow::{Context, Result, bail};
use serde::Serialize;
use std::sync::Arc;
use tokio::sync::{mpsc, oneshot};
use verum_ast::{FileId, Item, ItemKind, Module, decl::ImplItemKind};
use verum_common::{List, Map, Set, Text};
use verum_fast_parser::VerumParser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    instruction::Reg,
    interpreter::{
        DebugControl, DebugRunOutcome, InterpreterConfig, InterpreterState, dispatch_loop_debug,
    },
    module::{FunctionId, SourceMap, SourceMapEntry, VbcModule},
    types::StringId,
    value::Value,
};

const MAX_STEP_INSTRUCTIONS: u64 = 2_000_000;
const STEP_TIMEOUT_MS: u64 = 5_000;
const MAX_FRAMES: usize = 64;
const MAX_VARS: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepAction {
    Continue,
    Next,
    StepIn,
    StepOut,
}

impl StepAction {
    pub fn parse(raw: &str) -> Result<Self> {
        match raw {
            "continue" => Ok(Self::Continue),
            "next" | "over" | "step_over" => Ok(Self::Next),
            "step_in" | "in" | "stepIn" => Ok(Self::StepIn),
            "step_out" | "out" | "stepOut" => Ok(Self::StepOut),
            other => bail!("Unsupported debug step action: {other}"),
        }
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct BreakpointInfo {
    pub line: u32,
    pub actual_line: u32,
    pub verified: bool,
    pub pc: Option<u32>,
}

#[derive(Clone, Debug, Serialize)]
pub struct StackFrameInfo {
    pub id: usize,
    pub name: Text,
    pub line: Option<u32>,
    pub column: Option<u32>,
    pub pc: u32,
    pub is_current: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct CbgrRefMeta {
    pub tier: u8,
    pub kind: &'static str,
    pub generation: Option<u32>,
    pub epoch: Option<u16>,
    pub capabilities: Option<Text>,
    pub valid: Option<bool>,
    pub mutable: Option<bool>,
}

#[derive(Clone, Debug, Serialize)]
pub struct VariableInfo {
    pub name: Text,
    pub value: Text,
    pub ty: Text,
    pub is_parameter: bool,
    pub register: u16,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cbgr: Option<CbgrRefMeta>,
}

#[derive(Clone, Debug, Serialize)]
pub struct EvalResult {
    pub expression: Text,
    pub value: Text,
    pub ty: Text,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cbgr: Option<CbgrRefMeta>,
}

#[derive(Clone, Debug, Default, Serialize)]
pub struct CbgrRuntimeCounters {
    pub tier0_refs: u64,
    pub tier1_refs: u64,
    pub tier2_refs: u64,
    pub cbgr_checks: u64,
    pub cbgr_violations: u64,
}

#[derive(Clone, Debug, Serialize)]
pub struct DebugSnapshot {
    pub status: &'static str,
    pub stop_reason: Option<&'static str>,
    pub path: Option<Text>,
    pub line: Option<u32>,
    pub column: Option<u32>,
    pub pc: Option<u32>,
    pub instructions_executed: u64,
    pub return_value: Option<Text>,
    pub error: Option<Text>,
    pub frames: List<StackFrameInfo>,
    pub variables: List<VariableInfo>,
    pub selected_frame: usize,
    pub cbgr: CbgrRuntimeCounters,
    pub breakpoints: List<BreakpointInfo>,
    pub stdout: Text,
    pub stderr: Text,
}

struct ResolvedBp {
    requested_line: u32,
    actual_line: u32,
    function_id: FunctionId,
    pc: u32,
    verified: bool,
}

struct ActiveSession {
    path: Text,
    module: Arc<VbcModule>,
    state: InterpreterState,
    status: &'static str,
    stop_reason: Option<&'static str>,
    return_value: Option<Text>,
    error: Option<Text>,
    breakpoints: List<ResolvedBp>,
}

pub struct DebugController {
    pending_breakpoints: Map<Text, List<u32>>,
    session: Option<ActiveSession>,
}

enum DebugCommand {
    Start {
        path: Text,
        source: Text,
        breakpoints: Option<List<u32>>,
        stop_on_entry: bool,
        reply: oneshot::Sender<Result<DebugSnapshot>>,
    },
    SetBreakpoints {
        path: Text,
        lines: List<u32>,
        reply: oneshot::Sender<List<BreakpointInfo>>,
    },
    Step {
        action: StepAction,
        frame_id: usize,
        reply: oneshot::Sender<Result<DebugSnapshot>>,
    },
    Snapshot {
        frame_id: usize,
        reply: oneshot::Sender<DebugSnapshot>,
    },
    Evaluate {
        expression: Text,
        frame_id: usize,
        reply: oneshot::Sender<Result<EvalResult>>,
    },
    Pause {
        frame_id: usize,
        reply: oneshot::Sender<DebugSnapshot>,
    },
    Stop {
        reply: oneshot::Sender<DebugSnapshot>,
    },
}

/// Async-safe `Send + Sync` handle to a dedicated single-threaded VBC debug worker.
/// Keeps `!Send` interpreter state strictly confined to its owning OS thread and
/// ensures stepping never blocks Tokio HTTP/SSE tasks.
pub struct DebugService {
    tx: mpsc::UnboundedSender<DebugCommand>,
}

impl Default for DebugService {
    fn default() -> Self {
        Self::spawn()
    }
}

impl DebugService {
    pub fn spawn() -> Self {
        let (tx, mut rx) = mpsc::unbounded_channel::<DebugCommand>();
        let _ = std::thread::Builder::new()
            .name("verum-studio-debugger".into())
            .spawn(move || {
                let mut controller = DebugController::new();
                while let Some(cmd) = rx.blocking_recv() {
                    match cmd {
                        DebugCommand::Start {
                            path,
                            source,
                            breakpoints,
                            stop_on_entry,
                            reply,
                        } => {
                            let bp_slice = breakpoints.as_deref();
                            let _ = reply.send(controller.start(
                                path.as_str(),
                                source.as_str(),
                                bp_slice,
                                stop_on_entry,
                            ));
                        }
                        DebugCommand::SetBreakpoints { path, lines, reply } => {
                            let _ = reply.send(controller.set_breakpoints(path.as_str(), &lines));
                        }
                        DebugCommand::Step {
                            action,
                            frame_id,
                            reply,
                        } => {
                            let _ = reply.send(controller.step(action, frame_id));
                        }
                        DebugCommand::Snapshot { frame_id, reply } => {
                            let _ = reply.send(controller.snapshot(frame_id));
                        }
                        DebugCommand::Evaluate {
                            expression,
                            frame_id,
                            reply,
                        } => {
                            let _ = reply.send(controller.evaluate(expression.as_str(), frame_id));
                        }
                        DebugCommand::Pause { frame_id, reply } => {
                            let _ = reply.send(controller.pause(frame_id));
                        }
                        DebugCommand::Stop { reply } => {
                            let _ = reply.send(controller.stop());
                        }
                    }
                }
            });
        Self { tx }
    }

    pub async fn start(
        &self,
        path: &str,
        source: &str,
        breakpoints: Option<List<u32>>,
        stop_on_entry: bool,
    ) -> Result<DebugSnapshot> {
        let (reply, rx) = oneshot::channel();
        self.tx
            .send(DebugCommand::Start {
                path: Text::from(path),
                source: Text::from(source),
                breakpoints,
                stop_on_entry,
                reply,
            })
            .map_err(|_| anyhow::anyhow!("Debugger worker stopped"))?;
        rx.await.context("Debugger worker dropped reply")?
    }

    pub async fn set_breakpoints(&self, path: &str, lines: List<u32>) -> Result<List<BreakpointInfo>> {
        let (reply, rx) = oneshot::channel();
        self.tx
            .send(DebugCommand::SetBreakpoints {
                path: Text::from(path),
                lines,
                reply,
            })
            .map_err(|_| anyhow::anyhow!("Debugger worker stopped"))?;
        rx.await.context("Debugger worker dropped reply")
    }

    pub async fn step(&self, action: StepAction, frame_id: usize) -> Result<DebugSnapshot> {
        let (reply, rx) = oneshot::channel();
        self.tx
            .send(DebugCommand::Step {
                action,
                frame_id,
                reply,
            })
            .map_err(|_| anyhow::anyhow!("Debugger worker stopped"))?;
        rx.await.context("Debugger worker dropped reply")?
    }

    pub async fn snapshot(&self, frame_id: usize) -> Result<DebugSnapshot> {
        let (reply, rx) = oneshot::channel();
        self.tx
            .send(DebugCommand::Snapshot { frame_id, reply })
            .map_err(|_| anyhow::anyhow!("Debugger worker stopped"))?;
        rx.await.context("Debugger worker dropped reply")
    }

    pub async fn evaluate(&self, expression: &str, frame_id: usize) -> Result<EvalResult> {
        let (reply, rx) = oneshot::channel();
        self.tx
            .send(DebugCommand::Evaluate {
                expression: Text::from(expression),
                frame_id,
                reply,
            })
            .map_err(|_| anyhow::anyhow!("Debugger worker stopped"))?;
        rx.await.context("Debugger worker dropped reply")?
    }

    pub async fn pause(&self, frame_id: usize) -> Result<DebugSnapshot> {
        let (reply, rx) = oneshot::channel();
        self.tx
            .send(DebugCommand::Pause { frame_id, reply })
            .map_err(|_| anyhow::anyhow!("Debugger worker stopped"))?;
        rx.await.context("Debugger worker dropped reply")
    }

    pub async fn stop(&self) -> Result<DebugSnapshot> {
        let (reply, rx) = oneshot::channel();
        self.tx
            .send(DebugCommand::Stop { reply })
            .map_err(|_| anyhow::anyhow!("Debugger worker stopped"))?;
        rx.await.context("Debugger worker dropped reply")
    }
}

impl Default for DebugController {
    fn default() -> Self {
        Self::new()
    }
}

impl DebugController {
    pub fn new() -> Self {
        Self {
            pending_breakpoints: Map::new(),
            session: None,
        }
    }

    pub fn set_breakpoints(&mut self, path: &str, lines: &[u32]) -> List<BreakpointInfo> {
        let mut unique = Set::<u32>::new();
        let mut sorted = List::<u32>::new();
        for &line in lines {
            if line > 0 && unique.insert(line) {
                sorted.push(line);
            }
        }
        sorted.sort();
        self.pending_breakpoints.insert(Text::from(path), sorted.clone());

        if let Some(session) = &mut self.session
            && session.path.as_str() == path
        {
            session.breakpoints = resolve_breakpoints(&session.module, path, &sorted);
            return export_breakpoints(&session.breakpoints);
        }

        sorted
            .iter()
            .map(|&line| BreakpointInfo {
                line,
                actual_line: line,
                verified: false,
                pc: None,
            })
            .collect()
    }

    pub fn start(
        &mut self,
        path: &str,
        source: &str,
        breakpoints: Option<&[u32]>,
        stop_on_entry: bool,
    ) -> Result<DebugSnapshot> {
        let parser = VerumParser::new();
        let ast = parser
            .parse_module_str(source, FileId::new(1))
            .map_err(|errs| {
                let first = errs
                    .first()
                    .map(|e| format!("{e}"))
                    .unwrap_or_else(|| "Syntax error".into());
                anyhow::anyhow!("Cannot start debugger: {first}")
            })?;

        let module_name = derive_module_name(path);
        let config = CodegenConfig::new(module_name)
            .with_debug_info()
            .with_source_map();
        let mut module = VbcCodegen::with_config(config)
            .compile_module(&ast)
            .map_err(|e| anyhow::anyhow!("VBC compilation failed: {e}"))?;

        ensure_source_map(&mut module, path, source, &ast);

        let entry_id = find_entry_function(&module)
            .context("No `main` function found in this Verum source")?;
        let entry_desc = module
            .get_function(entry_id)
            .context("Compiled `main` descriptor missing")?;
        let reg_count = entry_desc.register_count.max(1);

        let module = Arc::new(module);
        let interp_cfg = InterpreterConfig {
            max_instructions: MAX_STEP_INSTRUCTIONS,
            timeout_ms: STEP_TIMEOUT_MS,
            ..InterpreterConfig::default()
        };
        let mut state = InterpreterState::with_config(module.clone(), interp_cfg);
        state.capture_output = true;
        let reg_base = state.registers.push_frame(reg_count);
        state
            .call_stack
            .push_frame(entry_id, reg_count, reg_base, Reg(0))
            .map_err(|e| anyhow::anyhow!("Failed to initialize call stack: {e:?}"))?;

        let bp_lines = if let Some(explicit) = breakpoints {
            let mut list = List::new();
            for &line in explicit {
                if line > 0 {
                    list.push(line);
                }
            }
            list.sort();
            list.dedup();
            self.pending_breakpoints.insert(Text::from(path), list.clone());
            list
        } else {
            self.pending_breakpoints
                .get(&Text::from(path))
                .cloned()
                .unwrap_or_default()
        };

        let resolved = resolve_breakpoints(&module, path, &bp_lines);
        self.session = Some(ActiveSession {
            path: Text::from(path),
            module,
            state,
            status: "stopped",
            stop_reason: Some("entry"),
            return_value: None,
            error: None,
            breakpoints: resolved,
        });

        if !stop_on_entry {
            return self.step(StepAction::Continue, 0);
        }
        Ok(self.snapshot(0))
    }

    pub fn step(&mut self, action: StepAction, frame_id: usize) -> Result<DebugSnapshot> {
        let session = self
            .session
            .as_mut()
            .context("No active debug session; start debugging first")?;
        if session.status != "stopped" {
            return Ok(self.snapshot(frame_id));
        }

        let start_depth = session.state.call_stack.depth();
        let start_frame = session
            .state
            .call_stack
            .current()
            .map(|f| (f.function, f.pc));
        let start_line = start_frame.and_then(|(fid, pc)| {
            session
                .module
                .instruction_source(fid, pc)
                .map(|(_, line, _)| line)
        });

        // Reset per-step instruction counter ceiling so long interactive sessions
        // remain bounded per step without artificially capping cumulative steps.
        let step_ceiling = session
            .state
            .global_instruction_count
            .saturating_add(MAX_STEP_INSTRUCTIONS);
        session.state.config.max_instructions = step_ceiling;

        let bp_pairs: List<(FunctionId, u32)> = session
            .breakpoints
            .iter()
            .filter(|bp| bp.verified)
            .map(|bp| (bp.function_id, bp.pc))
            .collect();
        let module = session.module.clone();

        let mut skipped_first = false;
        let mut hit_breakpoint = false;

        let outcome = dispatch_loop_debug(&mut session.state, |st, func_id, pc| {
            if !skipped_first {
                skipped_first = true;
                return DebugControl::Continue;
            }
            if bp_pairs.iter().any(|&(fid, bpc)| fid == func_id && bpc == pc) {
                hit_breakpoint = true;
                return DebugControl::Stop;
            }
            let depth = st.call_stack.depth();
            let current_line = module
                .instruction_source(func_id, pc)
                .map(|(_, line, _)| line);
            match action {
                StepAction::Continue => DebugControl::Continue,
                StepAction::StepIn => {
                    let changed_fn = start_frame.is_some_and(|(sf, _)| sf != func_id);
                    let changed_line = match (start_line, current_line) {
                        (Some(a), Some(b)) => a != b,
                        _ => true,
                    };
                    if changed_fn || changed_line {
                        DebugControl::Stop
                    } else {
                        DebugControl::Continue
                    }
                }
                StepAction::Next => {
                    if depth < start_depth {
                        return DebugControl::Stop;
                    }
                    if depth == start_depth {
                        let changed_line = match (start_line, current_line) {
                            (Some(a), Some(b)) => a != b,
                            _ => true,
                        };
                        if changed_line {
                            return DebugControl::Stop;
                        }
                    }
                    DebugControl::Continue
                }
                StepAction::StepOut => {
                    if depth < start_depth {
                        DebugControl::Stop
                    } else {
                        DebugControl::Continue
                    }
                }
            }
        });

        match outcome {
            Ok(DebugRunOutcome::Stopped { .. }) => {
                session.status = "stopped";
                session.stop_reason = Some(if hit_breakpoint { "breakpoint" } else { "step" });
            }
            Ok(DebugRunOutcome::Terminated(val)) => {
                session.status = "terminated";
                session.stop_reason = Some("terminated");
                session.return_value = Some(format_value(val));
            }
            Err(err) => {
                session.status = "error";
                session.stop_reason = Some("error");
                session.error = Some(Text::from(format!("{err}")));
            }
        }

        Ok(self.snapshot(frame_id))
    }

    pub fn stop(&mut self) -> DebugSnapshot {
        self.session = None;
        self.snapshot(0)
    }

    pub fn pause(&mut self, frame_id: usize) -> DebugSnapshot {
        if let Some(session) = &mut self.session
            && session.status == "stopped"
        {
            session.stop_reason = Some("pause");
        }
        self.snapshot(frame_id)
    }

    /// Inspect a local variable, register (`r0`), dereferenced CBGR register-ref (`*x`),
    /// or indexed tuple/object field (`x.0`) in the selected stack frame.
    pub fn evaluate(&self, expression: &str, frame_id: usize) -> Result<EvalResult> {
        let expr = expression.trim();
        if expr.is_empty() {
            bail!("Expression cannot be empty");
        }
        let session = self
            .session
            .as_ref()
            .context("No active debug session; start debugging first")?;
        let frame = session
            .state
            .call_stack
            .iter_rev()
            .nth(frame_id)
            .or_else(|| session.state.call_stack.current())
            .context("No active stack frame")?;
        let desc = session
            .module
            .get_function(frame.function)
            .context("Active function descriptor missing")?;

        let (deref, base_expr) = match expr.strip_prefix('*') {
            Some(rest) => (true, rest.trim()),
            None => (false, expr),
        };
        let (root_name, field_idx) = match base_expr.split_once('.') {
            Some((lhs, rhs)) => {
                let idx = rhs
                    .trim()
                    .parse::<usize>()
                    .with_context(|| format!("Unsupported field selector `{rhs}` (use numeric index)"))?;
                (lhs.trim(), Some(idx))
            }
            None => (base_expr, None),
        };

        let reg_index = if let Some(rest) = root_name.strip_prefix('r')
            && !rest.is_empty()
            && rest.bytes().all(|b| b.is_ascii_digit())
        {
            let r = rest.parse::<u16>().context("Invalid register number")?;
            if r >= desc.register_count {
                bail!("Register r{r} out of range for frame (count={})", desc.register_count);
            }
            r
        } else {
            desc.debug_variables
                .iter()
                .find(|v| session.module.get_string(v.name) == Some(root_name))
                .map(|v| v.register)
                .with_context(|| format!("Unknown local or register `{root_name}` in current frame"))?
        };

        let mut value = session
            .state
            .registers
            .get_absolute(frame.reg_base + u32::from(reg_index));
        if deref {
            if value.is_cbgr_regref() {
                let abs = value.cbgr_regref_abs();
                value = session.state.registers.get_absolute(abs);
            } else {
                bail!("Value `{root_name}` is not a dereferenceable register reference");
            }
        }
        if let Some(idx) = field_idx {
            if value.is_regular_ptr() && !value.is_nil() {
                let ptr = value.as_ptr::<u8>();
                if let Some(obj) = session.state.heap.get_object(ptr) {
                    let word_count = (obj.size() as usize) / std::mem::size_of::<Value>();
                    if idx >= word_count {
                        bail!("Field index {idx} out of range (size={} words)", word_count);
                    }
                    // SAFETY: `get_object` verified `ptr` belongs to a live VBC heap allocation
                    // of at least `obj.size()` bytes, and `idx < word_count`.
                    value = unsafe { *obj.data_ptr().cast::<Value>().add(idx) };
                } else {
                    bail!("Pointer `{root_name}` is not a tracked heap object");
                }
            } else {
                bail!("Cannot index field .{idx} on non-object value `{root_name}`");
            }
        }
        let cbgr = inspect_cbgr_meta(&session.state, value);
        Ok(EvalResult {
            expression: Text::from(expr),
            value: format_value_with_state(&session.state, value),
            ty: infer_value_type(value),
            cbgr,
        })
    }

    pub fn snapshot(&self, frame_id: usize) -> DebugSnapshot {
        let Some(session) = &self.session else {
            return DebugSnapshot {
                status: "idle",
                stop_reason: None,
                path: None,
                line: None,
                column: None,
                pc: None,
                instructions_executed: 0,
                return_value: None,
                error: None,
                frames: List::new(),
                variables: List::new(),
                selected_frame: 0,
                cbgr: CbgrRuntimeCounters::default(),
                breakpoints: List::new(),
                stdout: Text::new(),
                stderr: Text::new(),
            };
        };

        let mut frames = List::<StackFrameInfo>::new();
        for (idx, frame) in session
            .state
            .call_stack
            .iter_rev()
            .take(MAX_FRAMES)
            .enumerate()
        {
            let name = session
                .module
                .get_function(frame.function)
                .and_then(|f| session.module.get_string(f.name))
                .unwrap_or("<anonymous>");
            let loc = if idx == 0 {
                session.module.instruction_source(frame.function, frame.pc)
            } else {
                session
                    .module
                    .source_before_resume(frame.function, frame.pc)
            };
            frames.push(StackFrameInfo {
                id: idx,
                name: Text::from(name),
                line: loc.map(|(_, l, _)| l),
                column: loc.map(|(_, _, c)| u32::from(c)),
                pc: frame.pc,
                is_current: idx == 0,
            });
        }

        let clamped_frame = if frames.is_empty() {
            0
        } else {
            frame_id.min(frames.len() - 1)
        };
        let variables = session
            .state
            .call_stack
            .iter_rev()
            .nth(clamped_frame)
            .map(|frame| collect_frame_variables(&session.state, &session.module, frame))
            .unwrap_or_default();

        let (line, column, pc) = frames
            .first()
            .map(|f| (f.line, f.column, Some(f.pc)))
            .unwrap_or((None, None, None));

        let stats = &session.state.stats.cbgr_stats;
        DebugSnapshot {
            status: session.status,
            stop_reason: session.stop_reason,
            path: Some(session.path.clone()),
            line,
            column,
            pc,
            instructions_executed: session.state.global_instruction_count,
            return_value: session.return_value.clone(),
            error: session.error.clone(),
            frames,
            variables,
            selected_frame: clamped_frame,
            cbgr: CbgrRuntimeCounters {
                tier0_refs: stats.tier0_refs,
                tier1_refs: stats.tier1_refs,
                tier2_refs: stats.tier2_refs,
                cbgr_checks: stats.cbgr_checks,
                cbgr_violations: stats.cbgr_violations,
            },
            breakpoints: export_breakpoints(&session.breakpoints),
            stdout: Text::from(session.state.stdout_buffer.as_str()),
            stderr: Text::from(session.state.stderr_buffer.as_str()),
        }
    }
}

fn export_breakpoints(bps: &List<ResolvedBp>) -> List<BreakpointInfo> {
    bps.iter()
        .map(|bp| BreakpointInfo {
            line: bp.requested_line,
            actual_line: bp.actual_line,
            verified: bp.verified,
            pc: bp.verified.then_some(bp.pc),
        })
        .collect()
}

fn derive_module_name(path: &str) -> String {
    let stem = std::path::Path::new(path)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("studio_debug");
    let sanitized: String = stem
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    if sanitized.is_empty() {
        "studio_debug".to_owned()
    } else {
        sanitized
    }
}

fn find_entry_function(module: &VbcModule) -> Option<FunctionId> {
    if let Some(id) = module.find_function_by_name("main") {
        return Some(id);
    }
    module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|n| n == "main" || n.ends_with(".main"))
        })
        .map(|f| f.id)
}

/// Build a line-accurate source map from AST function/statement spans when the
/// compiled module does not already carry one, so breakpoints and line stepping
/// map directly to `.vr` source lines.
fn ensure_source_map(module: &mut VbcModule, path: &str, source: &str, ast: &Module) {
    if module
        .source_map
        .as_ref()
        .is_some_and(|sm| !sm.entries.is_empty())
    {
        return;
    }

    let line_starts = compute_line_starts(source);
    let mut fn_lines = Map::<Text, List<(u32, u16)>>::new();
    collect_ast_function_lines(&ast.items, &line_starts, &mut fn_lines);

    let file_sid = module.intern_string(path);
    let mut entries = Vec::<SourceMapEntry>::new();

    for func in &module.functions {
        if func.bytecode_length == 0 {
            continue;
        }
        let Some(name) = module.get_string(func.name) else {
            continue;
        };
        let leaf = name.rsplit('.').next().unwrap_or(name);
        let lines = fn_lines
            .get(&Text::from(name))
            .or_else(|| fn_lines.get(&Text::from(leaf)));
        let Some(lines) = lines else { continue };
        if lines.is_empty() {
            continue;
        }

        // Decode actual instruction offsets inside this function so every
        // source-map entry lands on a valid VBC instruction boundary.
        let start = func.bytecode_offset as usize;
        let end = start.saturating_add(func.bytecode_length as usize);
        let Some(slice) = module.bytecode.get(start..end) else {
            continue;
        };
        let mut instr_offsets = List::<u32>::new();
        let mut offset = 0usize;
        while offset < slice.len() {
            instr_offsets.push(func.bytecode_offset + offset as u32);
            let before = offset;
            if verum_vbc::bytecode::decode_instruction(slice, &mut offset).is_err()
                || offset <= before
            {
                break;
            }
        }
        if instr_offsets.is_empty() {
            instr_offsets.push(func.bytecode_offset);
        }

        let n_lines = lines.len();
        let n_instr = instr_offsets.len();
        for (i, &(line, col)) in lines.iter().enumerate() {
            let idx = if n_lines <= 1 {
                0
            } else {
                (i * n_instr / n_lines).min(n_instr - 1)
            };
            let bc_off = instr_offsets[idx];
            if entries.last().is_some_and(|last| last.bytecode_offset == bc_off) {
                continue;
            }
            entries.push(SourceMapEntry {
                bytecode_offset: bc_off,
                file_idx: 0,
                line,
                column: col,
            });
        }
    }

    entries.sort_by_key(|e| e.bytecode_offset);
    let files: Vec<StringId> = vec![file_sid];
    module.source_map = Some(SourceMap { files, entries });
}

fn collect_ast_function_lines(
    items: &[Item],
    line_starts: &[usize],
    out: &mut Map<Text, List<(u32, u16)>>,
) {
    for item in items {
        match &item.kind {
            ItemKind::Function(func) => {
                let mut lines = List::new();
                collect_function_body_lines(func, line_starts, &mut lines);
                out.insert(func.name.name.clone(), lines);
            }
            ItemKind::Impl(imp) => {
                for sub in &imp.items {
                    if let ImplItemKind::Function(func) = &sub.kind {
                        let mut lines = List::new();
                        collect_function_body_lines(func, line_starts, &mut lines);
                        out.insert(func.name.name.clone(), lines);
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_function_body_lines(
    func: &verum_ast::decl::FunctionDecl,
    line_starts: &[usize],
    out: &mut List<(u32, u16)>,
) {
    let mut seen = Set::<u32>::new();
    if let verum_common::Maybe::Some(body) = &func.body {
        let mut push_span = |start: u32| {
            let (line, col) = offset_to_line_col(line_starts, start as usize);
            if seen.insert(line) {
                out.push((line, col));
            }
        };
        match body {
            verum_ast::decl::FunctionBody::Block(block) => {
                for stmt in &block.stmts {
                    push_span(stmt.span.start);
                }
                if let verum_common::Maybe::Some(tail) = &block.expr {
                    push_span(tail.span.start);
                }
            }
            verum_ast::decl::FunctionBody::Expr(expr) => {
                push_span(expr.span.start);
            }
        }
    }
    if out.is_empty() {
        let (line, col) = offset_to_line_col(line_starts, func.span.start as usize);
        if seen.insert(line) {
            out.push((line, col));
        }
    }
}

fn resolve_breakpoints(module: &VbcModule, path: &str, lines: &[u32]) -> List<ResolvedBp> {
    let mut result = List::new();
    for &requested in lines {
        if let Some((actual_line, fid, pc)) = resolve_line(module, path, requested) {
            result.push(ResolvedBp {
                requested_line: requested,
                actual_line,
                function_id: fid,
                pc,
                verified: true,
            });
        } else {
            result.push(ResolvedBp {
                requested_line: requested,
                actual_line: requested,
                function_id: FunctionId(0),
                pc: 0,
                verified: false,
            });
        }
    }
    result
}

fn resolve_line(module: &VbcModule, path: &str, requested_line: u32) -> Option<(u32, FunctionId, u32)> {
    let sm = module.source_map.as_ref()?;
    let file_idx = sm
        .files
        .iter()
        .enumerate()
        .find_map(|(i, sid)| {
            let name = module.get_string(*sid)?;
            (name == path || path.ends_with(name) || name.ends_with(path)).then_some(i as u16)
        })
        .unwrap_or(0);

    let entry = sm
        .entries
        .iter()
        .filter(|e| e.file_idx == file_idx && e.line >= requested_line)
        .min_by_key(|e| (e.line, e.bytecode_offset))?;

    let owner = module.functions.iter().find_map(|func| {
        let pc = entry.bytecode_offset.checked_sub(func.bytecode_offset)?;
        (pc < func.bytecode_length).then_some((func.id, pc))
    })?;
    Some((entry.line, owner.0, owner.1))
}

fn collect_frame_variables(
    state: &InterpreterState,
    module: &VbcModule,
    frame: &verum_vbc::interpreter::CallFrame,
) -> List<VariableInfo> {
    let mut vars = List::new();
    let Some(desc) = module.get_function(frame.function) else {
        return vars;
    };

    if !desc.debug_variables.is_empty() {
        for info in desc.debug_variables.iter().take(MAX_VARS) {
            let name = module
                .get_string(info.name)
                .unwrap_or("<local>");
            let abs = frame.reg_base + u32::from(info.register);
            let value = state.registers.get_absolute(abs);
            vars.push(VariableInfo {
                name: Text::from(name),
                value: format_value_with_state(state, value),
                ty: infer_value_type(value),
                is_parameter: info.is_parameter,
                register: info.register,
                cbgr: inspect_cbgr_meta(state, value),
            });
        }
        return vars;
    }

    let limit = usize::from(desc.register_count).min(32);
    for reg in 0..limit {
        let abs = frame.reg_base + reg as u32;
        let value = state.registers.get_absolute(abs);
        if value.is_unit() {
            continue;
        }
        vars.push(VariableInfo {
            name: Text::from(format!("r{reg}")),
            value: format_value_with_state(state, value),
            ty: infer_value_type(value),
            is_parameter: reg < desc.params.len(),
            register: reg as u16,
            cbgr: inspect_cbgr_meta(state, value),
        });
    }
    vars
}

fn format_caps(bits: u16) -> Text {
    use verum_vbc::value::Capabilities;
    let mut parts = Vec::new();
    if bits & Capabilities::READ != 0 {
        parts.push("R");
    }
    if bits & Capabilities::WRITE != 0 {
        parts.push("W");
    }
    if bits & Capabilities::EXCLUSIVE != 0 {
        parts.push("EXCL");
    }
    if parts.is_empty() {
        Text::from(format!("0x{bits:x}"))
    } else {
        Text::from(parts.join("|"))
    }
}

fn inspect_cbgr_meta(state: &InterpreterState, value: Value) -> Option<CbgrRefMeta> {
    use verum_vbc::value::Capabilities;
    if value.is_cbgr_regref() {
        let abs = value.cbgr_regref_abs();
        let generation = value.cbgr_regref_generation();
        let is_mut = value.cbgr_regref_is_mut();
        let valid = (abs as usize) < state.registers.top()
            && state.registers.get_generation(abs) == generation;
        return Some(CbgrRefMeta {
            tier: 0,
            kind: "RegRef",
            generation: Some(generation),
            epoch: None,
            capabilities: Some(Text::from(if is_mut { "R|W" } else { "R" })),
            valid: Some(valid),
            mutable: Some(is_mut),
        });
    }
    if let Some(fat) = value.try_as_fat_ref() {
        let caps = fat.thin.capabilities().0;
        let valid = !fat.thin.is_null();
        return Some(CbgrRefMeta {
            tier: 0,
            kind: "FatRef",
            generation: Some(fat.thin.generation),
            epoch: Some(fat.thin.epoch()),
            capabilities: Some(format_caps(caps)),
            valid: Some(valid),
            mutable: Some(caps & Capabilities::WRITE != 0),
        });
    }
    if let Some(thin) = value.try_as_thin_ref() {
        let caps = thin.capabilities().0;
        let valid = !thin.is_null();
        return Some(CbgrRefMeta {
            tier: 0,
            kind: "ThinRef",
            generation: Some(thin.generation),
            epoch: Some(thin.epoch()),
            capabilities: Some(format_caps(caps)),
            valid: Some(valid),
            mutable: Some(caps & Capabilities::WRITE != 0),
        });
    }
    None
}

fn format_value_with_state(state: &InterpreterState, value: Value) -> Text {
    if value.is_cbgr_regref() {
        let abs = value.cbgr_regref_abs();
        let target = if (abs as usize) < state.registers.top() {
            format!(" → {}", format_value(state.registers.get_absolute(abs)))
        } else {
            String::new()
        };
        let sigil = if value.cbgr_regref_is_mut() { "&mut" } else { "&" };
        return Text::from(format!(
            "{sigil}r{abs} (gen={}){target}",
            value.cbgr_regref_generation()
        ));
    }
    if value.is_regular_ptr() && !value.is_nil() {
        let ptr = value.as_ptr::<u8>();
        if let Some(obj) = state.heap.get_object(ptr) {
            return Text::from(format!(
                "obj(type#{}, {}B @ 0x{:x})",
                obj.type_id().0, obj.size(), ptr as usize
            ));
        }
    }
    format_value(value)
}

fn format_value(value: Value) -> Text {
    if value.is_int() {
        Text::from(format!("{}", value.as_i64()))
    } else if value.is_float() {
        Text::from(format!("{}", value.as_f64()))
    } else if value.is_bool() {
        Text::from(if value.as_bool() { "true" } else { "false" })
    } else if value.is_nil() {
        Text::from("None")
    } else if value.is_cbgr_regref() {
        let sigil = if value.cbgr_regref_is_mut() { "&mut" } else { "&" };
        Text::from(format!(
            "{sigil}r{} (gen={})",
            value.cbgr_regref_abs(),
            value.cbgr_regref_generation()
        ))
    } else if value.is_unit() {
        Text::from("()")
    } else if value.is_small_string() {
        let ss = value.as_small_string();
        Text::from(format!("\"{}\"", ss.as_str()))
    } else if let Some(fat) = value.try_as_fat_ref() {
        Text::from(format!(
            "&FatRef(0x{:x}, meta={}, gen={}, ep={})",
            fat.thin.ptr as usize,
            fat.metadata,
            fat.thin.generation,
            fat.thin.epoch()
        ))
    } else if let Some(thin) = value.try_as_thin_ref() {
        Text::from(format!(
            "&ThinRef(0x{:x}, gen={}, ep={})",
            thin.ptr as usize,
            thin.generation,
            thin.epoch()
        ))
    } else if value.is_ptr() {
        Text::from(format!("ptr(0x{:x})", value.as_ptr::<u8>() as usize))
    } else {
        Text::from(format!("{value:?}"))
    }
}

fn infer_value_type(value: Value) -> Text {
    if value.is_int() {
        Text::from("Int")
    } else if value.is_float() {
        Text::from("Float")
    } else if value.is_bool() {
        Text::from("Bool")
    } else if value.is_nil() {
        Text::from("Maybe")
    } else if value.is_cbgr_regref() {
        Text::from(if value.cbgr_regref_is_mut() { "&mut RegRef" } else { "&RegRef" })
    } else if value.is_unit() {
        Text::from("()")
    } else if value.is_small_string() {
        Text::from("Text")
    } else if value.is_fat_ref() {
        Text::from("FatRef")
    } else if value.is_thin_ref() {
        Text::from("ThinRef")
    } else if value.is_ptr() {
        Text::from("Ref")
    } else {
        Text::from("Value")
    }
}

fn compute_line_starts(source: &str) -> List<usize> {
    let mut starts = List::new();
    starts.push(0);
    for (idx, b) in source.bytes().enumerate() {
        if b == b'\n' {
            starts.push(idx + 1);
        }
    }
    starts
}

fn offset_to_line_col(line_starts: &[usize], offset: usize) -> (u32, u16) {
    let line_idx = line_starts
        .partition_point(|&start| start <= offset)
        .saturating_sub(1);
    let col = offset.saturating_sub(line_starts[line_idx]) + 1;
    ((line_idx + 1) as u32, col.min(u16::MAX as usize) as u16)
}
