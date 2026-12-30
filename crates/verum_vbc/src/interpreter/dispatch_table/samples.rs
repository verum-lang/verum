//! Opt-in thread CPU samples of physical table-dispatch steps. One uniformly
//! jittered position per block, including partial blocks, in each dispatch
//! invocation. A jump, repeated loop or folded call is a single observation.
//! Endpoints are actual frame positions, not an inferred linear PC span.
//! No guest register, allocation address or operand is retained.

use super::{DispatchResult, InterpreterState};
use crate::VbcModule;
use serde::Serialize;
use std::cell::RefCell;
use std::sync::{Arc, Weak};
use verum_common::{List, Maybe, OrderedMap};

const MAX_ROWS: usize = 8192;
const MAX_IMAGES: usize = 32;
const MAX_PERIOD: u32 = 1 << 24;
const MAX_WINDOWS: usize = 32_768;
const MAX_WIDTH: u16 = 256;
const MAX_TAG_DEPTH: usize = 32;

#[inline]
fn thread_ns() -> Maybe<u64> {
    cpu_ns(false)
}

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[inline]
fn cpu_ns(process: bool) -> Maybe<u64> {
    let clock = if process {
        libc::CLOCK_PROCESS_CPUTIME_ID
    } else {
        libc::CLOCK_THREAD_CPUTIME_ID
    };
    let mut ts = std::mem::MaybeUninit::<libc::timespec>::uninit();
    // SAFETY: one writable timespec, read only after the OS reports success.
    if unsafe { libc::clock_gettime(clock, ts.as_mut_ptr()) } != 0 {
        return None;
    }
    // SAFETY: successful clock_gettime initialized the result.
    let ts = unsafe { ts.assume_init() };
    u64::try_from(ts.tv_sec)
        .ok()?
        .checked_mul(1_000_000_000)?
        .checked_add(ts.tv_nsec.try_into().ok()?)
}

#[cfg(not(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
)))]
fn cpu_ns(_process: bool) -> Maybe<u64> {
    None
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Point {
    image: u8,
    function: u32,
    pc: u32,
    opcode: Maybe<u8>,
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Site {
    start: Point,
    resume: Maybe<Point>,
    route: &'static str,
    /// Last confirmed specialized publication inside this physical interval.
    region: Maybe<&'static str>,
    /// Handler-reported dispatch site, which can be in a different frame.
    handler_pc_opcode: Maybe<(usize, u8)>,
    exit: &'static str,
    nested: bool,
    called_dispatch: bool,
}

#[derive(Default, Debug, Serialize)]
struct Totals {
    samples: u64,
    thread_ns: u64,
    zero_ns: u64,
    logical_steps: u64,
    unknown_steps: u64,
    max_steps: u64,
}

impl Totals {
    fn add(&mut self, ns: u64, steps: Maybe<u64>) {
        self.samples += 1;
        self.thread_ns += ns;
        self.zero_ns += u64::from(ns == 0);
        if let Some(steps) = steps {
            self.logical_steps += steps;
            self.max_steps = self.max_steps.max(steps);
        } else {
            self.unknown_steps += 1;
        }
    }
}

/// Bounded diagnostic report. Rows are [site, totals] pairs. Image indices
/// are local to this capture (zero is the first dispatched image). CPU sums
/// are raw sampled deltas, excluding recursively entered table dispatch.
#[derive(Debug, Serialize)]
pub struct Report {
    schema: &'static str,
    period: u32,
    seed: u64,
    clock_pair_mean_ns: u64,
    physical_steps: u64,
    images: usize,
    selected: u64,
    clock_errors: u64,
    faults: u64,
    last_fault: Maybe<(&'static str, Maybe<Point>)>,
    overflow: Totals,
    rows: List<(Site, Totals)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    windows: Maybe<Windows>,
}

/// Bounds and composition select the same physical intervals for a given
/// dispatch history. Composition adds work inside the timed interval.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum WindowMode {
    /// Record boundary times and step counts only.
    Bounds,
    /// Also retain the observed functions and regions within each window.
    Composition,
}

#[derive(Debug, Serialize)]
struct Windows {
    width: u16,
    mode: WindowMode,
    entry_thread_ns: Maybe<u64>,
    entry_process_ns: Maybe<u64>,
    dispatches: u64,
    selected_steps: u64,
    missing_composition: u64,
    records: List<Window>,
}

#[derive(Debug, Serialize)]
struct Window {
    dispatch: u64,
    ordinal: u64,
    first_step: u64,
    steps: u64,
    start: Point,
    resume: Maybe<Point>,
    exit: &'static str,
    nested: bool,
    segments: u64,
    logical_steps: Maybe<u64>,
    thread_ns: u64,
    composition: Maybe<Composition>,
}

/// Runs are [function, first PC, steps] in the starting image. A null
/// function denotes a foreign image. Runs describe visible dispatch starts
/// only. Even a single run can include work in a folded call or region.
#[derive(Debug, Default, Serialize)]
struct Composition {
    runs: List<(Maybe<u32>, u32, u16)>,
    #[serde(serialize_with = "serialize_routes")]
    routes: OrderedMap<&'static str, u16>,
    regions: List<&'static str>,
    crossed_frame: bool,
    mixed: bool,
}

// The labels are borrowed literals. OrderedMap's general serde implementation
// also requires owned deserialization, which these output-only keys lack.
fn serialize_routes<S: serde::Serializer>(
    routes: &OrderedMap<&'static str, u16>,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    serializer.collect_map(routes.iter())
}

/// Scratch for at most MAX_WIDTH physical starts per selected window.
/// Summarization and all map operations happen after the end clock.
struct Marker {
    function: Maybe<u32>,
    pc: u32,
    depth: usize,
    route: &'static str,
    exit: &'static str,
}

impl Composition {
    fn collect(
        markers: &[Marker],
        interval: &Interval,
        resume: Maybe<Point>,
        depth: Maybe<usize>,
    ) -> Self {
        let mut out = Self::default();
        let start = interval.start;
        let mut previous = None;
        for tag in markers {
            *out.routes.entry(tag.route).or_default() += 1;
            let frame = (tag.function, tag.depth);
            if previous == Some(frame) && tag.function.is_some() {
                out.runs.last_mut().expect("started run").2 += 1;
            } else {
                out.runs.push((tag.function, tag.pc, 1));
            }
            previous = Some(frame);
            out.crossed_frame |=
                tag.function != Some(start.function) || tag.depth != interval.depth;
            out.mixed |= !matches!(tag.route, "table" | "table_after_scalar" | "scalar")
                || tag.exit != "continue";
        }
        out.crossed_frame |= depth != Some(interval.depth)
            || resume.is_none_or(|p| p.image != start.image || p.function != start.function);
        for (i, name) in REGIONS.iter().enumerate() {
            if interval.regions & (1 << i) != 0 {
                out.regions.push(*name);
            }
        }
        out.mixed |= out.crossed_frame || interval.called_dispatch || !out.regions.is_empty();
        out
    }
}

// One bit per publication kind in Interval::regions. Keep the fallback last.
const REGIONS: [&str; 14] = [
    "integer",
    "integer_float",
    "float",
    "numeric_loop",
    "indexed_reads",
    "indexed_reads_float",
    "indexed_reads_unlink",
    "indexed_cycle",
    "indexed_header",
    "indexed_store",
    "indexed_call",
    "iteration_batch",
    "iteration_closed_owner",
    "other",
];
const _: () = assert!(REGIONS.len() <= u16::BITS as usize);

struct Capture {
    report: Report,
    rows: OrderedMap<Site, Totals>,
    images: List<Weak<VbcModule>>,
    active: Maybe<Interval>,
    stream: u64,
    depth: usize,
}

thread_local! {
    static CAPTURE: RefCell<Maybe<Capture>> = const { RefCell::new(None) };
}

struct Reset;
impl Drop for Reset {
    fn drop(&mut self) {
        CAPTURE.with(|c| c.borrow_mut().take());
    }
}

/// Observe ordinary dispatch on this host thread only. The closure's
/// result (including interpreter errors) is returned independently of the
/// diagnostic. A second capture cannot replace an active one.
pub fn observe<T>(
    period: u32,
    seed: u64,
    run: impl FnOnce() -> T,
) -> Result<(T, Report), &'static str> {
    capture(period, seed, None, run)
}

/// Sample one uniformly jittered window per block of `period` windows,
/// independently in each dispatch. The first has a random width in 1..=width
/// and the last may be partial. Both have the ordinary inclusion probability.
/// Keep all durations intact, including mixed or short windows.
pub fn observe_windows<T>(
    width: u16,
    period: u32,
    seed: u64,
    mode: WindowMode,
    run: impl FnOnce() -> T,
) -> Result<(T, Report), &'static str> {
    if !(2..=MAX_WIDTH).contains(&width) {
        return Err("sample window width must be 2 through 256");
    }
    let windows = Windows {
        width,
        mode,
        entry_thread_ns: None,
        entry_process_ns: None,
        dispatches: 0,
        selected_steps: 0,
        missing_composition: 0,
        records: List::new(),
    };
    capture(period, seed, Some(windows), run)
}

fn capture<T>(
    period: u32,
    seed: u64,
    windows: Maybe<Windows>,
    run: impl FnOnce() -> T,
) -> Result<(T, Report), &'static str> {
    if !(1..=MAX_PERIOD).contains(&period) {
        return Err("sample period must be 1 through 16777216");
    }
    if CAPTURE.with(|c| c.borrow().is_some()) {
        return Err("dispatch sampling already active on this thread");
    }
    let mut overhead = 0;
    for _ in 0..128 {
        let start = thread_ns().ok_or("thread CPU clock unavailable")?;
        overhead += thread_ns()
            .and_then(|end| end.checked_sub(start))
            .ok_or("invalid thread CPU clock")?;
    }
    let timed = windows.is_some();
    CAPTURE.with(|c| {
        *c.borrow_mut() = Some(Capture {
            report: Report {
                schema: if timed {
                    "vbc-physical-windows/1"
                } else {
                    "vbc-physical-dispatch/1"
                },
                period,
                seed,
                clock_pair_mean_ns: overhead / 128,
                physical_steps: 0,
                images: 0,
                selected: 0,
                clock_errors: 0,
                faults: 0,
                last_fault: None,
                overflow: Totals::default(),
                rows: List::new(),
                windows,
            },
            rows: OrderedMap::new(),
            images: List::new(),
            active: None,
            stream: seed,
            depth: 0,
        })
    });
    let _reset = Reset;
    let process_start = if timed { cpu_ns(true) } else { None };
    let thread_start = if timed { thread_ns() } else { None };
    let value = run();
    let thread_elapsed = thread_start.and_then(|t| thread_ns()?.checked_sub(t));
    let process_elapsed = process_start.and_then(|t| cpu_ns(true)?.checked_sub(t));
    let mut capture = CAPTURE
        .with(|c| c.borrow_mut().take())
        .expect("active capture");
    if let Some(w) = &mut capture.report.windows {
        w.entry_thread_ns = thread_elapsed;
        w.entry_process_ns = process_elapsed;
        if thread_elapsed.is_none() || process_elapsed.is_none() {
            capture.report.clock_errors += 1;
        }
    }
    capture.report.images = capture.images.len();
    capture.report.rows = capture.rows.into_iter().collect();
    Ok((value, capture.report))
}

impl Capture {
    fn image(&mut self, module: &Arc<VbcModule>) -> u8 {
        if let Some(id) = self
            .images
            .iter()
            .position(|m| m.as_ptr() == Arc::as_ptr(module))
        {
            return id as u8;
        }
        let id = self.images.len();
        if id < MAX_IMAGES {
            // Prevent address reuse without keeping the image contents alive.
            self.images.push(Arc::downgrade(module));
        }
        id as u8
    }

    fn point(&mut self, state: &InterpreterState) -> Maybe<Point> {
        let frame = state.call_stack.current()?;
        let image = self.image(&state.module);
        let opcode = state
            .module
            .get_function(frame.function)
            .filter(|f| frame.pc < f.bytecode_length)
            .and_then(|f| f.bytecode_offset.checked_add(frame.pc))
            .and_then(|offset| state.module.bytecode.get(offset as usize))
            .copied();
        Some(Point {
            image,
            function: frame.function.0,
            pc: frame.pc,
            opcode,
        })
    }
}

struct Interval {
    start: Point,
    before: u64,
    start_ns: Maybe<u64>,
    elapsed: Maybe<u64>,
    region: Maybe<&'static str>,
    called_dispatch: bool,
    depth: usize,
    segments: u64,
    interrupted: Maybe<&'static str>,
    regions: u16,
}

impl Interval {
    fn until(&self, end: Maybe<u64>) -> Maybe<u64> {
        self.elapsed?.checked_add(end?.checked_sub(self.start_ns?)?)
    }

    fn logical_steps(&self, state: Maybe<&InterpreterState>) -> Maybe<u64> {
        // The global fuel counter can include another dispatcher. Never
        // present its delta as the logical length of the parent's packet.
        state
            .filter(|_| !self.called_dispatch)
            .and_then(|s| s.global_instruction_count.checked_sub(self.before))
            .and_then(|n| n.checked_add(1))
    }
}

// SplitMix64 draws a new position only on selection or dispatch entry.
fn draw(seed: &mut u64) -> u64 {
    *seed = seed.wrapping_add(0x9e3779b97f4a7c15);
    let z = (*seed ^ (*seed >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
    z ^ (z >> 31)
}

pub(super) struct Dispatch {
    period: u64,
    seed: u64,
    steps: u64,
    next: u64,
    until: u64,
    windows: Maybe<Schedule>,
    suspended: Maybe<Interval>,
}

struct Schedule {
    dispatch: u64,
    phase: u64,
    width: u64,
    ordinal: u64,
    first_step: u64,
    markers: Maybe<List<Marker>>,
    image: Weak<VbcModule>,
}

impl Schedule {
    fn offset(&self, ordinal: u64) -> u64 {
        if ordinal == 0 {
            0
        } else {
            self.phase + (ordinal - 1) * self.width
        }
    }

    #[inline]
    fn mark(&mut self, state: &InterpreterState) {
        if let Some(markers) = &mut self.markers {
            let frame = state.call_stack.current().expect("selected frame");
            markers.push(Marker {
                function: (self.image.as_ptr() == Arc::as_ptr(&state.module))
                    .then_some(frame.function.0),
                pc: frame.pc,
                depth: state.call_stack.depth(),
                route: "entry",
                exit: "error",
            });
        }
    }
}

impl Dispatch {
    pub(super) fn enter(state: &InterpreterState) -> Self {
        CAPTURE.with(|cell| {
            let mut slot = cell.borrow_mut();
            let mut dispatch = Self {
                period: 0,
                seed: 0,
                steps: 0,
                next: u64::MAX,
                until: 0,
                windows: None,
                suspended: None,
            };
            if let Some(c) = slot.as_mut() {
                dispatch.suspended = c.active.take();
                if let Some(parent) = dispatch.suspended.as_mut() {
                    parent.elapsed = parent.until(thread_ns());
                    parent.called_dispatch = true;
                    parent.segments += 1;
                }
                if c.images.is_empty() {
                    c.image(&state.module);
                }
                c.depth += 1;
                dispatch.period = u64::from(c.report.period);
                dispatch.seed = draw(&mut c.stream);
                dispatch.next = draw(&mut dispatch.seed) % dispatch.period;
                if let Some(w) = &mut c.report.windows {
                    let width = u64::from(w.width);
                    let mut phase_seed = draw(&mut c.stream);
                    let schedule = Schedule {
                        dispatch: w.dispatches,
                        phase: 1 + draw(&mut phase_seed) % width,
                        width,
                        ordinal: dispatch.next,
                        first_step: 0,
                        markers: (w.mode == WindowMode::Composition && c.depth <= MAX_TAG_DEPTH)
                            .then(List::new),
                        image: Weak::new(),
                    };
                    w.dispatches += 1;
                    dispatch.next = schedule.offset(schedule.ordinal);
                    dispatch.windows = Some(schedule);
                }
            }
            dispatch
        })
    }

    #[inline(always)]
    pub(super) fn begin(&mut self, state: &InterpreterState) -> Step<'_> {
        if self.steps == self.next {
            self.start(state);
        }
        let selected = self.steps < self.until;
        if selected && let Some(w) = &mut self.windows {
            w.mark(state);
        }
        self.steps += 1;
        Step {
            dispatch: self,
            selected,
            route: "entry",
            site: None,
        }
    }

    #[inline(never)]
    fn start(&mut self, state: &InterpreterState) {
        let jitter = draw(&mut self.seed) % self.period;
        if let Some(w) = &mut self.windows {
            w.first_step = self.steps;
            w.ordinal = if self.steps == 0 {
                0
            } else {
                1 + (self.steps - w.phase) / w.width
            };
            self.until = w.offset(w.ordinal + 1);
            self.next = w.offset(w.ordinal - w.ordinal % self.period + self.period + jitter);
            if let Some(markers) = &mut w.markers {
                markers.clear();
                markers.reserve(w.width as usize);
                w.image = Arc::downgrade(&state.module);
            }
        } else {
            self.until = self.steps + 1;
            self.next = self.steps - self.steps % self.period + self.period + jitter;
        }
        CAPTURE.with(|cell| {
            let mut slot = cell.borrow_mut();
            let c = slot.as_mut().expect("active capture");
            let start = c.point(state).expect("dispatch selected a frame");
            c.report.selected += 1;
            c.active = Some(Interval {
                start,
                before: state.global_instruction_count,
                region: None,
                called_dispatch: false,
                depth: state.call_stack.depth(),
                segments: 1,
                interrupted: None,
                regions: 0,
                elapsed: Some(0),
                start_ns: thread_ns(),
            });
        });
    }

    #[inline]
    fn tag(&mut self, route: &'static str, exit: &'static str) {
        if let Some(last) = self
            .windows
            .as_mut()
            .and_then(|w| w.markers.as_mut())
            .and_then(|markers| markers.last_mut())
        {
            last.route = route;
            last.exit = exit;
        }
    }

    #[inline(never)]
    fn close_window(
        &mut self,
        state: Maybe<&InterpreterState>,
        exit: &'static str,
        end: Maybe<u64>,
    ) {
        self.until = 0;
        let schedule = self.windows.as_ref().expect("window schedule");
        let steps = self.steps - schedule.first_step;
        CAPTURE.with(|cell| {
            let mut slot = cell.borrow_mut();
            let c = slot.as_mut().expect("active capture");
            let interval = c.active.take().expect("active window");
            let resume = state.and_then(|s| c.point(s));
            let windows = c.report.windows.as_mut().expect("window report");
            windows.selected_steps += steps;
            let Some(ns) = interval.until(end) else {
                c.report.clock_errors += 1;
                return;
            };
            let logical_steps = interval.logical_steps(state);
            if windows.records.len() == MAX_WINDOWS
                || interval.start.image as usize >= MAX_IMAGES
                || resume.is_some_and(|p| p.image as usize >= MAX_IMAGES)
            {
                c.report.overflow.add(ns, logical_steps);
                return;
            }
            let composition = schedule.markers.as_ref().map(|tags| {
                Composition::collect(tags, &interval, resume, state.map(|s| s.call_stack.depth()))
            });
            if windows.mode == WindowMode::Composition && composition.is_none() {
                windows.missing_composition += 1;
            }
            windows.records.push(Window {
                dispatch: schedule.dispatch,
                ordinal: schedule.ordinal,
                first_step: schedule.first_step,
                steps,
                start: interval.start,
                resume,
                exit: interval.interrupted.unwrap_or(exit),
                nested: c.depth > 1,
                segments: interval.segments,
                logical_steps,
                thread_ns: ns,
                composition,
            });
        });
    }
}

impl Drop for Dispatch {
    fn drop(&mut self) {
        if self.period == 0 {
            return;
        }
        if self.until != 0 && self.windows.is_some() {
            // The dispatcher can stop before another step begins (fuel,
            // callback boundary, cooperative suspension or missing frame).
            self.close_window(None, "dispatch_exit", thread_ns());
        }
        CAPTURE.with(|cell| {
            let mut slot = cell.borrow_mut();
            let c = slot.as_mut().expect("active capture");
            c.report.physical_steps += self.steps;
            c.depth -= 1;
            c.active = self.suspended.take();
            if let Some(parent) = c.active.as_mut() {
                parent.start_ns = thread_ns();
            }
        });
    }
}

pub(super) struct Step<'a> {
    dispatch: &'a mut Dispatch,
    selected: bool,
    route: &'static str,
    site: Maybe<(usize, u8)>,
}

impl Step<'_> {
    #[inline(always)]
    pub(super) fn route(&mut self, name: &'static str) {
        self.route = name;
    }

    #[inline(always)]
    pub(super) fn table(&mut self) {
        if !self.selected
            || self
                .dispatch
                .windows
                .as_ref()
                .is_some_and(|w| w.markers.is_none())
        {
            return;
        }
        self.route = match self.route {
            "scalar_attempt" => "table_after_scalar",
            "iteration" => "table_after_entry",
            _ => "table",
        };
    }

    #[inline(always)]
    pub(super) fn site(&mut self, pc: usize, opcode: u8) {
        self.site = Some((pc, opcode));
    }

    #[inline(always)]
    pub(super) fn complete(
        &mut self,
        state: &InterpreterState,
        route: &'static str,
        exit: &'static str,
    ) {
        self.route(route);
        self.finish(state, exit);
    }

    #[inline(always)]
    pub(super) fn finish(&mut self, state: &InterpreterState, exit: &'static str) {
        if self.selected {
            if self.dispatch.steps < self.dispatch.until
                && matches!(exit, "continue" | "return" | "caught")
            {
                self.selected = false;
                self.dispatch.tag(self.route, exit);
                return;
            }
            self.close(Some(state), exit);
        }
    }

    #[inline(never)]
    fn close(&mut self, state: Maybe<&InterpreterState>, exit: &'static str) {
        let end = thread_ns();
        self.selected = false;
        if self.dispatch.windows.is_some() {
            self.dispatch.tag(self.route, exit);
            self.dispatch.close_window(state, exit, end);
            return;
        }
        CAPTURE.with(|cell| {
            let mut slot = cell.borrow_mut();
            let c = slot.as_mut().expect("active capture");
            let interval = c.active.take().expect("active step");
            let Some(ns) = interval.until(end) else {
                c.report.clock_errors += 1;
                return;
            };
            let steps = interval.logical_steps(state);
            let site = Site {
                start: interval.start,
                resume: state.and_then(|s| c.point(s)),
                route: self.route,
                region: interval.region,
                handler_pc_opcode: self.site,
                exit,
                nested: c.depth > 1,
                called_dispatch: interval.called_dispatch,
            };
            let overflow = site.start.image as usize >= MAX_IMAGES
                || site.resume.is_some_and(|p| p.image as usize >= MAX_IMAGES)
                || (c.rows.len() >= MAX_ROWS && !c.rows.contains_key(&site));
            let totals = if overflow {
                &mut c.report.overflow
            } else {
                c.rows.entry(site).or_default()
            };
            totals.add(ns, steps);
        });
    }
}

impl Drop for Step<'_> {
    fn drop(&mut self) {
        if self.selected {
            // Parameter checks and propagated handler failures use '?'.
            // No access to an expired register window.
            self.close(
                None,
                if std::thread::panicking() {
                    "unwind"
                } else {
                    "error"
                },
            );
        }
    }
}

#[inline]
pub(super) fn exit(result: &DispatchResult) -> &'static str {
    match result {
        DispatchResult::Continue => "continue",
        DispatchResult::Return(_) => "return",
        DispatchResult::FinalReturn(_) => "final_return",
        DispatchResult::Yield(_) => "yield",
        DispatchResult::Rethrow => "rethrow",
    }
}

pub(super) fn fault(state: &InterpreterState, kind: &'static str) {
    CAPTURE.with(|slot| {
        if let Some(c) = slot.borrow_mut().as_mut() {
            c.report.faults += 1;
            // A handler can advance the PC or pop the frame before failing.
            let point = if kind == "handler" {
                // A window's initial PC is not the failing step's PC.
                c.active
                    .as_ref()
                    .filter(|_| c.report.windows.is_none())
                    .map(|a| a.start)
            } else {
                if let Some(a) = &mut c.active {
                    a.interrupted = Some(kind);
                }
                c.point(state)
            };
            c.report.last_fault = Some((kind, point));
        }
    });
}

#[inline]
pub(super) fn region(name: &'static str) {
    CAPTURE.with(|slot| {
        if let Some(c) = slot.borrow_mut().as_mut()
            && let Some(active) = c.active.as_mut()
        {
            active.region = Some(name);
            if c.report
                .windows
                .as_ref()
                .is_some_and(|w| w.mode == WindowMode::Composition)
            {
                let idx = REGIONS
                    .iter()
                    .position(|n| *n == name)
                    .unwrap_or(REGIONS.len() - 1);
                active.regions |= 1 << idx;
            }
        }
    });
}

#[cfg(all(
    test,
    any(
        target_os = "linux",
        target_os = "android",
        target_vendor = "apple",
        target_os = "freebsd"
    )
))]
#[path = "../../../tests/interpreter/dispatch_samples.rs"]
mod tests;
