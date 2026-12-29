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

#[cfg(any(
    target_os = "linux",
    target_os = "android",
    target_vendor = "apple",
    target_os = "freebsd"
))]
#[inline]
fn thread_ns() -> Maybe<u64> {
    let mut ts = std::mem::MaybeUninit::<libc::timespec>::uninit();
    // SAFETY: one writable timespec, read only after the OS reports success.
    if unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, ts.as_mut_ptr()) } != 0 {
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
fn thread_ns() -> Maybe<u64> {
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
}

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
    CAPTURE.with(|c| {
        *c.borrow_mut() = Some(Capture {
            report: Report {
                schema: "vbc-physical-dispatch/1",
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
            },
            rows: OrderedMap::new(),
            images: List::new(),
            active: None,
            stream: seed,
            depth: 0,
        })
    });
    let _reset = Reset;
    let value = run();
    let mut capture = CAPTURE
        .with(|c| c.borrow_mut().take())
        .expect("active capture");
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
}

impl Interval {
    fn until(&self, end: Maybe<u64>) -> Maybe<u64> {
        self.elapsed?.checked_add(end?.checked_sub(self.start_ns?)?)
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
    suspended: Maybe<Interval>,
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
                suspended: None,
            };
            if let Some(c) = slot.as_mut() {
                dispatch.suspended = c.active.take();
                if let Some(parent) = dispatch.suspended.as_mut() {
                    parent.elapsed = parent.until(thread_ns());
                    parent.called_dispatch = true;
                }
                if c.images.is_empty() {
                    c.image(&state.module);
                }
                c.depth += 1;
                dispatch.period = u64::from(c.report.period);
                dispatch.seed = draw(&mut c.stream);
                dispatch.next = draw(&mut dispatch.seed) % dispatch.period;
            }
            dispatch
        })
    }

    #[inline(always)]
    pub(super) fn begin(&mut self, state: &InterpreterState) -> Step {
        let selected = self.steps == self.next;
        if selected {
            self.start(state);
        }
        self.steps += 1;
        Step {
            selected,
            route: "entry",
            site: None,
        }
    }

    #[inline(never)]
    fn start(&mut self, state: &InterpreterState) {
        self.next = self.steps - self.steps % self.period
            + self.period
            + draw(&mut self.seed) % self.period;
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
                elapsed: Some(0),
                start_ns: thread_ns(),
            });
        });
    }
}

impl Drop for Dispatch {
    fn drop(&mut self) {
        if self.period == 0 {
            return;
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

pub(super) struct Step {
    selected: bool,
    route: &'static str,
    site: Maybe<(usize, u8)>,
}

impl Step {
    #[inline(always)]
    pub(super) fn route(&mut self, name: &'static str) {
        self.route = name;
    }

    #[inline(always)]
    pub(super) fn table(&mut self) {
        if !self.selected {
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
            self.close(Some(state), exit);
        }
    }

    #[inline(never)]
    fn close(&mut self, state: Maybe<&InterpreterState>, exit: &'static str) {
        let end = thread_ns();
        self.selected = false;
        CAPTURE.with(|cell| {
            let mut slot = cell.borrow_mut();
            let c = slot.as_mut().expect("active capture");
            let interval = c.active.take().expect("active step");
            let Some(ns) = interval.until(end) else {
                c.report.clock_errors += 1;
                return;
            };
            // The global fuel counter can include another dispatcher. Never
            // present its delta as the logical length of the parent's packet.
            let steps = state
                .filter(|_| !interval.called_dispatch)
                .and_then(|s| s.global_instruction_count.checked_sub(interval.before))
                .and_then(|n| n.checked_add(1));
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

impl Drop for Step {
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
                c.active.as_ref().map(|a| a.start)
            } else {
                c.point(state)
            };
            c.report.last_fault = Some((kind, point));
        }
    });
}

#[inline]
pub(super) fn region(name: &'static str) {
    CAPTURE.with(|slot| {
        if let Some(active) = slot.borrow_mut().as_mut().and_then(|c| c.active.as_mut()) {
            active.region = Some(name);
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
