//! Safe subset of the C API. The solver owns all exported objects until the
//! last handle dies. Reject invalid terms before FFI and copy cvc5 1.5 errors
//! immediately, before another C API call clears the thread-local message.
use super::*;
use cvc5_sys as ffi;
use std::{
    ffi::{CStr, CString, c_char},
    ptr,
    rc::{Rc, Weak},
    time::Instant,
};

// cvc5 1.5 signals errors for both void and value-returning operations.
// Do not interpret default outputs or permit a later call to erase the error.
// All wrapped calls remain unsafe at the call site.
macro_rules! api {
    ($operation:ident($($arg:expr),* $(,)?)) => {{
        let value = ffi::$operation($($arg),*);
        checked(stringify!($operation), value)
    }};
}

fn checked<T>(operation: &'static str, value: T) -> Result<T, Cvc5Error> {
    // SAFETY: these two queries preserve the current thread's error state.
    // Copy the thread-local string before the next non-query API call.
    unsafe {
        if !ffi::cvc5_has_error() {
            return Ok(value);
        }
        let message = ffi::cvc5_get_error_message();
        let message = if message.is_null() {
            "missing native error message".to_owned()
        } else {
            CStr::from_ptr(message).to_string_lossy().into_owned()
        };
        Err(Cvc5Error::Native { operation, message })
    }
}

struct Session {
    tm: *mut ffi::Cvc5TermManager,
    solver: *mut ffi::Cvc5,
}

impl Drop for Session {
    fn drop(&mut self) {
        // SAFETY: no term, sort, model or backend outlives the last session
        // reference. cvc5 1.5 requires explicit release of managed exports.
        unsafe {
            ffi::cvc5_delete(self.solver);
            ffi::cvc5_term_manager_release(self.tm);
            ffi::cvc5_term_manager_delete(self.tm);
        }
    }
}

#[derive(Clone, Debug)]
enum Kind {
    Bool,
    Int,
    Real,
    Bv,
    Array(Rc<(Cvc5Sort, Cvc5Sort)>),
}

#[derive(Clone)]
pub struct Cvc5Sort {
    session: Rc<Session>,
    raw: ffi::Cvc5Sort,
    kind: Kind,
    depth: u8,
}

impl std::fmt::Debug for Cvc5Sort {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Cvc5Sort({:p})", self.raw)
    }
}

impl Cvc5Sort {
    pub fn as_raw_ptr(&self) -> ffi::Cvc5Sort {
        self.raw
    }
    fn same(&self, other: &Self) -> bool {
        // SAFETY: both handles belong to the same live term manager.
        Rc::ptr_eq(&self.session, &other.session)
            && unsafe { ffi::cvc5_sort_is_equal(self.raw, other.raw) && !ffi::cvc5_has_error() }
    }
}

#[derive(Clone, Debug)]
pub struct Cvc5Term {
    sort: Cvc5Sort,
    raw: ffi::Cvc5Term,
    symbol: Option<Text>,
}

#[derive(Debug)]
pub struct Cvc5Backend {
    session: Rc<Session>,
    config: Cvc5Config,
    names: Map<Text, Cvc5Term>,
    labels: Map<Text, usize>,
    depth: usize,
    stats: Cvc5Stats,
    generation: Rc<()>,
    last: Option<SatResult>,
    reason: Option<String>,
    poisoned: bool,
}

impl std::fmt::Debug for Session {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "cvc5 {}", ffi::CVC5_VERSION)
    }
}

#[derive(Debug)]
pub struct Cvc5Model {
    session: Rc<Session>,
    generation: Weak<()>,
    names: Map<Text, Cvc5Term>,
}

fn bad(message: &str) -> Cvc5Error {
    Cvc5Error::TermConstructionError(message.into())
}
fn invalid(message: &str) -> Cvc5Error {
    Cvc5Error::ConfigurationError(message.into())
}
fn cstring(text: &str) -> Result<CString, Cvc5Error> {
    CString::new(text).map_err(|_| bad("embedded NUL byte"))
}

unsafe fn copy_string(p: *const c_char) -> Result<String, Cvc5Error> {
    if p.is_null() {
        return Err(bad("null cvc5 string"));
    }
    // SAFETY: callers provide a cvc5 C string copied before the next API call.
    unsafe { CStr::from_ptr(p) }
        .to_str()
        .map(str::to_owned)
        .map_err(|_| bad("invalid UTF-8 from cvc5"))
}

impl Cvc5Backend {
    pub fn new(config: Cvc5Config) -> Result<Self, Cvc5Error> {
        if config.verbosity > 5 || config.timeout_ms == Some(0) {
            return Err(invalid("invalid verbosity or zero timeout"));
        }
        if config.quantifier_mode == QuantifierMode::None && config.logic == SmtLogic::ALL {
            return Err(invalid(
                "choose a quantifier-free logic instead of disabling instantiation",
            ));
        }
        if config.logic != SmtLogic::ALL
            && !matches!(
                config.quantifier_mode,
                QuantifierMode::Auto | QuantifierMode::None
            )
        {
            return Err(invalid("instantiation requires a quantified logic"));
        }
        // SAFETY: create the manager before the solver and immediately adopt
        // both pointers. A failed version/configuration check drops the owner.
        let session = unsafe {
            let tm = api!(cvc5_term_manager_new())?;
            if tm.is_null() {
                return Err(Cvc5Error::InitializationFailed("term manager".into()));
            }
            let solver = match api!(cvc5_new(tm)) {
                Ok(solver) => solver,
                Err(error) => {
                    ffi::cvc5_term_manager_delete(tm);
                    return Err(error);
                }
            };
            if solver.is_null() {
                ffi::cvc5_term_manager_delete(tm);
                return Err(Cvc5Error::InitializationFailed("solver".into()));
            }
            Rc::new(Session { tm, solver })
        };
        let solver = session.solver;
        // SAFETY: newly initialized solver, version returned as a C string.
        let version = unsafe { copy_string(api!(cvc5_get_version(solver))?)? };
        if version != ffi::CVC5_VERSION {
            return Err(Cvc5Error::NotAvailable(format!(
                "expected cvc5 {}, found {version}",
                ffi::CVC5_VERSION
            )));
        }
        let logic = cstring(config.logic.as_str())?;
        // SAFETY: logic identifiers come from a closed SMT-LIB enum.
        unsafe { api!(cvc5_set_logic(solver, logic.as_ptr()))? };
        let set = |key: &str, value: &str| -> Result<(), Cvc5Error> {
            let (k, v) = (cstring(key)?, cstring(value)?);
            // SAFETY: both C strings live through the call and option keys
            // and values are chosen here, before the first assertion.
            unsafe { api!(cvc5_set_option(solver, k.as_ptr(), v.as_ptr()))? };
            Ok(())
        };
        if let Some(timeout) = config.timeout_ms {
            set("tlimit-per", &timeout.to_string())?;
        }
        if let Some(seed) = config.random_seed {
            set("seed", &seed.to_string())?;
        }
        if config.verbosity != 0 {
            set("verbosity", &config.verbosity.to_string())?;
        }
        for (k, v) in [
            ("incremental", config.incremental),
            ("produce-models", config.produce_models),
            ("produce-proofs", config.produce_proofs),
            ("produce-unsat-cores", config.produce_unsat_cores),
        ] {
            set(k, if v { "true" } else { "false" })?;
        }
        if !config.preprocessing {
            set("simplification", "none")?;
        }
        match config.quantifier_mode {
            QuantifierMode::Auto => {}
            QuantifierMode::EMatching => set("e-matching", "true")?,
            QuantifierMode::CEGQI => set("cegqi", "true")?,
            QuantifierMode::MBQI => set("mbqi", "true")?,
            QuantifierMode::None => {}
        }
        Ok(Self {
            session,
            config,
            names: Map::new(),
            labels: Map::new(),
            depth: 0,
            stats: Cvc5Stats::default(),
            generation: Rc::new(()),
            last: None,
            reason: None,
            poisoned: false,
        })
    }
    fn check_owned(&self, sort: &Cvc5Sort) -> Result<(), Cvc5Error> {
        if !Rc::ptr_eq(&self.session, &sort.session) {
            return Err(bad("foreign cvc5 handle"));
        }
        Ok(())
    }
    fn predicate(&self, t: &Cvc5Term) -> Result<(), Cvc5Error> {
        self.check_owned(&t.sort)?;
        if !matches!(t.sort.kind, Kind::Bool) {
            return Err(bad("expected Bool assertion"));
        }
        Ok(())
    }
    fn invalidate(&mut self) {
        self.last = None;
        self.reason = None;
        self.generation = Rc::new(());
    }
    // A failed mutation or native check leaves the solver state uncertain. A
    // caller retrying must create a fresh session and replay its assertions.
    fn mutation<T>(&mut self, result: Result<T, Cvc5Error>) -> Result<T, Cvc5Error> {
        if result.is_err() {
            self.poisoned = true;
        }
        result
    }
    fn can_query(&self) -> Result<(), Cvc5Error> {
        if self.poisoned {
            return Err(invalid(
                "previous native failure requires a fresh cvc5 solver",
            ));
        }
        if !self.config.incremental && self.stats.total_checks > 0 {
            return Err(invalid("single-query solver already used"));
        }
        Ok(())
    }
    pub fn assert(&mut self, t: &Cvc5Term) -> Result<(), Cvc5Error> {
        self.can_query()?;
        self.predicate(t)?;
        self.invalidate();
        // SAFETY: validated Bool term belonging to this live solver.
        unsafe {
            let text = copy_string(api!(cvc5_term_to_string(t.raw))?)?;
            crate::solver_diagnostics::log_send(&format!("(assert {text})"));
            self.mutation(api!(cvc5_assert_formula(self.session.solver, t.raw)))?;
        }
        self.stats.total_assertions += 1;
        Ok(())
    }
    pub fn assert_and_track(&mut self, t: &Cvc5Term, label: &Text) -> Result<(), Cvc5Error> {
        if self.labels.contains_key(label) {
            return Err(bad("duplicate assertion label"));
        }
        self.assert(t)?;
        self.labels.insert(label.clone(), self.depth);
        Ok(())
    }
    pub fn check_sat(&mut self) -> Result<SatResult, Cvc5Error> {
        self.check_sat_assuming(&[])
    }
    pub fn check_sat_assuming(&mut self, assumptions: &[Cvc5Term]) -> Result<SatResult, Cvc5Error> {
        self.can_query()?;
        for a in assumptions {
            self.predicate(a)?;
        }
        self.invalidate();
        let args: List<_> = assumptions.iter().map(|a| a.raw).collect();
        let solver = self.session.solver;
        let mut command = "(check-sat)".to_string();
        // SAFETY: checked same-session Bool inputs; borrowed assertion arrays
        // are copied before another query. Results are opaque owned handles.
        let raw = unsafe {
            if !args.is_empty() {
                command = "(check-sat-assuming (".into();
                for t in &args {
                    command.push_str(&copy_string(api!(cvc5_term_to_string(*t))?)?);
                    command.push(' ');
                }
                command.push_str("))");
            }
            crate::solver_diagnostics::log_send(&command);
            if crate::solver_diagnostics::dump_smt_dir().is_some() {
                let mut dump = String::new();
                let mut size = 0;
                let arr = api!(cvc5_get_assertions(solver, &mut size))?;
                if size != 0 && arr.is_null() {
                    return Err(bad("null assertion array"));
                }
                for i in 0..size {
                    let text = copy_string(api!(cvc5_term_to_string(*arr.add(i)))?)?;
                    dump.push_str(&format!("(assert {text})\n"));
                }
                dump.push_str(&command);
                crate::solver_diagnostics::dump_smt_query("cvc5-query", &dump);
            }
            let started = Instant::now();
            let raw = if args.is_empty() {
                self.mutation(api!(cvc5_check_sat(solver)))?
            } else {
                self.mutation(api!(cvc5_check_sat_assuming(
                    solver,
                    args.len(),
                    args.as_ptr()
                )))?
            };
            self.stats.total_time_ms += started.elapsed().as_millis() as u64;
            self.stats.total_checks += 1;
            raw
        };
        if raw.is_null() {
            return self.mutation(Err(bad("null result handle")));
        }
        // SAFETY: this result is retained until the release below. Exactly one
        // status must hold, including the non-definitive Unknown status.
        let observation = (|| unsafe {
            let status = (
                api!(cvc5_result_is_sat(raw))?,
                api!(cvc5_result_is_unsat(raw))?,
                api!(cvc5_result_is_unknown(raw))?,
            );
            let reason = if status.2 {
                Some(api!(cvc5_result_get_unknown_explanation(raw))?.to_string())
            } else {
                None
            };
            Ok::<_, Cvc5Error>((status, reason))
        })();
        // SAFETY: release the owned result even when reading its flags failed.
        unsafe { ffi::cvc5_result_release(raw) };
        let (status, reason) = self.mutation(observation)?;
        self.reason = reason;
        let outcome = match status {
            (true, false, false) => {
                self.stats.sat_count += 1;
                SatResult::Sat
            }
            (false, true, false) => {
                self.stats.unsat_count += 1;
                SatResult::Unsat
            }
            (false, false, true) => {
                self.stats.unknown_count += 1;
                SatResult::Unknown
            }
            _ => return self.mutation(Err(bad("inconsistent cvc5 result flags"))),
        };
        self.last = Some(outcome);
        crate::solver_diagnostics::log_recv(outcome.as_str());
        Ok(outcome)
    }
    pub fn get_model(&self) -> Result<Cvc5Model, Cvc5Error> {
        if !self.config.produce_models || self.last != Some(SatResult::Sat) {
            return Err(Cvc5Error::ModelError(
                "requires a current SAT result and produce-models".into(),
            ));
        }
        Ok(Cvc5Model {
            session: self.session.clone(),
            generation: Rc::downgrade(&self.generation),
            names: self.names.clone(),
        })
    }
    pub fn eval(&self, t: &Cvc5Term) -> Result<Cvc5Value, Cvc5Error> {
        self.get_model()?.eval(t)
    }
    pub fn get_unsat_core(&self) -> Result<List<Cvc5Term>, Cvc5Error> {
        if !self.config.produce_unsat_cores || self.last != Some(SatResult::Unsat) {
            return Err(invalid(
                "requires a current UNSAT result and produce-unsat-cores",
            ));
        }
        let mut size = 0;
        let mut result = List::new();
        let sort = self.bool_sort();
        // SAFETY: borrowed array copied into managed handles with its reported
        // size while this owner is alive. Every assertion has Bool sort.
        unsafe {
            let arr = api!(cvc5_get_unsat_core(self.session.solver, &mut size))?;
            if size != 0 && arr.is_null() {
                return Err(bad("null core array"));
            }
            for i in 0..size {
                result.push(self.wrap(*arr.add(i), sort.clone())?);
            }
        }
        Ok(result)
    }
    pub fn get_proof(&self) -> Result<Maybe<String>, Cvc5Error> {
        if !self.config.produce_proofs || self.last != Some(SatResult::Unsat) {
            return Err(invalid(
                "requires a current UNSAT result and produce-proofs",
            ));
        }
        // SAFETY: request only the full proof of this solver's last UNSAT.
        // No assertion labels are passed (both pointers null, length 0).
        unsafe {
            let mut size = 0;
            let arr = api!(cvc5_get_proof(
                self.session.solver,
                ffi::CVC5_PROOF_COMPONENT_FULL,
                &mut size,
            ))?;
            if size == 0 {
                return Ok(None);
            }
            if arr.is_null() || size != 1 || (*arr).is_null() {
                return Err(bad("invalid full proof"));
            }
            copy_string(api!(cvc5_proof_to_string(
                self.session.solver,
                *arr,
                ffi::CVC5_PROOF_FORMAT_DEFAULT,
                0,
                ptr::null(),
                ptr::null_mut(),
            ))?)
            .map(Some)
        }
    }
    pub fn get_reason_unknown(&self) -> Result<String, Cvc5Error> {
        self.reason
            .clone()
            .ok_or_else(|| invalid("no current unknown result"))
    }
    pub fn get_stats(&self) -> &Cvc5Stats {
        &self.stats
    }
    pub fn push(&mut self) -> Result<(), Cvc5Error> {
        if !self.config.incremental {
            return Err(invalid("push requires incremental mode"));
        }
        self.can_query()?;
        self.invalidate();
        // SAFETY: live incremental solver.
        unsafe { self.mutation(api!(cvc5_push(self.session.solver, 1)))? };
        self.depth += 1;
        self.stats.push_count += 1;
        Ok(())
    }
    pub fn pop(&mut self, n: usize) -> Result<(), Cvc5Error> {
        if !self.config.incremental {
            return Err(invalid("pop requires incremental mode"));
        }
        self.can_query()?;
        if n > self.depth || n > u32::MAX as usize {
            return Err(Cvc5Error::StackUnderflow);
        }
        if n == 0 {
            return Ok(());
        }
        self.invalidate();
        // SAFETY: checked current depth and exact u32 conversion.
        unsafe { self.mutation(api!(cvc5_pop(self.session.solver, n as u32)))? };
        self.depth -= n;
        self.stats.pop_count += 1;
        self.labels.retain(|_, d| *d <= self.depth);
        Ok(())
    }
    fn sort(&self, raw: ffi::Cvc5Sort, kind: Kind, depth: u8) -> Cvc5Sort {
        assert!(!raw.is_null(), "cvc5 failed to allocate a sort");
        Cvc5Sort {
            session: self.session.clone(),
            raw,
            kind,
            depth,
        }
    }
    pub fn bool_sort(&self) -> Cvc5Sort {
        // SAFETY: the session retains its term manager.
        self.sort(
            unsafe { ffi::cvc5_get_boolean_sort(self.session.tm) },
            Kind::Bool,
            0,
        )
    }
    pub fn int_sort(&self) -> Cvc5Sort {
        // SAFETY: the session retains its term manager.
        self.sort(
            unsafe { ffi::cvc5_get_integer_sort(self.session.tm) },
            Kind::Int,
            0,
        )
    }
    pub fn real_sort(&self) -> Cvc5Sort {
        // SAFETY: the session retains its term manager.
        self.sort(
            unsafe { ffi::cvc5_get_real_sort(self.session.tm) },
            Kind::Real,
            0,
        )
    }
    pub fn bv_sort(&self, size: u32) -> Result<Cvc5Sort, Cvc5Error> {
        if size == 0 {
            return Err(bad("bit-vector width must be positive"));
        }
        // SAFETY: positive width, live manager.
        Ok(self.sort(
            unsafe { api!(cvc5_mk_bv_sort(self.session.tm, size))? },
            Kind::Bv,
            0,
        ))
    }
    pub fn array_sort(&self, index: Cvc5Sort, elem: Cvc5Sort) -> Result<Cvc5Sort, Cvc5Error> {
        self.check_owned(&index)?;
        self.check_owned(&elem)?;
        let depth = index.depth.max(elem.depth) + 1;
        if depth > 32 {
            return Err(bad("array sort nesting exceeds 32"));
        }
        // SAFETY: both finite sorts belong to this manager.
        let raw = unsafe { api!(cvc5_mk_array_sort(self.session.tm, index.raw, elem.raw))? };
        Ok(self.sort(raw, Kind::Array(Rc::new((index, elem))), depth))
    }
    fn wrap(&self, raw: ffi::Cvc5Term, sort: Cvc5Sort) -> Result<Cvc5Term, Cvc5Error> {
        if raw.is_null() {
            return Err(bad("null cvc5 term"));
        }
        Ok(Cvc5Term {
            raw,
            sort,
            symbol: None,
        })
    }
    pub fn mk_const(&mut self, name: &Text, sort: Cvc5Sort) -> Result<Cvc5Term, Cvc5Error> {
        self.check_owned(&sort)?;
        if name.is_empty() {
            return Err(bad("missing constant name"));
        }
        if let Some(t) = self.names.get(name) {
            return if t.sort.same(&sort) {
                Ok(t.clone())
            } else {
                Err(bad("conflicting constant sorts"))
            };
        }
        let n = cstring(name.as_str())?;
        // SAFETY: checked name and sort, live term manager.
        let raw = unsafe { api!(cvc5_mk_const(self.session.tm, sort.raw, n.as_ptr()))? };
        let mut t = self.wrap(raw, sort)?;
        t.symbol = Some(name.clone());
        self.names.insert(name.clone(), t.clone());
        self.invalidate();
        Ok(t)
    }
    pub fn mk_bool_val(&self, value: bool) -> Result<Cvc5Term, Cvc5Error> {
        // SAFETY: value is a native Bool, manager is live.
        self.wrap(
            unsafe { api!(cvc5_mk_boolean(self.session.tm, value))? },
            self.bool_sort(),
        )
    }
    pub fn mk_int_val(&self, value: i64) -> Result<Cvc5Term, Cvc5Error> {
        // SAFETY: value is in int64_t by construction.
        self.wrap(
            unsafe { api!(cvc5_mk_integer_int64(self.session.tm, value))? },
            self.int_sort(),
        )
    }
    pub fn mk_real_val(&self, num: i64, den: i64) -> Result<Cvc5Term, Cvc5Error> {
        if den == 0 {
            return Err(bad("zero denominator"));
        }
        self.real(&format!(
            "{}/{}",
            i128::from(num) * i128::from(den.signum()),
            den.unsigned_abs()
        ))
    }
    fn real(&self, ratio: &str) -> Result<Cvc5Term, Cvc5Error> {
        let s = cstring(ratio)?;
        // SAFETY: internally generated exact decimal integer or fraction,
        // always with positive denominator, never user-supplied SMT syntax.
        self.wrap(
            unsafe { api!(cvc5_mk_real(self.session.tm, s.as_ptr()))? },
            self.real_sort(),
        )
    }
    fn op(
        &self,
        kind: ffi::Cvc5Kind,
        args: &[Cvc5Term],
        sort: Cvc5Sort,
    ) -> Result<Cvc5Term, Cvc5Error> {
        for a in args {
            self.check_owned(&a.sort)?;
        }
        let raw: List<_> = args.iter().map(|t| t.raw).collect();
        // SAFETY: private callers enforce the operator's sort and arity.
        self.wrap(
            unsafe { api!(cvc5_mk_term(self.session.tm, kind, raw.len(), raw.as_ptr()))? },
            sort,
        )
    }
    fn numbers(&self, args: &[Cvc5Term]) -> Result<Cvc5Sort, Cvc5Error> {
        if args.len() < 2
            || !matches!(args[0].sort.kind, Kind::Int | Kind::Real)
            || !args.iter().all(|a| args[0].sort.same(&a.sort))
        {
            return Err(bad("expected two or more arguments of one numeric sort"));
        }
        self.check_owned(&args[0].sort)?;
        Ok(args[0].sort.clone())
    }
    pub fn mk_add(&self, args: &[Cvc5Term]) -> Result<Cvc5Term, Cvc5Error> {
        self.op(ffi::CVC5_KIND_ADD, args, self.numbers(args)?)
    }
    pub fn mk_sub(&self, args: &[Cvc5Term]) -> Result<Cvc5Term, Cvc5Error> {
        self.op(ffi::CVC5_KIND_SUB, args, self.numbers(args)?)
    }
    pub fn mk_mul(&self, args: &[Cvc5Term]) -> Result<Cvc5Term, Cvc5Error> {
        self.op(ffi::CVC5_KIND_MULT, args, self.numbers(args)?)
    }
    pub fn mk_div(&self, a: &Cvc5Term, b: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        let args = [a.clone(), b.clone()];
        let sort = self.numbers(&args)?;
        let op = if matches!(sort.kind, Kind::Int) {
            ffi::CVC5_KIND_INTS_DIVISION
        } else {
            ffi::CVC5_KIND_DIVISION
        };
        self.op(op, &args, sort)
    }
    pub fn mk_eq(&self, a: &Cvc5Term, b: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        if !a.sort.same(&b.sort) {
            return Err(bad("incompatible equality operands"));
        }
        self.op(
            ffi::CVC5_KIND_EQUAL,
            &[a.clone(), b.clone()],
            self.bool_sort(),
        )
    }
    fn compare(&self, k: ffi::Cvc5Kind, a: &Cvc5Term, b: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        let args = [a.clone(), b.clone()];
        self.numbers(&args)?;
        self.op(k, &args, self.bool_sort())
    }
    pub fn mk_lt(&self, a: &Cvc5Term, b: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        self.compare(ffi::CVC5_KIND_LT, a, b)
    }
    pub fn mk_le(&self, a: &Cvc5Term, b: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        self.compare(ffi::CVC5_KIND_LEQ, a, b)
    }
    pub fn mk_gt(&self, a: &Cvc5Term, b: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        self.compare(ffi::CVC5_KIND_GT, a, b)
    }
    pub fn mk_ge(&self, a: &Cvc5Term, b: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        self.compare(ffi::CVC5_KIND_GEQ, a, b)
    }
    fn logic(&self, k: ffi::Cvc5Kind, args: &[Cvc5Term]) -> Result<Cvc5Term, Cvc5Error> {
        if args.len() < 2 {
            return Err(bad("expected two or more Bool operands"));
        }
        for a in args {
            self.predicate(a)?;
        }
        self.op(k, args, self.bool_sort())
    }
    pub fn mk_and(&self, args: &[Cvc5Term]) -> Result<Cvc5Term, Cvc5Error> {
        self.logic(ffi::CVC5_KIND_AND, args)
    }
    pub fn mk_or(&self, args: &[Cvc5Term]) -> Result<Cvc5Term, Cvc5Error> {
        self.logic(ffi::CVC5_KIND_OR, args)
    }
    pub fn mk_implies(&self, a: &Cvc5Term, b: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        self.logic(ffi::CVC5_KIND_IMPLIES, &[a.clone(), b.clone()])
    }
    pub fn mk_not(&self, t: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        self.predicate(t)?;
        self.op(
            ffi::CVC5_KIND_NOT,
            std::slice::from_ref(t),
            self.bool_sort(),
        )
    }
    fn quantifier(
        &self,
        kind: ffi::Cvc5Kind,
        vars: &[Cvc5Term],
        body: &Cvc5Term,
    ) -> Result<Cvc5Term, Cvc5Error> {
        self.predicate(body)?;
        if self.config.logic != SmtLogic::ALL || vars.is_empty() {
            return Err(bad(
                "quantification requires binders and a quantified logic",
            ));
        }
        let mut sources = List::new();
        let mut bound = List::new();
        let tm = self.session.tm;
        for v in vars {
            self.check_owned(&v.sort)?;
            let name = v
                .symbol
                .as_ref()
                .ok_or_else(|| bad("a binder must be a named constant"))?;
            if sources.contains(&v.raw) {
                return Err(bad("repeated binder"));
            }
            let n = cstring(name.as_str())?;
            // SAFETY: fresh variable for this manager and source sort.
            let var = unsafe { api!(cvc5_mk_var(tm, v.sort.raw, n.as_ptr()))? };
            if var.is_null() {
                return Err(bad("cannot create binder"));
            }
            sources.push(v.raw);
            bound.push(var);
        }
        // SAFETY: these arrays have matching lengths and point to live
        // terms. All occurrences are replaced simultaneously, including
        // nested terms. cvc5 expects a VARIABLE_LIST and a Bool body.
        unsafe {
            let body = api!(cvc5_term_substitute_terms(
                body.raw,
                sources.len(),
                sources.as_ptr(),
                bound.as_ptr(),
            ))?;
            let list = api!(cvc5_mk_term(
                tm,
                ffi::CVC5_KIND_VARIABLE_LIST,
                bound.len(),
                bound.as_ptr(),
            ))?;
            if body.is_null() || list.is_null() {
                return Err(bad("cannot build quantified body"));
            }
            self.wrap(
                api!(cvc5_mk_term(tm, kind, 2, [list, body].as_ptr()))?,
                self.bool_sort(),
            )
        }
    }
    pub fn mk_forall(&self, vars: &[Cvc5Term], body: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        self.quantifier(ffi::CVC5_KIND_FORALL, vars, body)
    }
    pub fn mk_exists(&self, vars: &[Cvc5Term], body: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        self.quantifier(ffi::CVC5_KIND_EXISTS, vars, body)
    }
    pub fn mk_array_select(&self, a: &Cvc5Term, i: &Cvc5Term) -> Result<Cvc5Term, Cvc5Error> {
        let Kind::Array(pair) = &a.sort.kind else {
            return Err(bad("expected array"));
        };
        if !pair.0.same(&i.sort) {
            return Err(bad("wrong index sort"));
        }
        self.op(
            ffi::CVC5_KIND_SELECT,
            &[a.clone(), i.clone()],
            pair.1.clone(),
        )
    }
    pub fn mk_array_store(
        &self,
        a: &Cvc5Term,
        i: &Cvc5Term,
        v: &Cvc5Term,
    ) -> Result<Cvc5Term, Cvc5Error> {
        let Kind::Array(pair) = &a.sort.kind else {
            return Err(bad("expected array"));
        };
        if !pair.0.same(&i.sort) || !pair.1.same(&v.sort) {
            return Err(bad("wrong index or value sort"));
        }
        self.op(
            ffi::CVC5_KIND_STORE,
            &[a.clone(), i.clone(), v.clone()],
            a.sort.clone(),
        )
    }
    /// Lower only the checked fragment. An undeclared path lacks a sort:
    /// guessing Bool can turn an untyped source into a spurious proof.
    pub fn assert_formula_from_expr(
        &mut self,
        root: &verum_ast::expr::Expr,
    ) -> Result<(), Cvc5Error> {
        use verum_ast::{
            expr::{BinOp, Expr, ExprKind, UnOp},
            literal::LiteralKind,
        };
        let mut work: List<(&Expr, bool)> = List::new();
        let mut values: List<Cvc5Term> = List::new();
        work.push((root, false));
        let mut budget = 65_536;
        while let Some((expr, ready)) = work.pop() {
            if budget == 0 {
                return Err(bad("cvc5 expression size limit"));
            }
            budget -= 1;
            let t = match &expr.kind {
                ExprKind::Literal(lit) => match &lit.kind {
                    LiteralKind::Bool(v) => self.mk_bool_val(*v)?,
                    LiteralKind::Int(i) => {
                        let n = cstring(&i.value.to_string())?;
                        // SAFETY: signed decimal from the full-width integer.
                        let p = unsafe { api!(cvc5_mk_integer(self.session.tm, n.as_ptr()))? };
                        self.wrap(p, self.int_sort())?
                    }
                    LiteralKind::Float(f) => {
                        let n = num_rational::BigRational::from_float(f.value)
                            .ok_or_else(|| bad("non-finite Real"))?;
                        self.real(&n.to_string())?
                    }
                    _ => return Err(Cvc5Error::Unsupported("literal".into())),
                },
                ExprKind::Path(p) => {
                    let id = p
                        .as_ident()
                        .ok_or_else(|| bad("unresolved qualified path"))?;
                    self.names
                        .get(&Text::from(id.as_str()))
                        .cloned()
                        .ok_or_else(|| bad("name requires a prior sort declaration"))?
                }
                ExprKind::Binary { left, right, .. } if !ready => {
                    work.push((expr, true));
                    work.push((right, false));
                    work.push((left, false));
                    continue;
                }
                ExprKind::Binary { op, .. } => {
                    let b = values.pop().ok_or_else(|| bad("missing right operand"))?;
                    let a = values.pop().ok_or_else(|| bad("missing left operand"))?;
                    match op {
                        BinOp::And => self.mk_and(&[a, b])?,
                        BinOp::Or => self.mk_or(&[a, b])?,
                        BinOp::Eq => self.mk_eq(&a, &b)?,
                        BinOp::Ne => self.mk_not(&self.mk_eq(&a, &b)?)?,
                        BinOp::Add => self.mk_add(&[a, b])?,
                        BinOp::Sub => self.mk_sub(&[a, b])?,
                        BinOp::Mul => self.mk_mul(&[a, b])?,
                        BinOp::Lt => self.mk_lt(&a, &b)?,
                        BinOp::Le => self.mk_le(&a, &b)?,
                        BinOp::Gt => self.mk_gt(&a, &b)?,
                        BinOp::Ge => self.mk_ge(&a, &b)?,
                        // SMT-LIB integer division and division by zero do not
                        // reproduce the source semantics without side conditions.
                        _ => return Err(Cvc5Error::Unsupported(format!("binary operator {op:?}"))),
                    }
                }
                ExprKind::Unary { expr: child, .. } if !ready => {
                    work.push((expr, true));
                    work.push((child, false));
                    continue;
                }
                ExprKind::Unary { op, .. } => {
                    let a = values.pop().ok_or_else(|| bad("missing unary operand"))?;
                    match op {
                        UnOp::Not => self.mk_not(&a)?,
                        UnOp::Neg if matches!(a.sort.kind, Kind::Real | Kind::Int) => {
                            let sort = a.sort.clone();
                            self.op(ffi::CVC5_KIND_NEG, &[a], sort)?
                        }
                        _ => return Err(Cvc5Error::Unsupported(format!("unary operator {op:?}"))),
                    }
                }
                _ => {
                    return Err(Cvc5Error::Unsupported(
                        "expression outside typed cvc5 fragment".into(),
                    ));
                }
            };
            values.push(t);
        }
        if values.len() != 1 {
            return Err(bad("expression produced no unique result"));
        }
        self.assert(&values[0])
    }
    /// Each switcher request is independent, including a request after an
    /// earlier assertion failed. Do not let a previous UNSAT infect it.
    pub(crate) fn fresh_query(&self) -> Result<Self, Cvc5Error> {
        Self::new(self.config.clone())
    }
}

impl Cvc5Model {
    pub fn eval(&self, t: &Cvc5Term) -> Result<Cvc5Value, Cvc5Error> {
        if self.generation.upgrade().is_none() || !Rc::ptr_eq(&self.session, &t.sort.session) {
            return Err(Cvc5Error::ModelError("stale model or foreign term".into()));
        }
        // SAFETY: live SAT model in the same session. Getter preconditions
        // are checked first and text is copied before further solver calls.
        unsafe {
            let value = api!(cvc5_get_value(self.session.solver, t.raw))?;
            if value.is_null() {
                return Err(Cvc5Error::ModelError("null model value".into()));
            }
            if api!(cvc5_term_is_boolean_value(value))? {
                return Ok(Cvc5Value::Bool(api!(cvc5_term_get_boolean_value(value))?));
            }
            if matches!(t.sort.kind, Kind::Int) && api!(cvc5_term_is_int64_value(value))? {
                return Ok(Cvc5Value::Int(api!(cvc5_term_get_int64_value(value))?));
            }
            if matches!(t.sort.kind, Kind::Real) && api!(cvc5_term_is_real64_value(value))? {
                let (mut n, mut d) = (0, 0);
                api!(cvc5_term_get_real64_value(value, &mut n, &mut d))?;
                if let Ok(den) = i64::try_from(d) {
                    return Ok(Cvc5Value::Real(n, den));
                }
            }
            copy_string(api!(cvc5_term_to_string(value))?).map(Cvc5Value::Term)
        }
    }
    pub fn get_value(&self, name: &Text) -> Result<Cvc5Value, Cvc5Error> {
        self.eval(
            self.names
                .get(name)
                .ok_or_else(|| Cvc5Error::ModelError("unknown symbol".into()))?,
        )
    }
    pub fn to_map(&self) -> Result<Map<Text, Cvc5Value>, Cvc5Error> {
        if self.generation.upgrade().is_none() {
            return Err(Cvc5Error::ModelError("stale model".into()));
        }
        self.names
            .iter()
            .map(|(k, t)| Ok((k.clone(), self.eval(t)?)))
            .collect()
    }
}
