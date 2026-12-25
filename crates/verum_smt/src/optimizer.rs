//! Z3 Optimizer Module for MaxSAT/MinSAT
//!
//! This module provides comprehensive support for optimization problems using Z3's
//! Optimize API, including soft constraints, weighted objectives, and Pareto optimization.
//!
//! Based on experiments/z3.rs documentation
//! Used for optimizing refinement type constraints: finding minimal/maximal values
//! satisfying predicates like `Int{> 0 && < 100}`, solving weighted soft constraint
//! problems for type inference disambiguation, and Pareto-optimal solutions for
//! multi-objective verification tasks.

use std::time::Instant;

use z3::{
    Model, Optimize, SatResult, Symbol,
    ast::{Bool, Int, Real},
};

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{FromBytes, Signed, ToPrimitive};

use verum_common::Maybe;
use verum_common::{List, Map, Text};
use serde::{Deserialize, Serialize};

// ==================== Core Types ====================

/// Optimization objective
#[derive(Debug, Clone)]
pub enum Objective {
    /// Minimize an integer expression
    MinimizeInt(Int),
    /// Maximize an integer expression
    MaximizeInt(Int),
    /// Minimize a real expression
    MinimizeReal(Real),
    /// Maximize a real expression
    MaximizeReal(Real),
    /// Minimize with symbolic weight
    MinimizeWeighted { expr: Int, weight: Text },
    /// Maximize with symbolic weight
    MaximizeWeighted { expr: Int, weight: Text },
}

/// Soft constraint with weight
#[derive(Debug, Clone)]
pub struct SoftConstraint {
    /// The constraint
    pub constraint: Bool,
    /// Weight (penalty for violation)
    pub weight: Weight,
    /// Optional identifier
    pub id: Maybe<Text>,
}

/// Weight for soft constraints
#[derive(Debug, Clone)]
pub enum Weight {
    /// Numeric weight (u64)
    Numeric(u64),
    /// Symbolic weight (for hierarchical optimization)
    Symbolic(Text),
    /// Infinite weight (hard constraint)
    Infinite,
    /// Arbitrary precision integer weight
    BigInt(BigInt),
    /// Rational weight (for precise fractional weights)
    BigRational(BigRational),
}

impl Default for Weight {
    fn default() -> Self {
        Weight::Numeric(1)
    }
}

impl Weight {
    /// Return an exact, non-negative integer weight when representable.
    pub fn to_u64(&self) -> Option<u64> {
        match self {
            Weight::Numeric(n) => Some(*n),
            Weight::BigInt(big) => big.to_u64(),
            Weight::BigRational(rat) if rat.denom().is_positive() && rat.is_integer() => {
                rat.numer().to_u64()
            }
            Weight::BigRational(_) => None,
            Weight::Symbolic(_) | Weight::Infinite => None,
        }
    }

    /// Check if weight is finite
    pub fn is_finite(&self) -> bool {
        !matches!(self, Weight::Infinite)
    }
}

/// Optimization problem configuration
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct OptimizerConfig {
    /// Enable incremental solving
    pub incremental: bool,
    /// Maximum number of solutions for Pareto optimization
    pub max_solutions: Maybe<usize>,
    /// Timeout in milliseconds
    pub timeout_ms: Maybe<u64>,
    /// Enable unsat core extraction for soft constraints
    pub enable_cores: bool,
    /// Optimization method
    pub method: OptimizationMethod,
}

impl Default for OptimizerConfig {
    fn default() -> Self {
        Self {
            incremental: true,
            max_solutions: Maybe::Some(100),
            timeout_ms: Maybe::Some(30000),
            enable_cores: true,
            method: OptimizationMethod::Lexicographic,
        }
    }
}

/// Optimization method for multiple objectives
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum OptimizationMethod {
    /// Lexicographic (prioritized) optimization
    Lexicographic,
    /// Pareto optimization (find Pareto frontier)
    Pareto,
    /// Independent optimization
    Independent,
    /// Box optimization (bounding box)
    Box,
}

/// Optimization result
#[derive(Debug)]
pub struct OptimizationResult {
    /// Satisfiability status
    pub status: SatResult,
    /// Optimal model (if SAT)
    pub model: Maybe<Model>,
    /// Objective values
    pub objectives: Map<Text, ObjectiveValue>,
    /// Violated soft constraints
    pub violated: List<Text>,
    /// Unsat core (if UNSAT and cores enabled)
    pub core: Maybe<List<Text>>,
    /// Statistics
    pub stats: OptimizationStats,
}

/// Objective value in solution
#[derive(Debug, Clone)]
pub enum ObjectiveValue {
    Int(i64),
    Real(f64),
    Unbounded,
    Unknown,
}

/// Optimization statistics
#[derive(Debug, Clone, Default)]
pub struct OptimizationStats {
    /// Total solving time
    pub time_ms: u64,
    /// Number of iterations
    pub iterations: usize,
    /// Number of soft constraints
    pub num_soft: usize,
    /// Number of hard constraints
    pub num_hard: usize,
    /// Number of objectives
    pub num_objectives: usize,
}

// ==================== Optimizer Implementation ====================

/// Z3 optimizer wrapper
///
/// Note: In z3 0.19.4, Context is thread-local and doesn't need to be stored.
pub struct Z3Optimizer {
    /// Z3 optimize instance
    opt: Optimize,
    configuration_error: Maybe<Text>,
    /// Configuration
    config: OptimizerConfig,
    /// Objectives tracking
    objectives: Map<Text, Objective>,
    /// Soft constraints tracking
    soft_constraints: List<SoftConstraint>,
    /// Statistics
    stats: OptimizationStats,
}

impl Z3Optimizer {
    /// Create new optimizer
    pub fn new(config: OptimizerConfig) -> Self {
        let opt = Optimize::new();

        // Set parameters based on config. Both `timeout_ms` and
        // `method` route through a single `Params` so we don't
        // call `set_params` twice (which is destructive — second
        // call replaces first).
        //

        // `method` maps to Z3's `:opt.priority` parameter:
        //  Lexicographic → "lex" (objectives ranked by add-order)
        //  Pareto → "pareto" (find Pareto frontier across all)
        //  Box → "box" (independent bounding boxes)
        //  Independent → "box" (maps to Z3's box semantics —
        //  no separate Z3 priority)
        //

        // Closes the inert-defense pattern around
        // `OptimizerConfig.method`: pre-fix the field landed on
        // the optimizer but no code path consulted it, so callers
        // that set `method = Pareto` for multi-objective frontier
        // exploration silently got the lex default.
        let mut params = z3::Params::new();
        if let Maybe::Some(timeout) = config.timeout_ms {
            params.set_u32("timeout", timeout.min(u32::MAX as u64) as u32);
        }
        let priority_str = match config.method {
            OptimizationMethod::Lexicographic => "lex",
            OptimizationMethod::Pareto => "pareto",
            OptimizationMethod::Box => "box",
            // Z3's Optimize API has three priorities: lex (default),
            // pareto, box. `Independent` is a Verum-side abstraction
            // describing per-objective independent solving with no
            // shared state — Z3's closest equivalent is `box` which
            // also bounds objectives independently. The docstring on
            // OptimizationMethod::Independent should track this
            // mapping; a future Z3 API addition could route this
            // distinctly.
            OptimizationMethod::Independent => "box",
        };
        params.set_symbol("priority", Symbol::String(priority_str.to_string()));
        let configuration_error = opt
            .set_params(&params)
            .err()
            .map(|error| Text::from(format!("Z3 optimization parameters: {error}")));

        Self {
            opt,
            configuration_error,
            config,
            objectives: Map::new(),
            soft_constraints: List::new(),
            stats: OptimizationStats::default(),
        }
    }

    /// Add hard constraint
    pub fn assert(&mut self, constraint: &Bool) {
        self.opt.assert(constraint);
        self.stats.num_hard += 1;
    }

    /// Send the exact, non-negative penalty to Z3. The optional id selects
    /// an optimization group. Different groups form distinct objectives.
    pub fn assert_soft(&mut self, soft: SoftConstraint) -> Result<(), Text> {
        let group = |id: &Text| -> Result<Symbol, Text> {
            if id.as_str().contains('\0') {
                return Err("optimization group contains a NUL byte".into());
            }
            Ok(Symbol::String(id.to_string()))
        };
        let id = soft.id.as_ref().map(group).transpose()?;
        match &soft.weight {
            Weight::Numeric(w) => self.opt.assert_soft(&soft.constraint, *w, id),
            Weight::BigInt(big) => {
                if big.is_negative() {
                    return Err("negative soft constraint weight".into());
                }
                // z3::Weight is sealed. Its BigRational uses num's own BigInt,
                // which may differ from the one selected by the workspace.
                // Transfer signed big-endian bytes exactly without a u64 detour.
                let exact = BigRational::from_integer(FromBytes::from_be_bytes(
                    big.to_signed_bytes_be().as_slice(),
                ));
                self.opt.assert_soft(&soft.constraint, exact, id);
            }
            Weight::BigRational(rat) => {
                // A caller can construct non-normalized values with new_raw.
                if !rat.denom().is_positive() || rat.numer().is_negative() {
                    return Err("invalid rational soft constraint weight".into());
                }
                self.opt.assert_soft(&soft.constraint, rat.clone(), id);
            }
            Weight::Symbolic(sym) => self.opt.assert_soft(&soft.constraint, 1, Some(group(sym)?)),
            Weight::Infinite => {
                self.assert(&soft.constraint);
                return Ok(());
            }
        }
        self.soft_constraints.push(soft);
        self.stats.num_soft += 1;
        Ok(())
    }

    /// Add objective
    pub fn add_objective(&mut self, name: Text, objective: Objective) {
        match &objective {
            Objective::MinimizeInt(expr) => {
                self.opt.minimize(expr);
            }
            Objective::MaximizeInt(expr) => {
                self.opt.maximize(expr);
            }
            Objective::MinimizeReal(expr) => {
                self.opt.minimize(expr);
            }
            Objective::MaximizeReal(expr) => {
                self.opt.maximize(expr);
            }
            Objective::MinimizeWeighted {
                expr,
                weight: _weight,
            } => {
                // Handle weighted objective
                self.opt.minimize(expr);
            }
            Objective::MaximizeWeighted {
                expr,
                weight: _weight,
            } => {
                self.opt.maximize(expr);
            }
        }
        self.objectives.insert(name.clone(), objective);
        self.stats.num_objectives += 1;
    }

    /// A rejected configuration prevents optimization, including after reset.
    pub fn configuration_error(&self) -> Option<&Text> {
        self.configuration_error.as_ref()
    }

    /// Solve the optimization problem
    pub fn solve(&mut self) -> OptimizationResult {
        let start = Instant::now();

        let status = if self.configuration_error.is_some() {
            SatResult::Unknown
        } else {
            self.opt.check(&[])
        };
        let time_ms = start.elapsed().as_millis() as u64;

        self.stats.time_ms = time_ms;

        let model = if status == SatResult::Sat {
            self.opt.get_model()
        } else {
            Maybe::None
        };

        let objectives = Map::new();
        let violated = self.get_violated_soft_constraints(&model);
        let core = if status == SatResult::Unsat && self.config.enable_cores {
            self.get_unsat_core()
        } else {
            Maybe::None
        };

        OptimizationResult {
            status,
            model,
            objectives,
            violated,
            core,
            stats: self.stats.clone(),
        }
    }

    /// Get violated soft constraints
    fn get_violated_soft_constraints(&self, model: &Maybe<Model>) -> List<Text> {
        let mut violated = List::new();
        if let Maybe::Some(m) = model {
            for soft in &self.soft_constraints {
                let eval = m.eval(&soft.constraint, true);
                if let Some(val) = eval
                    && !val.as_bool().unwrap_or(false)
                    && let Maybe::Some(id) = &soft.id
                {
                    violated.push(id.clone());
                }
            }
        }
        violated
    }

    /// Get unsat core
    fn get_unsat_core(&self) -> Maybe<List<Text>> {
        // Z3 unsat core extraction
        let core = self.opt.get_unsat_core();
        let mut result = List::new();
        for ast in core {
            // Extract constraint identifiers
            result.push(Text::from(format!("{:?}", ast)));
        }
        if result.is_empty() {
            Maybe::None
        } else {
            Maybe::Some(result)
        }
    }

    /// Push scope for incremental solving.
    ///
    /// Honours `OptimizerConfig.incremental`: when disabled,
    /// scope manipulation is a no-op so callers that build the
    /// optimizer in non-incremental mode can't accidentally rely
    /// on push/pop semantics that aren't active. Without this
    /// gate the field had no observable effect.
    pub fn push(&mut self) {
        if self.config.incremental {
            self.opt.push();
        }
    }

    /// Pop scope. See [`push`] — no-op when incremental mode is
    /// disabled so push/pop pair stays balanced regardless of
    /// configuration.
    pub fn pop(&mut self) {
        if self.config.incremental {
            self.opt.pop();
        }
    }

    /// Whether incremental scope management is active. Mirrors
    /// `OptimizerConfig.incremental` for callers that need to
    /// branch on the policy without re-reading the config.
    pub fn is_incremental(&self) -> bool {
        self.config.incremental
    }
}

// ==================== MaxSAT Solver ====================

/// Specialized MaxSAT solver
pub struct MaxSATSolver {
    optimizer: Z3Optimizer,
    /// Clauses with weights
    clauses: List<(Bool, u64)>,
}

impl MaxSATSolver {
    /// Create new MaxSAT solver
    pub fn new() -> Self {
        let config = OptimizerConfig {
            method: OptimizationMethod::Lexicographic,
            ..Default::default()
        };
        Self {
            optimizer: Z3Optimizer::new(config),
            clauses: List::new(),
        }
    }

    /// Add hard clause
    pub fn add_hard(&mut self, clause: Bool) {
        self.optimizer.assert(&clause);
    }

    /// Add soft clause with weight
    pub fn add_soft(&mut self, clause: Bool, weight: u64) -> Result<(), Text> {
        let soft = SoftConstraint {
            constraint: clause.clone(),
            weight: Weight::Numeric(weight),
            // All clauses must contribute to one weighted sum. A distinct
            // group per clause would optimize lexicographically by position.
            id: Maybe::None,
        };
        self.optimizer.assert_soft(soft)?;
        self.clauses.push((clause, weight));
        Ok(())
    }

    /// Solve MaxSAT problem
    pub fn solve(&mut self) -> MaxSATResult {
        let result = self.optimizer.solve();

        // A model must assign every clause a Boolean before reporting an
        // optimum. A u128 fits the sum of at most usize::MAX u64 penalties.
        let score = result.model.as_ref().and_then(|model| {
            let mut cost = 0_u128;
            let mut satisfied = List::new();
            for (index, (clause, weight)) in self.clauses.iter().enumerate() {
                if model.eval(clause, true)?.as_bool()? {
                    satisfied.push(index);
                } else {
                    cost += u128::from(*weight);
                }
            }
            Some((cost, satisfied))
        });
        let status = match (result.status, &score) {
            (SatResult::Sat, None) => SatResult::Unknown,
            (status, _) => status,
        };
        let (cost, satisfied_clauses) = match score {
            Some((cost, clauses)) => (Some(cost), clauses),
            None => (None, List::new()),
        };
        MaxSATResult {
            status,
            model: result.model,
            cost,
            satisfied_clauses,
            stats: result.stats,
        }
    }
}

/// MaxSAT result
#[derive(Debug)]
pub struct MaxSATResult {
    /// Whether problem is satisfiable
    pub status: SatResult,
    /// Optimal model
    pub model: Maybe<Model>,
    /// Total cost (sum of weights of violated soft clauses)
    pub cost: Maybe<u128>,
    /// Indices of satisfied clauses
    pub satisfied_clauses: List<usize>,
    /// Statistics
    pub stats: OptimizationStats,
}

// ==================== Pareto Optimization ====================

/// Pareto optimization for multiple objectives
pub struct ParetoOptimizer {
    /// Base optimizer
    optimizer: Z3Optimizer,
}

impl ParetoOptimizer {
    /// Create new Pareto optimizer
    pub fn new() -> Self {
        let config = OptimizerConfig {
            method: OptimizationMethod::Pareto,
            ..Default::default()
        };
        Self {
            optimizer: Z3Optimizer::new(config),
        }
    }

    /// Add objective for Pareto optimization
    pub fn add_objective(&mut self, name: Text, objective: Objective) {
        self.optimizer.add_objective(name, objective);
    }

    /// Add constraint
    pub fn add_constraint(&mut self, constraint: Bool) {
        self.optimizer.assert(&constraint);
    }

    /// Find Pareto frontier
    pub fn find_pareto_frontier(&mut self) -> ParetoFrontier {
        let start = Instant::now();
        let mut solutions = List::new();
        let max_solutions = self.optimizer.config.max_solutions.unwrap_or(100);

        // Iteratively find Pareto solutions
        for _i in 0..max_solutions {
            self.optimizer.push();

            // Exclude previously found solutions
            for sol in &solutions {
                self.exclude_solution(sol);
            }

            let result = self.optimizer.solve();
            if result.status != SatResult::Sat {
                self.optimizer.pop();
                break;
            }

            if let Maybe::Some(model) = result.model {
                let solution = self.extract_solution(&model);
                solutions.push(solution);
            }

            self.optimizer.pop();
        }

        ParetoFrontier {
            solutions,
            time_ms: start.elapsed().as_millis() as u64,
        }
    }

    /// Exclude a solution from future searches
    fn exclude_solution(&mut self, _solution: &ParetoSolution) {
        // Create constraint that excludes this exact solution
        // This would need the actual variable assignments
    }

    /// Extract solution from model
    fn extract_solution(&self, _model: &Model) -> ParetoSolution {
        let objectives = Map::new();
        // Extract objective values from model
        ParetoSolution {
            objectives,
            dominates: List::new(),
        }
    }
}

/// Pareto solution
#[derive(Debug, Clone)]
pub struct ParetoSolution {
    /// Objective values
    pub objectives: Map<Text, ObjectiveValue>,
    /// Solutions this dominates
    pub dominates: List<usize>,
}

/// Pareto frontier result
#[derive(Debug)]
pub struct ParetoFrontier {
    /// Non-dominated solutions
    pub solutions: List<ParetoSolution>,
    /// Total computation time
    pub time_ms: u64,
}

// ==================== Hierarchical Optimization ====================

/// Hierarchical optimizer for lexicographic optimization
pub struct HierarchicalOptimizer {
    /// Base optimizer
    optimizer: Z3Optimizer,
    /// Objective hierarchy
    hierarchy: List<(Text, Objective)>,
}

impl HierarchicalOptimizer {
    /// Create new hierarchical optimizer
    pub fn new() -> Self {
        let config = OptimizerConfig {
            method: OptimizationMethod::Lexicographic,
            incremental: true,
            ..Default::default()
        };
        Self {
            optimizer: Z3Optimizer::new(config),
            hierarchy: List::new(),
        }
    }

    /// Add objective at priority level
    pub fn add_objective_at_level(&mut self, level: usize, name: Text, objective: Objective) {
        while self.hierarchy.len() <= level {
            self.hierarchy
                .push((Text::from(""), Objective::MinimizeInt(Int::from_i64(0))));
        }
        self.hierarchy[level] = (name, objective);
    }

    /// Solve hierarchically
    pub fn solve(&mut self) -> HierarchicalResult {
        let start = Instant::now();
        let mut level_results = List::new();

        // Clone hierarchy to avoid borrow conflicts
        let hierarchy_clone = self.hierarchy.clone();

        for (name, objective) in &hierarchy_clone {
            self.optimizer.push();
            self.optimizer
                .add_objective(name.clone(), objective.clone());

            let result = self.optimizer.solve();
            if result.status != SatResult::Sat {
                self.optimizer.pop();
                break;
            }

            // Fix this objective value for next levels
            if let Maybe::Some(model) = &result.model {
                self.fix_objective_value(objective, model);
            }

            level_results.push(result);
            self.optimizer.pop();
        }

        HierarchicalResult {
            levels: level_results,
            time_ms: start.elapsed().as_millis() as u64,
        }
    }

    /// Fix objective value as constraint
    fn fix_objective_value(&mut self, _objective: &Objective, _model: &Model) {
        // Extract value and add as constraint
        // This would evaluate the objective expression in the model
    }
}

/// Hierarchical optimization result
#[derive(Debug)]
pub struct HierarchicalResult {
    /// Results per level
    pub levels: List<OptimizationResult>,
    /// Total time
    pub time_ms: u64,
}
