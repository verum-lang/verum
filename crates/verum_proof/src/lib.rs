//! Native proof terms are checked independently of source elaboration and SMT traces.
//! A successful replay establishes exactly the supplied kernel judgment.
#![forbid(unsafe_code)]
pub mod admission;
mod binders;
mod derivation;
pub mod lean_export;
pub mod limits;
#[cfg(feature = "process")]
pub mod process;
pub mod projection;
pub mod proof_checker;
pub mod proof_checker_nbe;
