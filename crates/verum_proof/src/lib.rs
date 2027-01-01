//! Native proof terms are checked independently of source elaboration and SMT traces.
//! A successful replay establishes exactly the supplied kernel judgment.
#![forbid(unsafe_code)]
pub mod admission;
mod binders;
pub mod clause_intent;
pub mod common_reply;
pub mod credit_invariant;
mod derivation;
pub mod difference;
pub mod difference_branch;
pub mod difference_branch_load;
pub mod functional_dependency;
pub mod graph_bases;
pub mod graph_observations;
pub mod graph_provenance;
pub mod horn_credit;
pub mod ground;
pub mod horn_finite;
pub mod lean_export;
pub mod limits;
pub mod list_append_membership;
pub mod offset_proof;
pub mod one_loss;
pub mod one_loss_execution;
pub mod one_loss_source;
pub mod one_loss_utf16;
pub mod paid_admission;
pub mod paid_attempts;
pub mod paid_chain;
pub mod paid_continuation;
pub mod paid_domain;
pub mod paid_embedding;
pub mod paid_embedding_scope;
pub mod paid_embedding_slots;
pub mod paid_exposure;
pub mod paid_lifecycle;
pub mod paid_prefix;
pub mod paid_prior;
pub mod paid_provenance;
pub mod paid_readers;
pub mod paid_suffix;
#[cfg(feature = "process")]
pub mod process;
pub mod projection;
pub mod proof_checker;
pub mod proof_checker_nbe;
pub mod transition_table;
pub mod uniform_reading;
