//! Finite categorical probability: Markov-category structure on finite
//! stochastic kernels over a probability-weight type `prob::Prob`, bridged to
//! the Lean theorems under `lean/` by `THEOREM_MAP.md`, whose rows pair each
//! theorem with a witness test under `tests/`.

pub mod almost_sure;
pub mod bayes;
pub mod conditional;
pub mod credal;
pub mod decision;
pub mod deterministic;
pub mod diagram;
pub mod error;
#[cfg(feature = "async")]
pub mod exec;
pub mod expectation;
pub mod filter;
pub mod finset;
pub mod gaussian;
pub mod independence;
pub mod information_flow;
pub mod kernel;
pub mod markov;
pub mod prob;
pub mod prob_space;
pub mod rollout;
