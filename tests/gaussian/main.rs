//! Tests of `gaussian::Gaussian` on `Exact` values, in every feature lane:
//! the inputs that `new` and `with_mean` accept and refuse, the readings
//! against hand values, the errors of each method with their text, and values
//! with a denominator that is negative or not reduced.

mod constructor;
mod denominators;
#[path = "../formalization_lean/gaussian_fixtures.rs"]
mod gaussian_fixtures;
mod read_errors;
mod readings;
mod variance_after;
