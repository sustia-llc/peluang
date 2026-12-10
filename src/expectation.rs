//! Expectations of a vector of values under the columns of a kernel.

use crate::error::{Error, Result};
use crate::finset::reserve;
use crate::kernel::Kernel;
use crate::prob::{Prob, sum};

/// For each input `x` of `f`, in input order, the sum over the outputs `y` of
/// `f(y|x) · values[y]`, each product one `Prob::mul` and each sum through
/// `prob::sum`, for `values` a slice of one value of `P` for each output of
/// `f`. A value is not tested as a weight: it can fail `Prob::is_nonneg`. On
/// `f64` the input space is the finite values. On `Exact` it is the values
/// with a denominator other than 0: a value with the denominator 0 is outside
/// it, and a product with it panics. For a state `f` the result has one entry.
/// Returns `Error::ValueLength` when `values.len()` is not the cardinality of
/// the codomain of `f`, then `Error::NotFinite` with the index of the first
/// value `v` with `!v.approx_eq(&v)`, which on `f64` is a NaN or an infinity
/// and on `Exact` is no value, both with no product computed, then
/// `Error::TooLarge` when reserving a `Vec` capacity fails; no other
/// allocation reports an error. `prob::sum` states the effect of a parallel
/// run on `f64` weights.
pub fn expectation<P: Prob>(f: &Kernel<P>, values: &[P]) -> Result<Vec<P>> {
    let (inputs, outputs) = (f.dom().card(), f.cod().card());
    if values.len() != outputs {
        return Err(Error::ValueLength {
            expected: outputs,
            found: values.len(),
        });
    }
    if let Some(index) = values.iter().position(|value| !value.approx_eq(value)) {
        return Err(Error::NotFinite { index });
    }
    let mut out = reserve(inputs, 1)?;
    let mut terms = if inputs == 0 {
        Vec::new()
    } else {
        reserve(outputs, 1)?
    };
    for x in 0..inputs {
        terms.clear();
        terms.extend(
            values
                .iter()
                .enumerate()
                .map(|(y, value)| f.weight(x, y).mul(value)),
        );
        out.push(sum(&terms));
    }
    Ok(out)
}
