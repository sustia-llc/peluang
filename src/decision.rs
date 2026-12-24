//! Decision rules over a table of `Exact` values by scenario and by
//! alternative: the least and the greatest value of each alternative, their
//! weighted sum, the regret of each entry and the greatest regret of each
//! alternative, and the indices of the greatest and of the least score.

use core::cmp::Ordering;

use crate::error::{Error, Result};
use crate::finset::{product, reserve};
use crate::prob::{Exact, Prob};

/// The order of the value of `a` against the value of `b`, for `a` and `b`
/// with a denominator other than 0.
fn cmp_values(a: &Exact, b: &Exact) -> Ordering {
    let order = (a.numer() * b.denom()).cmp(&(b.numer() * a.denom()));
    if num_traits::Signed::is_negative(a.denom()) == num_traits::Signed::is_negative(b.denom()) {
        order
    } else {
        order.reverse()
    }
}

/// A table of `scenarios * alternatives` values, both counts at least 1.
/// Entry `n * alternatives + a` of the data is the value of alternative `a`
/// at scenario `n`, so the values of one scenario are contiguous.
#[derive(Clone, Debug, PartialEq)]
pub struct ValueTable {
    scenarios: usize,
    alternatives: usize,
    data: Vec<Exact>,
}

impl ValueTable {
    /// The table of `scenarios` by `alternatives` with the values `data`, by
    /// scenario and then by alternative, or the first failure of these tests
    /// in this order: `Error::TooLarge` when `scenarios * alternatives`
    /// overflows `usize`, `Error::EmptyTable` when `scenarios` or
    /// `alternatives` is 0, `Error::DataLength` when `data` does not have the
    /// length `scenarios * alternatives`. A value is not tested.
    pub fn new(scenarios: usize, alternatives: usize, data: Vec<Exact>) -> Result<Self> {
        let expected = product(scenarios, alternatives)?;
        if expected == 0 {
            return Err(Error::EmptyTable {
                scenarios,
                alternatives,
            });
        }
        if data.len() != expected {
            return Err(Error::DataLength {
                expected,
                found: data.len(),
            });
        }
        Ok(Self {
            scenarios,
            alternatives,
            data,
        })
    }

    /// The count of scenarios.
    pub fn scenarios(&self) -> usize {
        self.scenarios
    }

    /// The count of alternatives.
    pub fn alternatives(&self) -> usize {
        self.alternatives
    }

    /// The values, by scenario and then by alternative.
    pub fn values(&self) -> &[Exact] {
        &self.data
    }

    /// The values of `alternative` in scenario order, for `alternative` below
    /// the count of alternatives.
    fn column(&self, alternative: usize) -> impl Iterator<Item = &Exact> {
        (0..self.scenarios)
            .map(move |scenario| &self.data[scenario * self.alternatives + alternative])
    }
}

/// For each alternative of `table`, in order, the least of its values over
/// the scenarios, for values with a denominator other than 0. Returns
/// `Error::TooLarge` when reserving the `Vec` capacity of the result fails;
/// no other allocation reports an error.
pub fn worst(table: &ValueTable) -> Result<Vec<Exact>> {
    let mut out = reserve(table.alternatives, 1)?;
    for alternative in 0..table.alternatives {
        let least = table
            .column(alternative)
            .min_by(|x, y| cmp_values(x, y))
            .expect("invariant: a table has at least one scenario");
        out.push(least.clone());
    }
    Ok(out)
}

/// For each alternative of `table`, in order, the greatest of its values over
/// the scenarios, for values with a denominator other than 0. Returns
/// `Error::TooLarge` when reserving the `Vec` capacity of the result fails;
/// no other allocation reports an error.
pub fn best(table: &ValueTable) -> Result<Vec<Exact>> {
    let mut out = reserve(table.alternatives, 1)?;
    for alternative in 0..table.alternatives {
        let greatest = table
            .column(alternative)
            .max_by(|x, y| cmp_values(x, y))
            .expect("invariant: a table has at least one scenario");
        out.push(greatest.clone());
    }
    Ok(out)
}

/// For each alternative of `table`, in order,
/// `optimism * g + (1 - optimism) * l`, with `g` the greatest and `l` the
/// least of its values over the scenarios, for values and an `optimism` with
/// a denominator other than 0. Returns `Error::OptimismOutOfRange` when
/// `optimism` is below 0 or above 1, then `Error::TooLarge` when reserving
/// the `Vec` capacity of the result fails; no other allocation reports an
/// error.
pub fn hurwicz(table: &ValueTable, optimism: &Exact) -> Result<Vec<Exact>> {
    if cmp_values(optimism, &Exact::zero()).is_lt() || cmp_values(optimism, &Exact::one()).is_gt() {
        return Err(Error::OptimismOutOfRange {
            optimism: optimism.clone(),
        });
    }
    let rest = Exact::one() - optimism;
    let mut out = reserve(table.alternatives, 1)?;
    for alternative in 0..table.alternatives {
        let greatest = table
            .column(alternative)
            .max_by(|x, y| cmp_values(x, y))
            .expect("invariant: a table has at least one scenario");
        let least = table
            .column(alternative)
            .min_by(|x, y| cmp_values(x, y))
            .expect("invariant: a table has at least one scenario");
        out.push(optimism * greatest + &rest * least);
    }
    Ok(out)
}

/// The table with the counts of `table` whose value at scenario `n` and
/// alternative `a` is the greatest value of `table` at scenario `n` minus its
/// value at `(n, a)`, for values with a denominator other than 0. Returns
/// `Error::TooLarge` when reserving the `Vec` capacity of the result fails;
/// no other allocation reports an error.
pub fn regret(table: &ValueTable) -> Result<ValueTable> {
    let mut data = reserve(table.scenarios, table.alternatives)?;
    for row in table.data.chunks_exact(table.alternatives) {
        let top = row
            .iter()
            .max_by(|x, y| cmp_values(x, y))
            .expect("invariant: a table has at least one alternative");
        data.extend(row.iter().map(|value| top - value));
    }
    Ok(ValueTable {
        scenarios: table.scenarios,
        alternatives: table.alternatives,
        data,
    })
}

/// For each alternative of `table`, in order, the greatest over the
/// scenarios of its value in `regret(table)`, for values with a denominator
/// other than 0. Returns `Error::TooLarge` when reserving a `Vec` capacity
/// fails, of the table of `regret` and then of the result; no other
/// allocation reports an error.
pub fn max_regret(table: &ValueTable) -> Result<Vec<Exact>> {
    best(&regret(table)?)
}

/// Each index `i` of `scores` with no score above `scores[i]`, in increasing
/// order, for scores with a denominator other than 0; no index when `scores`
/// is empty. Returns `Error::TooLarge` when reserving the `Vec` capacity of
/// the result fails; no other allocation reports an error.
pub fn maximisers(scores: &[Exact]) -> Result<Vec<usize>> {
    indices_of(scores, scores.iter().max_by(|x, y| cmp_values(x, y)))
}

/// Each index `i` of `scores` with no score below `scores[i]`, in increasing
/// order, for scores with a denominator other than 0; no index when `scores`
/// is empty. Returns `Error::TooLarge` when reserving the `Vec` capacity of
/// the result fails; no other allocation reports an error.
pub fn minimisers(scores: &[Exact]) -> Result<Vec<usize>> {
    indices_of(scores, scores.iter().min_by(|x, y| cmp_values(x, y)))
}

/// Each index `i` of `scores` whose score has the value of `optimum`, in
/// increasing order, for scores and an `optimum` with a denominator other
/// than 0; no index when `optimum` is `None`. Returns `Error::TooLarge` when
/// reserving the `Vec` capacity of that many indices fails.
fn indices_of(scores: &[Exact], optimum: Option<&Exact>) -> Result<Vec<usize>> {
    let attains = |score: &Exact| optimum.is_some_and(|optimum| cmp_values(score, optimum).is_eq());
    let count = scores.iter().filter(|score| attains(score)).count();
    let mut out = reserve(count, 1)?;
    out.extend(
        scores
            .iter()
            .enumerate()
            .filter(|(_, score)| attains(score))
            .map(|(index, _)| index),
    );
    Ok(out)
}
