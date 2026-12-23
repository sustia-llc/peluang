//! Credal sets on a finite object, each given by a nonempty list of states on
//! `Exact` weights: the least and the greatest expectation of a vector of
//! values over the listed states, and the table of the expectations of each
//! alternative of a table by state.

use crate::decision::ValueTable;
use crate::error::{Error, Result};
use crate::expectation::expectation;
use crate::finset::{FinObj, product, reserve};
use crate::kernel::Kernel;
use crate::prob::{Exact, Prob};

/// The kernel `[n] → cod` whose column at input `j` is state `j` of a list of
/// `n` states of `cod`, with `n` at least 1.
#[derive(Clone, Debug, PartialEq)]
pub struct CredalSet {
    points: Kernel<Exact>,
}

impl CredalSet {
    /// The set of the list `states` of kernels `FinObj::unit() → cod`, or the
    /// first failure of these tests in this order: `Error::EmptyCredalSet`
    /// when `states` is empty; at the first state in list order that fails
    /// one of them, `Error::NotAState` when its domain is not
    /// `FinObj::unit()`, else `Error::NotParallel` when its codomain is not
    /// `cod`; `Error::TooLarge` when `states.len() * cod.card()` overflows
    /// `usize` or reserving a `Vec` capacity fails, and no other allocation
    /// reports an error; `Error::NegativeWeight` at the first entry, in list
    /// order and then in output order, that fails `Prob::is_nonneg`;
    /// `Error::NotNormalized` at the first state in list order whose column
    /// fails `Prob::is_normalized`. The `Error::NotParallel` holds in `fst`
    /// the domain and the codomain of that state, and in `snd`
    /// `FinObj::unit()` and `cod`. The `input` of `Error::NegativeWeight` and
    /// of `Error::NotNormalized` is the index of the state in `states`.
    pub fn new(cod: &FinObj, states: &[Kernel<Exact>]) -> Result<Self> {
        if states.is_empty() {
            return Err(Error::EmptyCredalSet);
        }
        let points = Kernel::from_states(&FinObj::new(states.len()), cod, states)?;
        let width = cod.card();
        for input in 0..states.len() {
            for output in 0..width {
                if !points.weight(input, output).is_nonneg() {
                    return Err(Error::NegativeWeight { input, output });
                }
            }
        }
        for input in 0..states.len() {
            let column = (0..width).map(|output| points.weight(input, output).clone());
            if !Exact::is_normalized(column) {
                return Err(Error::NotNormalized { input });
            }
        }
        Ok(Self { points })
    }

    /// The least, over the listed states, of the sum over the outputs `y` of
    /// the weight of `y` times `values[y]`, for `values` a slice of one value
    /// for each output, each with a denominator other than 0. Returns
    /// `Error::ValueLength` when `values.len()` is not the cardinality of the
    /// object of the states, then `Error::TooLarge` when reserving a `Vec`
    /// capacity fails; no other allocation reports an error.
    pub fn lower(&self, values: &[Exact]) -> Result<Exact> {
        let at_states = expectation(&self.points, values)?;
        Ok(at_states
            .into_iter()
            .min()
            .expect("invariant: a credal set lists at least one state"))
    }

    /// The greatest, over the listed states, of the sum over the outputs `y`
    /// of the weight of `y` times `values[y]`, for `values` a slice of one
    /// value for each output, each with a denominator other than 0. Returns
    /// `Error::ValueLength` when `values.len()` is not the cardinality of the
    /// object of the states, then `Error::TooLarge` when reserving a `Vec`
    /// capacity fails; no other allocation reports an error.
    pub fn upper(&self, values: &[Exact]) -> Result<Exact> {
        let at_states = expectation(&self.points, values)?;
        Ok(at_states
            .into_iter()
            .max()
            .expect("invariant: a credal set lists at least one state"))
    }

    /// For `by_state` a table whose scenario `y` is output `y` of the object
    /// of the states, with values of a denominator other than 0: the table
    /// with one scenario for each listed state and the alternatives of
    /// `by_state`, whose value at listed state `j` and alternative `a` is the
    /// sum over the outputs `y` of the weight of `y` under state `j` times
    /// the value of `by_state` at `(y, a)`. Returns `Error::ValueLength` when
    /// `by_state.scenarios()` is not the cardinality of the object of the
    /// states, then `Error::TooLarge` when the count of listed states times
    /// `by_state.alternatives()` overflows `usize` or reserving a `Vec`
    /// capacity fails; no other allocation reports an error.
    pub fn table(&self, by_state: &ValueTable) -> Result<ValueTable> {
        let (listed, outputs) = (self.points.dom().card(), self.points.cod().card());
        let alternatives = by_state.alternatives();
        if by_state.scenarios() != outputs {
            return Err(Error::ValueLength {
                expected: outputs,
                found: by_state.scenarios(),
            });
        }
        let len = product(listed, alternatives)?;
        let mut data = reserve(listed, alternatives)?;
        data.resize(len, Exact::zero());
        let mut column = reserve(outputs, 1)?;
        for alternative in 0..alternatives {
            column.clear();
            column.extend(
                by_state
                    .values()
                    .iter()
                    .skip(alternative)
                    .step_by(alternatives)
                    .cloned(),
            );
            let at_states = expectation(&self.points, &column)?;
            for (state, value) in at_states.into_iter().enumerate() {
                data[state * alternatives + alternative] = value;
            }
        }
        ValueTable::new(listed, alternatives, data)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: i64) -> Exact {
        Exact::new(n.into(), d.into())
    }

    /// The kernel `FinObj::unit() → [2]` with the column `weights`, under no
    /// column test.
    fn untested(weights: [Exact; 2]) -> Kernel<Exact> {
        Kernel::from_parts(FinObj::unit(), FinObj::new(2), weights.to_vec())
    }

    #[test]
    fn new_returns_empty_credal_set_on_no_state() {
        let got = CredalSet::new(&FinObj::new(2), &[]);
        assert!(
            matches!(got, Err(Error::EmptyCredalSet)),
            "CredalSet::new([2], no state): expected EmptyCredalSet, observed {got:?}"
        );
    }

    #[test]
    fn new_returns_not_a_state_ahead_of_not_parallel_and_of_the_column_tests() {
        let (two, three) = (FinObj::new(2), FinObj::new(3));
        let negative = untested([q(-1, 2), q(1, 1)]);
        let first = [q(1, 1), q(0, 1), q(0, 1)];
        let wide = Kernel::from_parts(two.clone(), three, [first.clone(), first].concat());
        let got = CredalSet::new(&two, &[negative, wide]);
        assert!(
            matches!(&got, Err(Error::NotAState { domain }) if *domain == two),
            "CredalSet::new([2], [(-1/2, 1), a kernel [2] → [3]]): expected NotAState {{ domain: \
             {two:?} }}, observed {got:?}"
        );
    }

    #[test]
    fn new_returns_not_parallel_ahead_of_the_column_tests() {
        let (unit, two, three) = (FinObj::unit(), FinObj::new(2), FinObj::new(3));
        let negative = untested([q(-1, 2), q(1, 1)]);
        let first = vec![q(1, 1), q(0, 1), q(0, 1)];
        let on_three = Kernel::from_parts(unit.clone(), three.clone(), first);
        let got = CredalSet::new(&two, &[negative, on_three]);
        let (fst, snd) = ((&unit, &three), (&unit, &two));
        assert!(
            matches!(&got, Err(Error::NotParallel { fst: a, snd: b })
                if (&a.0, &a.1) == fst && (&b.0, &b.1) == snd),
            "CredalSet::new([2], [(-1/2, 1), a state of [3]]): expected NotParallel {{ fst: \
             {fst:?}, snd: {snd:?} }}, observed {got:?}"
        );
    }

    #[test]
    fn new_returns_negative_weight_ahead_of_not_normalized() {
        let two = FinObj::new(2);
        let short = untested([q(1, 2), q(1, 3)]);
        let negative = untested([q(1, 1), q(-1, 2)]);
        let got = CredalSet::new(&two, &[short, negative]);
        assert!(
            matches!(
                got,
                Err(Error::NegativeWeight {
                    input: 1,
                    output: 1
                })
            ),
            "CredalSet::new([2], [(1/2, 1/3), (1, -1/2)]): expected NegativeWeight {{ input: 1, \
             output: 1 }}, observed {got:?}"
        );
    }

    #[test]
    fn new_returns_not_normalized_at_the_first_such_state() {
        let two = FinObj::new(2);
        let whole = untested([q(1, 4), q(3, 4)]);
        let short = untested([q(1, 2), q(1, 3)]);
        let long = untested([q(1, 1), q(1, 1)]);
        let got = CredalSet::new(&two, &[whole, short, long]);
        assert!(
            matches!(got, Err(Error::NotNormalized { input: 1 })),
            "CredalSet::new([2], [(1/4, 3/4), (1/2, 1/3), (1, 1)]): expected NotNormalized {{ \
             input: 1 }}, observed {got:?}"
        );
    }
}
