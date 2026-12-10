//! Finite stochastic kernels: dense column-stochastic matrices of `Prob`
//! weights between `FinObj`s.

use crate::error::{Error, Result};
use crate::finset::{FinObj, product, reserve};
use crate::prob::Prob;

/// A stochastic kernel `dom → cod`. Entry `x * cod.card() + y` of the data is
/// the weight of output `y` on input `x`, so each input's distribution is one
/// contiguous column.
#[derive(Clone, Debug, PartialEq)]
pub struct Kernel<P> {
    dom: FinObj,
    cod: FinObj,
    data: Vec<P>,
}

impl<P: Prob> Kernel<P> {
    /// The kernel `dom → cod` with columns taken from `data`, or the first
    /// failure of these tests in this order: `Error::TooLarge` when
    /// `dom.card() * cod.card()` overflows `usize`, `Error::DataLength` when
    /// `data` does not have that length, `Error::NegativeWeight` at the first
    /// entry failing `Prob::is_nonneg`, `Error::NotNormalized` at the first
    /// column failing `Prob::is_normalized`. `Kernel::state` runs these tests
    /// through this function. No other constructor runs them, and in the `f64`
    /// lane a composite can drift past `F64_TOLERANCE`.
    pub fn new(dom: FinObj, cod: FinObj, data: Vec<P>) -> Result<Self> {
        let width = cod.card();
        let expected = product(dom.card(), width)?;
        if data.len() != expected {
            return Err(Error::DataLength {
                expected,
                found: data.len(),
            });
        }
        if let Some(index) = data.iter().position(|weight| !weight.is_nonneg()) {
            return Err(Error::NegativeWeight {
                input: index / width,
                output: index % width,
            });
        }
        for input in 0..dom.card() {
            let start = input * width;
            let column = &data[start..start + width];
            if !P::is_normalized(column.iter().cloned()) {
                return Err(Error::NotNormalized { input });
            }
        }
        Ok(Self { dom, cod, data })
    }

    /// The kernel `FinObj::unit() → cod` with the single column `weights`,
    /// under the tests and errors of `Kernel::new`.
    pub fn state(cod: FinObj, weights: Vec<P>) -> Result<Self> {
        Self::new(FinObj::unit(), cod, weights)
    }

    /// The deterministic kernel sending each input `x` of `dom` to output
    /// `f(x)`, or `Error::NotAFunction` at the first input with
    /// `f(x) >= cod.card()`, or `Error::TooLarge` when `dom.card() * cod.card()`
    /// overflows `usize` or reserving a `Vec` capacity fails; no other
    /// allocation reports an error.
    pub fn from_fn(dom: FinObj, cod: FinObj, f: impl Fn(usize) -> usize) -> Result<Self> {
        let width = cod.card();
        let len = product(dom.card(), width)?;
        let mut data = reserve(dom.card(), width)?;
        data.resize(len, P::zero());
        for input in 0..dom.card() {
            let output = f(input);
            if output >= width {
                return Err(Error::NotAFunction { input, output });
            }
            data[input * width + output] = P::one();
        }
        Ok(Self { dom, cod, data })
    }

    /// The kernel `index → cod` whose column at input `k` is the column of
    /// `states[k]`, for `states` a list of `index.card()` kernels
    /// `FinObj::unit() → cod`. It runs no column test of `Kernel::new`: each
    /// column is copied as it is. Returns `Error::StateCount` when
    /// `states.len()` is not `index.card()`, then, at the first state in list
    /// order that fails one of them, `Error::NotAState` when its domain is not
    /// `FinObj::unit()`, else `Error::NotParallel` when its codomain is not
    /// `cod`, all three with no kernel built, then `Error::TooLarge` when
    /// `index.card() * cod.card()` overflows `usize` or reserving a `Vec`
    /// capacity fails; no other allocation reports an error. The
    /// `Error::NotParallel` holds in `fst` the domain and the codomain of that
    /// state, and in `snd` `FinObj::unit()` and `cod`.
    pub fn from_states(index: &FinObj, cod: &FinObj, states: &[Kernel<P>]) -> Result<Self> {
        if states.len() != index.card() {
            return Err(Error::StateCount {
                expected: index.card(),
                found: states.len(),
            });
        }
        let unit = FinObj::unit();
        for state in states {
            if state.dom != unit {
                return Err(Error::NotAState {
                    domain: state.dom.clone(),
                });
            }
            if state.cod != *cod {
                return Err(Error::NotParallel {
                    fst: Box::new((state.dom.clone(), state.cod.clone())),
                    snd: Box::new((unit, cod.clone())),
                });
            }
        }
        let mut data = reserve(index.card(), cod.card())?;
        for state in states {
            data.extend_from_slice(&state.data);
        }
        Ok(Self {
            dom: index.clone(),
            cod: cod.clone(),
            data,
        })
    }

    /// The distribution of input `x`, `None` when `x >= dom.card()`.
    pub fn column(&self, x: usize) -> Option<&[P]> {
        if x >= self.dom.card() {
            return None;
        }
        let width = self.cod.card();
        let start = x * width;
        self.data.get(start..start + width)
    }

    /// Whether `other` has the same domain, codomain and data length, and each
    /// entry agrees under `Prob::approx_eq`.
    pub fn approx_eq(&self, other: &Self) -> bool {
        self.dom == other.dom
            && self.cod == other.cod
            && self.data.len() == other.data.len()
            && self
                .data
                .iter()
                .zip(&other.data)
                .all(|(a, b)| a.approx_eq(b))
    }

    /// The kernel with exactly these fields. Under `debug_assertions` it
    /// panics when `data.len()` is not `dom.card() * cod.card()`; it runs no
    /// other test.
    pub(crate) fn from_parts(dom: FinObj, cod: FinObj, data: Vec<P>) -> Self {
        debug_assert_eq!(
            Some(data.len()),
            dom.card().checked_mul(cod.card()),
            "from_parts: data length vs dom.card() * cod.card() ({} * {})",
            dom.card(),
            cod.card()
        );
        Self { dom, cod, data }
    }

    /// A kernel equal to `self`, or `Error::TooLarge` when reserving the `Vec`
    /// capacity of its weights fails; no other allocation reports an error.
    pub(crate) fn try_clone(&self) -> Result<Self> {
        let mut data = reserve(self.dom.card(), self.cod.card())?;
        data.extend_from_slice(&self.data);
        Ok(Self {
            dom: self.dom.clone(),
            cod: self.cod.clone(),
            data,
        })
    }

    /// The domain.
    pub(crate) fn dom(&self) -> &FinObj {
        &self.dom
    }

    /// The codomain.
    pub(crate) fn cod(&self) -> &FinObj {
        &self.cod
    }

    /// The weight of output `y` on input `x`, for `x < dom.card()` and
    /// `y < cod.card()`.
    pub(crate) fn weight(&self, x: usize, y: usize) -> &P {
        &self.data[x * self.cod.card() + y]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prob::Exact;

    #[test]
    fn approx_eq_is_false_on_a_shorter_data() {
        let (dom, cod) = (FinObj::new(2), FinObj::new(2));
        let one = Exact::one;
        let zero = Exact::zero;
        let full = Kernel::from_parts(dom.clone(), cod.clone(), vec![one(), zero(), one(), zero()]);
        let short = Kernel {
            dom,
            cod,
            data: vec![one(), zero()],
        };
        let observed = (full.approx_eq(&short), short.approx_eq(&full));
        assert_eq!(
            observed,
            (false, false),
            "approx_eq between data of length 4 and its prefix of length 2 under equal \
             domain and codomain: expected (false, false), observed {observed:?}"
        );
    }

    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "from_parts: data length vs dom.card() * cod.card() (2 * 2)")]
    fn from_parts_panics_on_a_short_data() {
        let short = vec![Exact::one(), Exact::zero()];
        let _ = Kernel::from_parts(FinObj::new(2), FinObj::new(2), short);
    }
}
