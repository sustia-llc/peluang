//! One prediction and update step of the Bayes filter on finite kernels
//! (arXiv:2401.14669v3, eq. (4.7) and (4.8)).

use crate::error::{Error, Result};
use crate::finset::{FinObj, reserve};
use crate::kernel::Kernel;
use crate::markov::Compose;
use crate::prob::{Prob, sum};

/// For a state `prior : FinObj::unit() → Z`, `f : Z → X`, `g : X → Y` and
/// an `observation` below `Y.card()`, the state `FinObj::unit() → X` whose
/// weight at `x` is `g(observation|x) · q(x) / s`, where
/// `q(x) = Σ_z prior(z) · f(x|z)` (arXiv:2401.14669v3, eq. (4.7)) and
/// `s = Σ_x' g(observation|x') · q(x')` (eq. (4.8)), each sum through
/// `prob::sum`, and the uniform weight `1 / X.card()` at every `x` when
/// `s == P::zero()`. It computes `X.card() * Z.card()` products for `q` and
/// `X.card()` for the weights, and builds no joint of `prior ≫ f` with `Y`.
/// The result is built without the column tests of `Kernel::new`, so it is
/// not tested for normalization. Returns, in this order, each of the first
/// four with no kernel built: `Error::NotAState` when the domain of `prior`
/// is not `FinObj::unit()`; `Error::NotComposable` when the codomain of
/// `prior` differs from the domain of `f`; `Error::NotComposable` when the
/// codomain of `f` differs from the domain of `g`; `Error::NoSuchObservation`
/// when `observation` is not below `Y.card()`; then `Error::TooLarge` when
/// reserving a `Vec` capacity fails, for the `X.card()` weights or the
/// `Z.card()` terms of a sum, with no other allocation reporting an error;
/// then `Error::NoUniformWeight` when
/// `s == P::zero()` and `Prob::div_checked` returns `None` on `P::one()` over
/// `P::one()` added `X.card()` times. `prob::sum` states the effect of a
/// parallel run on `f64` weights. In the `f64` lane, underflow can turn a
/// positive weight into zero, so an observation with mass can count as
/// zero-mass.
pub fn step<P: Prob>(
    prior: &Kernel<P>,
    f: &Kernel<P>,
    g: &Kernel<P>,
    observation: usize,
) -> Result<Kernel<P>> {
    if *prior.domain() != FinObj::unit() {
        return Err(Error::NotAState {
            domain: prior.domain().clone(),
        });
    }
    prior.composable(f)?;
    f.composable(g)?;
    let observations = g.codomain().card();
    if observation >= observations {
        return Err(Error::NoSuchObservation {
            observation,
            observations,
        });
    }
    let (nz, nx) = (f.domain().card(), f.codomain().card());
    let mut weights = reserve(1, nx)?;
    let mut terms = reserve(nz, 1)?;
    for x in 0..nx {
        terms.clear();
        terms.extend((0..nz).map(|z| prior.weight(0, z).mul(f.weight(z, x))));
        weights.push(g.weight(x, observation).mul(&sum(&terms)));
    }
    let mass = sum(&weights);
    if mass == P::zero() {
        let weight = uniform_weight(nx)?;
        weights.fill(weight);
    } else {
        for weight in &mut weights {
            *weight = weight
                .div_checked(&mass)
                .expect("invariant: the divisor differs from P::zero()");
        }
    }
    Ok(Kernel::from_parts(
        FinObj::unit(),
        f.codomain().clone(),
        weights,
    ))
}

/// `P::one()` over `P::one()` added `card` times, or
/// `Error::NoUniformWeight` when `Prob::div_checked` returns `None` on that
/// quotient.
fn uniform_weight<P: Prob>(card: usize) -> Result<P> {
    let total = (0..card).fold(P::zero(), |acc, _| acc.add(&P::one()));
    P::one()
        .div_checked(&total)
        .ok_or(Error::NoUniformWeight { card })
}
