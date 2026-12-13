//! `information_flow::copy_then` and `bayes::bayesian_inverse` against the
//! composites of structure maps that they replace, on `Exact` weights in
//! every feature lane, at the inputs of the witnesses of `causal_eq` and of
//! `isBayesianInverse_bayesInv`: `copy_then(g, h)` equals
//! `g ≫ copy(X) ≫ whisker_right(h, X)`, and `bayesian_inverse(p, f)` equals
//! `conditional` of `p ≫ copy(X) ≫ whisker_right(f, X)` on `(Y, X)`, each
//! under `==`. On `f64` weights under `f64-prob`: `copy_then` of the uniform
//! state on `[2^22]`, from `[1]`, and `[2^22] → [1]` returns `Ok` with each of
//! its `2^22` weights `2^-22`, where `Kernel::copy([2^22])` returns
//! `Error::TooLarge`.

#[path = "formalization_lean/fixtures.rs"]
mod fixtures;

use peluang::bayes::bayesian_inverse;
use peluang::conditional::conditional;
use peluang::error::Result;
use peluang::information_flow::copy_then;
use peluang::kernel::Kernel;
use peluang::markov::Compose;

use crate::fixtures::{assert_kernel, c, hot, psi_t, s, s2};

#[test]
fn copy_then_equals_the_composite_it_replaces() -> Result<()> {
    let c = c()?;
    let w = c.codomain().clone();
    for (name, h) in [("s", s()?), ("s2", s2()?)] {
        let composite = c
            .compose(&Kernel::copy(&w)?)?
            .compose(&Kernel::whisker_right(&h, &w)?)?;
        assert_kernel(
            &format!("copy_then(c, {name}) against c ≫ copy(W) ≫ whisker_right({name}, W)"),
            &copy_then(&c, &h)?,
            &composite,
        );
    }
    Ok(())
}

#[test]
fn bayesian_inverse_equals_the_conditional_of_the_composite_it_replaces() -> Result<()> {
    let c = c()?;
    let (t, w) = (c.domain().clone(), c.codomain().clone());
    for (name, p) in [("psi_t", psi_t()?), ("hot", hot()?)] {
        let joint = p
            .compose(&Kernel::copy(&t)?)?
            .compose(&Kernel::whisker_right(&c, &t)?)?;
        assert_kernel(
            &format!(
                "bayesian_inverse({name}, c) against conditional({name} ≫ copy(T) ≫ \
                 whisker_right(c, T), W, T)"
            ),
            &bayesian_inverse(&p, &c)?,
            &conditional(&joint, &w, &t)?,
        );
    }
    Ok(())
}

#[cfg(feature = "f64-prob")]
#[test]
fn copy_then_returns_ok_where_the_composite_overflows() -> Result<()> {
    use peluang::error::Error;
    use peluang::finset::FinObj;

    let (one, wide) = (FinObj::new(1), FinObj::new(1 << 22));
    let weight = 1.0 / f64::from(1_u32 << 22);
    let g = Kernel::new(one.clone(), wide.clone(), vec![weight; 1 << 22])?;
    let h = Kernel::<f64>::from_fn(wide.clone(), one.clone(), |_| 0)?;
    let got = copy_then(&g, &h)?;
    let cod = one.tensor(&wide)?;
    assert!(
        *got.domain() == one && *got.codomain() == cod,
        "copy_then(g, h): expected [1] → [1] ⊗ [2^22], observed {:?} → {:?}",
        got.domain(),
        got.codomain()
    );
    let column = got.column(0).unwrap_or_default();
    let off = column.iter().position(|&x| x != weight);
    assert!(
        column.len() == 1 << 22 && off.is_none(),
        "copy_then(g, h): expected 2^22 weights, each {weight:e}, observed {} weights, the first \
         other at {off:?}",
        column.len()
    );
    let copy = Kernel::<f64>::copy(&wide);
    assert!(
        matches!(copy, Err(Error::TooLarge { .. })),
        "Kernel::copy([2^22]): expected TooLarge, observed {:?}",
        copy.as_ref().map(|k| k.domain().card())
    );
    Ok(())
}
