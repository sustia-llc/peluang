//! The composites of causality (Fritz 2020, Def. 11.31), positivity (Fritz
//! 2020, Def. 11.22) and relative positivity (Fritz 2020, Def. 13.16) on
//! kernels.

use crate::almost_sure::as_equal;
use crate::error::Result;
use crate::finset::reserve;
use crate::kernel::Kernel;
use crate::markov::Compose;
use crate::prob::Prob;

/// For `g : W → X` and `h : X → Y`, the kernel `g ≫ copy(X) ≫ (h ⊗ id_X)` of
/// type `W → Y ⊗ X`, with weight `g(x|w) · h(y|x)` of output `(y, x)`, at
/// index `y * X.card() + x`, on input `w`, computed into one reservation of
/// `W.card() * (Y.card() * X.card())` weights. Returns `Error::NotComposable`
/// when the codomain of `g` differs from the domain of `h`, with no kernel
/// built, then `Error::TooLarge` when a product overflows `usize` or
/// reserving a `Vec` capacity fails; no other allocation reports an error.
pub fn copy_then<P: Prob>(g: &Kernel<P>, h: &Kernel<P>) -> Result<Kernel<P>> {
    g.composable(h)?;
    let (x, y) = (g.codomain(), h.codomain());
    let cod = y.tensor(x)?;
    let (nw, nx, ny) = (g.domain().card(), x.card(), y.card());
    let mut data = reserve(nw, cod.card())?;
    for w in 0..nw {
        for out in 0..ny {
            data.extend((0..nx).map(|mid| g.weight(w, mid).mul(h.weight(mid, out))));
        }
    }
    Ok(Kernel::from_parts(g.domain().clone(), cod, data))
}

/// For `f : X → Y` and `g : Y → Z`, the kernels `f ≫ copy(Y) ≫ (g ⊗ id_Y)`
/// and `copy(X) ≫ ((f ≫ g) ⊗ f)` of type `X → Z ⊗ Y`. The second has weight
/// `(f ≫ g)(z|x) · f(y|x)` of output `(z, y)`, at index `z * Y.card() + y`, on
/// input `x`, computed after the one composite `f ≫ g` into one reservation
/// of `X.card() * (Z.card() * Y.card())` weights. Returns the errors of
/// `copy_then(f, g)`, then the `Error::TooLarge` of `f ≫ g`, then
/// `Error::TooLarge` when a product overflows `usize` or reserving a `Vec`
/// capacity fails; no other allocation reports an error.
fn sides<P: Prob>(f: &Kernel<P>, g: &Kernel<P>) -> Result<(Kernel<P>, Kernel<P>)> {
    let lhs = copy_then(f, g)?;
    let fg = f.compose(g)?;
    let (y, z) = (f.codomain(), g.codomain());
    let cod = z.tensor(y)?;
    let (nx, ny, nz) = (f.domain().card(), y.card(), z.card());
    let mut data = reserve(nx, cod.card())?;
    for x in 0..nx {
        for out in 0..nz {
            data.extend((0..ny).map(|mid| fg.weight(x, out).mul(f.weight(x, mid))));
        }
    }
    let rhs = Kernel::from_parts(f.domain().clone(), cod, data);
    Ok((lhs, rhs))
}

/// For `f : X → Y` and `g : Y → Z`, whether `f ≫ copy(Y) ≫ (g ⊗ id_Y)` equals
/// `copy(X) ≫ ((f ≫ g) ⊗ f)` under `Kernel::approx_eq`. Returns
/// `Error::NotComposable` when the codomain of `f` differs from the domain of
/// `g`, with no kernel built, then `true` with no kernel built when the domain
/// of `f` is empty, then the `Error::TooLarge` of building either side.
pub fn copy_comp_natural<P: Prob>(f: &Kernel<P>, g: &Kernel<P>) -> Result<bool> {
    f.composable(g)?;
    if f.domain().card() == 0 {
        return Ok(true);
    }
    let (lhs, rhs) = sides(f, g)?;
    Ok(lhs.approx_eq(&rhs))
}

/// For `p : A → X`, `f : X → Y` and `g : Y → Z`, whether
/// `f ≫ copy(Y) ≫ (g ⊗ id_Y)` and `copy(X) ≫ ((f ≫ g) ⊗ f)` are `p`-almost
/// surely equal under `almost_sure::as_equal`. Returns `Error::NotComposable`
/// when the codomain of `p` differs from the domain of `f`, then when the
/// codomain of `f` differs from the domain of `g`, each with no kernel built,
/// then `true` with no kernel built when the domain of `f` is empty, then the
/// `Error::TooLarge` of building either side. Both sides are built whether or
/// not `p` reaches each input.
pub fn copy_comp_natural_as<P: Prob>(p: &Kernel<P>, f: &Kernel<P>, g: &Kernel<P>) -> Result<bool> {
    p.composable(f)?;
    f.composable(g)?;
    if f.domain().card() == 0 {
        return Ok(true);
    }
    let (lhs, rhs) = sides(f, g)?;
    as_equal(p, &lhs, &rhs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::finset::FinObj;
    use crate::markov::Tensor;
    use crate::prob::Exact;

    fn r(n: i64, d: i64) -> Exact {
        Exact::new(n.into(), d.into())
    }

    fn labels(names: &[&str]) -> Result<FinObj> {
        FinObj::labeled(names.iter().map(|&name| name.to_owned()).collect())
    }

    /// The kernels `c : T → W`, `c2 : T → W` and `dd : W → S` of the witness
    /// of `copy_comp_natural_of_relativelyPositive`.
    fn c_c2_dd() -> Result<(Kernel<Exact>, Kernel<Exact>, Kernel<Exact>)> {
        let t = labels(&["hot", "cold"])?;
        let w = labels(&["sunny", "cloudy", "rainy"])?;
        let s = labels(&["on", "off"])?;
        let (zero, half) = (r(0, 1), r(1, 2));
        let c = Kernel::new(
            t.clone(),
            w.clone(),
            vec![
                half.clone(),
                half.clone(),
                zero.clone(),
                zero.clone(),
                r(1, 4),
                r(3, 4),
            ],
        )?;
        let c2 = Kernel::new(
            t,
            w.clone(),
            vec![
                half.clone(),
                half,
                zero.clone(),
                zero.clone(),
                zero,
                r(1, 1),
            ],
        )?;
        let dd = Kernel::from_fn(w, s, |x| usize::from(x == 2))?;
        Ok((c, c2, dd))
    }

    #[test]
    fn sides_right_side_equals_the_composite_it_replaces() -> Result<()> {
        let (c, c2, dd) = c_c2_dd()?;
        for (name, f) in [("c", &c), ("c2", &c2)] {
            let (_, rhs) = sides(f, &dd)?;
            let composite = Kernel::copy(f.domain())?.compose(&f.compose(&dd)?.tensor(f)?)?;
            assert!(
                rhs == composite,
                "right side of sides({name}, dd): expected copy(T) ≫ (({name} ≫ dd) ⊗ {name}) = \
                 {composite:?}, observed {rhs:?}"
            );
        }
        Ok(())
    }
}
