//! Witnesses of the theorems of `Peluang.BayesFilter` and
//! `Peluang.Instances.FinStoch.BayesFilter`: the defining equation of a
//! conditional for the reordered conditional of one step, its almost-sure
//! uniqueness, the step at `t = 0` and its link to `is_bayesian_inverse`, the
//! step at a point of the history, and `filter::step` against eq. (4.8),
//! against `bayesian_inverse` and against `conditional`, each with a control
//! that compares unequal or returns `false`.

use peluang::bayes::{bayesian_inverse, is_bayesian_inverse};
use peluang::conditional::conditional;
use peluang::error::Result;
use peluang::filter::step;
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::markov::Compose;
use peluang::prob::Exact;

use crate::fixtures::{
    assert_as_equal, assert_differs, assert_kernel, cols3, conditional_composite, lit, point, r,
    replace_column, show,
};

/// Asserts that the Def. 11.5 composite of `k` on `joint : A → x ⊗ y`
/// equals `joint` exactly when `expected`, naming the call `name`; panics
/// with `name` and the error when the engine returns an error.
#[track_caller]
fn assert_conditional(
    name: &str,
    joint: &Kernel<Exact>,
    x: &FinObj,
    y: &FinObj,
    k: &Kernel<Exact>,
    expected: bool,
) {
    let composite = match conditional_composite(joint, x, y, k) {
        Ok(composite) => composite,
        Err(e) => panic!(
            "{name}: Def. 11.5 composite of {} on {}: expected Ok, observed Err({e:?})",
            show(k),
            show(joint)
        ),
    };
    let observed = composite == *joint;
    assert_eq!(
        observed,
        expected,
        "{name}: Def. 11.5 composite == joint: expected {expected}, observed {observed}; \
         composite {}, joint {}",
        show(&composite),
        show(joint)
    );
}

/// `f ≫ copy(X) ≫ whisker_right(g, X) : Z → Y ⊗ X` for `f : Z → X` and
/// `g : X → Y`.
fn copy_observe(f: &Kernel<Exact>, g: &Kernel<Exact>) -> Result<Kernel<Exact>> {
    let x = f.codomain();
    f.compose(&Kernel::copy(x)?)?
        .compose(&Kernel::whisker_right(g, x)?)
}

/// `g : [2] → [2]`: input 0 to `(3/4, 1/4)`, input 1 to `(1/5, 4/5)`.
fn g_xy() -> Result<Kernel<Exact>> {
    let two = FinObj::new(2);
    lit(
        two.clone(),
        two,
        &[&[r(3, 4), r(1, 4)], &[r(1, 5), r(4, 5)]],
    )
}

/// The inputs of rows 1, 2 and 5: `H = [2]`, `Z = [3]`, `X = Y = [2]`,
/// `psi : I → H ⊗ Z` with `(1/6, 1/3, 1/2)` at `h = 0` and no mass at
/// `h = 1`, `f = cols3`, `g = g_xy`, `k = conditional(psi, H, Z)`,
/// `m = k ≫ f ≫ copy(X) ≫ whisker_right(g, X)` and `u = conditional(m, Y, X)`.
struct Step {
    h: FinObj,
    z: FinObj,
    x: FinObj,
    y: FinObj,
    psi: Kernel<Exact>,
    f: Kernel<Exact>,
    g: Kernel<Exact>,
    k: Kernel<Exact>,
    m: Kernel<Exact>,
    u: Kernel<Exact>,
}

fn step_inputs() -> Result<Step> {
    let (h, z, x, y) = (
        FinObj::new(2),
        FinObj::new(3),
        FinObj::new(2),
        FinObj::new(2),
    );
    let psi = Kernel::state(
        h.tensor(&z)?,
        vec![r(1, 6), r(1, 3), r(1, 2), r(0, 1), r(0, 1), r(0, 1)],
    )?;
    let (f, g) = (cols3()?, g_xy()?);
    let k = conditional(&psi, &h, &z)?;
    let m = k.compose(&copy_observe(&f, &g)?)?;
    let u = conditional(&m, &y, &x)?;
    Ok(Step {
        h,
        z,
        x,
        y,
        psi,
        f,
        g,
        k,
        m,
        u,
    })
}

impl Step {
    /// `psi ≫ (H ◁ (f ≫ copy(X) ≫ (g ▷ X))) ≫ α⁻¹[H, Y, X] : I → (H ⊗ Y) ⊗ X`.
    fn next_joint(&self) -> Result<Kernel<Exact>> {
        self.psi
            .compose(&Kernel::whisker_left(
                &self.h,
                &copy_observe(&self.f, &self.g)?,
            )?)?
            .compose(&Kernel::associator(&self.h, &self.y, &self.x)?)
    }

    /// `(σ[H, Y] ▷ I) ≫ α[Y, H, I] ≫ u : (H ⊗ Y) ⊗ I → X`.
    fn reordered(&self) -> Result<Kernel<Exact>> {
        let unit = FinObj::unit();
        Kernel::whisker_right(&Kernel::swap(&self.h, &self.y)?, &unit)?
            .compose(&Kernel::associator(&self.y, &self.h, &unit)?)?
            .compose(&self.u)
    }
}

/// THEOREM_MAP: CategoryTheory.MarkovCategory.IsConditional.filterStep
#[test]
fn witness_is_conditional_filter_step() -> Result<()> {
    let st = step_inputs()?;
    assert_conditional("hk: k of psi on H", &st.psi, &st.h, &st.z, &st.k, true);
    assert_conditional("hu: u of m on Y", &st.m, &st.y, &st.x, &st.u, true);
    let (next, hy) = (st.next_joint()?, st.h.tensor(&st.y)?);
    assert_conditional(
        "u reordered, of psi' on H ⊗ Y",
        &next,
        &hy,
        &st.x,
        &st.reordered()?,
        true,
    );
    assert_conditional(
        "control: u not reordered, of psi' on H ⊗ Y",
        &next,
        &hy,
        &st.x,
        &st.u,
        false,
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.MarkovCategory.IsConditional.filterStep_as
#[test]
fn witness_is_conditional_filter_step_as() -> Result<()> {
    let st = step_inputs()?;
    let (next, hy, unit) = (st.next_joint()?, st.h.tensor(&st.y)?, FinObj::unit());
    let b = conditional(&next, &hy, &st.x)?;
    assert_conditional("hb: b of psi' on H ⊗ Y", &next, &hy, &st.x, &b, true);
    let marginal = Kernel::copy(&unit)?.compose(&Kernel::whisker_right(
        &next.marginal_fst(&hy, &st.x)?,
        &unit,
    )?)?;
    let reordered = st.reordered()?;
    assert_as_equal(
        "as_equal(Δ[I] ≫ (marginalFst psi' ▷ I), b, u reordered)",
        &marginal,
        &b,
        &reordered,
        true,
    );
    assert_differs(
        "b against u reordered, at the inputs (1, y) of mass 0",
        &b,
        &reordered,
    );
    let other = replace_column(&b, 0, &[r(1, 1), r(0, 1)])?;
    assert_as_equal(
        "control: as_equal(Δ[I] ≫ (marginalFst psi' ▷ I), b with (0, 0) at (1, 0), u reordered)",
        &marginal,
        &other,
        &reordered,
        false,
    );
    Ok(())
}

/// The inputs of rows 3 and 4: `X = [3]`, `Y = [2]`, `f0 : I → X` with
/// `(1/2, 1/3, 1/6)`, and `g : X → Y` with the columns `columns`.
fn zero_inputs(columns: [[Exact; 2]; 3]) -> Result<(FinObj, FinObj, Kernel<Exact>, Kernel<Exact>)> {
    let (x, y) = (FinObj::new(3), FinObj::new(2));
    let f0 = Kernel::state(x.clone(), vec![r(1, 2), r(1, 3), r(1, 6)])?;
    let g = lit(
        x.clone(),
        y.clone(),
        &[&columns[0], &columns[1], &columns[2]],
    )?;
    Ok((x, y, f0, g))
}

/// `g0`: `(1/4, 3/4)`, `(2/3, 1/3)`, `(1, 0)`.
fn g0_columns() -> [[Exact; 2]; 3] {
    [[r(1, 4), r(3, 4)], [r(2, 3), r(1, 3)], [r(1, 1), r(0, 1)]]
}

/// `λ⁻¹[I] ≫ (I ◁ (f0 ≫ copy(X) ≫ (g ▷ X))) ≫ α⁻¹[I, Y, X] : I → (I ⊗ Y) ⊗ X`.
fn zero_joint(f0: &Kernel<Exact>, g: &Kernel<Exact>) -> Result<Kernel<Exact>> {
    let (unit, x, y) = (FinObj::unit(), f0.codomain(), g.codomain());
    Kernel::left_unitor(&unit)?
        .compose(&Kernel::whisker_left(&unit, &copy_observe(f0, g)?)?)?
        .compose(&Kernel::associator(&unit, y, x)?)
}

/// THEOREM_MAP: CategoryTheory.MarkovCategory.IsConditional.filterStep_zero
#[test]
fn witness_is_conditional_filter_step_zero() -> Result<()> {
    let unit = FinObj::unit();
    let (x, y, f0, g0) = zero_inputs(g0_columns())?;
    let m0 = Kernel::left_unitor(&unit)?.compose(&copy_observe(&f0, &g0)?)?;
    let u0 = conditional(&m0, &y, &x)?;
    assert_conditional("hu: u of λ[I] ≫ f0 ≫ … on Y", &m0, &y, &x, &u0, true);
    let reordered = Kernel::whisker_right(&Kernel::swap(&unit, &y)?, &unit)?
        .compose(&Kernel::associator(&y, &unit, &unit)?)?
        .compose(&u0)?;
    let iy = unit.tensor(&y)?;
    assert_conditional(
        "u reordered, of the joint at t = 0 on I ⊗ Y",
        &zero_joint(&f0, &g0)?,
        &iy,
        &x,
        &reordered,
        true,
    );
    let (_, _, _, g1) = zero_inputs([[r(3, 4), r(1, 4)], [r(1, 3), r(2, 3)], [r(0, 1), r(1, 1)]])?;
    assert_conditional(
        "control: u of g0 reordered, of the joint at t = 0 of g1 on I ⊗ Y",
        &zero_joint(&f0, &g1)?,
        &iy,
        &x,
        &reordered,
        false,
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.isConditional_filterStep_zero_iff
#[test]
fn witness_is_conditional_filter_step_zero_iff() -> Result<()> {
    let unit = FinObj::unit();
    let (x, y, f0, g0) = zero_inputs(g0_columns())?;
    let (joint, iy) = (zero_joint(&f0, &g0)?, unit.tensor(&y)?);
    let b1 = conditional(&joint, &iy, &x)?;
    let b2 = replace_column(&b1, 0, &[r(1, 1), r(0, 1), r(0, 1)])?;
    for (name, b, expected) in [
        ("b = conditional", &b1, true),
        ("b = conditional with (1, 0, 0) at y = 0", &b2, false),
    ] {
        let composite = conditional_composite(&joint, &iy, &x, b)?;
        let cond = composite == joint;
        let inverse = Kernel::left_unitor(&y)?
            .compose(&Kernel::right_unitor(&iy)?)?
            .compose(b)?;
        let bayes = is_bayesian_inverse(&f0, &g0, &inverse)?;
        assert_eq!(
            (cond, bayes),
            (expected, expected),
            "{name}: the conditional test and is_bayesian_inverse(f0, g0, λ⁻¹ ≫ ρ⁻¹ ≫ b): \
             expected ({expected}, {expected}), observed on the left; b {}",
            show(b)
        );
    }
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.IsConditional.instFilterStep
#[test]
fn witness_is_conditional_inst_filter_step() -> Result<()> {
    let st = step_inputs()?;
    let joint = copy_observe(&st.f, &st.g)?;
    let half = Kernel::state(st.h.clone(), vec![r(1, 2), r(1, 2)])?;
    for (name, h, expected) in [
        ("h the point at 1", point(st.h.clone(), 1)?, true),
        ("control: h = (1/2, 1/2)", half, false),
    ] {
        let lifted = h.compose(&Kernel::right_unitor(&st.h)?)?;
        let instantiated = lifted.compose(&st.k)?.compose(&joint)?;
        let u = Kernel::whisker_left(&st.y, &lifted)?.compose(&st.u)?;
        assert_conditional(
            &format!("{name}: (Y ◁ h') ≫ u, of (h' ≫ k) ≫ f ≫ copy(X) ≫ (g ▷ X) on Y"),
            &instantiated,
            &st.y,
            &st.x,
            &u,
            expected,
        );
    }
    Ok(())
}

/// The inputs of rows 6 and 8: `q : I → [3]` with `(1/2, 1/4, 1/4)`,
/// `f = cols3` and `g = g_xy`.
fn mass_inputs() -> Result<(Kernel<Exact>, Kernel<Exact>, Kernel<Exact>)> {
    let q = Kernel::state(FinObj::new(3), vec![r(1, 2), r(1, 4), r(1, 4)])?;
    Ok((q, cols3()?, g_xy()?))
}

/// `filter::step(q, f, g, y)`; panics with the inputs and the error when the
/// engine returns an error.
#[track_caller]
fn stepped(q: &Kernel<Exact>, f: &Kernel<Exact>, g: &Kernel<Exact>, y: usize) -> Kernel<Exact> {
    match step(q, f, g, y) {
        Ok(state) => state,
        Err(e) => panic!(
            "step({}, {}, {}, {y}): expected Ok, observed Err({e:?})",
            show(q),
            show(f),
            show(g)
        ),
    }
}

/// The weights `g(y|x) · (q ≫ f)(x)` of eq. (4.8) before the division, and
/// their sum.
fn weights(
    q: &Kernel<Exact>,
    f: &Kernel<Exact>,
    g: &Kernel<Exact>,
    y: usize,
) -> Result<(Vec<Exact>, Exact)> {
    let qf = q.compose(f)?;
    let column = qf.column(0).expect("invariant: a state has a column 0");
    let weights: Vec<Exact> = (0..column.len())
        .map(|x| {
            let gx = g.column(x).expect("invariant: x < dom.card() has a column");
            &gx[y] * &column[x]
        })
        .collect();
    let total = weights.iter().fold(r(0, 1), |acc, w| acc + w);
    Ok((weights, total))
}

/// THEOREM_MAP: FinStoch.filterStep_mass_of_sum_ne_zero
#[test]
fn witness_filter_step_mass_of_sum_ne_zero() -> Result<()> {
    let (q, f, g) = mass_inputs()?;
    let got = stepped(&q, &f, &g, 0);
    let (undivided, total) = weights(&q, &f, &g, 0)?;
    assert!(
        total == r(401, 960),
        "Σ_x g(0|x) · (q ≫ f)(x): expected 401/960, observed {total}"
    );
    let x = f.codomain().clone();
    assert_kernel(
        "step(q, f, g, 0)",
        &got,
        &Kernel::state(x.clone(), vec![r(285, 401), r(116, 401)])?,
    );
    let quotient: Vec<Exact> = undivided.iter().map(|w| w / &total).collect();
    assert_kernel(
        "step(q, f, g, 0) against g(0|x) · (q ≫ f)(x) over its sum",
        &got,
        &Kernel::state(x.clone(), quotient)?,
    );
    let inverse =
        point(g.codomain().clone(), 0)?.compose(&bayesian_inverse(&q.compose(&f)?, &g)?)?;
    assert_kernel(
        "step(q, f, g, 0) against δ_0 ≫ bayesian_inverse(q ≫ f, g)",
        &got,
        &inverse,
    );
    let observed = got.column(0);
    assert!(
        observed != Some(&undivided[..]),
        "control: step(q, f, g, 0): expected a column != {undivided:?}, the weights with no \
         division, observed {observed:?}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.filterStep_mass_of_sum_eq_zero
#[test]
fn witness_filter_step_mass_of_sum_eq_zero() -> Result<()> {
    let (z, x) = (FinObj::new(2), FinObj::new(3));
    let q = Kernel::state(z.clone(), vec![r(1, 3), r(2, 3)])?;
    let f = lit(
        z,
        x.clone(),
        &[&[r(1, 2), r(1, 2), r(0, 1)], &[r(1, 4), r(3, 4), r(0, 1)]],
    )?;
    let g = lit(
        x.clone(),
        FinObj::new(3),
        &[
            &[r(1, 2), r(1, 2), r(0, 1)],
            &[r(1, 3), r(2, 3), r(0, 1)],
            &[r(0, 1), r(0, 1), r(1, 1)],
        ],
    )?;
    let (_, total) = weights(&q, &f, &g, 2)?;
    assert!(
        total == r(0, 1),
        "Σ_x g(2|x) · (q ≫ f)(x): expected 0, observed {total}"
    );
    let uniform = Kernel::state(x.clone(), vec![r(1, 3), r(1, 3), r(1, 3)])?;
    assert_kernel("step(q, f, g, 2)", &stepped(&q, &f, &g, 2), &uniform);
    let other = stepped(&q, &f, &g, 0);
    assert_kernel(
        "step(q, f, g, 0)",
        &other,
        &Kernel::state(x, vec![r(3, 7), r(4, 7), r(0, 1)])?,
    );
    assert_differs("control: step(q, f, g, 0) against 1/|X|", &other, &uniform);
    Ok(())
}

/// THEOREM_MAP: FinStoch.filterStep_eq_cond
#[test]
fn witness_filter_step_eq_cond() -> Result<()> {
    let (q, f, g) = mass_inputs()?;
    let (x, y) = (f.codomain().clone(), g.codomain().clone());
    let got = stepped(&q, &f, &g, 0);
    let joint = q.compose(&copy_observe(&f, &g)?)?;
    let rhs = point(y.clone(), 0)?
        .compose(&Kernel::right_unitor(&y)?)?
        .compose(&conditional(&joint, &y, &x)?)?;
    assert_kernel(
        "step(q, f, g, 0) against δ_0 ≫ ρ⁻¹ ≫ conditional(q ≫ f ≫ copy(X) ≫ (g ▷ X), Y, X)",
        &got,
        &rhs,
    );
    let on_x = q
        .compose(&f)?
        .compose(&Kernel::copy(&x)?)?
        .compose(&Kernel::whisker_left(&x, &g)?)?;
    let control = point(x.clone(), 0)?
        .compose(&Kernel::right_unitor(&x)?)?
        .compose(&conditional(&on_x, &x, &y)?)?;
    assert_differs(
        "control: step(q, f, g, 0) against δ_0 ≫ ρ⁻¹ ≫ conditional(q ≫ f ≫ copy(X) ≫ (X ◁ g), \
         X, Y)",
        &got,
        &control,
    );
    Ok(())
}
