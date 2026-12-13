//! Witnesses of the independence theorems of `Peluang.Independence` and of
//! the countermodel of `Peluang.Instances.FinStoch.Independence`, at the
//! running example, at the states `p_ind` and `p_brk` on `T ⊗ P`, and at the
//! two-element object `B`. Witnesses of `Peluang.Monoidal.TensorList`,
//! `Peluang.Independence.Transitional` and the two countermodels of
//! Fritz–Klingler, Def. 20, in `Peluang.Instances.FinStoch.Independence`:
//! `Kernel::select`, `cond_indep_asym_form` and `is_cond_independent_asym` at
//! literals on unlabeled objects, at the states `ψ` and `ψ_bad` on
//! `W ⊗ (T ⊗ S)`, and at the identity of `B`, where the unit factors of
//! `copyUnits` and `unitsId` are absent from the flat codomain `B`. The engine
//! is strict: `Kernel::associator` stands for both `α` and `α⁻¹`, and
//! `Kernel::left_unitor`, `Kernel::right_unitor` stand for the unitors and
//! their inverses. Because the engine's associator is the identity on the
//! flattened object, these witnesses do not tell one associator from another.

use peluang::conditional::conditional;
use peluang::error::Result;
use peluang::finset::FinObj;
use peluang::independence::{cond_indep_asym_form, cond_indep_form, is_cond_independent_asym};
use peluang::kernel::Kernel;
use peluang::markov::{Compose, Tensor};
use peluang::prob::Exact;

use crate::fixtures::{
    assert_as_equal, assert_cond_independent_state, assert_differs, assert_independent,
    assert_kernel, c, coin, conditional_composite, f, h, j, lit, obj_b, obj_p, obj_s, obj_t, obj_w,
    p_brk, p_ind, psi_t, r, show,
};

/// THEOREM_MAP: CategoryTheory.MarkovCategory.displaysIndep_iff_exists
#[test]
fn witness_displays_indep_iff_exists() -> Result<()> {
    let (t, w, sp, pp) = (obj_t()?, obj_w()?, obj_s()?, obj_p()?);
    let (f, j, c, h) = (f()?, j()?, c()?, h()?);
    assert_independent("j", &j, &w, &sp, true);
    assert_kernel("marginalFst j", &j.marginal_fst(&w, &sp)?, &c);
    assert_kernel("marginalSnd j", &j.marginal_snd(&w, &sp)?, &h);
    let p_ind = p_ind()?;
    assert_independent("p_ind", &p_ind, &t, &pp, true);
    assert_kernel(
        "marginalFst p_ind",
        &p_ind.marginal_fst(&t, &pp)?,
        &Kernel::state(t.clone(), vec![r(4, 5), r(1, 5)])?,
    );
    assert_kernel(
        "marginalSnd p_ind",
        &p_ind.marginal_snd(&t, &pp)?,
        &Kernel::state(pp.clone(), vec![r(2, 5), r(3, 5)])?,
    );

    assert_independent("control: f", &f, &w, &sp, false);
    assert_kernel("control: marginalFst f", &f.marginal_fst(&w, &sp)?, &c);
    assert_kernel("control: marginalSnd f", &f.marginal_snd(&w, &sp)?, &h);
    let product = Kernel::copy(&t)?.compose(&c.tensor(&h)?)?;
    assert_kernel("control: Δ[T] ≫ (c ⊗ h)", &product, &j);
    assert_differs("control: Δ[T] ≫ (c ⊗ h) against f", &product, &f);
    assert_independent("control: p_brk", &p_brk()?, &t, &pp, false);
    Ok(())
}

/// The candidate conditional of `F : T → W ⊗ S` on `W` is
/// `(del_W ▷ T) ≫ λ_T ≫ marginalSnd F : W ⊗ T → S`. The engine's
/// `conditional(j, W, S)` is `Δ[T] ≫ (marginalFst j ▷ T)`-almost surely equal
/// to the candidate of `j`.
/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.displaysIndep_iff_isConditional
#[test]
fn witness_displays_indep_iff_is_conditional() -> Result<()> {
    let (t, w, sp) = (obj_t()?, obj_w()?, obj_s()?);
    let (f, j) = (f()?, j()?);
    let candidate = |k: &Kernel<Exact>| -> Result<Kernel<Exact>> {
        Kernel::whisker_right(&Kernel::del(&w)?, &t)?
            .compose(&Kernel::left_unitor(&t)?)?
            .compose(&k.marginal_snd(&w, &sp)?)
    };
    assert_kernel(
        "Def. 11.5 composite of (del_W ▷ T) ≫ λ_T ≫ marginalSnd j for j",
        &conditional_composite(&j, &w, &sp, &candidate(&j)?)?,
        &j,
    );
    let relativiser =
        Kernel::copy(&t)?.compose(&Kernel::whisker_right(&j.marginal_fst(&w, &sp)?, &t)?)?;
    let conditional_j = conditional(&j, &w, &sp)?;
    assert_as_equal(
        "as_equal(Δ[T] ≫ (marginalFst j ▷ T), conditional(j, W, S), (del_W ▷ T) ≫ λ_T ≫ marginalSnd j)",
        &relativiser,
        &conditional_j,
        &candidate(&j)?,
        true,
    );
    assert_differs(
        "control: conditional(j, W, S) against (del_W ▷ T) ≫ λ_T ≫ marginalSnd j",
        &conditional_j,
        &candidate(&j)?,
    );

    let composite_f = conditional_composite(&f, &w, &sp, &candidate(&f)?)?;
    assert_kernel(
        "control: Def. 11.5 composite of (del_W ▷ T) ≫ λ_T ≫ marginalSnd f for f",
        &composite_f,
        &j,
    );
    assert_differs(
        "control: Def. 11.5 composite of (del_W ▷ T) ≫ λ_T ≫ marginalSnd f against f",
        &composite_f,
        &f,
    );
    Ok(())
}

/// `condIndepForm` at `A = T`, `W = I`, `g = del_T`, `h = ρ_T ≫ c`,
/// `k = λ_T ≫ h`.
/// THEOREM_MAP: CategoryTheory.MarkovCategory.displaysCondIndep_unit_iff
#[test]
fn witness_displays_cond_indep_unit_iff() -> Result<()> {
    let (t, w, sp) = (obj_t()?, obj_w()?, obj_s()?);
    let form = cond_indep_form(
        &Kernel::del(&t)?,
        &Kernel::right_unitor(&t)?.compose(&c()?)?,
        &Kernel::left_unitor(&t)?.compose(&h()?)?,
    )?;
    let lambda_inv = Kernel::whisker_left(&w, &Kernel::left_unitor(&sp)?)?;
    assert_kernel(
        "condIndepForm(del_T, ρ_T ≫ c, λ_T ≫ h) against j ≫ (W ◁ λ_S⁻¹)",
        &form,
        &j()?.compose(&lambda_inv)?,
    );

    assert_independent("control: f", &f()?, &w, &sp, false);
    Ok(())
}

/// `ψ : I → W ⊗ (T ⊗ S)` is `condIndepForm` at `A = I`, `g = psi_t`,
/// `h = λ_T ≫ c`, `k = ρ_T ≫ h`. `ψ_bad` is `psi_t ≫ Δ[T] ≫ (f ▷ T) ≫
/// (W ◁ swap(S, T))`.
/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.displaysCondIndep_iff_state
#[test]
fn witness_displays_cond_indep_iff_state() -> Result<()> {
    let (t, w, sp) = (obj_t()?, obj_w()?, obj_s()?);
    let (psi_t, c, h) = (psi_t()?, c()?, h()?);
    let wts = w.tensor(&t)?.tensor(&sp)?;
    let psi = Kernel::state(
        wts.clone(),
        vec![
            r(1, 15),
            r(1, 30),
            r(0, 1),
            r(0, 1),
            r(1, 15),
            r(1, 30),
            r(1, 20),
            r(3, 20),
            r(0, 1),
            r(0, 1),
            r(3, 20),
            r(9, 20),
        ],
    )?;
    let form = cond_indep_form(
        &psi_t,
        &Kernel::left_unitor(&t)?.compose(&c)?,
        &Kernel::right_unitor(&t)?.compose(&h)?,
    )?;
    assert_kernel("condIndepForm(psi_t, λ_T ≫ c, ρ_T ≫ h)", &form, &psi);
    let state_form = psi_t
        .compose(&Kernel::copy(&t)?)?
        .compose(&Kernel::whisker_left(&t, &Kernel::copy(&t)?)?)?
        .compose(&c.tensor(&Kernel::whisker_left(&t, &h)?)?)?;
    assert_kernel(
        "Def. 12.1 composite psi_t ≫ Δ[T] ≫ (T ◁ Δ[T]) ≫ (c ⊗ (T ◁ h))",
        &state_form,
        &psi,
    );

    let psi_bad = Kernel::state(
        wts,
        vec![
            r(1, 30),
            r(1, 15),
            r(0, 1),
            r(0, 1),
            r(1, 10),
            r(0, 1),
            r(1, 5),
            r(0, 1),
            r(0, 1),
            r(0, 1),
            r(0, 1),
            r(3, 5),
        ],
    )?;
    assert_kernel(
        "control: psi_t ≫ Δ[T] ≫ (f ▷ T) ≫ (W ◁ swap(S, T))",
        &psi_t
            .compose(&Kernel::copy(&t)?)?
            .compose(&Kernel::whisker_right(&f()?, &t)?)?
            .compose(&Kernel::whisker_left(&w, &Kernel::swap(&sp, &t)?)?)?,
        &psi_bad,
    );
    assert_differs("control: ψ_bad against ψ", &psi_bad, &psi);
    let wt = w.tensor(&t)?;
    let ts = t.tensor(&sp)?;
    let wt_marginal = Kernel::state(
        wt.clone(),
        vec![r(1, 10), r(0, 1), r(1, 10), r(1, 5), r(0, 1), r(3, 5)],
    )?;
    let ts_marginal = Kernel::state(ts.clone(), vec![r(2, 15), r(1, 15), r(1, 5), r(3, 5)])?;
    for (name, state) in [("ψ", &psi), ("ψ_bad", &psi_bad)] {
        assert_kernel(
            &format!("control: (W, T) marginal of {name}"),
            &state.marginal_fst(&wt, &sp)?,
            &wt_marginal,
        );
        assert_kernel(
            &format!("control: (T, S) marginal of {name}"),
            &state.marginal_snd(&w, &ts)?,
            &ts_marginal,
        );
    }
    Ok(())
}

/// `cond_indep_form` at `A = T`, `W = S`, `g = h`, `h' : T ⊗ S → W`,
/// `k' : S ⊗ T → S` equals the Def. 12.16 composite built from `copy`, the
/// whiskers, the associators, `tensor` and `compose`.
#[test]
fn cond_indep_form_is_the_def_12_16_composite() -> Result<()> {
    let (t, w, sp) = (obj_t()?, obj_w()?, obj_s()?);
    let g = h()?;
    let h2 = lit(
        t.tensor(&sp)?,
        w.clone(),
        &[
            &[r(1, 2), r(1, 2), r(0, 1)],
            &[r(1, 3), r(1, 3), r(1, 3)],
            &[r(0, 1), r(1, 4), r(3, 4)],
            &[r(1, 1), r(0, 1), r(0, 1)],
        ],
    )?;
    let k2 = lit(
        sp.tensor(&t)?,
        sp.clone(),
        &[
            &[r(1, 5), r(4, 5)],
            &[r(1, 2), r(1, 2)],
            &[r(1, 1), r(0, 1)],
            &[r(1, 3), r(2, 3)],
        ],
    )?;
    let (a, ws) = (&t, &sp);
    let ww = ws.tensor(ws)?;
    let wa = ws.tensor(a)?;
    let w_copy3 = Kernel::copy(ws)?.compose(&Kernel::whisker_left(ws, &Kernel::copy(ws)?)?)?;
    let composite = Kernel::copy(a)?
        .compose(&Kernel::whisker_left(a, &Kernel::copy(a)?)?)?
        .compose(&Kernel::whisker_left(a, &Kernel::whisker_right(&g, a)?)?)?
        .compose(&Kernel::whisker_left(
            a,
            &Kernel::whisker_right(&w_copy3, a)?,
        )?)?
        .compose(&Kernel::whisker_left(a, &Kernel::associator(ws, &ww, a)?)?)?
        .compose(&Kernel::whisker_left(
            a,
            &Kernel::whisker_left(ws, &Kernel::associator(ws, ws, a)?)?,
        )?)?
        .compose(&Kernel::associator(a, ws, &ws.tensor(&wa)?)?)?
        .compose(&h2.tensor(&Kernel::whisker_left(ws, &k2)?)?)?;
    assert_kernel(
        "cond_indep_form(h, h', k') against the Def. 12.16 composite",
        &cond_indep_form(&g, &h2, &k2)?,
        &composite,
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.not_displaysIndep_coin_copy
#[test]
fn witness_not_displays_indep_coin_copy() -> Result<()> {
    let (b, coin) = (obj_b()?, coin()?);
    let bb = b.tensor(&b)?;
    let coin_copy = coin.compose(&Kernel::copy(&b)?)?;
    assert_kernel(
        "coin ≫ Δ[B]",
        &coin_copy,
        &Kernel::state(bb.clone(), vec![r(1, 2), r(0, 1), r(0, 1), r(1, 2)])?,
    );
    assert_independent("coin ≫ Δ[B]", &coin_copy, &b, &b, false);
    assert_kernel(
        "marginalFst (coin ≫ Δ[B])",
        &coin_copy.marginal_fst(&b, &b)?,
        &coin,
    );
    assert_kernel(
        "marginalSnd (coin ≫ Δ[B])",
        &coin_copy.marginal_snd(&b, &b)?,
        &coin,
    );
    assert_kernel(
        "Δ[I] ≫ (coin ⊗ coin)",
        &Kernel::copy(&FinObj::unit())?.compose(&coin.tensor(&coin)?)?,
        &Kernel::state(bb, vec![r(1, 4), r(1, 4), r(1, 4), r(1, 4)])?,
    );
    Ok(())
}

/// Asserts `is_cond_independent_asym(f, xs, zs, ys) == Ok(expected)`, naming
/// `name`; panics with `name` and the error when the engine returns an error.
#[track_caller]
fn assert_asym(
    name: &str,
    f: &Kernel<Exact>,
    xs: &[usize],
    zs: &[usize],
    ys: &[usize],
    expected: bool,
) {
    let observed = match is_cond_independent_asym(f, xs, zs, ys) {
        Ok(observed) => observed,
        Err(e) => panic!(
            "is_cond_independent_asym({name}, {xs:?}, {zs:?}, {ys:?}) on {}: expected \
             Ok({expected}), observed Err({e:?})",
            show(f)
        ),
    };
    assert_eq!(
        observed,
        expected,
        "is_cond_independent_asym({name}, {xs:?}, {zs:?}, {ys:?}) on {}: expected {expected}, \
         observed {observed}",
        show(f)
    );
}

/// The Def. 12.16 composite read off `f : A → cod` at the positions `xs`,
/// `ws`, `ys` of `cod`, whose factors make the objects `x`, `w`, `y`:
/// `cond_indep_form(f_W, swap(A, W) ≫ conditional(f_{W,X}, W, X),
/// conditional(f_{W,Y}, W, Y))`, each `f_…` through `Kernel::select`.
fn def_12_16_of(
    f: &Kernel<Exact>,
    (x, xs): (&FinObj, &[usize]),
    (w, ws): (&FinObj, &[usize]),
    (y, ys): (&FinObj, &[usize]),
) -> Result<Kernel<Exact>> {
    let wx: Vec<usize> = ws.iter().chain(xs).copied().collect();
    let wy: Vec<usize> = ws.iter().chain(ys).copied().collect();
    let h_aw = Kernel::swap(f.domain(), w)?.compose(&conditional(&f.select(&wx)?, w, x)?)?;
    let k_wa = conditional(&f.select(&wy)?, w, y)?;
    cond_indep_form(&f.select(ws)?, &h_aw, &k_wa)
}

/// `b : A → Z ⊗ Y` with `A`, `Z`, `Y` the unlabeled objects of 2, 2 and 3
/// elements; the mass of `z0` at `a1` is 0.
fn b_zy() -> Result<Kernel<Exact>> {
    lit(
        FinObj::new(2),
        FinObj::new(2).tensor(&FinObj::new(3))?,
        &[
            &[r(1, 4), r(1, 8), r(1, 8), r(1, 2), r(0, 1), r(0, 1)],
            &[r(0, 1), r(0, 1), r(0, 1), r(1, 3), r(1, 3), r(1, 3)],
        ],
    )
}

/// `h : Z → X` with `X` the unlabeled object of 3 elements.
fn h_zx() -> Result<Kernel<Exact>> {
    lit(
        FinObj::new(2),
        FinObj::new(3),
        &[&[r(1, 2), r(1, 4), r(1, 4)], &[r(0, 1), r(1, 3), r(2, 3)]],
    )
}

/// `(del_A ▷ Z) ≫ λ_Z ≫ k : A ⊗ Z → X`.
fn discard_then(a: &FinObj, z: &FinObj, k: &Kernel<Exact>) -> Result<Kernel<Exact>> {
    Kernel::whisker_right(&Kernel::del(a)?, z)?
        .compose(&Kernel::left_unitor(z)?)?
        .compose(k)
}

/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.select_comp_select
#[test]
fn witness_select_comp_select() -> Result<()> {
    let two = FinObj::new(2);
    let cod = two.tensor(&two)?.tensor(&two)?.tensor(&two)?;
    let up: Vec<Exact> = (1..=16).map(|n| r(n, 136)).collect();
    let down: Vec<Exact> = (1..=16).rev().map(|n| r(n, 136)).collect();
    let f4 = lit(two.clone(), cod, &[&up, &down])?;
    let pair = two.tensor(&two)?;
    let at_1_3 = lit(
        two.clone(),
        pair.clone(),
        &[
            &[r(24, 136), r(28, 136), r(40, 136), r(44, 136)],
            &[r(44, 136), r(40, 136), r(28, 136), r(24, 136)],
        ],
    )?;
    assert_kernel("select(f, [1, 3])", &f4.select(&[1, 3])?, &at_1_3);
    assert_kernel("marginal(f, [1, 3])", &f4.marginal(&[1, 3])?, &at_1_3);
    assert_kernel(
        "select(f, [1, 1])",
        &f4.select(&[1, 1])?,
        &lit(
            two,
            pair,
            &[
                &[r(52, 136), r(0, 1), r(0, 1), r(84, 136)],
                &[r(84, 136), r(0, 1), r(0, 1), r(52, 136)],
            ],
        )?,
    );
    let once = f4.select(&[3, 1, 1])?;
    assert_kernel(
        "select(select(f, [3, 1, 1]), [2, 0]) against select(f, [1, 3])",
        &once.select(&[2, 0])?,
        &at_1_3,
    );

    assert_differs(
        "control: select(select(f, [3, 1, 1]), [0, 2]) against select(f, [1, 3])",
        &once.select(&[0, 2])?,
        &at_1_3,
    );
    Ok(())
}

/// `cond_indep_asym_form(b, h)` at `A`, `Z`, `Y`, `X` of 2, 2, 3, 3
/// elements equals `cond_indep_form(marginal_fst(b), (del_A ▷ Z) ≫ λ_Z ≫ h,
/// conditional(b, Z, Y))`. The control feeds `A` to `h`: the form with
/// `h_a : A ⊗ Z → X`, equal to `h` except at `(a1, z1)`.
/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.displaysCondIndepAsym_iff_exists
#[test]
fn witness_displays_cond_indep_asym_iff_exists() -> Result<()> {
    let (a, z, y, x) = (
        FinObj::new(2),
        FinObj::new(2),
        FinObj::new(3),
        FinObj::new(3),
    );
    let (b, hz) = (b_zy()?, h_zx()?);
    let form = cond_indep_asym_form(&b, &hz)?;
    let zero = r(0, 1);
    assert_kernel(
        "cond_indep_asym_form(b, h)",
        &form,
        &lit(
            a.clone(),
            x.tensor(&z.tensor(&y)?)?,
            &[
                &[
                    r(1, 8),
                    r(1, 16),
                    r(1, 16),
                    zero.clone(),
                    zero.clone(),
                    zero.clone(),
                    r(1, 16),
                    r(1, 32),
                    r(1, 32),
                    r(1, 6),
                    zero.clone(),
                    zero.clone(),
                    r(1, 16),
                    r(1, 32),
                    r(1, 32),
                    r(1, 3),
                    zero.clone(),
                    zero.clone(),
                ],
                &[
                    zero.clone(),
                    zero.clone(),
                    zero.clone(),
                    zero.clone(),
                    zero.clone(),
                    zero.clone(),
                    zero.clone(),
                    zero.clone(),
                    zero.clone(),
                    r(1, 9),
                    r(1, 9),
                    r(1, 9),
                    zero.clone(),
                    zero.clone(),
                    zero.clone(),
                    r(2, 9),
                    r(2, 9),
                    r(2, 9),
                ],
            ],
        )?,
    );
    let (m, k) = (b.marginal_fst(&z, &y)?, conditional(&b, &z, &y)?);
    assert_kernel(
        "cond_indep_form(marginal_fst(b), (del_A ▷ Z) ≫ λ_Z ≫ h, conditional(b, Z, Y)) against \
         cond_indep_asym_form(b, h)",
        &cond_indep_form(&m, &discard_then(&a, &z, &hz)?, &k)?,
        &form,
    );
    assert_asym("cond_indep_asym_form(b, h)", &form, &[0], &[1], &[2], true);

    let h_a = lit(
        a.tensor(&z)?,
        x,
        &[
            &[r(1, 2), r(1, 4), r(1, 4)],
            &[r(0, 1), r(1, 3), r(2, 3)],
            &[r(1, 2), r(1, 4), r(1, 4)],
            &[r(1, 1), r(0, 1), r(0, 1)],
        ],
    )?;
    let fed = cond_indep_form(&m, &h_a, &k)?;
    assert_differs(
        "control: cond_indep_form(marginal_fst(b), h_a, conditional(b, Z, Y)) against \
         cond_indep_asym_form(b, h)",
        &fed,
        &form,
    );
    assert_asym(
        "control: cond_indep_form(marginal_fst(b), h_a, conditional(b, Z, Y))",
        &fed,
        &[0],
        &[1],
        &[2],
        false,
    );
    Ok(())
}

/// The inputs of `witness_displays_cond_indep_asym_iff_exists`: the Def. 12.16
/// form from `marginal_fst(b)`, `(del_A ▷ Z) ≫ λ_Z ≫ h` and
/// `conditional(b, Z, Y)`, and the Def. 12.16 form read off the composite
/// through `Kernel::select` and `conditional`, each equal to the composite.
/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.DisplaysCondIndepAsym.displaysCondIndep
#[test]
fn witness_displays_cond_indep_asym_displays_cond_indep() -> Result<()> {
    let (a, z, y, x) = (
        FinObj::new(2),
        FinObj::new(2),
        FinObj::new(3),
        FinObj::new(3),
    );
    let (b, hz) = (b_zy()?, h_zx()?);
    let form = cond_indep_asym_form(&b, &hz)?;
    assert_kernel(
        "cond_indep_form(marginal_fst(b), (del_A ▷ Z) ≫ λ_Z ≫ h, conditional(b, Z, Y)) against \
         cond_indep_asym_form(b, h)",
        &cond_indep_form(
            &b.marginal_fst(&z, &y)?,
            &discard_then(&a, &z, &hz)?,
            &conditional(&b, &z, &y)?,
        )?,
        &form,
    );
    assert_kernel(
        "Def. 12.16 form read off cond_indep_asym_form(b, h) at [0], [1], [2]",
        &def_12_16_of(&form, (&x, &[0]), (&z, &[1]), (&y, &[2]))?,
        &form,
    );
    Ok(())
}

/// `ψ : I → W ⊗ (T ⊗ S)`, `condIndepForm(psi_t, λ_T ≫ c, ρ_T ≫ h)`.
fn psi_wts() -> Result<Kernel<Exact>> {
    Kernel::state(
        obj_w()?.tensor(&obj_t()?)?.tensor(&obj_s()?)?,
        vec![
            r(1, 15),
            r(1, 30),
            r(0, 1),
            r(0, 1),
            r(1, 15),
            r(1, 30),
            r(1, 20),
            r(3, 20),
            r(0, 1),
            r(0, 1),
            r(3, 20),
            r(9, 20),
        ],
    )
}

/// `ψ_bad : I → W ⊗ (T ⊗ S)`, `psi_t ≫ Δ[T] ≫ (f ▷ T) ≫ (W ◁ swap(S, T))`.
fn psi_bad_wts() -> Result<Kernel<Exact>> {
    Kernel::state(
        obj_w()?.tensor(&obj_t()?)?.tensor(&obj_s()?)?,
        vec![
            r(1, 30),
            r(1, 15),
            r(0, 1),
            r(0, 1),
            r(1, 10),
            r(0, 1),
            r(1, 5),
            r(0, 1),
            r(0, 1),
            r(0, 1),
            r(0, 1),
            r(3, 5),
        ],
    )
}

/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.DisplaysCondIndepState.displaysCondIndepAsym
#[test]
fn witness_displays_cond_indep_state_displays_cond_indep_asym() -> Result<()> {
    let psi = psi_wts()?;
    assert_cond_independent_state("ψ", &psi, &[0], &[1], &[2], true);
    assert_asym("ψ", &psi, &[0], &[1], &[2], true);

    let psi_bad = psi_bad_wts()?;
    assert_cond_independent_state("control: ψ_bad", &psi_bad, &[0], &[1], &[2], false);
    assert_asym("control: ψ_bad", &psi_bad, &[0], &[1], &[2], false);
    Ok(())
}

/// On `ψ` and `ψ_bad` reordered to `T ⊗ W ⊗ S` by `Kernel::select` at
/// `[1, 0, 2]`, `is_cond_independent_asym` and `is_cond_independent_state`
/// at `[1]`, `[0]`, `[2]` agree: `true` on `ψ`, `false` on `ψ_bad`.
/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.displaysCondIndepAsym_iff_state
#[test]
fn witness_displays_cond_indep_asym_iff_state() -> Result<()> {
    for (name, state, expected) in [
        ("ψ at T ⊗ W ⊗ S", psi_wts()?.select(&[1, 0, 2])?, true),
        (
            "control: ψ_bad at T ⊗ W ⊗ S",
            psi_bad_wts()?.select(&[1, 0, 2])?,
            false,
        ),
    ] {
        assert_cond_independent_state(name, &state, &[1], &[0], &[2], expected);
        assert_asym(name, &state, &[1], &[0], &[2], expected);
    }
    Ok(())
}

/// At the inputs of `witness_displays_cond_indep_asym_iff_exists` with
/// `p, q : [3] → [2]`, neither deterministic: the composite followed by
/// `p ⊗ (Z ◁ q)` equals the composite of `(b ≫ (Z ◁ q), h ≫ p)`. The control
/// exchanges `p` and `q` in place.
/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.DisplaysCondIndepAsym.comp_tensorHom
#[test]
fn witness_displays_cond_indep_asym_comp_tensor_hom() -> Result<()> {
    let (z, three, two) = (FinObj::new(2), FinObj::new(3), FinObj::new(2));
    let (b, hz) = (b_zy()?, h_zx()?);
    let p = lit(
        three.clone(),
        two.clone(),
        &[
            &[r(1, 2), r(1, 2)],
            &[r(1, 3), r(2, 3)],
            &[r(1, 1), r(0, 1)],
        ],
    )?;
    let q = lit(
        three,
        two,
        &[
            &[r(1, 4), r(3, 4)],
            &[r(1, 1), r(0, 1)],
            &[r(0, 1), r(1, 1)],
        ],
    )?;
    let form = cond_indep_asym_form(&b, &hz)?;
    let after = form.compose(&p.tensor(&Kernel::whisker_left(&z, &q)?)?)?;
    let expected = cond_indep_asym_form(
        &b.compose(&Kernel::whisker_left(&z, &q)?)?,
        &hz.compose(&p)?,
    )?;
    assert_kernel(
        "cond_indep_asym_form(b, h) ≫ (p ⊗ (Z ◁ q)) against cond_indep_asym_form(b ≫ (Z ◁ q), \
         h ≫ p)",
        &after,
        &expected,
    );
    assert_asym(
        "cond_indep_asym_form(b, h) ≫ (p ⊗ (Z ◁ q))",
        &after,
        &[0],
        &[1],
        &[2],
        true,
    );

    assert_differs(
        "control: cond_indep_asym_form(b, h) ≫ (q ⊗ (Z ◁ p)) against \
         cond_indep_asym_form(b ≫ (Z ◁ q), h ≫ p)",
        &form.compose(&q.tensor(&Kernel::whisker_left(&z, &p)?)?)?,
        &expected,
    );
    Ok(())
}

/// `b5 : A → Z ⊗ (Y1 ⊗ Y2)`, every object of 2 elements: at `a0`, `y2 = z`
/// and `y1` uniform and independent of `z`; at `a1`, `z = y1 = y2` uniform.
fn b5() -> Result<Kernel<Exact>> {
    let two = FinObj::new(2);
    let zero = r(0, 1);
    lit(
        two.clone(),
        two.tensor(&two)?.tensor(&two)?,
        &[
            &[
                r(1, 4),
                zero.clone(),
                r(1, 4),
                zero.clone(),
                zero.clone(),
                r(1, 4),
                zero.clone(),
                r(1, 4),
            ],
            &[
                r(1, 2),
                zero.clone(),
                zero.clone(),
                zero.clone(),
                zero.clone(),
                zero.clone(),
                zero,
                r(1, 2),
            ],
        ],
    )
}

/// `h5 : Z → X1 ⊗ X2`: `x2 = z`, `x1` with weights `(1/3, 2/3)` at `z0` and
/// `(1/2, 1/2)` at `z1`.
fn h5() -> Result<Kernel<Exact>> {
    let two = FinObj::new(2);
    lit(
        two.clone(),
        two.tensor(&two)?,
        &[
            &[r(1, 3), r(0, 1), r(2, 3), r(0, 1)],
            &[r(0, 1), r(1, 2), r(0, 1), r(1, 2)],
        ],
    )
}

/// `cond_indep_asym_form(b5, h5) : A → X1 ⊗ X2 ⊗ Z ⊗ Y1 ⊗ Y2`.
fn f5() -> Result<Kernel<Exact>> {
    cond_indep_asym_form(&b5()?, &h5()?)
}

/// `Δ[A] ≫ (h_a ⊗ b5)` with `h_a : A → X1 ⊗ X2` the point `(0, 0)` at `a0`
/// and `(1, 0)` at `a1`: `X1` depends on `a` at every `(z, y1)`.
fn f5_bad() -> Result<Kernel<Exact>> {
    let two = FinObj::new(2);
    let h_a = lit(
        two.clone(),
        two.tensor(&two)?,
        &[
            &[r(1, 1), r(0, 1), r(0, 1), r(0, 1)],
            &[r(0, 1), r(0, 1), r(1, 1), r(0, 1)],
        ],
    )?;
    Kernel::copy(&two)?.compose(&h_a.tensor(&b5()?)?)
}

/// `f5` displays at `[0, 1]`, `[2]`, `[3, 4]`, and its marginal on `X1`, `Z`,
/// `Y1` (positions `[0, 2, 3]`) displays at `[0]`, `[1]`, `[2]`. The control
/// is the marginal of `f5_bad`, which does not display.
/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.DisplaysCondIndepAsym.marginal
#[test]
fn witness_displays_cond_indep_asym_marginal() -> Result<()> {
    let f = f5()?;
    assert_asym("f5", &f, &[0, 1], &[2], &[3, 4], true);
    assert_asym(
        "select(f5, [0, 2, 3])",
        &f.select(&[0, 2, 3])?,
        &[0],
        &[1],
        &[2],
        true,
    );

    let bad = f5_bad()?;
    assert_asym("control: f5_bad", &bad, &[0, 1], &[2], &[3, 4], false);
    assert_asym(
        "control: select(f5_bad, [0, 2, 3])",
        &bad.select(&[0, 2, 3])?,
        &[0],
        &[1],
        &[2],
        false,
    );
    Ok(())
}

/// `f5` displays at `[0, 1]`, `[2]`, `[3, 4]`, and so at `[1]`, `[2]`,
/// `[4, 3]`, positions of `xs` and of `ys` read through them. The control
/// moves the wire `Y1` into `Z`: `[1]`, `[3]`, `[4]`.
/// The state `x_eq_y2` on `[2] ⊗ [2] ⊗ [2]`, with `x = y2` and `y1` uniform
/// and independent, does not display at `[0]`, `[]`, `[1, 2]` nor at
/// `[1, 0]`, `[]`, `[2]`: the second position of `ys`, and of `xs`, decides.
/// The state `x_eq_z2` on `[2] ⊗ [2] ⊗ [2] ⊗ [2]`, with `x = z2 = y` and `z1`
/// uniform and independent, displays at `[0]`, `[1, 2]`, `[3]` and not at
/// `[0]`, `[1]`, `[3]`: given only `z1`, `x` and `y` are equal and uniform.
/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.DisplaysCondIndepAt.reidx
#[test]
fn witness_displays_cond_indep_at_reidx() -> Result<()> {
    let f = f5()?;
    assert_asym("f5", &f, &[0, 1], &[2], &[3, 4], true);
    assert_asym("f5", &f, &[1], &[2], &[4, 3], true);

    assert_asym("control: f5", &f, &[1], &[3], &[4], false);

    let two = FinObj::new(2);
    let mut weights = vec![r(0, 1); 8];
    for index in [0, 2, 5, 7] {
        weights[index] = r(1, 4);
    }
    let x_eq_y2 = Kernel::state(two.tensor(&two)?.tensor(&two)?, weights)?;
    assert_asym("control: x_eq_y2", &x_eq_y2, &[0], &[], &[1, 2], false);
    assert_asym("control: x_eq_y2", &x_eq_y2, &[1, 0], &[], &[2], false);

    let mut weights = vec![r(0, 1); 16];
    for index in [0, 4, 11, 15] {
        weights[index] = r(1, 4);
    }
    let x_eq_z2 = Kernel::state(two.tensor(&two)?.tensor(&two)?.tensor(&two)?, weights)?;
    assert_asym("x_eq_z2", &x_eq_z2, &[0], &[1, 2], &[3], true);
    assert_asym("control: x_eq_z2", &x_eq_z2, &[0], &[1], &[3], false);
    Ok(())
}

/// `copyUnits : B → B ⊗ (I ⊗ I)` is the identity of `B` in the flat engine,
/// codomain factors `[B]`. It displays Def. 12.16, as
/// `cond_indep_form(del_B, ρ_B, λ_B ≫ del_B)` and as the form read off it,
/// and not Def. 20 at `[0]`, `[]`, `[]`. The control `f : [2] → [3]`, the
/// point 1 at input 0 and the point 2 at input 1, does not display at `[0]`,
/// `[]`, `[]`: its output determines its input.
/// THEOREM_MAP: FinStoch.exists_displaysCondIndep_not_displaysCondIndepAsym
#[test]
fn witness_exists_displays_cond_indep_not_displays_cond_indep_asym() -> Result<()> {
    let (b, unit) = (obj_b()?, FinObj::unit());
    let copy_units = Kernel::<Exact>::identity(&b)?;
    assert_kernel(
        "cond_indep_form(del_B, ρ_B, λ_B ≫ del_B) against copyUnits",
        &cond_indep_form(
            &Kernel::del(&b)?,
            &Kernel::right_unitor(&b)?,
            &Kernel::left_unitor(&b)?.compose(&Kernel::del(&b)?)?,
        )?,
        &copy_units,
    );
    assert_kernel(
        "Def. 12.16 form read off copyUnits at [0], [], []",
        &def_12_16_of(&copy_units, (&b, &[0]), (&unit, &[]), (&unit, &[]))?,
        &copy_units,
    );
    assert_asym("copyUnits", &copy_units, &[0], &[], &[], false);

    let zero = r(0, 1);
    let one_two = lit(
        FinObj::new(2),
        FinObj::new(3),
        &[
            &[zero.clone(), r(1, 1), zero.clone()],
            &[zero.clone(), zero, r(1, 1)],
        ],
    )?;
    assert_asym("control: one_two", &one_two, &[0], &[], &[], false);
    Ok(())
}

/// `unitsId : B → I ⊗ (I ⊗ B)` is the identity of `B` in the flat engine,
/// codomain factors `[B]`: the composite `cond_indep_asym_form(𝟙 B, 𝟙 I)`,
/// displaying Def. 20 at `[]`, `[]`, `[0]`; after the reorder to
/// `B ⊗ (I ⊗ I)`, which is `copyUnits`, not at `[0]`, `[]`, `[]`.
/// THEOREM_MAP: FinStoch.exists_displaysCondIndepAsym_not_symm
#[test]
fn witness_exists_displays_cond_indep_asym_not_symm() -> Result<()> {
    let b = obj_b()?;
    let units_id = Kernel::<Exact>::identity(&b)?;
    assert_kernel(
        "cond_indep_asym_form(𝟙 B, 𝟙 I) against unitsId",
        &cond_indep_asym_form(&units_id, &Kernel::identity(&FinObj::unit())?)?,
        &units_id,
    );
    assert_asym("unitsId", &units_id, &[], &[], &[0], true);
    assert_asym("unitsId reordered", &units_id, &[0], &[], &[], false);
    Ok(())
}
