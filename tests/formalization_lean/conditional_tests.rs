//! Witnesses of the theorems of `Peluang.AlmostSure`,
//! `Peluang.Instances.FinStoch.AlmostSure` and
//! `Peluang.Instances.FinStoch.Conditional` at the running example, the
//! entries of `conditional` at a kernel on unlabeled objects with one row of
//! mass 0, and the rejections of `as_equal` and `conditional`.

use peluang::almost_sure::as_equal;
use peluang::conditional::conditional;
use peluang::error::{Error, Result};
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::markov::{Compose, Tensor};
use peluang::prob::Exact;

use crate::fixtures::{
    assert_as_equal, assert_kernel, c, conditional_composite, copy_whisker, e, f, hot_c, labels,
    lit, obj_s, obj_t, obj_w, psi_t, r, s, show,
};

/// `s` with the column at input `at` replaced by `column`, the other columns
/// read from `s()`, for every index `at`. Returns an error naming `at` and the
/// domain card when `at` is not below the domain card of `s`, and an error
/// naming the input and `s` when `s` has no column at an input below its
/// domain card.
fn s_with_column(at: usize, column: [Exact; 2]) -> anyhow::Result<Kernel<Exact>> {
    let s = s()?;
    let card = s.domain().card();
    anyhow::ensure!(
        at < card,
        "s_with_column: expected an index below the domain card {card} of s, observed {at}"
    );
    let mut data = Vec::new();
    for x in 0..card {
        let Some(own) = s.column(x) else {
            anyhow::bail!("column {x} of {} is missing", show(&s));
        };
        if x == at {
            data.extend_from_slice(&column);
        } else {
            data.extend_from_slice(own);
        }
    }
    Ok(Kernel::new(s.domain().clone(), s.codomain().clone(), data)?)
}

/// `s` with the column at rainy replaced by `rainy`.
fn s_with_rainy(rainy: [Exact; 2]) -> anyhow::Result<Kernel<Exact>> {
    s_with_column(2, rainy)
}

/// `s` with the column at sunny replaced by `sunny`.
fn s_with_sunny(sunny: [Exact; 2]) -> anyhow::Result<Kernel<Exact>> {
    s_with_column(0, sunny)
}

/// `s'`: `s` with the column at rainy `(1, 0)`.
fn s_prime() -> anyhow::Result<Kernel<Exact>> {
    s_with_rainy([r(1, 1), r(0, 1)])
}

/// `s''`: `s` with the column at sunny `(1, 0)`.
fn s_double_prime() -> anyhow::Result<Kernel<Exact>> {
    s_with_sunny([r(1, 1), r(0, 1)])
}

/// `psi_t ≫ Δ[T] ≫ (T ◁ c) : I → T ⊗ W`.
fn joint() -> Result<Kernel<Exact>> {
    let t = obj_t()?;
    psi_t()?
        .compose(&Kernel::copy(&t)?)?
        .compose(&Kernel::whisker_left(&t, &c()?)?)
}

/// `p ≫ Δ[X] ≫ (Δ[X] ▷ X) ≫ ((f ▷ X) ⊗ₘ g)` with `X` the domain of `f`.
fn copy_tensor(p: &Kernel<Exact>, f: &Kernel<Exact>, g: &Kernel<Exact>) -> Result<Kernel<Exact>> {
    let x = f.domain();
    p.compose(&Kernel::copy(x)?)?
        .compose(&Kernel::whisker_right(&Kernel::copy(x)?, x)?)?
        .compose(&Kernel::whisker_right(f, x)?.tensor(g)?)
}

/// Asserts the column of `k` at input `x` equals `expected`, naming `side`.
#[track_caller]
fn assert_column(side: &str, k: &Kernel<Exact>, x: usize, expected: &[Exact]) {
    let fmt = |column: &[Exact]| {
        let weights: Vec<String> = column.iter().map(ToString::to_string).collect();
        format!("({})", weights.join(", "))
    };
    let observed = k.column(x);
    assert!(
        observed == Some(expected),
        "{side}: expected column {x} = {}, observed {} in {}",
        fmt(expected),
        observed.map_or_else(|| "none".to_owned(), fmt),
        show(k)
    );
}

/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.almostSurelyEq_equivalence
#[test]
fn witness_almost_surely_eq_equivalence() -> anyhow::Result<()> {
    let (q, s, s1, s3) = (hot_c()?, s()?, s_prime()?, s_double_prime()?);
    let s2 = s_with_rainy([r(1, 2), r(1, 2)])?;
    assert_as_equal("refl: as_equal(q, s, s)", &q, &s, &s, true);
    let forward = as_equal(&q, &s1, &s)?;
    let backward = as_equal(&q, &s, &s1)?;
    assert!(
        forward && backward,
        "symm: expected as_equal(q, s', s) = as_equal(q, s, s') = true, observed {forward} and {backward}"
    );
    let forward = as_equal(&q, &s3, &s)?;
    let backward = as_equal(&q, &s, &s3)?;
    assert!(
        !forward && !backward,
        "symm: expected as_equal(q, s'', s) = as_equal(q, s, s'') = false, observed {forward} and {backward}"
    );
    assert_as_equal("trans: as_equal(q, s, s')", &q, &s, &s1, true);
    assert_as_equal("trans: as_equal(q, s', s2)", &q, &s1, &s2, true);
    assert_as_equal("trans: as_equal(q, s, s2)", &q, &s, &s2, true);
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.AlmostSurelyEq.comp
#[test]
fn witness_almost_surely_eq_comp() -> anyhow::Result<()> {
    let (q, s, s1, e) = (hot_c()?, s()?, s_prime()?, e()?);
    assert_as_equal("as_equal(q, s', s)", &q, &s1, &s, true);
    assert_as_equal(
        "as_equal(q, s' ≫ e, s ≫ e)",
        &q,
        &s1.compose(&e)?,
        &s.compose(&e)?,
        true,
    );
    assert_as_equal(
        "as_equal(q, s'' ≫ e, s ≫ e)",
        &q,
        &s_double_prime()?.compose(&e)?,
        &s.compose(&e)?,
        false,
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.CopyDiscardCategory.AlmostSurelyEq.copy_tensorHom
#[test]
fn witness_almost_surely_eq_copy_tensor_hom() -> anyhow::Result<()> {
    let (q, s, s1, s2) = (hot_c()?, s()?, s_prime()?, s_double_prime()?);
    let g1 = s_with_rainy([r(1, 2), r(1, 2)])?;
    assert_as_equal("hf: as_equal(q, s', s)", &q, &s1, &s, true);
    assert_as_equal("hg: as_equal(q, g', s)", &q, &g1, &s, true);
    let (w, sp) = (obj_w()?, obj_s()?);
    let (on, off, zero) = ([r(1, 18), r(1, 9)], [r(1, 9), r(2, 9)], r(0, 1));
    let expected = Kernel::state(
        sp.tensor(&w)?.tensor(&sp)?,
        [
            &on[..],
            &[r(1, 2), zero.clone()],
            &[zero.clone(), zero.clone()],
            &off[..],
            &[zero.clone(), zero.clone()],
            &[zero.clone(), zero],
        ]
        .concat(),
    )?;
    let with_s = copy_tensor(&q, &s, &s)?;
    assert_kernel("q ≫ Δ ≫ (Δ ▷ W) ≫ ((s ▷ W) ⊗ₘ s)", &with_s, &expected);
    assert_kernel(
        "q ≫ Δ ≫ (Δ ▷ W) ≫ ((s' ▷ W) ⊗ₘ g')",
        &copy_tensor(&q, &s1, &g1)?,
        &with_s,
    );
    let control = copy_tensor(&q, &s2, &g1)?;
    assert!(
        control != with_s,
        "control: expected q ≫ Δ ≫ (Δ ▷ W) ≫ ((s'' ▷ W) ⊗ₘ g') != {}, observed equal",
        show(&with_s)
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.almostSurelyEq_iff
#[test]
fn witness_almost_surely_eq_iff() -> anyhow::Result<()> {
    let (q, s, s1, s2) = (hot_c()?, s()?, s_prime()?, s_double_prime()?);
    let s_flip = s_with_sunny([r(2, 3), r(1, 3)])?;
    assert_column("q, sunny reached", &q, 0, &[r(1, 2), r(1, 2), r(0, 1)]);
    assert_column("s at sunny", &s, 0, &[r(1, 3), r(2, 3)]);
    assert_column("s_flip at sunny", &s_flip, 0, &[r(2, 3), r(1, 3)]);
    for (name, k) in [("s''", &s2), ("s_flip", &s_flip)] {
        for x in 1..s.domain().card() {
            let Some(own) = s.column(x) else {
                panic!("column {x} of {} is missing", show(&s));
            };
            assert_column(&format!("{name} at input {x}, as s"), k, x, own);
        }
    }
    for (name, label, f, expected) in [
        ("s'", "differs only at rainy, unreached", &s1, true),
        ("s''", "differs at sunny, reached", &s2, false),
        ("s", "identical", &s, true),
        ("s_flip", "equal support at sunny", &s_flip, false),
    ] {
        assert_as_equal(
            &format!("as_equal(q, {name}, s), {label}"),
            &q,
            f,
            &s,
            expected,
        );
        let (lhs, rhs) = (copy_whisker(&q, f)?, copy_whisker(&q, &s)?);
        let def = lhs == rhs;
        assert_eq!(
            def,
            expected,
            "Def. 13.1 for ({name}, s): expected q ≫ Δ[W] ≫ ({name} ▷ W) == q ≫ Δ[W] ≫ (s ▷ W) to be {expected}, observed {def}: {} vs {}",
            show(&lhs),
            show(&rhs)
        );
    }

    assert_as_equal("as_equal(c, s'', s)", &c()?, &s2, &s, false);
    assert_as_equal(
        "as_equal(c, s', s), rainy reached only from cold",
        &c()?,
        &s1,
        &s,
        false,
    );
    let p = lit(
        obj_t()?,
        obj_w()?,
        &[&[r(1, 2), r(1, 2), r(0, 1)], &[r(1, 4), r(3, 4), r(0, 1)]],
    )?;
    assert_as_equal("as_equal(p, s', s), p missing rainy", &p, &s1, &s, true);

    let (third, one, zero) = (r(1, 3), r(1, 1), r(0, 1));
    let rest: [&[Exact]; 2] = [
        &[zero.clone(), one.clone(), zero.clone()],
        &[zero.clone(), zero.clone(), one],
    ];
    let k1 = lit(
        obj_w()?,
        obj_w()?,
        &[
            &[third.clone(), third.clone(), third.clone()],
            rest[0],
            rest[1],
        ],
    )?;
    let k2 = lit(
        obj_w()?,
        obj_w()?,
        &[&[third, r(2, 3), zero], rest[0], rest[1]],
    )?;
    assert_as_equal(
        "as_equal(q, k1, k2), equal at output 0 of sunny",
        &q,
        &k1,
        &k2,
        false,
    );
    let (lhs, rhs) = (copy_whisker(&q, &k1)?, copy_whisker(&q, &k2)?);
    let def = lhs == rhs;
    assert!(
        !def,
        "Def. 13.1 for (k1, k2): expected q ≫ Δ[W] ≫ (k1 ▷ W) == q ≫ Δ[W] ≫ (k2 ▷ W) to be false, observed {def}: {} vs {}",
        show(&lhs),
        show(&rhs)
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.copy_comp_whiskerRight_mass
#[test]
fn witness_copy_comp_whisker_right_mass() -> Result<()> {
    let w = obj_w()?;
    let expected = Kernel::state(
        obj_s()?.tensor(&w)?,
        vec![r(1, 6), r(1, 2), r(0, 1), r(1, 3), r(0, 1), r(0, 1)],
    )?;
    let observed = hot_c()?
        .compose(&Kernel::copy(&w)?)?
        .compose(&Kernel::whisker_right(&s()?, &w)?)?;
    assert_kernel("q ≫ Δ[W] ≫ (s ▷ W)", &observed, &expected);
    Ok(())
}

/// THEOREM_MAP: FinStoch.marginalFst_mass
#[test]
fn witness_marginal_fst_mass() -> Result<()> {
    let observed = f()?.marginal_fst(&obj_w()?, &obj_s()?)?;
    assert_kernel("marginalFst f", &observed, &c()?);
    Ok(())
}

/// THEOREM_MAP: FinStoch.isConditional_cond
#[test]
fn witness_is_conditional_cond() -> Result<()> {
    let (t, w, sp) = (obj_t()?, obj_w()?, obj_s()?);

    let joint = joint()?;
    let joint_literal = Kernel::state(
        t.tensor(&w)?,
        vec![r(1, 10), r(1, 10), r(0, 1), r(0, 1), r(1, 5), r(3, 5)],
    )?;
    assert_kernel("psi_t ≫ Δ[T] ≫ (T ◁ c)", &joint, &joint_literal);
    let got = conditional(&joint, &t, &w);
    let Ok(cond_joint) = got else {
        panic!("(a) conditional(joint, T, W): expected Ok, observed {got:?}");
    };
    assert_column(
        "(a) cond(joint) at (cold, unit)",
        &cond_joint,
        1,
        &[r(0, 1), r(1, 4), r(3, 4)],
    );

    let f = f()?;
    let got = conditional(&f, &w, &sp);
    let Ok(cond) = got else {
        panic!("(b) conditional(f, W, S): expected Ok, observed {got:?}");
    };
    assert_kernel(
        "(b) Δ[T] ≫ (marginalFst f ▷ T) ≫ (Δ[W] ▷ T) ≫ α ≫ (W ◁ cond f)",
        &conditional_composite(&f, &w, &sp, &cond)?,
        &f,
    );

    let uniform = [r(1, 2), r(1, 2)];
    assert_column("(c) cond(f) at (sunny, cold)", &cond, 1, &uniform);
    assert_column("(c) cond(f) at (rainy, hot)", &cond, 4, &uniform);

    let g = lit(
        t.clone(),
        sp.tensor(&w)?,
        &[
            &[r(1, 2), r(1, 2), r(0, 1), r(0, 1), r(0, 1), r(0, 1)],
            &[r(0, 1), r(0, 1), r(1, 4), r(1, 2), r(1, 4), r(0, 1)],
        ],
    )?;
    let got = conditional(&g, &sp, &w);
    let Ok(cond_g) = got else {
        panic!("(d) conditional(g, S, W): expected Ok, observed {got:?}");
    };
    let third = r(1, 3);
    assert_column(
        "(d) cond(g : T → S ⊗ W) at (off, hot)",
        &cond_g,
        2,
        &[third.clone(), third.clone(), third],
    );
    Ok(())
}

/// `X = [3]`, `Y = [2]` and `m : [2] → X ⊗ Y` with the column
/// `(1/6, 1/3 | 1/16, 3/16 | 1/4, 0)` at input 0 and
/// `(0, 0 | 1/2, 1/6 | 1/12, 1/4)` at input 1.
fn zero_row() -> Result<(FinObj, FinObj, Kernel<Exact>)> {
    let (x, y) = (FinObj::new(3), FinObj::new(2));
    let m = lit(
        FinObj::new(2),
        x.tensor(&y)?,
        &[
            &[r(1, 6), r(1, 3), r(1, 16), r(3, 16), r(1, 4), r(0, 1)],
            &[r(0, 1), r(0, 1), r(1, 2), r(1, 6), r(1, 12), r(1, 4)],
        ],
    )?;
    Ok((x, y, m))
}

/// For `m` of `zero_row`, the weights of `m` at input `a` and outputs
/// `(i, 0)`, `(i, 1)`, and their sum.
fn row_of(m: &Kernel<Exact>, i: usize, a: usize) -> ([Exact; 2], Exact) {
    let column = m.column(a).expect("invariant: a < dom.card() has a column");
    let row = [column[i * 2].clone(), column[i * 2 + 1].clone()];
    let mass = &row[0] + &row[1];
    (row, mass)
}

/// THEOREM_MAP: FinStoch.cond_mass_of_sum_ne_zero
#[test]
fn witness_cond_mass_of_sum_ne_zero() -> Result<()> {
    let (x, y, m) = zero_row()?;
    let cond = conditional(&m, &x, &y)?;
    let literals = [
        (0, 0, [r(1, 3), r(2, 3)]),
        (1, 0, [r(1, 4), r(3, 4)]),
        (1, 1, [r(3, 4), r(1, 4)]),
        (2, 0, [r(1, 1), r(0, 1)]),
        (2, 1, [r(1, 4), r(3, 4)]),
    ];
    let nonzero: Vec<(usize, usize)> = (0..3)
        .flat_map(|i| (0..2).map(move |a| (i, a)))
        .filter(|&(i, a)| row_of(&m, i, a).1 != r(0, 1))
        .collect();
    let listed: Vec<(usize, usize)> = literals.iter().map(|&(i, a, _)| (i, a)).collect();
    assert_eq!(
        nonzero, listed,
        "the rows (x, a) of m with a mass other than 0: expected the right side, observed the left"
    );
    for (i, a, literal) in &literals {
        let (row, mass) = row_of(&m, *i, *a);
        let at = i * 2 + a;
        let side = format!("cond(m) at (x{i}, a{a})");
        assert_column(&side, &cond, at, literal);
        let quotient = [&row[0] / &mass, &row[1] / &mass];
        assert_column(&format!("{side}, m over the row sum"), &cond, at, &quotient);
        let observed = cond.column(at);
        assert!(
            observed != Some(&row[..]),
            "control: {side}: expected a column != ({}, {}), the weights of m with no \
             division, observed {observed:?}",
            row[0],
            row[1]
        );
    }
    Ok(())
}

/// THEOREM_MAP: FinStoch.cond_mass_of_sum_eq_zero
#[test]
fn witness_cond_mass_of_sum_eq_zero() -> Result<()> {
    let (x, y, m) = zero_row()?;
    let cond = conditional(&m, &x, &y)?;
    let uniform = [r(1, 2), r(1, 2)];
    for i in 0..3 {
        for a in 0..2 {
            let (_, mass) = row_of(&m, i, a);
            let (at, side) = (i * 2 + a, format!("cond(m) at (x{i}, a{a})"));
            if (i, a) == (0, 1) {
                assert!(
                    mass == r(0, 1),
                    "the row sum of m at (x0, a1): expected 0, observed {mass}"
                );
                assert_column(&side, &cond, at, &uniform);
            } else {
                let observed = cond.column(at);
                assert!(
                    mass != r(0, 1) && observed != Some(&uniform[..]),
                    "control: {side}: expected a row sum != 0 and a column != (1/2, 1/2), \
                     observed the row sum {mass} and the column {observed:?}"
                );
            }
        }
    }
    Ok(())
}

/// The running example `f`, and the instance of the Lean proof with `B` the
/// object labeled `["false", "true"]`: index 0 is Lean's `false` and index 1
/// is Lean's `true`, `f : I → B ⊗ B` has weight 1 at `(true, true)`,
/// `g1 = cond f` and `g2 : B ⊗ I → B` sends every input to `true`.
/// THEOREM_MAP: FinStoch.isConditional_not_unique
#[test]
fn witness_is_conditional_not_unique() -> Result<()> {
    let (w, sp) = (obj_w()?, obj_s()?);
    let f = f()?;
    let got = conditional(&f, &w, &sp);
    let Ok(g1) = got else {
        panic!("conditional(f, W, S): expected Ok, observed {got:?}");
    };
    let marginal = f.marginal_fst(&w, &sp)?;
    let observed = marginal.column(1).and_then(|column| column.first());
    assert!(
        observed == Some(&r(0, 1)),
        "marginalFst f at (cold, sunny): expected 0, observed {observed:?} in {}",
        show(&marginal)
    );
    let mut data = Vec::new();
    for x in 0..g1.domain().card() {
        match g1.column(x) {
            Some(_) if x == 1 => data.extend([r(1, 1), r(0, 1)]),
            Some(column) => data.extend_from_slice(column),
            None => panic!("column {x} of {} is missing", show(&g1)),
        }
    }
    let got = Kernel::new(g1.domain().clone(), sp.clone(), data);
    let Ok(g2) = got else {
        panic!(
            "g2 = g1 with (sunny, cold) at (1, 0) from {}: expected Ok, observed {got:?}",
            show(&g1)
        );
    };
    let got = conditional_composite(&f, &w, &sp, &g1);
    let Ok(composite) = got else {
        panic!("Def. 11.5 composite of g1 = cond f: expected Ok, observed {got:?}");
    };
    assert_kernel("Def. 11.5 composite of g1 = cond f", &composite, &f);
    let got = conditional_composite(&f, &w, &sp, &g2);
    let Ok(composite) = got else {
        panic!(
            "Def. 11.5 composite of g2 = g1 with (sunny, cold) at (1, 0): expected Ok, observed {got:?}"
        );
    };
    assert_kernel(
        "Def. 11.5 composite of g2 = g1 with (sunny, cold) at (1, 0)",
        &composite,
        &f,
    );
    assert!(g1 != g2, "expected g1 != g2, observed both {}", show(&g1));

    let b = labels(&["false", "true"])?;
    let bool_f = Kernel::state(b.tensor(&b)?, vec![r(0, 1), r(0, 1), r(0, 1), r(1, 1)])?;
    let got = conditional(&bool_f, &b, &b);
    let Ok(bool_g1) = got else {
        panic!("conditional(f, B, B), f at (true, true): expected Ok, observed {got:?}");
    };
    let got = Kernel::from_fn(b.tensor(&FinObj::unit())?, b.clone(), |_| 1);
    let Ok(bool_g2) = got else {
        panic!("g2 = constant true : B ⊗ I → B: expected Ok, observed {got:?}");
    };
    let got = conditional_composite(&bool_f, &b, &b, &bool_g1);
    let Ok(composite) = got else {
        panic!(
            "Def. 11.5 composite of g1 = cond f, f at (true, true): expected Ok, observed {got:?}"
        );
    };
    assert_kernel(
        "Def. 11.5 composite of g1 = cond f, f at (true, true)",
        &composite,
        &bool_f,
    );
    let got = conditional_composite(&bool_f, &b, &b, &bool_g2);
    let Ok(composite) = got else {
        panic!(
            "Def. 11.5 composite of g2 = constant true, f at (true, true): expected Ok, observed {got:?}"
        );
    };
    assert_kernel(
        "Def. 11.5 composite of g2 = constant true, f at (true, true)",
        &composite,
        &bool_f,
    );
    assert!(
        bool_g1 != bool_g2,
        "f at (true, true): expected cond f != constant true, observed both {}",
        show(&bool_g1)
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.instHasConditionals
#[test]
fn witness_has_conditionals() -> Result<()> {
    let (t, w, sp, empty) = (obj_t()?, obj_w()?, obj_s()?, FinObj::new(0));
    let empty_s = Kernel::<Exact>::new(empty.clone(), w.tensor(&sp)?, Vec::new())?;
    let empty_empty = Kernel::<Exact>::new(empty.clone(), w.tensor(&empty)?, Vec::new())?;
    for (name, k, x, y, a) in [
        ("f", f()?, &w, &sp, &t),
        ("joint", joint()?, &t, &w, &FinObj::unit()),
        ("0 → W ⊗ S", empty_s, &w, &sp, &empty),
        ("0 → W ⊗ 0", empty_empty, &w, &empty, &empty),
    ] {
        let got = conditional(&k, x, y);
        let dom = x.tensor(a)?;
        assert!(
            matches!(&got, Ok(g) if g.domain() == &dom && g.codomain() == y),
            "conditional({name}): expected Ok of a kernel {dom:?} → {y:?}, observed {got:?}"
        );
        if let Ok(g) = &got {
            assert_kernel(
                &format!("Def. 11.5 composite of conditional({name})"),
                &conditional_composite(&k, x, y, g)?,
                &k,
            );
        }
    }
    Ok(())
}

#[test]
fn as_equal_rejects_mismatched_shapes() -> Result<()> {
    let (q, s, e) = (hot_c()?, s()?, e()?);
    let got = as_equal(&q, &e, &e);
    assert!(
        matches!(&got, Err(Error::NotComposable { codomain, domain })
            if *codomain == obj_w()? && *domain == obj_s()?),
        "p into S-domain f: expected NotComposable {{ codomain: W, domain: S }}, observed {got:?}"
    );
    let got = as_equal(&q, &e, &s);
    assert!(
        matches!(&got, Err(Error::NotComposable { codomain, domain })
            if *codomain == obj_w()? && *domain == obj_s()?),
        "composability checked before the f/g shape: expected NotComposable, observed {got:?}"
    );
    let se = s.compose(&e)?;
    let s_shape = (obj_w()?, obj_s()?);
    for (name, g, g_shape) in [
        ("codomain differs", &se, (obj_w()?, obj_t()?)),
        ("domain differs", &e, (obj_s()?, obj_t()?)),
    ] {
        let got = as_equal(&q, &s, g);
        assert!(
            matches!(&got, Err(Error::NotParallel { fst, snd })
                if **fst == s_shape && **snd == g_shape),
            "{name}: expected NotParallel {{ fst: {s_shape:?}, snd: {g_shape:?} }}, observed {got:?}"
        );
    }
    Ok(())
}

#[test]
fn s_with_column_rejects_the_domain_card() -> anyhow::Result<()> {
    let card = s()?.domain().card();
    let prefix = "s_with_column: expected an index below the domain card";
    for at in [card, card + 1] {
        match s_with_column(at, [r(1, 1), r(0, 1)]) {
            Ok(k) => panic!(
                "s_with_column({at}) with domain card {card}: expected Err, observed Ok({})",
                show(&k)
            ),
            Err(err) => {
                let msg = err.to_string();
                let naming = format!("observed {at}");
                let card_naming = format!("domain card {card} of s");
                assert!(
                    msg.starts_with(prefix) && msg.contains(&card_naming) && msg.ends_with(&naming),
                    "s_with_column({at}): expected a message starting with {prefix:?}, containing {card_naming:?} and ending with {naming:?}, observed {msg:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn conditional_rejects_a_wrong_split() -> Result<()> {
    let (w, sp) = (obj_w()?, obj_s()?);
    let f = f()?;
    let cod = w.tensor(&sp)?;
    for (name, x, y) in [
        ("factors swapped", &sp, &w),
        ("mismatch only on y", &w, &w),
        ("x is the whole codomain", &cod, &FinObj::new(1)),
    ] {
        let got = conditional(&f, x, y);
        assert!(
            matches!(&got, Err(Error::NotATensor { codomain, fst, snd })
                if *codomain == cod && fst == x && snd == y),
            "{name}: expected NotATensor {{ codomain: {cod:?}, fst: {x:?}, snd: {y:?} }}, observed {got:?}"
        );
    }
    Ok(())
}
