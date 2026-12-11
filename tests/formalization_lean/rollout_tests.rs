//! Witnesses of the theorems of `Peluang.Rollout`: the entries of
//! `rollout::trajectory` compared with literals built through `Kernel::new`
//! and with composites through `Compose::compose` and `Tensor::tensor`, each
//! with a control that compares unequal.

use peluang::error::Result;
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::markov::{Compose, Tensor};
use peluang::prob::Exact;
use peluang::rollout::trajectory;

use crate::fixtures::{
    assert_differs, assert_kernel, entry, last, lit, r, roll_a, roll_b, roll_g, roll_s, show,
};

/// The kernel `[2] → [2]` with the two columns, through `Kernel::new`.
fn two_by_two(zero: [Exact; 2], one: [Exact; 2]) -> Result<Kernel<Exact>> {
    let two = FinObj::new(2);
    lit(two.clone(), two, &[&zero, &one])
}

/// `roll_s ≫ roll_a ≫ roll_b ≫ roll_g`, the literal.
fn s_a_b_g() -> Result<Kernel<Exact>> {
    two_by_two([r(5, 8), r(3, 8)], [r(31, 48), r(17, 48)])
}

/// `roll_s ≫ roll_a ≫ roll_b`, the literal.
fn s_a_b() -> Result<Kernel<Exact>> {
    two_by_two([r(1, 4), r(3, 4)], [r(7, 24), r(17, 24)])
}

/// THEOREM_MAP: CategoryTheory.rollout_append
#[test]
fn witness_rollout_append() -> Result<()> {
    let (s, a, b, g) = (roll_s()?, roll_a()?, roll_b()?, roll_g()?);
    let whole = last(&s, &[&a, &b, &g])?;
    assert_kernel("last(s, [a, b] ++ [g])", &whole, &s_a_b_g()?);
    let split = last(&last(&s, &[&a, &b])?, &[&g])?;
    assert_kernel("last(last(s, [a, b]), [g])", &split, &whole);

    let control = last(&s, &[&g, &a, &b])?;
    assert_kernel(
        "control: last(s, [g] ++ [a, b])",
        &control,
        &two_by_two([r(5, 24), r(19, 24)], [r(11, 48), r(37, 48)])?,
    );
    assert_differs(
        "control: last(s, [g] ++ [a, b]) against last(last(s, [a, b]), [g])",
        &control,
        &split,
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.rollout_concat
#[test]
fn witness_rollout_concat() -> Result<()> {
    let (s, a, b, g) = (roll_s()?, roll_a()?, roll_b()?, roll_g()?);
    let whole = last(&s, &[&a, &b, &g])?;
    assert_kernel("last(s, [a, b] ++ [g])", &whole, &s_a_b_g()?);
    let prefix = last(&s, &[&a, &b])?;
    assert_kernel("last(s, [a, b])", &prefix, &s_a_b()?);
    assert_kernel("last(s, [a, b]) ≫ g", &prefix.compose(&g)?, &whole);

    assert_differs(
        "control: last(s, [a, b]) ≫ a against last(s, [a, b] ++ [g])",
        &prefix.compose(&a)?,
        &whole,
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.comp_rollout
#[test]
fn witness_comp_rollout() -> Result<()> {
    let (two, three) = (FinObj::new(2), FinObj::new(3));
    let (a, b) = (roll_a()?, roll_b()?);
    let t = lit(
        two.clone(),
        three.clone(),
        &[&[r(1, 2), r(1, 2), r(0, 1)], &[r(0, 1), r(1, 3), r(2, 3)]],
    )?;
    let s = lit(
        three.clone(),
        two.clone(),
        &[
            &[r(1, 1), r(0, 1)],
            &[r(1, 2), r(1, 2)],
            &[r(1, 4), r(3, 4)],
        ],
    )?;
    let expected = two_by_two([r(5, 24), r(19, 24)], [r(5, 18), r(13, 18)])?;
    let before = last(&t.compose(&s)?, &[&a, &b])?;
    assert_kernel("last(t ≫ s, [a, b])", &before, &expected);
    let rolled = last(&s, &[&a, &b])?;
    assert_kernel("t ≫ last(s, [a, b])", &t.compose(&rolled)?, &before);

    let t_other = lit(
        two,
        three,
        &[&[r(1, 2), r(1, 2), r(0, 1)], &[r(1, 1), r(0, 1), r(0, 1)]],
    )?;
    let control = t_other.compose(&rolled)?;
    assert!(
        control.column(0) == before.column(0),
        "control: t' ≫ last(s, [a, b]) at input 0: expected the column of last(t ≫ s, [a, b]) \
         in {}, observed {}",
        show(&before),
        show(&control)
    );
    assert_differs(
        "control: t' ≫ last(s, [a, b]), t' = t with input 1 at (1, 0, 0), against \
         last(t ≫ s, [a, b])",
        &control,
        &before,
    );
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.getElem?_trajectory
#[test]
fn witness_get_elem_trajectory() -> Result<()> {
    let (s, a, b, g) = (roll_s()?, roll_a()?, roll_b()?, roll_g()?);
    let steps = [&a, &b, &g];
    let states = trajectory(&s, &steps)?;
    assert_eq!(
        states.len(),
        4,
        "trajectory(s, [a, b, g]): expected 4 entries, observed {}",
        states.len()
    );
    let literals = [
        roll_s()?,
        two_by_two([r(1, 4), r(3, 4)], [r(1, 8), r(7, 8)])?,
        s_a_b()?,
        s_a_b_g()?,
    ];
    for (i, literal) in literals.iter().enumerate() {
        let state = entry(&states, i);
        assert_kernel(&format!("trajectory(s, [a, b, g])[{i}]"), state, literal);
        assert_kernel(
            &format!("last(s, [a, b, g][..{i}])"),
            &last(&s, &steps[..i])?,
            state,
        );
    }

    for i in 0..3 {
        assert_differs(
            &format!(
                "control: trajectory(s, [a, b, g])[{i}] against last(s, [a, b, g][..{}])",
                i + 1
            ),
            entry(&states, i),
            &last(&s, &steps[..=i])?,
        );
    }
    Ok(())
}

/// THEOREM_MAP: CategoryTheory.rollout_tensorHom_map
#[test]
fn witness_rollout_tensor_hom_map() -> Result<()> {
    let (two, three) = (FinObj::new(2), FinObj::new(3));
    let fs = [roll_a()?, roll_b()?, roll_g()?];
    let gs = [
        Kernel::from_fn(three.clone(), three.clone(), |x| (x + 1) % 3)?,
        lit(
            three.clone(),
            three.clone(),
            &[
                &[r(1, 2), r(1, 2), r(0, 1)],
                &[r(0, 1), r(1, 1), r(0, 1)],
                &[r(0, 1), r(0, 1), r(1, 1)],
            ],
        )?,
        lit(
            three.clone(),
            three.clone(),
            &[
                &[r(1, 1), r(0, 1), r(0, 1)],
                &[r(1, 1), r(0, 1), r(0, 1)],
                &[r(0, 1), r(1, 2), r(1, 2)],
            ],
        )?,
    ];
    let s = Kernel::state(two.clone(), vec![r(1, 2), r(1, 2)])?;
    let s2 = Kernel::state(three.clone(), vec![r(1, 2), r(1, 4), r(1, 4)])?;

    let pairs = fs
        .iter()
        .zip(&gs)
        .map(|(f, g)| f.tensor(g))
        .collect::<Result<Vec<_>>>()?;
    let pair_steps: Vec<&Kernel<Exact>> = pairs.iter().collect();
    let joint = last(&s.tensor(&s2)?, &pair_steps)?;
    let expected = Kernel::state(
        two.tensor(&three)?,
        vec![r(15, 32), r(5, 64), r(5, 64), r(9, 32), r(3, 64), r(3, 64)],
    )?;
    assert_kernel("last(s ⊗ₘ s', [f_i ⊗ₘ g_i])", &joint, &expected);

    let fst = last(&s, &fs.iter().collect::<Vec<_>>())?;
    let snd = last(&s2, &gs.iter().collect::<Vec<_>>())?;
    assert_kernel(
        "last(s, fs)",
        &fst,
        &Kernel::state(two, vec![r(5, 8), r(3, 8)])?,
    );
    assert_kernel(
        "last(s', gs)",
        &snd,
        &Kernel::state(three, vec![r(3, 4), r(1, 8), r(1, 8)])?,
    );
    assert_kernel("last(s, fs) ⊗ₘ last(s', gs)", &fst.tensor(&snd)?, &joint);

    let control = snd.tensor(&fst)?;
    assert_differs(
        "control: last(s', gs) ⊗ₘ last(s, fs) against last(s ⊗ₘ s', [f_i ⊗ₘ g_i])",
        &control,
        &joint,
    );
    assert!(
        control.column(0) != joint.column(0),
        "control: the weights of last(s', gs) ⊗ₘ last(s, fs): expected weights other than \
         those of {}, observed {}",
        show(&joint),
        show(&control)
    );
    Ok(())
}
