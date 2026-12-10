//! `rollout::table` against the composite of structure maps
//! `(init ▷ Π) ≫ (step ▷ U) ≫ step ≫ am`, on `Exact` weights, at 2 models of
//! 3 states, 2 outcomes and 3 actions and the 9 policies of depth 2. The
//! policy object `Π` is `U ⊗ U`, and the policy `(u1, u2)` is at index
//! `u1 * 3 + u2`, the first action major. `init : M → M ⊗ S` copies the model
//! index and draws the start state of the model, `step : M ⊗ S ⊗ U → M ⊗ S`
//! copies the model index and applies the transition of the model at the
//! action, and `am : M ⊗ S → O` is the observation kernel of the model. The
//! columns of the table at model 0 under `(1, 0)` and at model 1 under
//! `(0, 1)` and `(1, 0)` are compared with literals.

#[path = "formalization_lean/fixtures.rs"]
mod fixtures;

use peluang::error::Result;
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::markov::Compose;
use peluang::prob::Exact;
use peluang::rollout::{ModelRefs, table};

use crate::fixtures::{Model, assert_kernel, lit, r, show};

/// The kernel `[3] → cod` with `columns` in input order.
fn on_states(cod: usize, columns: [&[Exact]; 3]) -> Result<Kernel<Exact>> {
    lit(FinObj::new(3), FinObj::new(cod), &columns)
}

/// The two models, each on 3 states and 2 outcomes with 3 actions.
fn models() -> Result<Vec<Model>> {
    let three = FinObj::new(3);
    Ok(vec![
        Model {
            start: Kernel::state(three.clone(), vec![r(1, 2), r(1, 3), r(1, 6)])?,
            transitions: vec![
                Kernel::identity(&three)?,
                on_states(
                    3,
                    [
                        &[r(1, 4), r(3, 4), r(0, 1)],
                        &[r(0, 1), r(1, 4), r(3, 4)],
                        &[r(3, 4), r(0, 1), r(1, 4)],
                    ],
                )?,
                on_states(
                    3,
                    [
                        &[r(2, 3), r(1, 6), r(1, 6)],
                        &[r(1, 2), r(1, 2), r(0, 1)],
                        &[r(1, 3), r(1, 3), r(1, 3)],
                    ],
                )?,
            ],
            observation: on_states(
                2,
                [
                    &[r(9, 10), r(1, 10)],
                    &[r(1, 2), r(1, 2)],
                    &[r(1, 5), r(4, 5)],
                ],
            )?,
        },
        Model {
            start: Kernel::state(three.clone(), vec![r(1, 4), r(1, 4), r(1, 2)])?,
            transitions: vec![
                on_states(
                    3,
                    [
                        &[r(4, 5), r(1, 5), r(0, 1)],
                        &[r(1, 10), r(4, 5), r(1, 10)],
                        &[r(0, 1), r(1, 5), r(4, 5)],
                    ],
                )?,
                Kernel::from_fn(three.clone(), three.clone(), |s| (s + 1) % 3)?,
                on_states(
                    3,
                    [
                        &[r(1, 2), r(1, 4), r(1, 4)],
                        &[r(1, 2), r(1, 4), r(1, 4)],
                        &[r(1, 2), r(1, 4), r(1, 4)],
                    ],
                )?,
            ],
            observation: on_states(
                2,
                [
                    &[r(3, 4), r(1, 4)],
                    &[r(1, 3), r(2, 3)],
                    &[r(1, 10), r(9, 10)],
                ],
            )?,
        },
    ])
}

/// The column of `k` at input `x`; panics when `k` has none.
#[track_caller]
fn column(k: &Kernel<Exact>, x: usize) -> &[Exact] {
    match k.column(x) {
        Some(column) => column,
        None => panic!("expected a column {x}, observed none in {}", show(k)),
    }
}

#[test]
fn table_equals_the_composite_of_structure_maps() -> Result<()> {
    let (m, s, u, o) = (
        FinObj::new(2),
        FinObj::new(3),
        FinObj::new(3),
        FinObj::new(2),
    );
    let pi = u.tensor(&u)?;
    let models = models()?;
    let refs: Vec<ModelRefs<'_, Exact>> = models.iter().map(Model::refs).collect();
    let pairs: Vec<[usize; 2]> = (0..3)
        .flat_map(|u1| (0..3).map(move |u2| [u1, u2]))
        .collect();
    let policies: Vec<&[usize]> = pairs.iter().map(|pair| &pair[..]).collect();
    let got = table(&m, &pi, &o, &refs, &policies)?;

    for (model, policy, literal) in [
        (0, 3, [r(41, 80), r(39, 80)]),
        (1, 1, [r(343, 800), r(457, 800)]),
        (1, 3, [r(1099, 2400), r(1301, 2400)]),
    ] {
        let observed = column(&got, model * 9 + policy);
        assert!(
            observed == literal,
            "table at model {model}, policy {:?}: expected ({}, {}), observed {observed:?}",
            pairs[policy],
            literal[0],
            literal[1]
        );
    }

    let (mut dm, mut am, mut bx) = (Vec::new(), Vec::new(), Vec::new());
    for model in &models {
        dm.extend_from_slice(column(&model.start, 0));
        for state in 0..3 {
            am.extend_from_slice(column(&model.observation, state));
            for transition in &model.transitions {
                bx.extend_from_slice(column(transition, state));
            }
        }
    }
    let ms = m.tensor(&s)?;
    let dm = Kernel::new(m.clone(), s.clone(), dm)?;
    let am = Kernel::new(ms.clone(), o, am)?;
    let bx = Kernel::new(ms.tensor(&u)?, s.clone(), bx)?;
    let copy_m = Kernel::copy(&m)?;
    let init = copy_m.compose(&Kernel::whisker_left(&m, &dm)?)?;
    let step =
        Kernel::whisker_right(&copy_m, &s.tensor(&u)?)?.compose(&Kernel::whisker_left(&m, &bx)?)?;
    let composite = Kernel::whisker_right(&init, &pi)?
        .compose(&Kernel::whisker_right(&step, &u)?)?
        .compose(&step)?
        .compose(&am)?;
    assert_kernel(
        "table against (init ▷ Π) ≫ (step ▷ U) ≫ step ≫ am",
        &got,
        &composite,
    );
    Ok(())
}
