//! Witnesses of the theorems of `Peluang.Instances.FinStoch.Table`:
//! `Kernel::from_states` and `rollout::table` compared with literals built
//! through `Kernel::new`, their columns read with a point state and compared
//! with the states and with the entries of `rollout::trajectory`; and the
//! test helpers `family`, `of_family`, `rollout_param` and `table_param`,
//! the forms of `FinStoch.family`, `FinStoch.Hom.ofFamily`,
//! `FinStoch.rolloutParam` and `FinStoch.tableParam`, compared with each
//! other, with `trajectory` and with `table`. Each has a control that
//! compares unequal.

use peluang::error::Result;
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::markov::{Compose, Tensor};
use peluang::prob::Exact;
use peluang::rollout::{ModelRefs, table, trajectory};

use crate::fixtures::{
    Model, TABLE_POLICIES, assert_differs, assert_kernel, cols3, delta, entry, last, lit, r,
    replace_column, roll_a, roll_b, roll_g, table_column, table_lit, table_literal, table_models,
};

/// `rollout::table` on `models` and `policies`, with the objects
/// `[models.len()]`, `[policies.len()]` and `[2]`.
fn table_of(models: &[Model], policies: &[&[usize]]) -> Result<Kernel<Exact>> {
    let refs: Vec<ModelRefs<'_, Exact>> = models.iter().map(Model::refs).collect();
    table(
        &FinObj::new(models.len()),
        &FinObj::new(policies.len()),
        &FinObj::new(2),
        &refs,
        policies,
    )
}

/// `δ_(k, π) ≫ table` for a `table` on `[2] ⊗ [4]`.
fn column_at(table: &Kernel<Exact>, k: usize, policy: usize) -> Result<Kernel<Exact>> {
    let index = FinObj::new(2).tensor(&FinObj::new(4))?;
    delta(&index, k * 4 + policy)?.compose(table)
}

/// THEOREM_MAP: FinStoch.point_comp_ofStates
#[test]
fn witness_point_comp_of_states() -> Result<()> {
    let (index, outcomes) = (FinObj::new(3), FinObj::new(3));
    let columns = [
        [r(1, 2), r(1, 4), r(1, 4)],
        [r(0, 1), r(1, 3), r(2, 3)],
        [r(1, 5), r(1, 5), r(3, 5)],
    ];
    let states = columns
        .iter()
        .map(|column| Kernel::state(outcomes.clone(), column.to_vec()))
        .collect::<Result<Vec<_>>>()?;
    let joined = Kernel::from_states(&index, &outcomes, &states)?;
    let expected = lit(
        index.clone(),
        outcomes,
        &[&columns[0], &columns[1], &columns[2]],
    )?;
    assert_kernel("from_states(K, O, cols)", &joined, &expected);
    for k in 0..3 {
        let observed = delta(&index, k)?.compose(&joined)?;
        assert_kernel(
            &format!("δ_{k} ≫ from_states(K, O, cols)"),
            &observed,
            &states[k],
        );
        let other = (k + 1) % 3;
        assert_differs(
            &format!("control: δ_{k} ≫ from_states(K, O, cols) against cols[{other}]"),
            &observed,
            &states[other],
        );
    }
    Ok(())
}

/// THEOREM_MAP: FinStoch.ofStates_point_comp
#[test]
fn witness_of_states_point_comp() -> Result<()> {
    let (index, outcomes) = (FinObj::new(3), FinObj::new(2));
    let f = cols3()?;
    let states = (0..3)
        .map(|k| delta(&index, k)?.compose(&f))
        .collect::<Result<Vec<_>>>()?;
    let joined = Kernel::from_states(&index, &outcomes, &states)?;
    assert_kernel("from_states(K, O, [δ_k ≫ f])", &joined, &f);

    let other = replace_column(&f, 2, &[r(1, 1), r(0, 1)])?;
    assert_differs(
        "control: from_states(K, O, [δ_k ≫ f]) against f with input 2 at (1, 0)",
        &joined,
        &other,
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.point_comp_table
#[test]
fn witness_point_comp_table() -> Result<()> {
    let models = table_models()?;
    let got = table_of(&models, &TABLE_POLICIES)?;
    assert_kernel("table", &got, &table_literal()?);
    for (k, model) in models.iter().enumerate() {
        for (p, policy) in TABLE_POLICIES.iter().enumerate() {
            let observed = column_at(&got, k, p)?;
            assert_kernel(
                &format!("δ_({k}, {p}) ≫ table"),
                &observed,
                &table_column(model, policy)?,
            );
            assert_differs(
                &format!(
                    "control: δ_({k}, {p}) ≫ table against last ≫ obs of model {} under policy \
                     {p}",
                    1 - k
                ),
                &observed,
                &table_column(&models[1 - k], policy)?,
            );
            for (q, other) in TABLE_POLICIES.iter().enumerate() {
                if q != p {
                    assert_differs(
                        &format!(
                            "control: δ_({k}, {p}) ≫ table against last ≫ obs of model {k} \
                             under policy {q}"
                        ),
                        &observed,
                        &table_column(model, other)?,
                    );
                }
            }
        }
    }
    Ok(())
}

/// THEOREM_MAP: FinStoch.point_comp_table_take
#[test]
fn witness_point_comp_table_take() -> Result<()> {
    let models = table_models()?;
    let first = [r(2, 3), r(1, 3)];
    let second = [r(4, 5), r(1, 5)];
    let cut_to_0 = table_lit(
        2,
        4,
        &[
            first.clone(),
            first.clone(),
            first.clone(),
            first.clone(),
            second.clone(),
            second.clone(),
            second.clone(),
            second.clone(),
        ],
    )?;
    let cut_to_1 = table_lit(
        2,
        4,
        &[
            first,
            [r(7, 12), r(5, 12)],
            [r(7, 12), r(5, 12)],
            [r(11, 18), r(7, 18)],
            second,
            [r(1, 2), r(1, 2)],
            [r(1, 2), r(1, 2)],
            [r(9, 10), r(1, 10)],
        ],
    )?;
    let literals = [cut_to_0, cut_to_1, table_literal()?, table_literal()?];
    for (t, literal) in literals.iter().enumerate() {
        let cut: Vec<&[usize]> = TABLE_POLICIES
            .iter()
            .map(|policy| &policy[..t.min(policy.len())])
            .collect();
        let got = table_of(&models, &cut)?;
        assert_kernel(&format!("table of the policies cut to {t}"), &got, literal);
        for (k, model) in models.iter().enumerate() {
            for (p, policy) in TABLE_POLICIES.iter().enumerate() {
                let states = trajectory(&model.start, &model.steps(policy))?;
                let observed = column_at(&got, k, p)?;
                let at = t.min(policy.len());
                assert_kernel(
                    &format!(
                        "δ_({k}, {p}) ≫ table of the policies cut to {t}, against \
                         trajectory[{at}] ≫ obs"
                    ),
                    &observed,
                    &entry(&states, at).compose(&model.observation)?,
                );
                if policy.len() == 2 && t < 2 {
                    assert_differs(
                        &format!(
                            "control: δ_({k}, {p}) ≫ table of the policies cut to {t}, against \
                             trajectory[{}] ≫ obs",
                            t + 1
                        ),
                        &observed,
                        &entry(&states, t + 1).compose(&model.observation)?,
                    );
                }
            }
        }
    }
    Ok(())
}

/// `family K u`: `λ⁻¹[S] ≫ (δ_u ▷ S) ≫ k : S → S` for `k : actions ⊗ S → S`.
fn family(k: &Kernel<Exact>, actions: &FinObj, u: usize) -> Result<Kernel<Exact>> {
    let s = k.codomain();
    Kernel::left_unitor(s)?
        .compose(&Kernel::whisker_right(&delta(actions, u)?, s)?)?
        .compose(k)
}

/// `family K u` for each `u` of `actions`, in order.
fn families(k: &Kernel<Exact>, actions: &FinObj) -> Result<Vec<Kernel<Exact>>> {
    (0..actions.card()).map(|u| family(k, actions, u)).collect()
}

/// `Hom.ofFamily b`: the kernel `actions ⊗ S → S` whose column at `(u, s)`,
/// at index `u * S.card() + s`, is the column of `b[u]` at `s`, through
/// `Kernel::new`.
fn of_family(actions: &FinObj, s: &FinObj, b: &[Kernel<Exact>]) -> Result<Kernel<Exact>> {
    let mut data = Vec::new();
    for kernel in b {
        for x in 0..s.card() {
            data.extend_from_slice(
                kernel
                    .column(x)
                    .expect("invariant: x < S.card() has a column"),
            );
        }
    }
    Kernel::new(actions.tensor(s)?, s.clone(), data)
}

/// `rolloutParam s k us`: `s` followed, for each action `u` of `us` in order,
/// by the step `t ↦ λ⁻¹[I] ≫ (δ_u ⊗ t) ≫ k`.
fn rollout_param(
    s: &Kernel<Exact>,
    k: &Kernel<Exact>,
    actions: &FinObj,
    us: &[usize],
) -> Result<Kernel<Exact>> {
    let unit = FinObj::unit();
    us.iter().try_fold(s.clone(), |state, &u| {
        Kernel::left_unitor(&unit)?
            .compose(&delta(actions, u)?.tensor(&state)?)?
            .compose(k)
    })
}

/// One model over a parameter kernel: the start state, the kernel
/// `actions ⊗ S → S` and the observation kernel.
struct ParamModel {
    start: Kernel<Exact>,
    kernel: Kernel<Exact>,
    observation: Kernel<Exact>,
}

/// `tableParam`: the kernel `[models.len()] ⊗ [policies.len()] → [2]` whose
/// column at `(k, π)` is `rollout_param` from the start of `models[k]` over
/// its kernel and `policies[π]`, followed by its observation kernel, through
/// `Kernel::from_states`.
fn table_param(
    models: &[ParamModel],
    actions: &FinObj,
    policies: &[&[usize]],
) -> Result<Kernel<Exact>> {
    let mut columns = Vec::new();
    for model in models {
        for policy in policies {
            columns.push(
                rollout_param(&model.start, &model.kernel, actions, policy)?
                    .compose(&model.observation)?,
            );
        }
    }
    let index = FinObj::new(models.len()).tensor(&FinObj::new(policies.len()))?;
    Kernel::from_states(&index, &FinObj::new(2), &columns)
}

/// The models of `table_models` with the transitions `families(kernels[k])`.
fn family_models(kernels: &[Kernel<Exact>], actions: &FinObj) -> Result<Vec<Model>> {
    table_models()?
        .into_iter()
        .zip(kernels)
        .map(|(model, kernel)| {
            Ok(Model {
                transitions: families(kernel, actions)?,
                ..model
            })
        })
        .collect()
}

/// The models of `table_models` with the parameter kernels `kernels`.
fn param_models(kernels: &[Kernel<Exact>]) -> Result<Vec<ParamModel>> {
    Ok(table_models()?
        .into_iter()
        .zip(kernels)
        .map(|(model, kernel)| ParamModel {
            start: model.start,
            kernel: kernel.clone(),
            observation: model.observation,
        })
        .collect())
}

/// `K : [3] ⊗ [2] → [2]` with the columns `(1/2, 1/2)`, `(1/3, 2/3)`,
/// `(1/4, 3/4)`, `(1, 0)`, `(1/5, 4/5)`, `(2/5, 3/5)` at `(u, s)` in index
/// order.
fn param_kernel() -> Result<Kernel<Exact>> {
    lit(
        FinObj::new(3).tensor(&FinObj::new(2))?,
        FinObj::new(2),
        &[
            &[r(1, 2), r(1, 2)],
            &[r(1, 3), r(2, 3)],
            &[r(1, 4), r(3, 4)],
            &[r(1, 1), r(0, 1)],
            &[r(1, 5), r(4, 5)],
            &[r(2, 5), r(3, 5)],
        ],
    )
}

/// THEOREM_MAP: FinStoch.family_ofFamily
#[test]
fn witness_family_of_family() -> Result<()> {
    let (actions, s) = (FinObj::new(3), FinObj::new(2));
    let b = [roll_a()?, roll_b()?, roll_g()?];
    let k = of_family(&actions, &s, &b)?;
    for u in 0..3 {
        let observed = family(&k, &actions, u)?;
        assert_kernel(&format!("family(of_family(B), {u})"), &observed, &b[u]);
        let next = (u + 1) % 3;
        assert_differs(
            &format!("control: family(of_family(B), {u}) against B[{next}]"),
            &observed,
            &b[next],
        );
    }
    Ok(())
}

/// THEOREM_MAP: FinStoch.ofFamily_family
#[test]
fn witness_of_family_family() -> Result<()> {
    let (actions, s) = (FinObj::new(3), FinObj::new(2));
    let k = param_kernel()?;
    let observed = of_family(&actions, &s, &families(&k, &actions)?)?;
    assert_kernel("of_family(family(K))", &observed, &k);
    let other = replace_column(&k, 5, &[r(3, 5), r(2, 5)])?;
    assert_differs(
        "control: of_family(family(K)) against K with column (3/5, 2/5) at input (2, 1)",
        &observed,
        &other,
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.rolloutParam_eq_rollout
#[test]
fn witness_rollout_param_eq_rollout() -> Result<()> {
    let (actions, s) = (FinObj::new(3), FinObj::new(2));
    let (k, start) = (
        param_kernel()?,
        Kernel::state(s.clone(), vec![r(1, 3), r(2, 3)])?,
    );
    let steps = families(&k, &actions)?;
    let us = [2, 0, 1];
    let observed = rollout_param(&start, &k, &actions, &us)?;
    let along: Vec<&Kernel<Exact>> = us.iter().map(|&u| &steps[u]).collect();
    let rollout = last(&start, &along)?;
    assert_kernel(
        "rollout_param(s, K, [2, 0, 1]) against last(s, family(K) at [2, 0, 1])",
        &observed,
        &rollout,
    );
    assert_kernel(
        "rollout_param(s, K, [2, 0, 1])",
        &observed,
        &Kernel::state(s.clone(), vec![r(17, 24), r(7, 24)])?,
    );
    let reversed = rollout_param(&start, &k, &actions, &[1, 0, 2])?;
    assert_kernel(
        "rollout_param(s, K, [1, 0, 2])",
        &reversed,
        &Kernel::state(s, vec![r(37, 120), r(83, 120)])?,
    );
    assert_differs(
        "control: rollout_param(s, K, [1, 0, 2]) against last(s, family(K) at [2, 0, 1])",
        &reversed,
        &rollout,
    );
    Ok(())
}

/// The parameter kernels `[2] ⊗ [2] → [2]` of row 12: model 0 with the
/// columns of `roll_a` at action 0 and of `roll_b` at action 1, model 1 with
/// those of `roll_g` and `roll_a`; `last` in place of the column of model 1
/// at `(1, 1)`.
fn table_kernels(last: [Exact; 2]) -> Result<[Kernel<Exact>; 2]> {
    let index = FinObj::new(2).tensor(&FinObj::new(2))?;
    Ok([
        lit(
            index.clone(),
            FinObj::new(2),
            &[
                &[r(1, 2), r(1, 2)],
                &[r(0, 1), r(1, 1)],
                &[r(0, 1), r(1, 1)],
                &[r(1, 3), r(2, 3)],
            ],
        )?,
        lit(
            index,
            FinObj::new(2),
            &[
                &[r(1, 1), r(0, 1)],
                &[r(1, 2), r(1, 2)],
                &[r(1, 2), r(1, 2)],
                &last,
            ],
        )?,
    ])
}

/// THEOREM_MAP: FinStoch.tableParam_eq_table
#[test]
fn witness_table_param_eq_table() -> Result<()> {
    let actions = FinObj::new(2);
    let kernels = table_kernels([r(0, 1), r(1, 1)])?;
    let observed = table_param(&param_models(&kernels)?, &actions, &TABLE_POLICIES)?;
    let at_families = table_of(&family_models(&kernels, &actions)?, &TABLE_POLICIES)?;
    assert_kernel(
        "table_param(K) against table at family(K)",
        &observed,
        &at_families,
    );
    assert_kernel("table_param(K)", &observed, &table_literal()?);
    let changed = table_kernels([r(1, 1), r(0, 1)])?;
    let other = table_param(&param_models(&changed)?, &actions, &TABLE_POLICIES)?;
    assert_differs(
        "control: table_param(K with model 1 at (1, 1) to (1, 0)) against table at family(K)",
        &other,
        &at_families,
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.table_eq_tableParam
#[test]
fn witness_table_eq_table_param() -> Result<()> {
    let (actions, s) = (FinObj::new(2), FinObj::new(2));
    let models = table_models()?;
    let got = table_of(&models, &TABLE_POLICIES)?;
    assert_kernel("table", &got, &table_literal()?);
    let kernels = models
        .iter()
        .map(|model| of_family(&actions, &s, &model.transitions))
        .collect::<Result<Vec<_>>>()?;
    assert_kernel(
        "table against table_param at of_family of each model's transitions",
        &got,
        &table_param(&param_models(&kernels)?, &actions, &TABLE_POLICIES)?,
    );
    let exchanged = [kernels[1].clone(), kernels[0].clone()];
    assert_differs(
        "control: table against table_param with the transitions of the two models exchanged",
        &got,
        &table_param(&param_models(&exchanged)?, &actions, &TABLE_POLICIES)?,
    );
    Ok(())
}
