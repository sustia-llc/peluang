//! Witnesses of the theorems of `Peluang.Instances.FinStoch.Table`:
//! `Kernel::from_states` and `rollout::table` compared with literals built
//! through `Kernel::new`, their columns read with a point state and compared
//! with the states and with the entries of `rollout::trajectory`, each with
//! a control that compares unequal.

use peluang::error::Result;
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::markov::Compose;
use peluang::prob::Exact;
use peluang::rollout::{ModelRefs, table, trajectory};

use crate::fixtures::{
    Model, TABLE_POLICIES, assert_differs, assert_kernel, cols3, delta, entry, lit, r,
    replace_column, table_column, table_lit, table_literal, table_models,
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
