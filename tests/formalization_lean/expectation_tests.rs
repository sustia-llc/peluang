//! Witnesses of the theorems of `Peluang.Instances.FinStoch.Expectation`:
//! `expectation::expectation` compared with literals, with itself along a
//! composite, with the weighted sum of its entries under the columns of a
//! kernel, and with the least and the greatest of those entries, each with a
//! control that compares unequal.

use peluang::error::Result;
use peluang::expectation::expectation;
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::markov::{Compose, Tensor};
use peluang::prob::Exact;
use peluang::rollout::{ModelRefs, table};

use crate::fixtures::{
    Model, TABLE_POLICIES, assert_values, assert_values_differ, cols3, delta, lit, prefs, r,
    roll_s, show, show_values, table_column, table_models,
};

/// The entry of `values`, for `values` of one entry; panics with `side` and
/// the values otherwise.
#[track_caller]
fn only(side: &str, values: &[Exact]) -> Exact {
    match values {
        [value] => value.clone(),
        _ => panic!(
            "{side}: expected one entry, observed {}",
            show_values(values)
        ),
    }
}

/// The sum over `k` of `weights[k] * values[offset + k * stride]`, on the
/// operators of `Exact`.
fn weighted(weights: &[Exact], values: &[Exact], offset: usize, stride: usize) -> Exact {
    weights
        .iter()
        .enumerate()
        .fold(r(0, 1), |acc, (k, weight)| {
            acc + weight * &values[offset + k * stride]
        })
}

/// The weights of the state `w`; panics when `w` has no column 0.
#[track_caller]
fn weights_of(w: &Kernel<Exact>) -> &[Exact] {
    match w.column(0) {
        Some(column) => column,
        None => panic!("expected a column 0, observed none in {}", show(w)),
    }
}

/// THEOREM_MAP: FinStoch.expectAt_comp
#[test]
fn witness_expect_at_comp() -> Result<()> {
    let f = roll_s()?;
    let g = lit(
        FinObj::new(2),
        FinObj::new(3),
        &[&[r(1, 2), r(1, 4), r(1, 4)], &[r(0, 1), r(1, 3), r(2, 3)]],
    )?;
    let c = [r(-3, 2), r(2, 1), r(1, 2)];
    let whole = expectation(&f.compose(&g)?, &c)?;
    assert_values("expectation(f ≫ g, c)", &whole, &[r(7, 16), r(23, 32)]);
    let inner = expectation(&g, &c)?;
    assert_values("expectation(g, c)", &inner, &[r(-1, 8), r(1, 1)]);
    assert_values(
        "expectation(f, expectation(g, c))",
        &expectation(&f, &inner)?,
        &whole,
    );

    let c_other = [r(-3, 2), r(2, 1), r(1, 1)];
    assert_values_differ(
        "control: expectation(f, expectation(g, c')), c' = c with outcome 2 at 1, against \
         expectation(f ≫ g, c)",
        &expectation(&f, &expectation(&g, &c_other)?)?,
        &whole,
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.expectAt_ofFun
#[test]
fn witness_expect_at_of_fun() -> Result<()> {
    let three = FinObj::new(3);
    let outputs = [2, 2, 0];
    let f = Kernel::<Exact>::from_fn(three.clone(), three, |x| outputs[x])?;
    let c = [r(-3, 2), r(7, 4), r(1, 3)];
    let observed = expectation(&f, &c)?;
    assert_values(
        "expectation(from_fn [2, 2, 0], c)",
        &observed,
        &[r(1, 3), r(1, 3), r(-3, 2)],
    );
    let through: Vec<Exact> = outputs.iter().map(|&y| c[y].clone()).collect();
    assert_values("c[f(x)] at each x", &through, &observed);

    assert_values_differ(
        "control: expectation(from_fn [2, 2, 0], c) against c[x] at each x",
        &observed,
        &c,
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.expect_point_comp_table
#[test]
fn witness_expect_point_comp_table() -> Result<()> {
    let models = table_models()?;
    let refs: Vec<ModelRefs<'_, Exact>> = models.iter().map(Model::refs).collect();
    let outcomes = FinObj::new(2);
    let c = prefs();
    let got = table(
        &FinObj::new(2),
        &FinObj::new(4),
        &outcomes,
        &refs,
        &TABLE_POLICIES,
    )?;
    let observed = expectation(&got, &c)?;
    assert_values(
        "expectation(table, c)",
        &observed,
        &[
            r(-5, 12),
            r(-7, 48),
            r(-47, 144),
            r(-1, 18),
            r(-17, 20),
            r(1, 8),
            r(-11, 16),
            r(-3, 80),
        ],
    );
    let under = |model: &Model, policy: &[usize]| -> Result<Exact> {
        let side = "expectation(last ≫ obs, c)";
        Ok(only(side, &expectation(&table_column(model, policy)?, &c)?))
    };
    for (k, model) in models.iter().enumerate() {
        for (p, policy) in TABLE_POLICIES.iter().enumerate() {
            let at = &observed[k * 4 + p];
            let expected = under(model, policy)?;
            assert!(
                *at == expected,
                "expectation(table, c) at ({k}, {p}): expected {expected}, the entry of \
                 expectation(last ≫ obs, c) of model {k} under policy {p}, observed {at}"
            );
            let other = under(&models[1 - k], policy)?;
            assert!(
                *at != other,
                "control: expectation(table, c) at ({k}, {p}): expected a value != {other}, the \
                 entry of model {} under policy {p}, observed {at}",
                1 - k
            );
        }
    }
    Ok(())
}

/// THEOREM_MAP: FinStoch.expect_comp
#[test]
fn witness_expect_comp() -> Result<()> {
    let (t, c) = (cols3()?, prefs());
    let w = Kernel::state(FinObj::new(3), vec![r(1, 2), r(1, 3), r(1, 6)])?;
    let columns = expectation(&t, &c)?;
    assert_values(
        "expectation(T, c)",
        &columns,
        &[r(1, 8), r(2, 3), r(15, 16)],
    );
    let mixed = only("expectation(w ≫ T, c)", &expectation(&w.compose(&t)?, &c)?);
    assert!(
        mixed == r(127, 288),
        "expectation(w ≫ T, c): expected 127/288, observed {mixed}"
    );
    let sum = weighted(weights_of(&w), &columns, 0, 1);
    assert!(
        mixed == sum,
        "expectation(w ≫ T, c): expected {sum}, the sum over k of w[k] times entry k of \
         expectation(T, c), observed {mixed}"
    );

    let third = r(1, 3);
    let uniform = weighted(&[third.clone(), third.clone(), third], &columns, 0, 1);
    assert!(
        mixed != uniform,
        "control: expectation(w ≫ T, c): expected a value != {uniform}, the sum with the \
         weights (1/3, 1/3, 1/3), observed {mixed}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.expect_tensor_point_comp
#[test]
fn witness_expect_tensor_point_comp() -> Result<()> {
    let (models, policies, outcomes) = (FinObj::new(2), FinObj::new(3), FinObj::new(2));
    let t = lit(
        models.tensor(&policies)?,
        outcomes,
        &[
            &[r(2, 3), r(1, 3)],
            &[r(7, 12), r(5, 12)],
            &[r(5, 9), r(4, 9)],
            &[r(4, 5), r(1, 5)],
            &[r(1, 2), r(1, 2)],
            &[r(3, 4), r(1, 4)],
        ],
    )?;
    let c = prefs();
    let w = Kernel::state(models, vec![r(1, 3), r(2, 3)])?;
    let columns = expectation(&t, &c)?;
    assert_values(
        "expectation(T, c)",
        &columns,
        &[
            r(-5, 12),
            r(-7, 48),
            r(-1, 18),
            r(-17, 20),
            r(1, 8),
            r(-11, 16),
        ],
    );
    let unitor = Kernel::<Exact>::left_unitor(&FinObj::unit())?;
    let literals = [r(-127, 180), r(5, 144), r(-103, 216)];
    for (p, literal) in literals.iter().enumerate() {
        let state = unitor.compose(&w.tensor(&delta(&policies, p)?)?)?;
        let side = format!("expectation(λ⁻¹ ≫ (w ⊗ₘ δ_{p}) ≫ T, c)");
        let mixed = only(&side, &expectation(&state.compose(&t)?, &c)?);
        assert!(
            mixed == *literal,
            "{side}: expected {literal}, observed {mixed}"
        );
        let sum = weighted(weights_of(&w), &columns, p, 3);
        assert!(
            mixed == sum,
            "{side}: expected {sum}, the sum over k of w[k] times entry (k, {p}) of \
             expectation(T, c), observed {mixed}"
        );
        let q = (p + 1) % 3;
        let other = weighted(weights_of(&w), &columns, q, 3);
        assert!(
            mixed != other,
            "control: {side}: expected a value != {other}, the sum with the entries (k, {q}), \
             observed {mixed}"
        );
    }
    Ok(())
}

/// A state on `[3]`, its name, and whether each of its weights is positive.
type Mixture = (&'static str, Kernel<Exact>, bool);

/// The five states of the bounds witnesses: the three point states and two
/// states with three positive weights.
fn mixtures() -> Result<Vec<Mixture>> {
    let three = FinObj::new(3);
    Ok(vec![
        ("δ_0", delta(&three, 0)?, false),
        ("δ_1", delta(&three, 1)?, false),
        ("δ_2", delta(&three, 2)?, false),
        (
            "(2/3, 1/6, 1/6)",
            Kernel::state(three.clone(), vec![r(2, 3), r(1, 6), r(1, 6)])?,
            true,
        ),
        (
            "(1/6, 1/6, 2/3)",
            Kernel::state(three, vec![r(1, 6), r(1, 6), r(2, 3)])?,
            true,
        ),
    ])
}

/// `expectation(cols3, prefs)` after asserting its literal, and the entry of
/// `expectation(w ≫ cols3, prefs)` for each `w` of `mixtures`, after
/// asserting the literal of each.
fn column_and_mixture_values() -> Result<(Vec<Exact>, Vec<Exact>)> {
    let (t, c) = (cols3()?, prefs());
    let columns = expectation(&t, &c)?;
    assert_values(
        "expectation(T, c)",
        &columns,
        &[r(1, 8), r(2, 3), r(15, 16)],
    );
    let mut values = Vec::new();
    for (name, w, _) in mixtures()? {
        let side = format!("expectation({name} ≫ T, c)");
        values.push(only(&side, &expectation(&w.compose(&t)?, &c)?));
    }
    assert_values(
        "expectation(w ≫ T, c) at δ_0, δ_1, δ_2, (2/3, 1/6, 1/6), (1/6, 1/6, 2/3)",
        &values,
        &[r(1, 8), r(2, 3), r(15, 16), r(101, 288), r(109, 144)],
    );
    Ok((columns, values))
}

/// THEOREM_MAP: FinStoch.isLeast_expect_comp
#[test]
fn witness_is_least_expect_comp() -> Result<()> {
    let (columns, values) = column_and_mixture_values()?;
    let least = columns.iter().min();
    assert!(
        least == Some(&r(1, 8)),
        "the least entry of expectation(T, c): expected 1/8, observed {least:?}"
    );
    let least = r(1, 8);
    assert!(
        columns[0] == least && values[0] == least,
        "the least entry: expected {least} at column 0 and at expectation(δ_0 ≫ T, c), \
         observed {} and {}",
        columns[0],
        values[0]
    );
    for ((name, _, interior), value) in mixtures()?.iter().zip(&values) {
        assert!(
            *value >= least,
            "expectation({name} ≫ T, c): expected a value at or above {least}, observed {value}"
        );
        assert!(
            !*interior || *value > least,
            "expectation({name} ≫ T, c), each weight positive: expected a value above {least}, \
             observed {value}"
        );
    }

    let second = r(2, 3);
    let below: Vec<&Exact> = values.iter().filter(|value| **value < second).collect();
    assert!(
        below == [&r(1, 8), &r(101, 288)],
        "control: the second-least column entry {second} as a lower bound: expected the values \
         1/8 and 101/288 below it, observed {below:?}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.isGreatest_expect_comp
#[test]
fn witness_is_greatest_expect_comp() -> Result<()> {
    let (columns, values) = column_and_mixture_values()?;
    let greatest = columns.iter().max();
    assert!(
        greatest == Some(&r(15, 16)),
        "the greatest entry of expectation(T, c): expected 15/16, observed {greatest:?}"
    );
    let greatest = r(15, 16);
    assert!(
        columns[2] == greatest && values[2] == greatest,
        "the greatest entry: expected {greatest} at column 2 and at expectation(δ_2 ≫ T, c), \
         observed {} and {}",
        columns[2],
        values[2]
    );
    for ((name, _, interior), value) in mixtures()?.iter().zip(&values) {
        assert!(
            *value <= greatest,
            "expectation({name} ≫ T, c): expected a value at or below {greatest}, observed \
             {value}"
        );
        assert!(
            !*interior || *value < greatest,
            "expectation({name} ≫ T, c), each weight positive: expected a value below \
             {greatest}, observed {value}"
        );
    }

    let second = r(2, 3);
    let above: Vec<&Exact> = values.iter().filter(|value| **value > second).collect();
    assert!(
        above == [&r(15, 16), &r(109, 144)],
        "control: the second-greatest column entry {second} as an upper bound: expected the \
         values 15/16 and 109/144 above it, observed {above:?}"
    );
    Ok(())
}
