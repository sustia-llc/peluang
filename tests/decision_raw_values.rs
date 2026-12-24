//! `decision::worst`, `decision::best`, `decision::hurwicz`,
//! `decision::regret`, `decision::max_regret`, `decision::maximisers` and
//! `decision::minimisers` on values built with `Exact::new_raw`, with a
//! negative denominator or not in lowest terms: each result against literals
//! on `1/-2` and `1/3`, `maximisers` on three forms of `1/2`,
//! `maximisers` and `minimisers` on each pair of the raw values `n/d`, `n`
//! from -3 to 3 and `d` from -3 to 3 without 0, against the same call on the
//! two reduced values, and `hurwicz` at the raw values `-1/-2`, `1/-2` and
//! `-3/-2` of `optimism`.

use peluang::decision::{
    ValueTable, best, hurwicz, max_regret, maximisers, minimisers, regret, worst,
};
use peluang::error::{Error, Result};
use peluang::prob::Exact;

/// `n/d` in lowest terms with a positive denominator.
fn r(n: i64, d: i64) -> Exact {
    Exact::new(n.into(), d.into())
}

/// `n/d` with the numerator `n` and the denominator `d` as given.
fn raw(n: i64, d: i64) -> Exact {
    Exact::new_raw(n.into(), d.into())
}

/// `values` in order, in parentheses, each as it is stored.
fn show(values: &[Exact]) -> String {
    let items: Vec<String> = values.iter().map(ToString::to_string).collect();
    format!("({})", items.join(", "))
}

/// Asserts that the values of `observed`, each reduced, are `== expected`,
/// naming `side`.
#[track_caller]
fn assert_values(side: &str, observed: &[Exact], expected: &[Exact]) {
    let reduced: Vec<Exact> = observed.iter().map(Exact::reduced).collect();
    assert!(
        reduced == expected,
        "{side}: expected {}, observed {}",
        show(expected),
        show(observed)
    );
}

/// Asserts `observed == expected`, naming `side`.
#[track_caller]
fn assert_indices(side: &str, observed: &[usize], expected: &[usize]) {
    assert!(
        observed == expected,
        "{side}: expected {expected:?}, observed {observed:?}"
    );
}

#[test]
fn worst_best_and_hurwicz_order_a_negative_denominator_by_value() -> Result<()> {
    let table = ValueTable::new(2, 1, vec![raw(1, -2), r(1, 3)])?;
    assert_values(
        "worst of the 2×1 table (1/-2, 1/3)",
        &worst(&table)?,
        &[r(-1, 2)],
    );
    assert_values(
        "best of the 2×1 table (1/-2, 1/3)",
        &best(&table)?,
        &[r(1, 3)],
    );
    assert_values(
        "hurwicz of the 2×1 table (1/-2, 1/3) at 0",
        &hurwicz(&table, &r(0, 1))?,
        &[r(-1, 2)],
    );
    assert_values(
        "hurwicz of the 2×1 table (1/-2, 1/3) at 1",
        &hurwicz(&table, &r(1, 1))?,
        &[r(1, 3)],
    );
    Ok(())
}

#[test]
fn regret_and_max_regret_order_a_negative_denominator_by_value() -> Result<()> {
    let table = ValueTable::new(1, 2, vec![raw(1, -2), r(1, 3)])?;
    assert_values(
        "regret of the 1×2 table (1/-2, 1/3)",
        regret(&table)?.values(),
        &[r(5, 6), r(0, 1)],
    );
    assert_values(
        "max_regret of the 1×2 table (1/-2, 1/3)",
        &max_regret(&table)?,
        &[r(5, 6), r(0, 1)],
    );
    Ok(())
}

#[test]
fn maximisers_and_minimisers_order_a_negative_denominator_by_value() -> Result<()> {
    let scores = [raw(1, -2), r(1, 3)];
    assert_indices("maximisers(1/-2, 1/3)", &maximisers(&scores)?, &[1]);
    assert_indices("minimisers(1/-2, 1/3)", &minimisers(&scores)?, &[0]);
    Ok(())
}

#[test]
fn maximisers_take_three_forms_of_one_value_as_equal() -> Result<()> {
    let scores = [r(1, 2), raw(2, 4), raw(-1, -2)];
    assert_indices(
        "maximisers(1/2, 2/4, -1/-2)",
        &maximisers(&scores)?,
        &[0, 1, 2],
    );
    Ok(())
}

#[test]
fn hurwicz_tests_the_range_of_a_raw_optimism_by_value() -> Result<()> {
    let table = ValueTable::new(2, 1, vec![raw(1, -2), r(1, 3)])?;
    let got = hurwicz(&table, &raw(-1, -2));
    assert!(
        matches!(&got, Ok(scores) if scores.iter().map(Exact::reduced).eq([r(-1, 12)])),
        "hurwicz of the 2×1 table (1/-2, 1/3) at the optimism -1/-2: expected Ok((-1/12)), \
         observed {got:?}"
    );
    for (optimism, value) in [(raw(1, -2), r(-1, 2)), (raw(-3, -2), r(3, 2))] {
        let got = hurwicz(&table, &optimism);
        assert!(
            matches!(&got, Err(Error::OptimismOutOfRange { optimism: held })
                if held.reduced() == value),
            "hurwicz at the optimism {optimism}: expected OptimismOutOfRange {{ optimism: \
             {value} }}, observed {got:?}"
        );
    }
    Ok(())
}

#[test]
fn maximisers_and_minimisers_of_each_raw_pair_are_those_of_the_reduced_pair() -> Result<()> {
    let grid: Vec<(i64, i64)> = (-3..=3)
        .flat_map(|n| (-3..=3).filter(|&d| d != 0).map(move |d| (n, d)))
        .collect();
    let mut pairs = 0;
    for &(n, d) in &grid {
        for &(m, e) in &grid {
            let (stored, reduced) = ([raw(n, d), raw(m, e)], [r(n, d), r(m, e)]);
            for (name, observed, expected) in [
                ("maximisers", maximisers(&stored)?, maximisers(&reduced)?),
                ("minimisers", minimisers(&stored)?, minimisers(&reduced)?),
            ] {
                assert!(
                    observed == expected,
                    "{name}{}: expected {expected:?}, the indices of {name}{}, observed \
                     {observed:?}",
                    show(&stored),
                    show(&reduced)
                );
            }
            pairs += 1;
        }
    }
    assert!(
        pairs == 1764,
        "the pairs of raw values compared: expected 1764, observed {pairs}"
    );
    Ok(())
}
