//! Witnesses of the theorems `expectAt_add`, `expectAt_smul`, `expectAt_mono`
//! and `expectAt_const` of `Peluang.Instances.FinStoch.Expectation` and of
//! the theorems of `Peluang.Instances.FinStoch.Credal`:
//! `expectation::expectation`, `CredalSet::lower`, `CredalSet::upper`, and
//! `CredalSet::table` under `decision::worst`, `decision::best` and
//! `decision::max_regret`, compared with literals, with each other and with
//! the expectation under 11 mixtures of the listed states. On a coin of two
//! outcomes, the inputs are the kernel and the credal set of the listed
//! states `(7/25, 18/25)` and `(7/10, 3/10)`, the two point states and their
//! credal set, the vectors of values `J1` to `J6`, sums and multiples of
//! them, `J6` with one entry multiplied, `(3, 4)`, `(47/20, 3)` and the
//! constants `47/20`, `-3` and `0`, and the table by outcome whose
//! alternatives are `J1` to `J6`. The inputs of `credalTable_expectAt` are
//! the kernel of `rollout::table` on the two models and the four policies of
//! `fixtures`, the values `prefs`, the kernel and the credal set of the
//! states `(1/3, 2/3)` and `(3/4, 1/4)` of the object of the models, and the
//! kernel of the two states exchanged. Each has a control that gives the
//! other answer.

use peluang::credal::CredalSet;
use peluang::decision::{ValueTable, best, max_regret, worst};
use peluang::error::Result;
use peluang::expectation::expectation;
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::markov::{Compose, Tensor};
use peluang::prob::Exact;
use peluang::rollout::{ModelRefs, table};

use crate::fixtures::{
    Model, TABLE_POLICIES, assert_values, assert_values_differ, delta, prefs, r, show_values,
    table_models,
};

/// The object of the two outcomes of the coin: heads at 0, tails at 1.
fn coin_obj() -> FinObj {
    FinObj::new(2)
}

/// The two listed states of the coin: `(7/25, 18/25)` and `(7/10, 3/10)`.
fn coin_states() -> Result<Vec<Kernel<Exact>>> {
    Ok(vec![
        Kernel::state(coin_obj(), vec![r(7, 25), r(18, 25)])?,
        Kernel::state(coin_obj(), vec![r(7, 10), r(3, 10)])?,
    ])
}

/// `E : [2] → coin`, the kernel of `coin_states`, through
/// `Kernel::from_states`.
fn coin_kernel() -> Result<Kernel<Exact>> {
    Kernel::from_states(&FinObj::new(2), &coin_obj(), &coin_states()?)
}

/// The credal set of `coin_states`.
fn coin() -> Result<CredalSet> {
    CredalSet::new(&coin_obj(), &coin_states()?)
}

/// The six vectors of values `J1` to `J6` on the coin, each with its name.
fn gambles() -> Vec<(&'static str, Vec<Exact>)> {
    vec![
        ("J1", vec![r(4, 1), r(0, 1)]),
        ("J2", vec![r(0, 1), r(4, 1)]),
        ("J3", vec![r(3, 1), r(2, 1)]),
        ("J4", vec![r(1, 2), r(3, 1)]),
        ("J5", vec![r(47, 20), r(47, 20)]),
        ("J6", vec![r(41, 10), r(-3, 10)]),
    ]
}

/// The vector `J(i + 1)` of `gambles`.
fn gamble(i: usize) -> Vec<Exact> {
    gambles().swap_remove(i).1
}

/// The literals of `lower` on the coin at `J1` to `J6`.
fn lowers() -> Vec<Exact> {
    vec![
        r(28, 25),
        r(6, 5),
        r(57, 25),
        r(5, 4),
        r(47, 20),
        r(233, 250),
    ]
}

/// The literals of `upper` on the coin at `J1` to `J6`.
fn uppers() -> Vec<Exact> {
    vec![
        r(14, 5),
        r(72, 25),
        r(27, 10),
        r(23, 10),
        r(47, 20),
        r(139, 50),
    ]
}

/// The 11 states `(i/10, 1 - i/10) ≫ E` of the coin, for `i` from 0 to 10,
/// each with its name. The state at `i = 10` is listed state 0 and the state
/// at `i = 0` is listed state 1.
fn mixtures() -> Result<Vec<(String, Kernel<Exact>)>> {
    let e = coin_kernel()?;
    (0..=10)
        .map(|i| {
            let w = Kernel::state(FinObj::new(2), vec![r(i, 10), r(10 - i, 10)])?;
            Ok((format!("({i}/10, {}/10) ≫ E", 10 - i), w.compose(&e)?))
        })
        .collect()
}

/// The entry of `expectation(state, values)`; panics with `side` and the
/// entries when there is not one entry.
#[track_caller]
fn under(side: &str, state: &Kernel<Exact>, values: &[Exact]) -> Result<Exact> {
    match expectation(state, values)?.as_slice() {
        [value] => Ok(value.clone()),
        entries => panic!(
            "{side}: expected one entry, observed {}",
            show_values(entries)
        ),
    }
}

/// `under(state, g)` for each `(name, state)` of `mixtures`, in order.
fn under_each(mixtures: &[(String, Kernel<Exact>)], g: &[Exact]) -> Result<Vec<Exact>> {
    mixtures
        .iter()
        .map(|(name, state)| under(&format!("expectation({name}, g)"), state, g))
        .collect()
}

/// The sum of `a` and `b`, entry by entry.
fn plus(a: &[Exact], b: &[Exact]) -> Vec<Exact> {
    a.iter().zip(b).map(|(x, y)| x + y).collect()
}

/// `t` times each entry of `a`.
fn times(t: &Exact, a: &[Exact]) -> Vec<Exact> {
    a.iter().map(|x| t * x).collect()
}

/// The least entry of `values`; panics with `side` on no entry.
#[track_caller]
fn least(side: &str, values: &[Exact]) -> Exact {
    match values.iter().min() {
        Some(value) => value.clone(),
        None => panic!("{side}: expected an entry, observed none"),
    }
}

/// The greatest entry of `values`; panics with `side` on no entry.
#[track_caller]
fn greatest(side: &str, values: &[Exact]) -> Exact {
    match values.iter().max() {
        Some(value) => value.clone(),
        None => panic!("{side}: expected an entry, observed none"),
    }
}

/// The table by outcome of the coin, heads and then tails, whose alternative
/// `a` is `J(a + 1)`.
fn gamble_table() -> Result<ValueTable> {
    let gambles = gambles();
    let data = (0..2)
        .flat_map(|y| gambles.iter().map(move |(_, g)| g[y].clone()))
        .collect();
    ValueTable::new(2, 6, data)
}

/// THEOREM_MAP: FinStoch.expectAt_add
#[test]
fn witness_expect_at_add() -> Result<()> {
    let e = coin_kernel()?;
    let (j1, j2, j3) = (gamble(0), gamble(1), gamble(2));
    let whole = expectation(&e, &plus(&j1, &j2))?;
    assert_values("expectation(E, J1 + J2)", &whole, &[r(4, 1), r(4, 1)]);
    let (first, second) = (expectation(&e, &j1)?, expectation(&e, &j2)?);
    assert_values("expectation(E, J1)", &first, &[r(28, 25), r(14, 5)]);
    assert_values("expectation(E, J2)", &second, &[r(72, 25), r(6, 5)]);
    let sum = plus(&first, &second);
    assert_values(
        "expectation(E, J1) + expectation(E, J2), entry by entry, against expectation(E, J1 + J2)",
        &sum,
        &whole,
    );

    assert_values_differ(
        "control: expectation(E, J1 + J3) against expectation(E, J1) + expectation(E, J2)",
        &expectation(&e, &plus(&j1, &j3))?,
        &sum,
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.expectAt_smul
#[test]
fn witness_expect_at_smul() -> Result<()> {
    let e = coin_kernel()?;
    let j6 = gamble(5);
    let base = expectation(&e, &j6)?;
    assert_values("expectation(E, J6)", &base, &[r(233, 250), r(139, 50)]);
    for (t, literal) in [
        (r(3, 2), [r(699, 500), r(417, 100)]),
        (r(-2, 1), [r(-233, 125), r(-139, 25)]),
    ] {
        let scaled = expectation(&e, &times(&t, &j6))?;
        assert_values(&format!("expectation(E, {t} · J6)"), &scaled, &literal);
        let outside = times(&t, &base);
        assert_values(
            &format!("{t} · expectation(E, J6) against expectation(E, {t} · J6)"),
            &outside,
            &scaled,
        );

        let one_entry = [&t * &j6[0], j6[1].clone()];
        assert_values_differ(
            &format!(
                "control: expectation(E, J6 with {t} times its entry at heads only) against {t} · \
                 expectation(E, J6)"
            ),
            &expectation(&e, &one_entry)?,
            &outside,
        );
    }
    Ok(())
}

/// THEOREM_MAP: FinStoch.expectAt_mono
#[test]
fn witness_expect_at_mono() -> Result<()> {
    let e = coin_kernel()?;
    let (j2, j3, above) = (gamble(1), gamble(2), [r(3, 1), r(4, 1)]);
    let (low, high) = (expectation(&e, &j2)?, expectation(&e, &above)?);
    assert_values("expectation(E, J2)", &low, &[r(72, 25), r(6, 5)]);
    assert_values("expectation(E, (3, 4))", &high, &[r(93, 25), r(33, 10)]);
    for (x, (below, over)) in low.iter().zip(&high).enumerate() {
        assert!(
            j2[x] <= above[x] && below <= over,
            "entry {x} of expectation(E, J2) against expectation(E, (3, 4)), with J2 at or below \
             (3, 4) at each outcome: expected a value at or below {over}, observed {below}"
        );
    }

    let other = expectation(&e, &j3)?;
    assert_values("expectation(E, J3)", &other, &[r(57, 25), r(27, 10)]);
    assert!(
        low[0] > other[0],
        "control: entry 0 of expectation(E, J2) against expectation(E, J3), with J2 below J3 at \
         heads and above it at tails: expected a value above {}, observed {}",
        other[0],
        low[0]
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.expectAt_const
#[test]
fn witness_expect_at_const() -> Result<()> {
    let e = coin_kernel()?;
    for a in [r(47, 20), r(-3, 1), r(0, 1)] {
        let constant = [a.clone(), a.clone()];
        assert_values(
            &format!("expectation(E, the constant {a})"),
            &expectation(&e, &constant)?,
            &constant,
        );
    }

    assert_values_differ(
        "control: expectation(E, (47/20, 3)) against the constant 47/20",
        &expectation(&e, &[r(47, 20), r(3, 1)])?,
        &[r(47, 20), r(47, 20)],
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.isLeast_expect_comp_lowerExpect
#[test]
fn witness_is_least_expect_comp_lower_expect() -> Result<()> {
    let (set, mixtures) = (coin()?, mixtures()?);
    for ((name, g), literal) in gambles().iter().zip(lowers()) {
        let lower = set.lower(g)?;
        assert!(
            lower == literal,
            "lower({name}): expected {literal}, observed {lower}"
        );
        let values = under_each(&mixtures, g)?;
        for ((mixture, _), value) in mixtures.iter().zip(&values) {
            assert!(
                *value >= lower,
                "expectation({mixture}, {name}): expected a value at or above lower({name}) = \
                 {lower}, observed {value}"
            );
        }
        assert!(
            values.contains(&lower),
            "expectation of {name} under the 11 mixtures: expected lower({name}) = {lower} at one \
             of them, observed {}",
            show_values(&values)
        );
    }

    let j2 = gamble(1);
    let (at_heads, lower) = (
        under("expectation(δ_heads, J2)", &delta(&coin_obj(), 0)?, &j2)?,
        set.lower(&j2)?,
    );
    assert!(
        at_heads < lower,
        "control: expectation(δ_heads, J2), the point state of heads, against lower(J2) = \
         {lower}: expected a value below it, observed {at_heads}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.isGreatest_expect_comp_upperExpect
#[test]
fn witness_is_greatest_expect_comp_upper_expect() -> Result<()> {
    let (set, mixtures) = (coin()?, mixtures()?);
    for ((name, g), literal) in gambles().iter().zip(uppers()) {
        let upper = set.upper(g)?;
        assert!(
            upper == literal,
            "upper({name}): expected {literal}, observed {upper}"
        );
        let values = under_each(&mixtures, g)?;
        for ((mixture, _), value) in mixtures.iter().zip(&values) {
            assert!(
                *value <= upper,
                "expectation({mixture}, {name}): expected a value at or below upper({name}) = \
                 {upper}, observed {value}"
            );
        }
        assert!(
            values.contains(&upper),
            "expectation of {name} under the 11 mixtures: expected upper({name}) = {upper} at one \
             of them, observed {}",
            show_values(&values)
        );
    }

    let j2 = gamble(1);
    let (at_tails, upper) = (
        under("expectation(δ_tails, J2)", &delta(&coin_obj(), 1)?, &j2)?,
        set.upper(&j2)?,
    );
    assert!(
        at_tails > upper,
        "control: expectation(δ_tails, J2), the point state of tails, against upper(J2) = \
         {upper}: expected a value above it, observed {at_tails}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.inf'_le_lowerExpect
#[test]
fn witness_inf_le_lower_expect() -> Result<()> {
    let set = coin()?;
    for ((name, g), literal) in gambles().iter().zip(lowers()) {
        let (bottom, lower) = (least(name, g), set.lower(g)?);
        assert!(
            lower == literal && bottom <= lower,
            "lower({name}): expected {literal}, at or above the least entry {bottom} of {name}, \
             observed {lower}"
        );
    }

    let above = [r(3, 1), r(4, 1)];
    let (bottom, lower) = (least("(3, 4)", &above), set.lower(&above)?);
    assert!(
        lower == r(33, 10),
        "lower((3, 4)): expected 33/10, observed {lower}"
    );
    assert!(
        lower > bottom,
        "control: lower((3, 4)) against the least entry {bottom} of (3, 4), the comparison \
         reversed: expected a value above it, observed {lower}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.upperExpect_le_sup'
#[test]
fn witness_upper_expect_le_sup() -> Result<()> {
    let set = coin()?;
    for ((name, g), literal) in gambles().iter().zip(uppers()) {
        let (top, upper) = (greatest(name, g), set.upper(g)?);
        assert!(
            upper == literal && upper <= top,
            "upper({name}): expected {literal}, at or below the greatest entry {top} of {name}, \
             observed {upper}"
        );
    }

    let above = [r(3, 1), r(4, 1)];
    let (top, upper) = (greatest("(3, 4)", &above), set.upper(&above)?);
    assert!(
        upper == r(93, 25),
        "upper((3, 4)): expected 93/25, observed {upper}"
    );
    assert!(
        upper < top,
        "control: upper((3, 4)) against the greatest entry {top} of (3, 4), the comparison \
         reversed: expected a value below it, observed {upper}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.lowerExpect_id
#[test]
fn witness_lower_expect_id() -> Result<()> {
    let points = CredalSet::new(
        &coin_obj(),
        &[delta(&coin_obj(), 0)?, delta(&coin_obj(), 1)?],
    )?;
    let literals = [r(0, 1), r(0, 1), r(2, 1), r(1, 2), r(47, 20), r(-3, 10)];
    for ((name, g), literal) in gambles().iter().zip(literals) {
        let (bottom, lower) = (least(name, g), points.lower(g)?);
        assert!(
            lower == literal && lower == bottom,
            "lower({name}) on the set of the two point states: expected {literal}, the least \
             entry {bottom} of {name}, observed {lower}"
        );
    }

    let j1 = gamble(0);
    let (bottom, lower) = (least("J1", &j1), coin()?.lower(&j1)?);
    assert!(
        lower != bottom,
        "control: lower(J1) on the coin against the least entry of J1: expected a value != \
         {bottom}, observed {lower}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.inf'_lt_lowerExpect_credalExample
#[test]
fn witness_inf_lt_lower_expect_credal_example() -> Result<()> {
    let set = coin()?;
    let j1 = gamble(0);
    let (bottom, lower) = (least("J1", &j1), set.lower(&j1)?);
    assert!(
        bottom == r(0, 1) && lower == r(28, 25) && bottom < lower,
        "the least entry of J1 and lower(J1): expected 0 and 28/25, the first below the second, \
         observed {bottom} and {lower}"
    );

    let j5 = gamble(4);
    let (bottom, lower) = (least("J5", &j5), set.lower(&j5)?);
    assert!(
        bottom == lower,
        "control: lower(J5) against the least entry {bottom} of the constant J5: expected that \
         value, observed {lower}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.upperExpect_mono
#[test]
fn witness_upper_expect_mono() -> Result<()> {
    let set = coin()?;
    let (j2, j3, above) = (gamble(1), gamble(2), [r(3, 1), r(4, 1)]);
    let (low, high) = (set.upper(&j2)?, set.upper(&above)?);
    assert!(
        low == r(72, 25) && high == r(93, 25) && low <= high,
        "upper(J2) and upper((3, 4)), with J2 at or below (3, 4) at each outcome: expected 72/25 \
         and 93/25, the first at or below the second, observed {low} and {high}"
    );

    let other = set.upper(&j3)?;
    assert!(
        other == r(27, 10),
        "upper(J3): expected 27/10, observed {other}"
    );
    assert!(
        low > other,
        "control: upper(J2) against upper(J3) = {other}, with J2 below J3 at heads and above it \
         at tails: expected a value above it, observed {low}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.upperExpect_const
#[test]
fn witness_upper_expect_const() -> Result<()> {
    let set = coin()?;
    for a in [r(47, 20), r(-3, 1), r(0, 1)] {
        let upper = set.upper(&[a.clone(), a.clone()])?;
        assert!(
            upper == a,
            "upper(the constant {a}): expected {a}, observed {upper}"
        );
    }

    let upper = set.upper(&[r(47, 20), r(3, 1)])?;
    assert!(
        upper == r(1409, 500),
        "upper((47/20, 3)): expected 1409/500, observed {upper}"
    );
    assert!(
        upper != r(47, 20),
        "control: upper((47/20, 3)) against the constant 47/20: expected a value != 47/20, \
         observed {upper}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.upperExpect_add_le
#[test]
fn witness_upper_expect_add_le() -> Result<()> {
    let set = coin()?;
    let (j1, j2) = (gamble(0), gamble(1));
    let both = plus(&j1, &j2);
    let (whole, parts) = (set.upper(&both)?, set.upper(&j1)? + set.upper(&j2)?);
    assert!(
        whole == r(4, 1) && parts == r(142, 25) && whole <= parts,
        "upper(J1 + J2) and upper(J1) + upper(J2): expected 4 and 142/25, the first at or below \
         the second, observed {whole} and {parts}"
    );

    let (whole, parts) = (set.lower(&both)?, set.lower(&j1)? + set.lower(&j2)?);
    assert!(
        whole > parts,
        "control: lower(J1 + J2) against lower(J1) + lower(J2) = {parts}, lower in place of \
         upper: expected a value above it, observed {whole}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.upperExpect_smul
#[test]
fn witness_upper_expect_smul() -> Result<()> {
    let set = coin()?;
    let j6 = gamble(5);
    let base = set.upper(&j6)?;
    assert!(
        base == r(139, 50),
        "upper(J6): expected 139/50, observed {base}"
    );
    for (t, literal) in [(r(0, 1), r(0, 1)), (r(3, 2), r(417, 100))] {
        let scaled = set.upper(&times(&t, &j6))?;
        assert!(
            scaled == literal && scaled == &t * &base,
            "upper({t} · J6): expected {literal}, which is {t} · upper(J6), observed {scaled}"
        );
    }

    let negated = set.upper(&times(&r(-1, 1), &j6))?;
    assert!(
        negated == r(-233, 250),
        "upper(-J6): expected -233/250, observed {negated}"
    );
    assert!(
        negated != -&base,
        "control: upper(-J6) against -upper(J6), the factor -1: expected a value != {}, observed \
         {negated}",
        -&base
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.lowerExpect_eq_neg_upperExpect_neg
#[test]
fn witness_lower_expect_eq_neg_upper_expect_neg() -> Result<()> {
    let set = coin()?;
    let minus = r(-1, 1);
    for ((name, g), literal) in gambles().iter().zip(lowers()) {
        let (lower, conjugate) = (set.lower(g)?, -set.upper(&times(&minus, g))?);
        assert!(
            lower == literal && conjugate == lower,
            "lower({name}) and -upper(-{name}): expected {literal} and {literal}, observed \
             {lower} and {conjugate}"
        );
    }

    let j1 = gamble(0);
    let (lower, negated) = (set.lower(&j1)?, -set.upper(&j1)?);
    assert!(
        negated != lower,
        "control: -upper(J1) against lower(J1): expected a value != {lower}, observed {negated}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.exists_upperExpect_add_lt
#[test]
fn witness_exists_upper_expect_add_lt() -> Result<()> {
    let set = coin()?;
    let (j1, j2, j5) = (gamble(0), gamble(1), gamble(4));
    let (whole, parts) = (
        set.upper(&plus(&j1, &j2))?,
        set.upper(&j1)? + set.upper(&j2)?,
    );
    assert!(
        whole == r(4, 1) && parts == r(142, 25) && whole < parts,
        "upper(J1 + J2) and upper(J1) + upper(J2): expected 4 and 142/25, the first below the \
         second, observed {whole} and {parts}"
    );

    let (whole, parts) = (
        set.upper(&plus(&j5, &j5))?,
        set.upper(&j5)? + set.upper(&j5)?,
    );
    assert!(
        whole == parts,
        "control: upper(J5 + J5) against upper(J5) + upper(J5) = {parts}, on the constant J5: \
         expected that value, observed {whole}"
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.isLeast_expect_comp_worst
#[test]
fn witness_is_least_expect_comp_worst() -> Result<()> {
    let (set, by_outcome, mixtures) = (coin()?, gamble_table()?, mixtures()?);
    let by_listed = set.table(&by_outcome)?;
    assert_values(
        "E.table(v)",
        by_listed.values(),
        &[
            r(28, 25),
            r(72, 25),
            r(57, 25),
            r(23, 10),
            r(47, 20),
            r(233, 250),
            r(14, 5),
            r(6, 5),
            r(27, 10),
            r(5, 4),
            r(47, 20),
            r(139, 50),
        ],
    );
    let scores = worst(&by_listed)?;
    assert_values("worst(E.table(v))", &scores, &lowers());
    for (score, (name, g)) in scores.iter().zip(gambles()) {
        let values = under_each(&mixtures, &g)?;
        for ((mixture, _), value) in mixtures.iter().zip(&values) {
            assert!(
                value >= score,
                "expectation({mixture}, {name}): expected a value at or above the score {score} \
                 of {name} in worst(E.table(v)), observed {value}"
            );
        }
        assert!(
            values.contains(score),
            "expectation of {name} under the 11 mixtures: expected the score {score} of {name} \
             in worst(E.table(v)) at one of them, observed {}",
            show_values(&values)
        );
    }

    let skipped = worst(&by_outcome)?;
    assert_values(
        "worst(v)",
        &skipped,
        &[r(0, 1), r(0, 1), r(2, 1), r(1, 2), r(47, 20), r(-3, 10)],
    );
    assert_values_differ(
        "control: worst(v), on the table by outcome, against worst(E.table(v))",
        &skipped,
        &scores,
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.isGreatest_expect_comp_best
#[test]
fn witness_is_greatest_expect_comp_best() -> Result<()> {
    let (set, by_outcome, mixtures) = (coin()?, gamble_table()?, mixtures()?);
    let scores = best(&set.table(&by_outcome)?)?;
    assert_values("best(E.table(v))", &scores, &uppers());
    for (score, (name, g)) in scores.iter().zip(gambles()) {
        let values = under_each(&mixtures, &g)?;
        for ((mixture, _), value) in mixtures.iter().zip(&values) {
            assert!(
                value <= score,
                "expectation({mixture}, {name}): expected a value at or below the score {score} \
                 of {name} in best(E.table(v)), observed {value}"
            );
        }
        assert!(
            values.contains(score),
            "expectation of {name} under the 11 mixtures: expected the score {score} of {name} \
             in best(E.table(v)) at one of them, observed {}",
            show_values(&values)
        );
    }

    let skipped = best(&by_outcome)?;
    assert_values(
        "best(v)",
        &skipped,
        &[r(4, 1), r(4, 1), r(3, 1), r(3, 1), r(47, 20), r(41, 10)],
    );
    assert_values_differ(
        "control: best(v), on the table by outcome, against best(E.table(v))",
        &skipped,
        &scores,
    );
    Ok(())
}

/// The regret of each of `J1` to `J6` under `state`: the greatest of their
/// expectations under it minus the expectation of each.
fn regrets_under(name: &str, state: &Kernel<Exact>) -> Result<Vec<Exact>> {
    let values = gambles()
        .iter()
        .map(|(g_name, g)| under(&format!("expectation({name}, {g_name})"), state, g))
        .collect::<Result<Vec<_>>>()?;
    let top = greatest(name, &values);
    Ok(values.iter().map(|value| &top - value).collect())
}

/// THEOREM_MAP: FinStoch.isGreatest_regret_expect_comp
#[test]
fn witness_is_greatest_regret_expect_comp() -> Result<()> {
    let (set, mixtures) = (coin()?, mixtures()?);
    let scores = max_regret(&set.table(&gamble_table()?)?)?;
    assert_values(
        "max_regret(E.table(v))",
        &scores,
        &[
            r(44, 25),
            r(8, 5),
            r(3, 5),
            r(31, 20),
            r(53, 100),
            r(487, 250),
        ],
    );
    let mut attained = [false; 6];
    for (i, (mixture, state)) in mixtures.iter().enumerate() {
        let listed = i == 0 || i == 10;
        for (a, regret) in regrets_under(mixture, state)?.iter().enumerate() {
            assert!(
                *regret <= scores[a],
                "the regret of J{} under {mixture}: expected a value at or below its score {} in \
                 max_regret(E.table(v)), observed {regret}",
                a + 1,
                scores[a]
            );
            attained[a] |= listed && *regret == scores[a];
        }
    }
    assert!(
        attained == [true; 6],
        "the regret of each of J1 to J6 under the two listed states: expected its score in \
         max_regret(E.table(v)) at one of them, observed by alternative {attained:?}"
    );

    let at_heads = regrets_under("δ_heads", &delta(&coin_obj(), 0)?)?;
    assert!(
        at_heads[1] > scores[1],
        "control: the regret of J2 under δ_heads, the point state of heads, against its score {} \
         in max_regret(E.table(v)): expected a value above it, observed {}",
        scores[1],
        at_heads[1]
    );
    Ok(())
}

/// THEOREM_MAP: FinStoch.credalTable_expectAt
#[test]
fn witness_credal_table_expect_at() -> Result<()> {
    let models = table_models()?;
    let refs: Vec<ModelRefs<'_, Exact>> = models.iter().map(Model::refs).collect();
    let (index, models_obj, policies) = (FinObj::new(2), FinObj::new(2), FinObj::new(4));
    let c = prefs();
    let t = table(
        &models_obj,
        &policies,
        &FinObj::new(2),
        &refs,
        &TABLE_POLICIES,
    )?;
    let by_model = ValueTable::new(2, 4, expectation(&t, &c)?)?;
    let states = [
        Kernel::state(models_obj.clone(), vec![r(1, 3), r(2, 3)])?,
        Kernel::state(models_obj.clone(), vec![r(3, 4), r(1, 4)])?,
    ];
    let observed = CredalSet::new(&models_obj, &states)?.table(&by_model)?;
    assert_values(
        "E.table(v), v the table of expectation(T, c) by model and policy",
        observed.values(),
        &[
            r(-127, 180),
            r(5, 144),
            r(-245, 432),
            r(-47, 1080),
            r(-21, 40),
            r(-5, 64),
            r(-5, 12),
            r(-49, 960),
        ],
    );
    let id = Kernel::<Exact>::identity(&policies)?;
    let composite = |states: &[Kernel<Exact>]| -> Result<Vec<Exact>> {
        let e = Kernel::from_states(&index, &models_obj, states)?;
        expectation(&e.tensor(&id)?.compose(&t)?, &c)
    };
    assert_values(
        "E.table(v) against expectation((E ⊗ 𝟙) ≫ T, c)",
        observed.values(),
        &composite(&states)?,
    );

    let [first, second] = states;
    assert_values_differ(
        "control: E.table(v) against expectation((E' ⊗ 𝟙) ≫ T, c), E' the two states of E \
         exchanged",
        observed.values(),
        &composite(&[second, first])?,
    );
    Ok(())
}
