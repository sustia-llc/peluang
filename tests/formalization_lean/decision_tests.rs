//! Witnesses of the theorems of `Peluang.Decision.Rules`: `decision::worst`,
//! `decision::best`, `decision::hurwicz`, `decision::regret`,
//! `decision::max_regret`, `decision::maximisers` and `decision::minimisers`
//! compared with literals and with each other, on Milnor's table of 4
//! scenarios by 4 alternatives, on the tables `T2` and `T3` of 2 scenarios by
//! 2 alternatives, on the tables of the values of Milnor's table and of `T2`
//! minus the greatest value of their scenario, and on lists of scores. Each
//! has a control that gives the other answer.

use peluang::decision::{
    ValueTable, best, hurwicz, max_regret, maximisers, minimisers, regret, worst,
};
use peluang::error::Result;
use peluang::prob::Exact;

use crate::fixtures::{assert_values, assert_values_differ, r, show_values};

/// The values of each alternative of Milnor's table, by scenario.
const ROWS: [[i64; 4]; 4] = [[2, 2, 0, 1], [1, 1, 1, 1], [0, 4, 0, 0], [1, 3, 0, 0]];

/// Milnor's table: 4 scenarios by 4 alternatives, alternative `a` with the
/// values `ROWS[a]`.
fn milnor() -> Result<ValueTable> {
    let data = (0..4)
        .flat_map(|n| ROWS.iter().map(move |row| r(row[n], 1)))
        .collect();
    ValueTable::new(4, 4, data)
}

/// The integers `values` as `Exact`.
fn ints(values: &[i64]) -> Vec<Exact> {
    values.iter().map(|&n| r(n, 1)).collect()
}

/// `T2`: 2 scenarios by 2 alternatives, with the values `(3, 1)` at scenario
/// 0 and `(0, 2)` at scenario 1.
fn t2() -> Result<ValueTable> {
    ValueTable::new(2, 2, ints(&[3, 1, 0, 2]))
}

/// `T3`: 2 scenarios by 2 alternatives, with the values `(3, 1)` at scenario
/// 0 and `(2, 0)` at scenario 1.
fn t3() -> Result<ValueTable> {
    ValueTable::new(2, 2, ints(&[3, 1, 2, 0]))
}

/// The scores `[1/3, 2, 1/3, 5/2]`.
fn other_scores() -> [Exact; 4] {
    [r(1, 3), r(2, 1), r(1, 3), r(5, 2)]
}

/// The values of alternative `a` of `table`, by scenario.
fn column(table: &ValueTable, a: usize) -> Vec<Exact> {
    table
        .values()
        .iter()
        .skip(a)
        .step_by(table.alternatives())
        .cloned()
        .collect()
}

/// The greatest entry of `values`; panics on no entry.
#[track_caller]
fn greatest(values: &[Exact]) -> Exact {
    match values.iter().max() {
        Some(value) => value.clone(),
        None => panic!("expected an entry, observed none"),
    }
}

/// The values of `table` minus the greatest value of their scenario, by
/// scenario and then by alternative.
fn minus_scenario_top(table: &ValueTable) -> Vec<Exact> {
    table
        .values()
        .chunks(table.alternatives())
        .flat_map(|row| {
            let top = greatest(row);
            row.iter().map(move |value| value - &top)
        })
        .collect()
}

/// The scores of `hurwicz` on Milnor's table at the optimism 0, 1/4, 1/2
/// and 1.
fn hurwicz_literals() -> Vec<(Exact, Vec<Exact>)> {
    vec![
        (r(0, 1), ints(&[0, 1, 0, 0])),
        (r(1, 4), vec![r(1, 2), r(1, 1), r(1, 1), r(3, 4)]),
        (r(1, 2), vec![r(1, 1), r(1, 1), r(2, 1), r(3, 2)]),
        (r(1, 1), ints(&[2, 1, 4, 3])),
    ]
}

/// Asserts `observed == expected`, naming `side`.
#[track_caller]
fn assert_indices(side: &str, observed: &[usize], expected: &[usize]) {
    assert!(
        observed == expected,
        "{side}: expected {expected:?}, observed {observed:?}"
    );
}

/// THEOREM_MAP: Decision.hurwicz_zero
#[test]
fn witness_hurwicz_zero() -> Result<()> {
    let t = milnor()?;
    let low = worst(&t)?;
    assert_values("worst(t)", &low, &ints(&[0, 1, 0, 0]));
    assert_values(
        "hurwicz(t, 0) against worst(t)",
        &hurwicz(&t, &r(0, 1))?,
        &low,
    );

    let half = hurwicz(&t, &r(1, 2))?;
    assert_values(
        "hurwicz(t, 1/2)",
        &half,
        &[r(1, 1), r(1, 1), r(2, 1), r(3, 2)],
    );
    assert_values_differ("control: hurwicz(t, 1/2) against worst(t)", &half, &low);
    Ok(())
}

/// THEOREM_MAP: Decision.hurwicz_one
#[test]
fn witness_hurwicz_one() -> Result<()> {
    let t = milnor()?;
    let high = best(&t)?;
    assert_values("best(t)", &high, &ints(&[2, 1, 4, 3]));
    assert_values(
        "hurwicz(t, 1) against best(t)",
        &hurwicz(&t, &r(1, 1))?,
        &high,
    );

    let half = hurwicz(&t, &r(1, 2))?;
    assert_values(
        "hurwicz(t, 1/2)",
        &half,
        &[r(1, 1), r(1, 1), r(2, 1), r(3, 2)],
    );
    assert_values_differ("control: hurwicz(t, 1/2) against best(t)", &half, &high);
    Ok(())
}

/// THEOREM_MAP: Decision.worst_le_hurwicz
#[test]
fn witness_worst_le_hurwicz() -> Result<()> {
    let t = milnor()?;
    let low = worst(&t)?;
    assert_values("worst(t)", &low, &ints(&[0, 1, 0, 0]));
    for (optimism, literal) in hurwicz_literals() {
        let scores = hurwicz(&t, &optimism)?;
        for (a, (score, bound)) in scores.iter().zip(&low).enumerate() {
            assert!(
                score >= bound,
                "hurwicz(t, {optimism}) at alternative {a}: expected a value at or above \
                 worst(t) = {bound}, observed {score}"
            );
        }
        assert_values(&format!("hurwicz(t, {optimism})"), &scores, &literal);
    }

    let scores = hurwicz(&t, &r(3, 4))?;
    assert_values(
        "hurwicz(t, 3/4)",
        &scores,
        &[r(3, 2), r(1, 1), r(3, 1), r(9, 4)],
    );
    assert!(
        scores[2] > low[2],
        "control: hurwicz(t, 3/4) at alternative 2 against worst(t) = {}, the comparison \
         reversed: expected a value above it, observed {}",
        low[2],
        scores[2]
    );
    Ok(())
}

/// THEOREM_MAP: Decision.hurwicz_le_best
#[test]
fn witness_hurwicz_le_best() -> Result<()> {
    let t = milnor()?;
    let high = best(&t)?;
    assert_values("best(t)", &high, &ints(&[2, 1, 4, 3]));
    for (optimism, literal) in hurwicz_literals() {
        let scores = hurwicz(&t, &optimism)?;
        for (a, (score, bound)) in scores.iter().zip(&high).enumerate() {
            assert!(
                score <= bound,
                "hurwicz(t, {optimism}) at alternative {a}: expected a value at or below \
                 best(t) = {bound}, observed {score}"
            );
        }
        assert_values(&format!("hurwicz(t, {optimism})"), &scores, &literal);
    }

    let scores = hurwicz(&t, &r(3, 4))?;
    assert_values(
        "hurwicz(t, 3/4)",
        &scores,
        &[r(3, 2), r(1, 1), r(3, 1), r(9, 4)],
    );
    assert!(
        scores[2] < high[2],
        "control: hurwicz(t, 3/4) at alternative 2 against best(t) = {}, the comparison \
         reversed: expected a value below it, observed {}",
        high[2],
        scores[2]
    );
    Ok(())
}

/// THEOREM_MAP: Decision.regret_nonneg
#[test]
fn witness_regret_nonneg() -> Result<()> {
    let t = milnor()?;
    let regrets = regret(&t)?;
    let shape = (regrets.scenarios(), regrets.alternatives());
    assert!(
        shape == (4, 4),
        "regret(t): expected 4 scenarios by 4 alternatives, observed {shape:?}"
    );
    let by_alternative = [[0, 2, 1, 0], [1, 3, 0, 0], [2, 0, 1, 1], [1, 1, 1, 1]];
    for (a, literal) in by_alternative.iter().enumerate() {
        assert_values(
            &format!("regret(t) at alternative {a}, by scenario"),
            &column(&regrets, a),
            &ints(literal),
        );
    }
    let zero = r(0, 1);
    assert!(
        regrets.values().iter().all(|value| *value >= zero),
        "regret(t): expected each value at or above 0, observed {}",
        show_values(regrets.values())
    );

    let regrets = regret(&t2()?)?;
    assert_values("regret(T2)", regrets.values(), &ints(&[0, 2, 2, 0]));
    let signed: Vec<Exact> = regrets.values().iter().map(|value| -value).collect();
    assert!(
        signed.iter().any(|value| *value < zero),
        "control: the values of regret(T2) with the sign changed: expected a value below 0, \
         observed {}",
        show_values(&signed)
    );
    Ok(())
}

/// THEOREM_MAP: Decision.exists_regret_eq_zero
#[test]
fn witness_exists_regret_eq_zero() -> Result<()> {
    let t = milnor()?;
    let regrets = regret(&t)?;
    let zero = r(0, 1);
    let zeros_of = |values: &[Exact]| -> Vec<usize> {
        (0..values.len()).filter(|&a| values[a] == zero).collect()
    };
    let literals: [&[usize]; 4] = [&[0], &[2], &[1], &[0, 1]];
    for (n, row) in regrets.values().chunks(4).enumerate() {
        let zeros = zeros_of(row);
        assert!(
            !zeros.is_empty() && zeros == literals[n],
            "regret(t) at scenario {n}: expected the value 0 at the alternatives {:?}, observed \
             it at {zeros:?}",
            literals[n]
        );
    }

    let regrets = regret(&t3()?)?;
    assert_values("regret(T3)", regrets.values(), &ints(&[0, 2, 0, 2]));
    let zeros = zeros_of(&column(&regrets, 1));
    assert!(
        zeros.is_empty(),
        "control: regret(T3) at alternative 1, by scenario: expected the value 0 at no scenario, \
         observed it at the scenarios {zeros:?}"
    );
    Ok(())
}

/// THEOREM_MAP: Decision.inf'_sub_sup'_eq_neg_maxRegret
#[test]
fn witness_inf_sub_sup_eq_neg_max_regret() -> Result<()> {
    let t = milnor()?;
    let signed = ValueTable::new(4, 4, minus_scenario_top(&t))?;
    let least = worst(&signed)?;
    assert_values(
        "worst(t minus the greatest value of each scenario)",
        &least,
        &ints(&[-2, -3, -2, -1]),
    );
    let scores = max_regret(&t)?;
    let negated: Vec<Exact> = scores.iter().map(|score| -score).collect();
    assert_values(
        "-max_regret(t) against worst(t minus the greatest value of each scenario)",
        &negated,
        &least,
    );

    let t2 = t2()?;
    let least = worst(&ValueTable::new(2, 2, minus_scenario_top(&t2))?)?;
    assert_values(
        "worst(T2 minus the greatest value of each scenario)",
        &least,
        &ints(&[-2, -2]),
    );
    let scores = max_regret(&t2)?;
    assert_values("max_regret(T2)", &scores, &ints(&[2, 2]));
    assert_values_differ(
        "control: max_regret(T2), with no sign, against worst(T2 minus the greatest value of \
         each scenario)",
        &scores,
        &least,
    );
    Ok(())
}

/// THEOREM_MAP: Decision.mem_maximisers
#[test]
fn witness_mem_maximisers() -> Result<()> {
    let scores = [r(1, 2), r(1, 1), r(1, 1), r(3, 4)];
    let picks = maximisers(&scores)?;
    assert_indices("maximisers([1/2, 1, 1, 3/4])", &picks, &[1, 2]);
    for (i, score) in scores.iter().enumerate() {
        let unbeaten = scores.iter().all(|other| other <= score);
        assert!(
            picks.contains(&i) == unbeaten,
            "index {i} in maximisers([1/2, 1, 1, 3/4]): expected {unbeaten}, whether no score is \
             above {score}, observed {picks:?}"
        );
    }

    let scores = other_scores();
    let picks = maximisers(&scores)?;
    assert_indices("maximisers([1/3, 2, 1/3, 5/2])", &picks, &[3]);
    let beaten = scores.iter().any(|other| *other > scores[1]);
    assert!(
        !picks.contains(&1) && beaten,
        "control: index 1 of [1/3, 2, 1/3, 5/2], with a score above 2 ({beaten}): expected it \
         outside maximisers, observed {picks:?}"
    );
    Ok(())
}

/// THEOREM_MAP: Decision.mem_minimisers
#[test]
fn witness_mem_minimisers() -> Result<()> {
    let lists: [(Vec<Exact>, &[usize]); 2] =
        [(ints(&[2, 3, 2, 1]), &[3]), (ints(&[1, 0, 0]), &[1, 2])];
    for (scores, literal) in &lists {
        let shown = show_values(scores);
        let picks = minimisers(scores)?;
        assert_indices(&format!("minimisers{shown}"), &picks, literal);
        for (i, score) in scores.iter().enumerate() {
            let unbeaten = scores.iter().all(|other| other >= score);
            assert!(
                picks.contains(&i) == unbeaten,
                "index {i} in minimisers{shown}: expected {unbeaten}, whether no score is below \
                 {score}, observed {picks:?}"
            );
        }
    }

    let picks = minimisers(&other_scores())?;
    assert_indices("minimisers([1/3, 2, 1/3, 5/2])", &picks, &[0, 2]);
    assert!(
        !picks.contains(&3),
        "control: index 3 of [1/3, 2, 1/3, 5/2]: expected it outside minimisers, observed \
         {picks:?}"
    );
    Ok(())
}

/// Three lists of scores, of the lengths 1, 2 and 4.
fn score_lists() -> [Vec<Exact>; 3] {
    [
        ints(&[-1]),
        ints(&[3, -2]),
        vec![r(0, 1), r(1, 3), r(-1, 1), r(1, 3)],
    ]
}

/// THEOREM_MAP: Decision.maximisers_nonempty
#[test]
fn witness_maximisers_nonempty() -> Result<()> {
    let literals: [&[usize]; 3] = [&[0], &[0], &[1, 3]];
    for (scores, literal) in score_lists().iter().zip(literals) {
        let picks = maximisers(scores)?;
        assert!(
            !picks.is_empty() && picks == literal,
            "maximisers{}: expected the indices {literal:?}, at least one, observed {picks:?}",
            show_values(scores)
        );
    }

    let picks = maximisers(&[])?;
    assert!(
        picks.is_empty(),
        "control: maximisers of no score: expected no index, observed {picks:?}"
    );
    Ok(())
}

/// THEOREM_MAP: Decision.minimisers_nonempty
#[test]
fn witness_minimisers_nonempty() -> Result<()> {
    let literals: [&[usize]; 3] = [&[0], &[1], &[2]];
    for (scores, literal) in score_lists().iter().zip(literals) {
        let picks = minimisers(scores)?;
        assert!(
            !picks.is_empty() && picks == literal,
            "minimisers{}: expected the indices {literal:?}, at least one, observed {picks:?}",
            show_values(scores)
        );
    }

    let picks = minimisers(&[])?;
    assert!(
        picks.is_empty(),
        "control: minimisers of no score: expected no index, observed {picks:?}"
    );
    Ok(())
}

/// THEOREM_MAP: Decision.maximisers_worst_milnorTable
#[test]
fn witness_maximisers_worst_milnor_table() -> Result<()> {
    let t = milnor()?;
    let picks = maximisers(&worst(&t)?)?;
    assert_indices("maximisers(worst(t))", &picks, &[1]);

    let others = maximisers(&best(&t)?)?;
    assert_indices("maximisers(best(t))", &others, &[2]);
    assert!(
        others != picks,
        "control: maximisers(best(t)) against maximisers(worst(t)): expected indices != \
         {picks:?}, observed {others:?}"
    );
    Ok(())
}

/// THEOREM_MAP: Decision.maximisers_hurwicz_milnorTable
#[test]
fn witness_maximisers_hurwicz_milnor_table() -> Result<()> {
    let t = milnor()?;
    for optimism in [r(1, 2), r(1, 1)] {
        let picks = maximisers(&hurwicz(&t, &optimism)?)?;
        assert_indices(&format!("maximisers(hurwicz(t, {optimism}))"), &picks, &[2]);
    }

    let picks = maximisers(&hurwicz(&t, &r(1, 5))?)?;
    assert!(
        picks == [1],
        "control: maximisers(hurwicz(t, 1/5)), an optimism below 1/4: expected [1], observed \
         {picks:?}"
    );
    Ok(())
}

/// THEOREM_MAP: Decision.maximisers_hurwicz_quarter_milnorTable
#[test]
fn witness_maximisers_hurwicz_quarter_milnor_table() -> Result<()> {
    let t = milnor()?;
    let scores = hurwicz(&t, &r(1, 4))?;
    assert_values(
        "hurwicz(t, 1/4)",
        &scores,
        &[r(1, 2), r(1, 1), r(1, 1), r(3, 4)],
    );
    let picks = maximisers(&scores)?;
    assert_indices("maximisers(hurwicz(t, 1/4))", &picks, &[1, 2]);

    let others = maximisers(&hurwicz(&t, &r(1, 2))?)?;
    assert_indices("maximisers(hurwicz(t, 1/2))", &others, &[2]);
    assert!(
        others != [1, 2],
        "control: maximisers(hurwicz(t, 1/2)), an optimism above 1/4: expected indices != [1, 2], \
         observed {others:?}"
    );
    Ok(())
}

/// THEOREM_MAP: Decision.minimisers_maxRegret_milnorTable
#[test]
fn witness_minimisers_max_regret_milnor_table() -> Result<()> {
    let t = milnor()?;
    let scores = max_regret(&t)?;
    assert_values("max_regret(t)", &scores, &ints(&[2, 3, 2, 1]));
    let picks = minimisers(&scores)?;
    assert_indices("minimisers(max_regret(t))", &picks, &[3]);

    let others = maximisers(&scores)?;
    assert!(
        others == [1],
        "control: maximisers(max_regret(t)), the greatest in place of the least: expected [1], \
         observed {others:?}"
    );
    Ok(())
}
