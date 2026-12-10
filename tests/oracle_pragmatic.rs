//! The fixture `tests/fixtures/aif-v0.16.0-policy.tsv` against the engine, on
//! `Exact` weights in every feature lane. The fixture holds reference values
//! of the crate `aif` 0.16.0 (`sustia-llc/tira`, tag `aif-v0.16.0`) for 240
//! models; its header lines 9 to 11 state the format of its `M`, `P` and `V`
//! lines. Each model is rebuilt through `Kernel::new` from the integers of
//! its `M` line. For each `P` line, each predicted state equals the entry of
//! `rollout::trajectory` at its step, and each predicted outcome equals that
//! entry followed by the observation kernel, under `==` on
//! `Exact::from_float` of the parsed value. For each `V` line, the parsed
//! `pragmatic` has the bits of its `bits` column, and
//! `Exact::from_float(pragmatic)` is within `1/10^12` of minus
//! `Exact::from_float(LN_2)` times the sum of the entries of
//! `expectation::expectation` of `rollout::table`, on a one-model index and
//! the prefixes of the row's actions, at the vector that is 1 at `k` and 0
//! elsewhere. Two controls: with `(k + 1) % n_obs` in place of `k`, 6,303 of
//! the 6,330 `V` lines are above the bound, and with the two actions
//! exchanged, 948 of the 952 `P` lines of depth 2 with two different actions
//! differ from the engine.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};
use peluang::expectation::expectation;
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::markov::Compose;
use peluang::prob::{Exact, Prob};
use peluang::rollout::{table, trajectory};

const FIXTURE: &str = include_str!("fixtures/aif-v0.16.0-policy.tsv");

/// The model of an `M` line.
struct Model {
    outcomes: FinObj,
    start: Kernel<Exact>,
    transitions: Vec<Kernel<Exact>>,
    observation: Kernel<Exact>,
}

/// A `P` line: `states[t]` and `outcomes[t]` are the vectors of step `t + 1`.
struct Prediction<'a> {
    line: usize,
    id: &'a str,
    depth: usize,
    policy: &'a str,
    actions: Vec<usize>,
    states: Vec<Vec<f64>>,
    outcomes: Vec<Vec<f64>>,
}

/// A `V` line.
struct Value<'a> {
    line: usize,
    id: &'a str,
    depth: usize,
    policy: &'a str,
    actions: Vec<usize>,
    k: usize,
    pragmatic: f64,
    bits: &'a str,
}

/// The lines of the fixture.
struct Fixture<'a> {
    header_lines: usize,
    models: BTreeMap<&'a str, Model>,
    predictions: Vec<Prediction<'a>>,
    values: Vec<Value<'a>>,
}

/// The numerators of `text`, `,` between them, each over `den`.
fn column(text: &str, den: i64) -> Result<Vec<Exact>> {
    text.split(',')
        .map(|n| Ok(Exact::new(n.parse::<i64>()?.into(), den.into())))
        .collect()
}

/// The kernel `dom → cod` with one column of `text` for each input, `;`
/// between columns, through `Kernel::new`.
fn kernel(text: &str, den: i64, dom: &FinObj, cod: &FinObj) -> Result<Kernel<Exact>> {
    let mut data = Vec::new();
    for part in text.split(';') {
        let weights = column(part, den)?;
        ensure!(
            weights.len() == cod.card(),
            "a column of {} entries, expected {}",
            weights.len(),
            cod.card()
        );
        data.extend(weights);
    }
    Ok(Kernel::new(dom.clone(), cod.clone(), data)?)
}

/// The model of the fields `den` to `b` of an `M` line.
fn model([den, ns, no, nu, d, a, b]: [&str; 7]) -> Result<Model> {
    let den: i64 = den.parse()?;
    ensure!(den > 0, "den = {den}, expected a positive integer");
    let (states, outcomes) = (FinObj::new(ns.parse()?), FinObj::new(no.parse()?));
    let transitions = b
        .split('|')
        .map(|block| kernel(block, den, &states, &states))
        .collect::<Result<Vec<_>>>()?;
    let actions: usize = nu.parse()?;
    ensure!(
        transitions.len() == actions,
        "b has {} blocks, expected {actions}",
        transitions.len()
    );
    Ok(Model {
        start: Kernel::state(states.clone(), column(d, den)?)?,
        observation: kernel(a, den, &states, &outcomes)?,
        transitions,
        outcomes,
    })
}

/// The integers of `text`, `,` between them.
fn indices(text: &str) -> Result<Vec<usize>> {
    text.split(',').map(|n| Ok(n.parse()?)).collect()
}

/// The vectors of `text`, `;` between vectors and `,` between their `f64`
/// entries.
fn vectors(text: &str) -> Result<Vec<Vec<f64>>> {
    text.split(';')
        .map(|vector| vector.split(',').map(|x| Ok(x.parse()?)).collect())
        .collect()
}

/// The `P` line of the fields `id` to `outcomes`, at `line`.
fn prediction<'a>(
    line: usize,
    [id, depth, policy, actions, states, outcomes]: [&'a str; 6],
) -> Result<Prediction<'a>> {
    Ok(Prediction {
        line,
        id,
        depth: depth.parse()?,
        policy,
        actions: indices(actions)?,
        states: vectors(states)?,
        outcomes: vectors(outcomes)?,
    })
}

/// The `V` line of the fields `id` to `bits`, at `line`.
fn value<'a>(
    line: usize,
    [id, depth, policy, actions, k, pragmatic, bits]: [&'a str; 7],
) -> Result<Value<'a>> {
    Ok(Value {
        line,
        id,
        depth: depth.parse()?,
        policy,
        actions: indices(actions)?,
        k: k.parse()?,
        pragmatic: pragmatic.parse()?,
        bits,
    })
}

/// The fixture, parsed with `str` methods.
fn parse() -> Result<Fixture<'static>> {
    let mut fixture = Fixture {
        header_lines: 0,
        models: BTreeMap::new(),
        predictions: Vec::new(),
        values: Vec::new(),
    };
    for (index, text) in FIXTURE.lines().enumerate() {
        let line = index + 1;
        if text.starts_with('#') {
            fixture.header_lines += 1;
            continue;
        }
        let fields: Vec<&str> = text.split('\t').collect();
        let at = || format!("line {line}");
        match *fields.as_slice() {
            ["M", id, den, ns, no, nu, d, a, b] => {
                let model = model([den, ns, no, nu, d, a, b]).with_context(at)?;
                ensure!(
                    fixture.models.insert(id, model).is_none(),
                    "line {line}: a second M line of {id}"
                );
            }
            ["P", id, depth, policy, actions, states, outcomes] => {
                let row = prediction(line, [id, depth, policy, actions, states, outcomes]);
                fixture.predictions.push(row.with_context(at)?);
            }
            ["V", id, depth, policy, actions, k, pragmatic, bits] => {
                let row = value(line, [id, depth, policy, actions, k, pragmatic, bits]);
                fixture.values.push(row.with_context(at)?);
            }
            _ => bail!("line {line}: not a header line, an M line, a P line or a V line"),
        }
    }
    Ok(fixture)
}

/// The model of `id`, or an error naming `line`.
fn model_of<'a>(fixture: &'a Fixture<'_>, id: &str, line: usize) -> Result<&'a Model> {
    fixture
        .models
        .get(id)
        .with_context(|| format!("line {line}: no M line of {id} above it"))
}

/// A count of cases and the text of the first three.
#[derive(Default)]
struct Cases {
    count: usize,
    first: Vec<String>,
}

impl Cases {
    fn push(&mut self, text: String) {
        if self.count < 3 {
            self.first.push(text);
        }
        self.count += 1;
    }
}

/// `Exact::from_float(x)`, or an error naming `x`.
fn exact(x: f64) -> Result<Exact> {
    Exact::from_float(x).with_context(|| format!("{x:?} is not finite"))
}

/// Which vectors of a `P` line `differing` compares.
#[derive(Clone, Copy)]
enum Side {
    States,
    Outcomes,
}

/// The entries of the `side` vectors of `row` that differ, under `==` on
/// `Exact::from_float`, from the engine on `actions`: for `Side::States`
/// from entry `t` of `rollout::trajectory`, for `Side::Outcomes` from that
/// entry followed by the observation kernel, at each step `t` from 1.
fn differing(
    model: &Model,
    row: &Prediction<'_>,
    actions: &[usize],
    side: Side,
) -> Result<Vec<String>> {
    let (name, vectors, width) = match side {
        Side::States => ("state", &row.states, model.start.codomain().card()),
        Side::Outcomes => ("outcome", &row.outcomes, model.outcomes.card()),
    };
    ensure!(
        row.depth == actions.len() && vectors.len() == row.depth,
        "line {}: depth {}, {} actions and {} {name} vectors",
        row.line,
        row.depth,
        actions.len(),
        vectors.len()
    );
    let steps = actions
        .iter()
        .map(|&action| {
            model
                .transitions
                .get(action)
                .with_context(|| format!("line {}: no transition of action {action}", row.line))
        })
        .collect::<Result<Vec<_>>>()?;
    let states = trajectory(&model.start, &steps)?;
    ensure!(
        states.len() == row.depth + 1,
        "line {}: trajectory over {} steps: expected {} entries, observed {}",
        row.line,
        row.depth,
        row.depth + 1,
        states.len()
    );
    let mut out = Vec::new();
    for (step, (state, vector)) in states.iter().skip(1).zip(vectors).enumerate() {
        let outcome;
        let engine = match side {
            Side::States => state,
            Side::Outcomes => {
                outcome = state.compose(&model.observation)?;
                &outcome
            }
        };
        let weights = engine
            .column(0)
            .with_context(|| format!("line {}: no column 0", row.line))?;
        ensure!(
            vector.len() == width && weights.len() == width,
            "line {}: a {name} vector of {} entries against {} weights, expected {width}",
            row.line,
            vector.len(),
            weights.len()
        );
        for (index, (&parsed, weight)) in vector.iter().zip(weights).enumerate() {
            if exact(parsed)? != *weight {
                out.push(format!(
                    "line {} row {}/{}/{} {name} of step {} entry {index}: expected {parsed:?}, \
                     observed {weight}",
                    row.line,
                    row.id,
                    row.depth,
                    row.policy,
                    step + 1
                ));
            }
        }
    }
    Ok(out)
}

/// The `P` lines with an entry of `side` that differs from the engine.
fn rows_differing(fixture: &Fixture<'_>, side: Side) -> Result<Cases> {
    let mut cases = Cases::default();
    for row in &fixture.predictions {
        let model = model_of(fixture, row.id, row.line)?;
        if let Some(first) = differing(model, row, &row.actions, side)?
            .into_iter()
            .next()
        {
            cases.push(first);
        }
    }
    Ok(cases)
}

/// `Exact::from_float(pragmatic)` plus `Exact::from_float(LN_2)` times the
/// sum of the entries of `expectation` of `table`, on a one-model index and
/// the prefixes of the actions of `row`, at the vector that is 1 at `k` and
/// 0 elsewhere; with it, that sum.
fn pragmatic_error(model: &Model, row: &Value<'_>, k: usize) -> Result<(Exact, Exact)> {
    ensure!(
        row.depth == row.actions.len() && k < model.outcomes.card(),
        "line {}: depth {}, {} actions, k = {k} over {} outcomes",
        row.line,
        row.depth,
        row.actions.len(),
        model.outcomes.card()
    );
    let prefixes: Vec<&[usize]> = (1..=row.depth).map(|t| &row.actions[..t]).collect();
    let predicted = table(
        &FinObj::new(1),
        &FinObj::new(row.depth),
        &model.outcomes,
        &[(&model.start, &model.transitions, &model.observation)],
        &prefixes,
    )?;
    let mut indicator = vec![Exact::zero(); model.outcomes.card()];
    indicator[k] = Exact::one();
    let sum = expectation(&predicted, &indicator)?
        .iter()
        .fold(Exact::zero(), |acc, entry| acc + entry);
    let ln_2 = exact(std::f64::consts::LN_2)?;
    Ok((exact(row.pragmatic)? + ln_2 * &sum, sum))
}

/// The `V` lines whose error is above `1/10^12` in absolute value, with `k`
/// of the line, or `(k + 1) % n_obs` when `wrong_k`.
fn rows_above_bound(fixture: &Fixture<'_>, wrong_k: bool) -> Result<Cases> {
    let bound = Exact::new(1.into(), 1_000_000_000_000_i64.into());
    let mut cases = Cases::default();
    for row in &fixture.values {
        let model = model_of(fixture, row.id, row.line)?;
        let k = if wrong_k {
            (row.k + 1) % model.outcomes.card()
        } else {
            row.k
        };
        let (error, sum) = pragmatic_error(model, row, k)?;
        if error > bound || -&error > bound {
            cases.push(format!(
                "line {} row {}/{}/{}/{}: expected pragmatic + LN_2 · sum within 1/10^12 of 0 \
                 for pragmatic = {:?} and sum = {sum} at k = {k}, observed {error}",
                row.line, row.id, row.depth, row.policy, row.k, row.pragmatic
            ));
        }
    }
    Ok(cases)
}

#[test]
fn fixture_holds_240_models_6330_values_and_2148_predictions() -> Result<()> {
    let fixture = parse()?;
    let observed = (
        fixture.header_lines,
        fixture.models.len(),
        fixture.values.len(),
        fixture.predictions.len(),
    );
    assert_eq!(
        observed,
        (11, 240, 6330, 2148),
        "expected 11 header lines, 240 M lines, 6330 V lines and 2148 P lines, observed on the \
         left"
    );
    Ok(())
}

#[test]
fn predicted_states_equal_the_entries_of_trajectory() -> Result<()> {
    let fixture = parse()?;
    let cases = rows_differing(&fixture, Side::States)?;
    assert!(
        cases.count == 0,
        "P lines with a predicted state != the entry of trajectory: expected 0 of {}, observed \
         {}; the first: {:#?}",
        fixture.predictions.len(),
        cases.count,
        cases.first
    );
    Ok(())
}

#[test]
fn predicted_outcomes_equal_the_entries_followed_by_the_observation() -> Result<()> {
    let fixture = parse()?;
    let cases = rows_differing(&fixture, Side::Outcomes)?;
    assert!(
        cases.count == 0,
        "P lines with a predicted outcome != the entry of trajectory followed by the \
         observation kernel: expected 0 of {}, observed {}; the first: {:#?}",
        fixture.predictions.len(),
        cases.count,
        cases.first
    );
    Ok(())
}

#[test]
fn pragmatic_is_within_the_bound_of_the_expectation_of_the_table() -> Result<()> {
    let fixture = parse()?;
    let mut bits = Cases::default();
    for row in &fixture.values {
        let observed = format!("{:016x}", row.pragmatic.to_bits());
        if observed != row.bits {
            bits.push(format!(
                "line {}: expected the bits {}, observed {observed} for {:?}",
                row.line, row.bits, row.pragmatic
            ));
        }
    }
    assert!(
        bits.count == 0,
        "V lines whose parsed pragmatic has other bits than the bits column: expected 0, \
         observed {}; the first: {:#?}",
        bits.count,
        bits.first
    );
    let cases = rows_above_bound(&fixture, false)?;
    assert!(
        cases.count == 0,
        "V lines above the bound: expected 0 of {}, observed {}; the first: {:#?}",
        fixture.values.len(),
        cases.count,
        cases.first
    );
    Ok(())
}

#[test]
fn control_with_the_next_k_6303_values_are_above_the_bound() -> Result<()> {
    let fixture = parse()?;
    let cases = rows_above_bound(&fixture, true)?;
    assert!(
        cases.count == 6303,
        "control: V lines above the bound with (k + 1) % n_obs in place of k: expected 6303 of \
         {}, observed {}",
        fixture.values.len(),
        cases.count
    );
    Ok(())
}

#[test]
fn control_with_the_two_actions_exchanged_948_predictions_differ() -> Result<()> {
    let fixture = parse()?;
    let (mut rows, mut differ) = (0, 0);
    for row in &fixture.predictions {
        let [first, second] = row.actions[..] else {
            continue;
        };
        if first == second {
            continue;
        }
        rows += 1;
        let model = model_of(&fixture, row.id, row.line)?;
        let exchanged = [second, first];
        let states = differing(model, row, &exchanged, Side::States)?;
        let outcomes = differing(model, row, &exchanged, Side::Outcomes)?;
        if !(states.is_empty() && outcomes.is_empty()) {
            differ += 1;
        }
    }
    assert_eq!(
        (rows, differ),
        (952, 948),
        "control: P lines of depth 2 with two different actions, and those of them that differ \
         from the engine on the two actions exchanged: expected (952, 948), observed on the left"
    );
    Ok(())
}
