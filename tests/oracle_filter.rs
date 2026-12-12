//! The fixture `tests/fixtures/aif-v0.16.0-filter.tsv` against
//! `filter::step`, on `Exact` weights in every feature lane. The fixture
//! holds the beliefs of the crate `aif` 0.16.0 (`sustia-llc/tira`, tag
//! `aif-v0.16.0`) before and after one step of the state update, for 240
//! models; its header lines 9 and 10 state the format of its `M` and `F`
//! lines. Each model is rebuilt through `Kernel::new` from the integers of
//! its `M` line. The `F` lines of a model, in file order, are its steps
//! `t = 1, 2, …`. The prior of step 1 is the start state of the model, and
//! the prior of step `t > 1` is the result of `filter::step` at step
//! `t - 1`; the parsed `before` is read for its length and, at `t = 1`, is
//! within `1/10^12` of the start state under `Exact::from_float`. Each step
//! runs `filter::step` on the prior, the transition of the row's action, the
//! observation kernel and the row's observation, and each entry of its
//! result is within `1/10^12` of `Exact::from_float` of the entry of
//! `after`.

use std::collections::BTreeMap;

use anyhow::{Context, Result, bail, ensure};
use peluang::filter::step;
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::markov::Compose;
use peluang::prob::Exact;

const FIXTURE: &str = include_str!("fixtures/aif-v0.16.0-filter.tsv");

/// The model of an `M` line.
struct Model {
    start: Kernel<Exact>,
    transitions: Vec<Kernel<Exact>>,
    observation: Kernel<Exact>,
}

/// An `F` line.
struct Row<'a> {
    line: usize,
    id: &'a str,
    t: usize,
    action: usize,
    observation: usize,
    before: Vec<f64>,
    after: Vec<f64>,
}

/// The lines of the fixture.
struct Fixture<'a> {
    header_lines: usize,
    models: BTreeMap<&'a str, Model>,
    rows: Vec<Row<'a>>,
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
    })
}

/// The `f64` entries of `text`, `,` between them.
fn vector(text: &str) -> Result<Vec<f64>> {
    text.split(',').map(|x| Ok(x.parse()?)).collect()
}

/// The `F` line of the fields `id` to `after`, at `line`.
fn row<'a>(
    line: usize,
    [id, t, action, observation, before, after]: [&'a str; 6],
) -> Result<Row<'a>> {
    Ok(Row {
        line,
        id,
        t: t.parse()?,
        action: action.parse()?,
        observation: observation.parse()?,
        before: vector(before)?,
        after: vector(after)?,
    })
}

/// The fixture, parsed with `str` methods.
fn parse() -> Result<Fixture<'static>> {
    let mut fixture = Fixture {
        header_lines: 0,
        models: BTreeMap::new(),
        rows: Vec::new(),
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
            ["F", id, t, action, observation, before, after] => {
                let parsed = row(line, [id, t, action, observation, before, after]);
                fixture.rows.push(parsed.with_context(at)?);
            }
            _ => bail!("line {line}: not a header line, an M line or an F line"),
        }
    }
    Ok(fixture)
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

/// The entries of `parsed` farther than `1/10^12` from `weights` under
/// `Exact::from_float`, as `(index, parsed, weight)`.
fn above_bound(parsed: &[f64], weights: &[Exact]) -> Result<Vec<(usize, f64, Exact)>> {
    let bound = Exact::new(1.into(), 1_000_000_000_000_i64.into());
    let mut out = Vec::new();
    for (index, (&x, weight)) in parsed.iter().zip(weights).enumerate() {
        let error = exact(x)? - weight;
        if error > bound || -&error > bound {
            out.push((index, x, weight.clone()));
        }
    }
    Ok(out)
}

/// The weights of the state `k`, or an error naming `line`.
fn weights_of(k: &Kernel<Exact>, line: usize) -> Result<&[Exact]> {
    k.column(0)
        .with_context(|| format!("line {line}: no column 0"))
}

/// The steps of the `F` lines: the rows whose `before` at `t = 1` has an
/// entry above the bound from the start state, and the rows whose `after`
/// has an entry above the bound from the result of `filter::step`.
fn steps(fixture: &Fixture<'_>) -> Result<(Cases, Cases)> {
    let mut chains: BTreeMap<&str, (usize, Kernel<Exact>)> = BTreeMap::new();
    let (mut starts, mut afters) = (Cases::default(), Cases::default());
    for row in &fixture.rows {
        let model = fixture
            .models
            .get(row.id)
            .with_context(|| format!("line {}: no M line of {} above it", row.line, row.id))?;
        let (last_t, prior) = chains
            .remove(row.id)
            .unwrap_or_else(|| (0, model.start.clone()));
        let ns = model.start.codomain().card();
        ensure!(
            row.t == last_t + 1 && row.before.len() == ns && row.after.len() == ns,
            "line {}: t = {} after t = {last_t}, before of {} entries and after of {} entries \
             over {ns} states",
            row.line,
            row.t,
            row.before.len(),
            row.after.len()
        );
        if row.t == 1 {
            let start = weights_of(&model.start, row.line)?;
            if let Some((index, x, weight)) = above_bound(&row.before, start)?.into_iter().next() {
                starts.push(format!(
                    "line {} row {}/1 before entry {index}: expected {x:?} within 1/10^12 of the \
                     start state, observed {weight}",
                    row.line, row.id
                ));
            }
        }
        let f = model.transitions.get(row.action).with_context(|| {
            format!("line {}: no transition of action {}", row.line, row.action)
        })?;
        let next = step(&prior, f, &model.observation, row.observation)
            .with_context(|| format!("line {}: step", row.line))?;
        let weights = weights_of(&next, row.line)?;
        if let Some((index, x, weight)) = above_bound(&row.after, weights)?.into_iter().next() {
            afters.push(format!(
                "line {} row {}/{} after entry {index}: expected {x:?} within 1/10^12, observed \
                 {weight}",
                row.line, row.id, row.t
            ));
        }
        chains.insert(row.id, (row.t, next));
    }
    Ok((starts, afters))
}

#[test]
fn fixture_holds_10_header_lines_240_models_and_690_filter_rows() -> Result<()> {
    let fixture = parse()?;
    let observed = (
        fixture.header_lines,
        fixture.models.len(),
        fixture.rows.len(),
    );
    assert_eq!(
        observed,
        (10, 240, 690),
        "expected 10 header lines, 240 M lines and 690 F lines, observed on the left"
    );
    Ok(())
}

#[test]
fn each_filter_row_is_within_the_bound_of_step() -> Result<()> {
    let fixture = parse()?;
    let (starts, afters) = steps(&fixture)?;
    assert!(
        starts.count == 0,
        "F lines at t = 1 whose before is above the bound from the start state: expected 0, \
         observed {}; the first: {:#?}",
        starts.count,
        starts.first
    );
    assert!(
        afters.count == 0,
        "F lines whose after is above the bound from filter::step: expected 0 of {}, observed \
         {}; the first: {:#?}",
        fixture.rows.len(),
        afters.count,
        afters.first
    );
    Ok(())
}
