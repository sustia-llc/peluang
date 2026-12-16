//! The choice of a request among rival models of one observable, on `Exact`
//! weights, with `f64` in the two quantities that carry a logarithm and in
//! the printed digits of `A_n` and of the differences of `A_8`.
//! The input space is six tables `rollout::table` of 12 models, 6 policies
//! and 4 outcomes: table `r` takes the models at positions `12r` to
//! `12r + 11` among the 81 models with 4 outcomes of
//! `tests/fixtures/aif-v0.16.0-policy.tsv`, in file order, and the policies
//! are the action lists `[0]`, `[1]`, `[0,0]`, `[0,1]`, `[1,0]` and `[1,1]`.
//! A request names a policy `π` and returns one outcome of the column of one
//! fixed model at `π`. The index state `w` on the models starts at the
//! uniform state and is updated through `conditional::conditional`. For each
//! table and each of seven rules that pick the policy of the next request,
//! the example computes `A_n` for `n` from 0 to 8: the sum, over the outcome
//! histories of length `n` with a probability above 0, of the probability of
//! the history times the greatest weight of the index state after it. With
//! `T_π` the kernel of the 12 columns at `π`, the rules are `cap` (the
//! greatest upper bound, over all index states, of the information gain
//! `G_w(π) = H(w ≫ T_π) − Σ_k w(k) · H(T(k, π))` in nats, by the
//! Blahut–Arimoto iteration), `ig` (the greatest `G_w(π)` at the current
//! `w`), `tv` (the greatest value of the least total-variation distance
//! between two columns at `π`), `first` (policy 0), `ig-fixed` (the greatest
//! `G_w(π)` at the uniform state), `round` (policy `t mod 6` at request `t`)
//! and `prag` (the greatest entry of `expectation::expectation` of
//! `w ≫ T_π` at the vector that is 1/2 at outcome 0 and 1 elsewhere). It
//! prints, per table, the model ids, the three quantities of each policy,
//! the three policies picked once, `A_0` to `A_8` and the count of ties of
//! each rule, and three differences of `A_8`; then the counts of the passed
//! assertions P0 to P7, and one line for each of the comparisons H-C, H-A
//! and H-B. A comparison passes when its difference is at least 1/100 on at
//! least 5 of the 6 tables, and when H-C does not pass, the lines of H-A and
//! H-B read `NOT READABLE`. `main` returns an error when an assertion of P0
//! to P7 fails, and `Ok` whatever the three comparisons say.

use anyhow::{Context, Result, bail, ensure};
use num_traits::ToPrimitive;
use peluang::conditional::conditional;
use peluang::expectation::expectation;
use peluang::finset::FinObj;
use peluang::kernel::Kernel;
use peluang::markov::Compose;
use peluang::prob::{Exact, Prob};
use peluang::rollout::{ModelRefs, table};

/// The path of the fixture under the manifest directory.
const FIXTURE: &str = "tests/fixtures/aif-v0.16.0-policy.tsv";

/// The count of tables.
const TABLES: usize = 6;

/// The count of models of a table.
const MODELS: usize = 12;

/// The count of outcomes of a model of a table.
const OUTCOMES: usize = 4;

/// The action lists of the policies, policy `π` at index `π`.
const POLICIES: [&[usize]; 6] = [&[0], &[1], &[0, 0], &[0, 1], &[1, 0], &[1, 1]];

/// The count of requests of a history of a table.
const REQUESTS: usize = 8;

/// The count of tables on which a difference of `A_8` must be at least the
/// margin for its comparison to pass.
const BAR: usize = 5;

/// Two `f64` values of a quantity closer than this count as equal in a
/// choice.
const TIE: f64 = 1e-9;

/// P1: the bound of `|G|` at a point state.
const POINT_BOUND: f64 = 1e-12;

/// P2: the value of `G` at the uniform state, and of its upper bound, on the
/// hand table with the columns `(3/4, 1/4)` and `(1/4, 3/4)`.
const HAND_GAIN: f64 = 0.130_812;

/// P2: the bound of the distance to `HAND_GAIN`.
const HAND_BOUND: f64 = 1e-6;

/// P5: the Blahut–Arimoto iteration stops when its upper value less its
/// lower value is below this.
const GAP: f64 = 1e-10;

/// P5: the greatest count of steps of the Blahut–Arimoto iteration.
const STEPS: usize = 1_000_000;

/// P5: at each step of the Blahut–Arimoto iteration, its upper value less
/// its lower value is at least this.
const GAP_FLOOR: f64 = -1e-12;

/// P5: at each step of the Blahut–Arimoto iteration, the sum of its weights
/// is within this of 1.
const WEIGHT_BOUND: f64 = 1e-9;

/// P5: the bound that the Blahut–Arimoto iteration returns is at least `G`
/// at the uniform state less this.
const UNIFORM_SLACK: f64 = 1e-9;

/// The rational `n / d`.
fn ratio(n: i64, d: i64) -> Exact {
    Exact::new(n.into(), d.into())
}

/// `x` as `f64` through `ToPrimitive::to_f64`, or an error naming the table
/// `of` and `x` when the conversion returns no value.
fn to_f64(x: &Exact, of: &str) -> Result<f64> {
    x.to_f64()
        .with_context(|| format!("{of}: to_f64 of {x}: expected a value, observed None"))
}

/// The distribution of input `x` of `kernel`, or an error naming the table
/// `of` and `x`.
fn column<'a>(kernel: &'a Kernel<Exact>, x: usize, of: &str) -> Result<&'a [Exact]> {
    kernel
        .column(x)
        .with_context(|| format!("{of}: no column {x} in a kernel"))
}

/// `values` with 12 digits after the point, `,` between them.
fn decimals(values: &[f64]) -> String {
    let parts: Vec<String> = values.iter().map(|x| format!("{x:.12}")).collect();
    parts.join(",")
}

/// The counts of passed assertions of the pins P0 to P7, pin `Pn` at index
/// `n`.
#[derive(Default)]
struct Pins {
    passed: [usize; 8],
}

impl Pins {
    /// Adds 1 to the count of pin `pin` when `holds`; otherwise an error
    /// that names the pin, then `message()`.
    fn check(&mut self, pin: usize, holds: bool, message: impl FnOnce() -> String) -> Result<()> {
        ensure!(holds, "pin P{pin}: {}", message());
        self.passed[pin] += 1;
        Ok(())
    }
}

/// A model of an `M` line.
struct Model {
    id: String,
    start: Kernel<Exact>,
    transitions: Vec<Kernel<Exact>>,
    observation: Kernel<Exact>,
}

/// The numerators of `text`, `,` between them, each over `den`.
fn weights_of(text: &str, den: i64) -> Result<Vec<Exact>> {
    text.split(',')
        .map(|n| Ok(ratio(n.parse::<i64>()?, den)))
        .collect()
}

/// The kernel `dom → cod` with one column of `text` for each input, `;`
/// between columns, through `Kernel::new`.
fn kernel(text: &str, den: i64, dom: &FinObj, cod: &FinObj) -> Result<Kernel<Exact>> {
    let mut data = Vec::new();
    for part in text.split(';') {
        let entries = weights_of(part, den)?;
        ensure!(
            entries.len() == cod.card(),
            "a column of {} entries, expected {}",
            entries.len(),
            cod.card()
        );
        data.extend(entries);
    }
    Ok(Kernel::new(dom.clone(), cod.clone(), data)?)
}

/// The model of the fields `id` to `b` of an `M` line.
fn model([id, den, ns, no, nu, d, a, b]: [&str; 8]) -> Result<Model> {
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
        id: id.to_owned(),
        start: Kernel::state(states.clone(), weights_of(d, den)?)?,
        observation: kernel(a, den, &states, &outcomes)?,
        transitions,
    })
}

/// The count of `M` lines of the fixture, read at run time, and the models
/// of those with `OUTCOMES` outcomes, in file order. A line whose first field
/// is `M` and whose count of fields is not 9 is an error that names its line
/// number.
fn fixture_models() -> Result<(usize, Vec<Model>)> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURE);
    let text =
        std::fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
    let mut rows = 0;
    let mut models = Vec::new();
    for (index, line) in text.lines().enumerate() {
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.first() != Some(&"M") {
            continue;
        }
        let at = || format!("{FIXTURE}: line {}", index + 1);
        let ["M", id, den, ns, no, nu, d, a, b] = *fields.as_slice() else {
            bail!("{}: an M line of {} fields, expected 9", at(), fields.len());
        };
        rows += 1;
        if no.parse::<usize>().with_context(at)? == OUTCOMES {
            models.push(model([id, den, ns, no, nu, d, a, b]).with_context(at)?);
        }
    }
    Ok((rows, models))
}

/// A table `M ⊗ P → O` cut into its policies.
struct Testbed {
    /// The name of the table in an error.
    name: String,
    /// Whether the table is one of the six tables, the input space of the
    /// pins P1, P3, P5 and P6.
    pinned: bool,
    /// The count of models.
    models: usize,
    /// The count of outcomes.
    outcomes: usize,
    /// The object `M`.
    models_obj: FinObj,
    /// The object `O`.
    outcomes_obj: FinObj,
    /// The object `O ⊗ M`.
    joint_obj: FinObj,
    /// `T_π : M → O` at index `π`.
    slices: Vec<Kernel<Exact>>,
    /// `T(o | k, π)` as `f64` at `[π][k][o]`.
    floats: Vec<Vec<Vec<f64>>>,
    /// `H(T(k, π))` at `[π][k]`.
    entropies: Vec<Vec<f64>>,
    /// The vector `c`: 1/2 at outcome 0 and 1 at each other outcome.
    values: Vec<Exact>,
    /// The least and the greatest entry of `expectation(T_π, c)` at index
    /// `π`.
    bounds: Vec<(Exact, Exact)>,
}

/// The `Testbed` of `rollouts`, a kernel with the column of model `k` and
/// policy `π` at input `k * policies + π`: `T_π` is `Kernel::from_states` of
/// the columns at the inputs `k * policies + π`, each through
/// `Kernel::state`.
fn testbed(
    name: &str,
    rollouts: &Kernel<Exact>,
    [models, policies, outcomes]: [usize; 3],
    pinned: bool,
) -> Result<Testbed> {
    let (models_obj, outcomes_obj) = (FinObj::new(models), FinObj::new(outcomes));
    let mut values = vec![Exact::one(); outcomes];
    *values
        .first_mut()
        .with_context(|| format!("{name}: no outcome"))? = ratio(1, 2);
    let mut bed = Testbed {
        name: name.to_owned(),
        pinned,
        models,
        outcomes,
        joint_obj: outcomes_obj.tensor(&models_obj)?,
        models_obj,
        outcomes_obj,
        slices: Vec::new(),
        floats: Vec::new(),
        entropies: Vec::new(),
        values,
        bounds: Vec::new(),
    };
    for pi in 0..policies {
        let mut states = Vec::with_capacity(models);
        for k in 0..models {
            let weights = column(rollouts, k * policies + pi, name)?.to_vec();
            states.push(Kernel::state(bed.outcomes_obj.clone(), weights)?);
        }
        let slice = Kernel::from_states(&bed.models_obj, &bed.outcomes_obj, &states)?;
        let (mut float_columns, mut column_entropies) = (Vec::new(), Vec::new());
        for k in 0..models {
            let weights = column(&slice, k, name)?;
            float_columns.push(floats(weights, name)?);
            column_entropies.push(entropy(weights, name)?);
        }
        let of_columns = expectation(&slice, &bed.values)?;
        let least = of_columns.iter().min().cloned();
        let greatest = of_columns.iter().max().cloned();
        bed.bounds.push(
            least
                .zip(greatest)
                .with_context(|| format!("{name}: no model"))?,
        );
        bed.floats.push(float_columns);
        bed.entropies.push(column_entropies);
        bed.slices.push(slice);
    }
    Ok(bed)
}

/// The uniform state on the models of `bed`.
fn uniform_state(bed: &Testbed) -> Result<Kernel<Exact>> {
    let weight = ratio(1, i64::try_from(bed.models)?);
    Ok(Kernel::state(
        bed.models_obj.clone(),
        vec![weight; bed.models],
    )?)
}

/// `H(p)` in nats on `f64`: the sum, from left to right, of `−x · ln x` for
/// `x` each weight of `p` converted with `to_f64`; a weight that converts to
/// `0.0` adds 0. An error of a conversion names the table `of`.
fn entropy(p: &[Exact], of: &str) -> Result<f64> {
    let mut sum = 0.0_f64;
    for weight in p {
        let x = to_f64(weight, of)?;
        if x != 0.0 {
            sum -= x * x.ln();
        }
    }
    Ok(sum)
}

/// `G_w(π) = H(w ≫ T_π) − Σ_k w(k) · H(T(k, π))` on `f64`, for `weights` the
/// weights of `w` as `f64` and `predicted` the weights of `w ≫ T_π`; the sum
/// over `k` runs from left to right.
fn gain(bed: &Testbed, pi: usize, weights: &[f64], predicted: &[Exact]) -> Result<f64> {
    let mut of_columns = 0.0_f64;
    for (weight, h) in weights.iter().zip(&bed.entropies[pi]) {
        of_columns += weight * h;
    }
    Ok(entropy(predicted, &bed.name)? - of_columns)
}

/// The upper bound of `G_w(π)` over the index states `w`, by the
/// Blahut–Arimoto iteration on `f64` from the uniform state. A step computes
/// `q(o) = Σ_k w(k) · T(o | k, π)`, `d(k) = Σ_o T(o | k, π) · ln(T(o | k, π)
/// / q(o))` with 0 for a term with `T(o | k, π) = 0`, `lower = Σ_k w(k) ·
/// d(k)` and `upper`, the greatest `d(k)`. It returns `lower` at the first
/// step with `upper − lower < GAP`; otherwise `w(k)` becomes `w(k) ·
/// exp(d(k))` divided by the sum of these over `k`. Returns an error at the
/// first step where the sum of the `w(k)`, from left to right, is not within
/// `WEIGHT_BOUND` of 1, or where `upper − lower >= GAP_FLOOR` does not hold;
/// at the stop, when `lower >= gain_uniform − UNIFORM_SLACK` does not hold,
/// for `gain_uniform` the `G_u(π)` at the uniform state `u`; and when `STEPS`
/// steps do not reach `upper − lower < GAP`. A NaN fails each of the first
/// three. On a pinned table each of the four is the error of pin P5; on a
/// hand table it names the table and no pin.
fn gain_bound(bed: &Testbed, pi: usize, gain_uniform: f64) -> Result<f64> {
    let pin = if bed.pinned { "pin P5: " } else { "" };
    let columns = &bed.floats[pi];
    let count = f64::from(u32::try_from(columns.len())?);
    let mut w = vec![1.0 / count; columns.len()];
    let mut gap = f64::INFINITY;
    for step in 1..=STEPS {
        let mut of_weights = 0.0_f64;
        for weight in &w {
            of_weights += weight;
        }
        ensure!(
            (of_weights - 1.0).abs() <= WEIGHT_BOUND,
            "{pin}{}, policy {pi}, step {step} of the Blahut–Arimoto iteration: expected the sum \
             of the weights within {WEIGHT_BOUND:e} of 1, observed {of_weights:?}",
            bed.name
        );
        let mut q = vec![0.0_f64; bed.outcomes];
        for (weight, weights) in w.iter().zip(columns) {
            for (sum, t) in q.iter_mut().zip(weights) {
                *sum += weight * t;
            }
        }
        let d: Vec<f64> = columns
            .iter()
            .map(|weights| {
                let mut sum = 0.0_f64;
                for (t, mixed) in weights.iter().zip(&q) {
                    if *t != 0.0 {
                        sum += t * (t / mixed).ln();
                    }
                }
                sum
            })
            .collect();
        let mut lower = 0.0_f64;
        for (weight, term) in w.iter().zip(&d) {
            lower += weight * term;
        }
        let upper = d.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        gap = upper - lower;
        ensure!(
            gap >= GAP_FLOOR,
            "{pin}{}, policy {pi}, step {step} of the Blahut–Arimoto iteration: expected upper − \
             lower >= {GAP_FLOOR:e}, observed upper − lower = {gap:e}",
            bed.name
        );
        if gap < GAP {
            let least = gain_uniform - UNIFORM_SLACK;
            ensure!(
                lower >= least,
                "{pin}{}, policy {pi}, step {step} of the Blahut–Arimoto iteration: expected a \
                 bound of at least G_u − {UNIFORM_SLACK:e} = {least:?} at the stop, observed \
                 {lower:?}",
                bed.name
            );
            return Ok(lower);
        }
        let scaled: Vec<f64> = w
            .iter()
            .zip(&d)
            .map(|(weight, term)| weight * term.exp())
            .collect();
        let total: f64 = scaled.iter().sum();
        w = scaled.into_iter().map(|x| x / total).collect();
    }
    bail!(
        "{pin}{}, policy {pi}: expected upper − lower < {GAP:e} within {STEPS} steps of the \
         Blahut–Arimoto iteration, observed upper − lower = {gap:e} at step {STEPS}",
        bed.name
    )
}

/// `D(π)`: the least, over the pairs `k < k'` of models, of half the sum over
/// the outcomes `o` of `|T(o | k, π) − T(o | k', π)|`, on `Exact`.
fn distance(bed: &Testbed, pi: usize) -> Result<Exact> {
    let slice = &bed.slices[pi];
    let mut least: Option<Exact> = None;
    for k in 0..bed.models {
        for other in k + 1..bed.models {
            let (a, b) = (
                column(slice, k, &bed.name)?,
                column(slice, other, &bed.name)?,
            );
            let total = a.iter().zip(b).fold(Exact::zero(), |acc, (x, y)| {
                if x > y { acc + (x - y) } else { acc + (y - x) }
            });
            let half = total * ratio(1, 2);
            if least.as_ref().is_none_or(|current| half < *current) {
                least = Some(half);
            }
        }
    }
    least.with_context(|| format!("{}: fewer than two models", bed.name))
}

/// The policy that a choice takes, and whether a second policy meets the
/// test of the choice.
#[derive(Clone, Copy)]
struct Choice {
    policy: usize,
    tie: bool,
}

/// The choice among the indices of `meeting`, in increasing order: the first
/// one, with a tie when there is a second.
fn first_of(mut meeting: impl Iterator<Item = usize>) -> Result<Choice> {
    let policy = meeting.next().context("a choice among no policy")?;
    Ok(Choice {
        policy,
        tie: meeting.next().is_some(),
    })
}

/// The choice of the greatest of the `f64` values: with `g` the greatest
/// value, the lowest index whose value is above `g − TIE`. An error when a
/// value is not finite.
fn greatest_f64(values: &[f64]) -> Result<Choice> {
    ensure!(
        values.iter().all(|x| x.is_finite()),
        "a choice among the values {values:?}: expected finite values"
    );
    let g = values.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    first_of((0..values.len()).filter(|&pi| values[pi] > g - TIE))
}

/// The choice of the greatest of the `Exact` values: the lowest index among
/// the greatest values.
fn greatest_exact(values: &[Exact]) -> Result<Choice> {
    let g = values.iter().max().context("a choice among no policy")?;
    first_of((0..values.len()).filter(|&pi| values[pi] == *g))
}

/// The quantities of each policy of a table that read no updated index
/// state, and the three choices made once per table.
struct Quantities {
    /// `G_u(π)` at the uniform state `u`, at index `π`.
    gain_uniform: Vec<f64>,
    /// The upper bound of `G_w(π)` over the index states, at index `π`.
    gain_bound: Vec<f64>,
    /// `D(π)` at index `π`.
    distance: Vec<Exact>,
    /// The policy of greatest `gain_bound`.
    cap: Choice,
    /// The policy of greatest `distance`.
    tv: Choice,
    /// The policy of greatest `gain_uniform`.
    ig_fixed: Choice,
}

/// The `Quantities` of `bed`. Returns the error of `gain_bound` of the first
/// policy whose Blahut–Arimoto iteration fails a test. An error of one of the
/// three choices names the table and the rule.
fn quantities(bed: &Testbed) -> Result<Quantities> {
    let of = &bed.name;
    let uniform = uniform_state(bed)?;
    let weights = floats(column(&uniform, 0, of)?, of)?;
    let (mut gain_uniform, mut gain_bounds, mut distances) = (Vec::new(), Vec::new(), Vec::new());
    for (pi, slice) in bed.slices.iter().enumerate() {
        let predicted = uniform.compose(slice)?;
        let at_uniform = gain(bed, pi, &weights, column(&predicted, 0, of)?)?;
        gain_uniform.push(at_uniform);
        gain_bounds.push(gain_bound(bed, pi, at_uniform)?);
        distances.push(distance(bed, pi)?);
    }
    let at = |rule: Rule| format!("{of}: the choice of rule {}", rule.name());
    Ok(Quantities {
        cap: greatest_f64(&gain_bounds).with_context(|| at(Rule::Cap))?,
        tv: greatest_exact(&distances).with_context(|| at(Rule::Tv))?,
        ig_fixed: greatest_f64(&gain_uniform).with_context(|| at(Rule::IgFixed))?,
        gain_uniform,
        gain_bound: gain_bounds,
        distance: distances,
    })
}

/// Each weight of `weights` through `to_f64`. An error names the table `of`.
fn floats(weights: &[Exact], of: &str) -> Result<Vec<f64>> {
    weights.iter().map(|weight| to_f64(weight, of)).collect()
}

/// A rule: a map from a history of requests and outcomes to the policy of
/// the next request.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Rule {
    /// The policy of greatest upper bound of `G_w(π)` over the index states.
    Cap,
    /// The policy of greatest `G_w(π)` at the index state of the history.
    Ig,
    /// The policy of greatest `D(π)`.
    Tv,
    /// Policy 0.
    First,
    /// The policy of greatest `G_u(π)` at the uniform state `u`.
    IgFixed,
    /// Policy `t mod |P|` at request `t`, from `t = 0`.
    Round,
    /// The policy of greatest `V_w(π)` at the index state of the history.
    Prag,
}

/// The rules, in the order of their lines; `rule as usize` is the index of
/// `rule`.
const RULES: [Rule; 7] = [
    Rule::Cap,
    Rule::Ig,
    Rule::Tv,
    Rule::First,
    Rule::IgFixed,
    Rule::Round,
    Rule::Prag,
];

impl Rule {
    /// The name of the rule in a line of the output.
    fn name(self) -> &'static str {
        match self {
            Rule::Cap => "cap",
            Rule::Ig => "ig",
            Rule::Tv => "tv",
            Rule::First => "first",
            Rule::IgFixed => "ig-fixed",
            Rule::Round => "round",
            Rule::Prag => "prag",
        }
    }

    /// Whether the rule reads the index state of the history.
    fn reads_state(self) -> bool {
        matches!(self, Rule::Ig | Rule::Prag)
    }
}

/// What a rule gives on a table.
struct Run {
    /// `A_n` at index `n`, for `n` from 0 to the count of requests.
    a: Vec<Exact>,
    /// The count of tie events of the choices of the rule.
    ties: usize,
    /// The count of passed assertions of pin P6.
    bounds: usize,
}

/// The sum over the histories of one rule on one table.
struct Walk<'a> {
    bed: &'a Testbed,
    quantities: &'a Quantities,
    rule: Rule,
    /// The length of the longest histories.
    requests: usize,
    /// The policy and the outcome of each request of the current history.
    history: Vec<(usize, usize)>,
    run: Run,
}

impl Walk<'_> {
    /// Adds to `run` the terms of the history that ends in the index state
    /// `state` with the probability `mass` after `t` requests, and of each
    /// expanded history that extends it. `A_t` gains `mass` times the
    /// greatest weight of `state`. With `p = state ≫ T_π` at the policy `π`
    /// of the rule, each outcome `o` with `p(o)` other than 0 is expanded
    /// with the probability `mass · p(o)`. On a pinned table, for `ig` and
    /// `prag`, it asserts pin P6 at `state` and each policy.
    fn visit(&mut self, state: &Kernel<Exact>, mass: &Exact, t: usize) -> Result<()> {
        let bed = self.bed;
        let weights = column(state, 0, &bed.name)?;
        let greatest = weights
            .iter()
            .max()
            .with_context(|| format!("{}: an index state with no weight", bed.name))?;
        self.run.a[t] += mass * greatest;
        let last = t == self.requests;
        let reads_state = self.rule.reads_state();
        let mut predicted = Vec::new();
        if reads_state && (bed.pinned || !last) {
            for slice in &bed.slices {
                predicted.push(state.compose(slice)?);
            }
        }
        let mut values = Vec::new();
        if bed.pinned || self.rule == Rule::Prag {
            for p in &predicted {
                values.push(value(bed, p)?);
            }
        }
        if bed.pinned {
            self.assert_bounds(&values)?;
        }
        if last {
            return Ok(());
        }
        let pi = self.request(t, weights, &predicted, &values)?;
        let chances = if reads_state {
            predicted.swap_remove(pi)
        } else {
            state.compose(&bed.slices[pi])?
        };
        let posterior = update(bed, pi, weights)?;
        for (o, chance) in column(&chances, 0, &bed.name)?.iter().enumerate() {
            if num_traits::Zero::is_zero(chance) {
                continue;
            }
            let after = column(&posterior, o, &bed.name)?.to_vec();
            let next = Kernel::state(bed.models_obj.clone(), after)?;
            self.history.push((pi, o));
            self.visit(&next, &(mass * chance), t + 1)?;
            self.history.pop();
        }
        Ok(())
    }

    /// Pin P6 at the current history: `values[π]`, the `V_w(π)` of its index
    /// state, is at or above the least and at or below the greatest entry of
    /// `expectation(T_π, c)`, in the order of `Exact`.
    fn assert_bounds(&mut self, values: &[Exact]) -> Result<()> {
        for (pi, (v, (least, greatest))) in values.iter().zip(&self.bed.bounds).enumerate() {
            ensure!(
                least <= v && v <= greatest,
                "pin P6: {}, rule {}, the history {:?} of (policy, outcome) pairs, policy {pi}: \
                 expected V_w within [{least}, {greatest}], observed {v}",
                self.bed.name,
                self.rule.name(),
                self.history
            );
            self.run.bounds += 1;
        }
        Ok(())
    }

    /// The policy of request `t` at the index state with the weights
    /// `weights`, for `predicted[π]` the state `w ≫ T_π` and `values[π]` its
    /// `V_w(π)`; a tie event of a choice of `ig` or `prag` adds 1 to the
    /// ties. An error of a choice of `ig` or `prag` names the table, the
    /// rule and the current history.
    fn request(
        &mut self,
        t: usize,
        weights: &[Exact],
        predicted: &[Kernel<Exact>],
        values: &[Exact],
    ) -> Result<usize> {
        let choice = match self.rule {
            Rule::Cap => return Ok(self.quantities.cap.policy),
            Rule::Tv => return Ok(self.quantities.tv.policy),
            Rule::IgFixed => return Ok(self.quantities.ig_fixed.policy),
            Rule::First => return Ok(0),
            Rule::Round => return Ok(t % self.bed.slices.len()),
            Rule::Ig => self.greatest_gain(weights, predicted),
            Rule::Prag => greatest_exact(values),
        }
        .with_context(|| {
            format!(
                "{}, rule {}, the history {:?} of (policy, outcome) pairs: the choice of the \
                 request",
                self.bed.name,
                self.rule.name(),
                self.history
            )
        })?;
        self.run.ties += usize::from(choice.tie);
        Ok(choice.policy)
    }

    /// The choice of the greatest `G_w(π)` at the index state with the
    /// weights `weights`, for `predicted[π]` the state `w ≫ T_π`.
    fn greatest_gain(&self, weights: &[Exact], predicted: &[Kernel<Exact>]) -> Result<Choice> {
        let of = &self.bed.name;
        let weights = floats(weights, of)?;
        let mut gains = Vec::with_capacity(predicted.len());
        for (pi, p) in predicted.iter().enumerate() {
            gains.push(gain(self.bed, pi, &weights, column(p, 0, of)?)?);
        }
        greatest_f64(&gains)
    }
}

/// `V_w(π)`: the one entry of `expectation(predicted, c)`, for `predicted`
/// the state `w ≫ T_π`.
fn value(bed: &Testbed, predicted: &Kernel<Exact>) -> Result<Exact> {
    let entries = expectation(predicted, &bed.values)?;
    ensure!(
        entries.len() == 1,
        "{}: expectation of a state: expected 1 entry, observed {}",
        bed.name,
        entries.len()
    );
    entries
        .into_iter()
        .next()
        .context("invariant: one entry, tested above")
}

/// The kernel `O ⊗ I → M` whose column at the outcome `o` is the index state
/// after the request `π` with the outcome `o`, from the index state with the
/// weights `weights`: `conditional` on `O` of the state on `O ⊗ M` with the
/// weight `w(k) · T(o | k, π)` at index `o * |M| + k`.
fn update(bed: &Testbed, pi: usize, weights: &[Exact]) -> Result<Kernel<Exact>> {
    let slice = &bed.slices[pi];
    let mut joint = Vec::with_capacity(bed.outcomes * bed.models);
    for o in 0..bed.outcomes {
        for (k, weight) in weights.iter().enumerate() {
            joint.push(weight * &column(slice, k, &bed.name)?[o]);
        }
    }
    let joint = Kernel::state(bed.joint_obj.clone(), joint)?;
    Ok(conditional(&joint, &bed.outcomes_obj, &bed.models_obj)?)
}

/// The `Run` of `rule` on `bed` over the histories of at most `requests`
/// requests, from the uniform state with the probability 1. The ties of
/// `cap`, `tv` and `ig-fixed` are those of their one choice in `quantities`.
fn endpoint(bed: &Testbed, quantities: &Quantities, rule: Rule, requests: usize) -> Result<Run> {
    let once = match rule {
        Rule::Cap => quantities.cap.tie,
        Rule::Tv => quantities.tv.tie,
        Rule::IgFixed => quantities.ig_fixed.tie,
        Rule::Ig | Rule::First | Rule::Round | Rule::Prag => false,
    };
    let mut walk = Walk {
        bed,
        quantities,
        rule,
        requests,
        history: Vec::with_capacity(requests),
        run: Run {
            a: vec![Exact::zero(); requests + 1],
            ties: usize::from(once),
            bounds: 0,
        },
    };
    walk.visit(&uniform_state(bed)?, &Exact::one(), 0)?;
    Ok(walk.run)
}

/// Pin P2, on the hand table with 2 models, 2 outcomes, one policy and the
/// columns `(3/4, 1/4)` and `(1/4, 3/4)`: the upper bound of `G` and `G` at
/// the uniform state are each within `HAND_BOUND` of `HAND_GAIN`.
fn hand_gain(pins: &mut Pins) -> Result<()> {
    let columns = vec![ratio(3, 4), ratio(1, 4), ratio(1, 4), ratio(3, 4)];
    let hand = Kernel::new(FinObj::new(2), FinObj::new(2), columns)?;
    let bed = testbed("the hand table of P2", &hand, [2, 1, 2], false)?;
    let quantities = quantities(&bed)?;
    let named = [
        ("the upper bound of G", quantities.gain_bound[0]),
        ("G at the uniform state", quantities.gain_uniform[0]),
    ];
    for (name, observed) in named {
        pins.check(2, (observed - HAND_GAIN).abs() <= HAND_BOUND, || {
            format!(
                "{name} on the hand table with the columns (3/4, 1/4) and (1/4, 3/4): expected \
                 within {HAND_BOUND:e} of {HAND_GAIN}, observed {observed:?}"
            )
        })?;
    }
    Ok(())
}

/// Pin P4, on the hand table with 4 models, 4 outcomes, one policy and the
/// column of model `k` the point mass at `k`: `A_1 == 1` for each rule.
fn hand_identification(pins: &mut Pins) -> Result<()> {
    let hand = Kernel::<Exact>::identity(&FinObj::new(4))?;
    let bed = testbed("the hand table of P4", &hand, [4, 1, 4], false)?;
    let quantities = quantities(&bed)?;
    for rule in RULES {
        let run = endpoint(&bed, &quantities, rule, 1)?;
        pins.check(4, run.a[1] == Exact::one(), || {
            format!(
                "rule {} on the hand table with the column of model k the point mass at k: \
                 expected A_1 = 1, observed {}",
                rule.name(),
                run.a[1]
            )
        })?;
    }
    Ok(())
}

/// Pin P7, on the hand table with 2 models, 2 outcomes, one policy and the
/// columns `(1, 0)` and `(1/2, 1/2)`: `A_1 == 3/4` for each rule.
fn hand_update(pins: &mut Pins) -> Result<()> {
    let columns = vec![ratio(1, 1), ratio(0, 1), ratio(1, 2), ratio(1, 2)];
    let hand = Kernel::new(FinObj::new(2), FinObj::new(2), columns)?;
    let bed = testbed("the hand table of P7", &hand, [2, 1, 2], false)?;
    let quantities = quantities(&bed)?;
    let expected = ratio(3, 4);
    for rule in RULES {
        let run = endpoint(&bed, &quantities, rule, 1)?;
        pins.check(7, run.a[1] == expected, || {
            format!(
                "rule {} on the hand table with the columns (1, 0) and (1/2, 1/2): expected \
                 A_1 = {expected}, observed {}",
                rule.name(),
                run.a[1]
            )
        })?;
    }
    Ok(())
}

/// Pin P1 on `bed`: for each model `k` and each policy `π`, `G` at the point
/// state of `k` has an absolute value of at most `POINT_BOUND`.
fn point_gains(bed: &Testbed, pins: &mut Pins) -> Result<()> {
    for k in 0..bed.models {
        let point = Kernel::<Exact>::from_fn(FinObj::unit(), bed.models_obj.clone(), |_| k)?;
        let weights = floats(column(&point, 0, &bed.name)?, &bed.name)?;
        for (pi, slice) in bed.slices.iter().enumerate() {
            let predicted = point.compose(slice)?;
            let g = gain(bed, pi, &weights, column(&predicted, 0, &bed.name)?)?;
            pins.check(1, g.abs() <= POINT_BOUND, || {
                format!(
                    "{}, model {k}, policy {pi}: expected |G| <= {POINT_BOUND:e} at the point \
                     state of the model, observed G = {g:?}",
                    bed.name
                )
            })?;
        }
    }
    Ok(())
}

/// Adds the lines of table `r` over `models` to `lines`, with its assertions
/// of the pins P1, P3, P5 and P6; it prints nothing. Returns whether each of
/// the differences H-A, H-B and H-C of `A_8`, in that order, is at least
/// 1/100.
fn table_lines(
    r: usize,
    models: &[Model],
    pins: &mut Pins,
    lines: &mut Vec<String>,
) -> Result<[bool; 3]> {
    let refs: Vec<ModelRefs<'_, Exact>> = models
        .iter()
        .map(|m| (&m.start, m.transitions.as_slice(), &m.observation))
        .collect();
    let rollouts = table(
        &FinObj::new(MODELS),
        &FinObj::new(POLICIES.len()),
        &FinObj::new(OUTCOMES),
        &refs,
        &POLICIES,
    )?;
    let shape = [MODELS, POLICIES.len(), OUTCOMES];
    let bed = testbed(&format!("table {r}"), &rollouts, shape, true)?;
    let ids: Vec<&str> = models.iter().map(|m| m.id.as_str()).collect();
    lines.push(format!("table={r} models={}", ids.join(",")));

    point_gains(&bed, pins)?;
    let quantities = quantities(&bed)?;
    pins.passed[5] += quantities.gain_bound.len();
    let fractions: Vec<String> = quantities.distance.iter().map(Exact::to_string).collect();
    lines.push(format!(
        "table={r} g_u={}",
        decimals(&quantities.gain_uniform)
    ));
    lines.push(format!(
        "table={r} gbar={}",
        decimals(&quantities.gain_bound)
    ));
    lines.push(format!("table={r} d={}", fractions.join(",")));
    lines.push(format!(
        "table={r} pick cap={} tv={} ig-fixed={}",
        quantities.cap.policy, quantities.tv.policy, quantities.ig_fixed.policy
    ));

    let start = ratio(1, i64::try_from(MODELS)?);
    let mut finals = Vec::with_capacity(RULES.len());
    for rule in RULES {
        let run = endpoint(&bed, &quantities, rule, REQUESTS)?;
        pins.check(3, run.a[0] == start, || {
            format!(
                "table {r}, rule {}: expected A_0 = {start}, observed {}",
                rule.name(),
                run.a[0]
            )
        })?;
        pins.passed[6] += run.bounds;
        lines.push(format!(
            "table={r} rule={} A={} ties={}",
            rule.name(),
            decimals(&floats(&run.a, &bed.name)?),
            run.ties
        ));
        finals.push(run.a[REQUESTS].clone());
    }

    let of = |rule: Rule| &finals[rule as usize];
    let null_b = std::cmp::max(of(Rule::IgFixed), of(Rule::Round));
    let differences = [
        of(Rule::Cap) - of(Rule::Tv),
        of(Rule::Ig) - null_b,
        of(Rule::Ig) - of(Rule::Prag),
    ];
    let shown = floats(&differences, &bed.name)?;
    lines.push(format!(
        "table={r} diff H-A={:.12} H-B={:.12} H-C={:.12}",
        shown[0], shown[1], shown[2]
    ));
    let margin = ratio(1, 100);
    Ok(differences.map(|difference| difference >= margin))
}

fn main() -> Result<()> {
    let mut pins = Pins::default();
    let (rows, models) = fixture_models()?;
    pins.check(0, rows == 240, || {
        format!("the M rows of {FIXTURE}: expected 240, observed {rows}")
    })?;
    pins.check(0, models.len() == 81, || {
        format!(
            "the M rows of {FIXTURE} with {OUTCOMES} outcomes: expected 81, observed {}",
            models.len()
        )
    })?;
    hand_gain(&mut pins)?;
    hand_identification(&mut pins)?;
    hand_update(&mut pins)?;

    let mut met = [0_usize; 3];
    let mut lines = Vec::new();
    for r in 0..TABLES {
        let of_r = &models[MODELS * r..MODELS * (r + 1)];
        let of_table = table_lines(r, of_r, &mut pins, &mut lines)?;
        for (count, at_margin) in met.iter_mut().zip(of_table) {
            *count += usize::from(at_margin);
        }
    }
    for line in &lines {
        println!("{line}");
    }

    let counts: Vec<String> = pins
        .passed
        .iter()
        .enumerate()
        .map(|(pin, count)| format!("P{pin}={count}"))
        .collect();
    let total: usize = pins.passed.iter().sum();
    println!("pins: {}, all {total} passed", counts.join(" "));

    let [met_a, met_b, met_c] = met;
    let readable = met_c >= BAR;
    let verdict = |count: usize| match (readable, count >= BAR) {
        (false, _) => "NOT READABLE",
        (true, true) => "PASS",
        (true, false) => "MISS",
    };
    let tables = format!("of {TABLES} tables at or above the margin 1/100");
    let control = if readable { "PASS" } else { "MISS" };
    println!("H-C: {control} ({met_c} {tables})");
    println!("H-A: {} ({met_a} {tables})", verdict(met_a));
    println!("H-B: {} ({met_b} {tables})", verdict(met_b));
    Ok(())
}
