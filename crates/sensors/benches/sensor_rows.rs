//! The criterion bench `sensor_rows`: one row of 5 readings by
//! `Ensemble::read_row`, for `Request::Adapt`, `Request::Bound` and
//! `Request::Plan` with the plan of `Ensemble::fixed_plan`. The ensemble holds
//! the six models of `distance_models` on 12 sensors at fixed places, 8 of
//! them readable and 4 of them targets, fitted on synthetic residuals from a
//! fixed stream of integers. Each iteration reads the row on a new ensemble.
//! Before a case is measured, its belief is compared with one computed on
//! `f64` by linear solves, and a difference ends the bench with a panic.

use std::hint::black_box;
use std::num::NonZeroUsize;

use criterion::{BatchSize, Criterion, criterion_group, criterion_main};
use peluang::gaussian::Gaussian;
use peluang_sensors::{
    Belief, Ensemble, READS, Request, distance_models, greatest_mixture_variance,
};

/// The positions in metres of the 12 sensors.
const PLACES: [(f64, f64); 12] = [
    (7.0, 6.0),
    (3.5, 1.0),
    (3.0, 16.5),
    (25.5, 3.5),
    (5.0, 13.5),
    (1.0, 4.0),
    (4.0, 4.5),
    (6.5, 17.5),
    (5.0, 9.0),
    (20.0, 17.5),
    (1.0, 5.0),
    (25.5, 10.5),
];
const READABLE: [usize; 8] = [0, 1, 3, 4, 6, 7, 9, 10];
const TARGETS: [usize; 4] = [2, 5, 8, 11];
/// The count of the residual rows that the models are fitted on.
const ROWS: usize = 72;
/// The relative distance at which two numbers of a check are equal.
const TOLERANCE: f64 = 1e-9;

/// A fixed stream of integers.
struct Stream(u64);

impl Stream {
    /// The next number of the stream, a multiple of 1/64 from -2 to 2.
    fn next(&mut self) -> f64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 33) % 257) as f64 / 64.0 - 2.0
    }

    /// A residual at each sensor: a plane over the places plus a noise.
    fn residual(&mut self) -> Vec<f64> {
        let (level, east, north) = (self.next(), self.next(), self.next());
        PLACES
            .iter()
            .map(|(x, y)| level + east * x / 16.0 + north * y / 16.0 + self.next() / 4.0)
            .collect()
    }
}

/// The covariances of the six models on `f64`, the same models as `Gaussian`,
/// and the mean and the values of the row to read.
struct Problem {
    covariances: Vec<Vec<f64>>,
    models: Vec<Gaussian>,
    mean: Vec<f64>,
    values: Vec<f64>,
}

impl Problem {
    fn new() -> Self {
        let mut stream = Stream(0x9E37_79B9_7F4A_7C15);
        let residuals: Vec<Vec<f64>> = (0..ROWS).map(|_| stream.residual()).collect();
        let covariances: Vec<Vec<f64>> = distance_models(&residuals, &PLACES, NonZeroUsize::MIN)
            .expect("invariant: each correlation matrix is positive definite")
            .into_iter()
            .map(|model| model.covariance)
            .collect();
        let models = covariances
            .iter()
            .map(|covariance| Ensemble::gaussian(covariance, PLACES.len()))
            .collect::<Result<_, _>>()
            .expect("invariant: each fitted covariance is positive definite");
        let mean = vec![20.0; PLACES.len()];
        let values = stream.residual().iter().map(|r| 20.0 + r).collect();
        Self {
            covariances,
            models,
            mean,
            values,
        }
    }

    /// An ensemble that has read no row.
    fn ensemble(&self) -> Ensemble {
        Ensemble::new(self.models.clone(), &READABLE, &TARGETS)
            .expect("invariant: each model has the 12 coordinates")
    }

    /// The belief of a new ensemble after the row, with the ensemble.
    fn read(&self, ensemble: Ensemble, request: Request<'_>) -> (Belief, Ensemble) {
        let belief = ensemble
            .read_row(request, &self.mean, &self.values)
            .expect("invariant: the row has a finite value at each of the 12 sensors");
        (belief, ensemble)
    }

    /// Each model given the values at `read`, by linear solves on `f64`.
    fn given(&self, read: &[usize]) -> Vec<Given> {
        let offsets: Vec<f64> = read
            .iter()
            .map(|&i| self.values[i] - self.mean[i])
            .collect();
        self.covariances
            .iter()
            .map(|covariance| {
                let at = |i: usize, j: usize| covariance[i * PLACES.len() + j];
                let joint: Vec<Vec<f64>> = read
                    .iter()
                    .map(|&i| read.iter().map(|&j| at(i, j)).collect())
                    .collect();
                let (scaled, log_det) = solve(joint.clone(), offsets.clone());
                let mut given = Given {
                    means: Vec::new(),
                    variances: Vec::new(),
                    log_weight: -0.5 * (dot(&scaled, &offsets) + log_det),
                };
                for &target in &TARGETS {
                    let cross: Vec<f64> = read.iter().map(|&i| at(i, target)).collect();
                    let (gain, _) = solve(joint.clone(), cross.clone());
                    given.means.push(self.mean[target] + dot(&cross, &scaled));
                    given
                        .variances
                        .push(at(target, target) - dot(&gain, &cross));
                }
                given
            })
            .collect()
    }

    /// Panics when `belief` is not the belief of `request` that the linear
    /// solves give: a position whose score is not the least one or that is not
    /// the one of the plan, a weight, a mean or a variance.
    fn check(&self, name: &str, request: Request<'_>, belief: &Belief) {
        assert_eq!(belief.read.len(), READS, "{name}: count of the readings");
        for (step, &position) in belief.read.iter().enumerate() {
            let before = &belief.read[..step];
            if let Request::Plan(plan) = request {
                assert_eq!(position, plan[step], "{name}: position of step {step}");
                continue;
            }
            let score = |s: usize| self.score(request, before, s);
            let least = READABLE
                .into_iter()
                .filter(|s| !before.contains(s))
                .map(score)
                .fold(f64::INFINITY, f64::min);
            assert!(
                READABLE.contains(&position) && !before.contains(&position),
                "{name}: position {position} of step {step} is not open"
            );
            close(
                &format!("{name}: score of step {step}"),
                score(position),
                least,
            );
        }
        let given = self.given(&belief.read);
        let weights = weights(&given);
        for (k, (observed, expected)) in belief.weights.iter().zip(&weights).enumerate() {
            close(&format!("{name}: weight {k}"), *observed, *expected);
        }
        assert_eq!(belief.weights.len(), weights.len(), "{name}: weights");
        assert_eq!(belief.predictions.len(), TARGETS.len(), "{name}: targets");
        for (t, observed) in belief.predictions.iter().enumerate() {
            let mean: f64 = weights
                .iter()
                .zip(&given)
                .map(|(w, g)| w * g.means[t])
                .sum();
            let variance: f64 = weights
                .iter()
                .zip(&given)
                .map(|(w, g)| w * (g.variances[t] + (g.means[t] - mean).powi(2)))
                .sum();
            close(&format!("{name}: mean {t}"), observed.mean, mean);
            close(
                &format!("{name}: variance {t}"),
                observed.variance,
                variance,
            );
        }
    }

    /// The score of a reading of `position` after the readings of `before`,
    /// for `Request::Adapt` and `Request::Bound`.
    fn score(&self, request: Request<'_>, before: &[usize], position: usize) -> f64 {
        let now = self.given(before);
        let next = self.given(&[before, &[position]].concat());
        let sums: Vec<f64> = next.iter().map(|g| g.variances.iter().sum()).collect();
        if request == Request::Bound {
            let means: Vec<Vec<f64>> = now.into_iter().map(|g| g.means).collect();
            greatest_mixture_variance(&sums, &means)
                .expect("invariant: the search ends on six models and four targets")
        } else {
            dot(&weights(&now), &sums)
        }
    }
}

/// A model given some values: the mean and the variance at each target, and
/// the logarithm of its weight up to a term that all models share.
struct Given {
    means: Vec<f64>,
    variances: Vec<f64>,
    log_weight: f64,
}

/// The weights of the models, with the sum 1.
fn weights(given: &[Given]) -> Vec<f64> {
    let top = given
        .iter()
        .map(|g| g.log_weight)
        .fold(f64::NEG_INFINITY, f64::max);
    let raw: Vec<f64> = given.iter().map(|g| (g.log_weight - top).exp()).collect();
    let sum: f64 = raw.iter().sum();
    raw.iter().map(|entry| entry / sum).collect()
}

/// The sum of the products of the entries of `a` and `b` at equal positions.
fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// The solution of `a x = b` for a positive definite matrix `a`, and the
/// logarithm of its determinant, by elimination.
fn solve(mut a: Vec<Vec<f64>>, mut b: Vec<f64>) -> (Vec<f64>, f64) {
    let n = b.len();
    let mut log_det = 0.0;
    for k in 0..n {
        log_det += a[k][k].ln();
        for r in k + 1..n {
            let factor = a[r][k] / a[k][k];
            let top = a[k].clone();
            for (entry, t) in a[r].iter_mut().zip(&top) {
                *entry -= factor * t;
            }
            b[r] -= factor * b[k];
        }
    }
    for k in (0..n).rev() {
        let tail: f64 = (k + 1..n).map(|c| a[k][c] * b[c]).sum();
        b[k] = (b[k] - tail) / a[k][k];
    }
    (b, log_det)
}

/// Panics when `observed` is not within `TOLERANCE` of `expected`.
fn close(what: &str, observed: f64, expected: f64) {
    assert!(
        (observed - expected).abs() <= TOLERANCE * expected.abs().max(1e-3),
        "{what}: observed {observed}, expected {expected}"
    );
}

/// The group `sensor_rows`: the cases `adapt`, `bound` and `plan`.
fn sensor_rows(criterion: &mut Criterion) {
    let problem = Problem::new();
    let plan = problem
        .ensemble()
        .fixed_plan()
        .expect("invariant: 8 sensors are readable");
    let mut group = criterion.benchmark_group("sensor_rows");
    for (name, request) in [
        ("adapt", Request::Adapt),
        ("bound", Request::Bound),
        ("plan", Request::Plan(&plan)),
    ] {
        let (belief, _) = problem.read(problem.ensemble(), request);
        problem.check(name, request, &belief);
        group.bench_function(name, |bencher| {
            bencher.iter_batched(
                || problem.ensemble(),
                |ensemble| problem.read(ensemble, black_box(request)),
                BatchSize::LargeInput,
            );
        });
    }
    group.finish();
}

criterion_group!(benches, sensor_rows);
criterion_main!(benches);
