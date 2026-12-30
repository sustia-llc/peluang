//! The gungraun bench `gaussian_calls`: the instruction counts of one call of
//! `Gaussian::new`, `Gaussian::read` and `Gaussian::variance_after`, each at
//! 6, 12 and 24 coordinates. The covariance of the coordinates `i` and `j` is
//! `1 / (1 + |i - j|)`, and the mean of `i` is `i`. `read` reads the middle
//! coordinate, and `variance_after` gives the variance of the coordinate 0
//! after a reading of the middle one. The setup builds the arguments, and the
//! teardown checks the result against the formulas on the entries of the
//! covariance and drops it.

use gungraun::prelude::*;
use peluang::gaussian::{Gaussian, Reading};
use peluang::prob::Exact;

/// `numer / denom`.
fn q(numer: usize, denom: usize) -> Exact {
    Exact::new(numer.into(), denom.into())
}

/// The covariance of the coordinates `i` and `j`.
fn entry(i: usize, j: usize) -> Exact {
    q(1, 1 + i.abs_diff(j))
}

/// The mean and the covariance with `n` coordinates.
fn tables(n: usize) -> (Vec<Exact>, Vec<Exact>) {
    let mean = (0..n).map(|i| q(i, 1)).collect();
    let covariance = (0..n * n).map(|at| entry(at / n, at % n)).collect();
    (mean, covariance)
}

/// The Gaussian of `tables(n)`.
fn gaussian(n: usize) -> Gaussian {
    let (mean, covariance) = tables(n);
    Gaussian::new(mean, covariance).expect("invariant: the covariance is positive definite")
}

/// The Gaussian of `tables(n)`, with the coordinate and the value to read.
fn reading(n: usize) -> (Gaussian, usize, Exact) {
    (gaussian(n), n / 2, q(1, 3))
}

/// Panics when `built` does not hold the tables of its count of coordinates.
fn check_new(built: Gaussian) {
    let (mean, covariance) = tables(built.mean().len());
    assert_eq!(built.mean(), mean, "mean");
    assert_eq!(built.covariance(), covariance, "covariance");
}

/// Panics when the Gaussian or the reading is not that of the formulas.
fn check_read((after, s, value, reading): (Gaussian, usize, Exact, Reading)) {
    let n = after.mean().len();
    let residual = value - q(s, 1);
    for i in 0..n {
        let gain = entry(i, s) / entry(s, s);
        assert_eq!(
            after.mean()[i],
            q(i, 1) + &gain * &residual,
            "mean {i} of {n}"
        );
        for j in 0..n {
            assert_eq!(
                after.covariance()[i * n + j],
                entry(i, j) - &gain * entry(s, j),
                "covariance ({i}, {j}) of {n}"
            );
        }
    }
    assert_eq!(reading.residual, residual, "residual");
    assert_eq!(reading.variance, entry(s, s), "variance");
}

/// Panics when `variance` is not that of the formula at the coordinate 0.
fn check_variance_after((before, s, _, variance): (Gaussian, usize, Exact, Exact)) {
    assert_eq!(
        variance,
        entry(0, 0) - entry(0, s) * entry(s, 0) / entry(s, s),
        "variance of the coordinate 0 of {}",
        before.mean().len()
    );
}

#[library_benchmark(setup = tables, teardown = check_new)]
#[bench::n6(6)]
#[bench::n12(12)]
#[bench::n24(24)]
fn new((mean, covariance): (Vec<Exact>, Vec<Exact>)) -> Gaussian {
    Gaussian::new(mean, covariance).expect("invariant: the covariance is positive definite")
}

#[library_benchmark(setup = reading, teardown = check_read)]
#[bench::n6(6)]
#[bench::n12(12)]
#[bench::n24(24)]
fn read(
    (mut gaussian, index, value): (Gaussian, usize, Exact),
) -> (Gaussian, usize, Exact, Reading) {
    let reading = gaussian
        .read(index, &value)
        .expect("invariant: the variance of the coordinate is 1");
    (gaussian, index, value, reading)
}

#[library_benchmark(setup = reading, teardown = check_variance_after)]
#[bench::n6(6)]
#[bench::n12(12)]
#[bench::n24(24)]
fn variance_after(
    (gaussian, index, value): (Gaussian, usize, Exact),
) -> (Gaussian, usize, Exact, Exact) {
    let variance = gaussian
        .variance_after(index, 0)
        .expect("invariant: the variance of the coordinate is 1");
    (gaussian, index, value, variance)
}

library_benchmark_group!(
    name = gaussian_calls,
    benchmarks = [new, read, variance_after]
);
main!(library_benchmark_groups = gaussian_calls);
