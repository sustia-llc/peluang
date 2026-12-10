//! `prob::sum_with`: the parallel and sequential branches agree on exact
//! rational term vectors across the `PAR_THRESHOLD` boundary. `prob::sum`
//! over unit terms records at least one add at `PAR_THRESHOLD - 1` and at
//! `PAR_THRESHOLD` terms, runs no add on a rayon worker at the first and at
//! least one at the second. Outside a rayon pool, `prob::sum` and
//! `prob::sum_with(_, true)` at `PAR_THRESHOLD` terms and
//! `prob::sum_with(_, true)` at 2 terms run exactly one add off a worker, the
//! last add, on the calling thread; `prob::sum_with(_, true)` at 1 term runs
//! every add on the calling thread. `Compose::compose`, `Kernel::marginal_fst`,
//! `Kernel::marginal_snd`, `Kernel::marginal` and `expectation::expectation`
//! run no add on a rayon worker when the summed object has `PAR_THRESHOLD - 1`
//! elements and at least one at `PAR_THRESHOLD`. `expectation::expectation` of
//! a state on `n` outcomes, for `n` of `PAR_THRESHOLD` and
//! `3 * PAR_THRESHOLD + 7`, with the `Exact` weight `(y + 1) / (n (n + 1) / 2)`
//! at outcome `y` and values of both signs, equals the sequential fold of the
//! products.

#![cfg(feature = "parallel")]

mod common;
mod probe;

mod exact {
    use crate::common::telescoping;
    use peluang::error::Result;
    use peluang::expectation::expectation;
    use peluang::finset::FinObj;
    use peluang::kernel::Kernel;
    use peluang::prob::{Exact, PAR_THRESHOLD, Prob, sum_with};

    #[test]
    fn expectation_equals_the_sequential_fold_at_and_above_threshold() -> Result<()> {
        for n in [PAR_THRESHOLD, 3 * PAR_THRESHOLD + 7] {
            let total = n * (n + 1) / 2;
            let weights: Vec<Exact> = (0..n)
                .map(|y| Exact::new((y + 1).into(), total.into()))
                .collect();
            let values: Vec<Exact> = (0..n)
                .map(|y| {
                    let size = i64::try_from(y + 1).expect("invariant: test sizes fit in i64");
                    let signed = if y % 2 == 0 { size } else { -size };
                    Exact::new(signed.into(), 3.into())
                })
                .collect();
            let fold = weights
                .iter()
                .zip(&values)
                .fold(Exact::zero(), |acc, (weight, value)| acc + weight * value);
            let state = Kernel::state(FinObj::new(n), weights)?;
            let got = expectation(&state, &values)?;
            assert!(
                got == [fold.clone()],
                "expectation over {n} outcomes: expected the one entry {fold}, the sequential \
                 fold, observed {got:?}"
            );
        }
        Ok(())
    }

    #[test]
    fn sum_with_branches_agree() {
        for n in [
            0,
            1,
            PAR_THRESHOLD - 1,
            PAR_THRESHOLD,
            3 * PAR_THRESHOLD + 7,
        ] {
            let terms = telescoping(n);
            let par = sum_with(&terms, true);
            let seq = sum_with(&terms, false);
            assert_eq!(
                par, seq,
                "n = {n}: parallel sum {par} != sequential sum {seq}"
            );
        }
    }

    #[test]
    fn sum_with_empty_is_zero() {
        let par = sum_with::<Exact>(&[], true);
        let seq = sum_with::<Exact>(&[], false);
        assert_eq!(par, Exact::zero(), "parallel sum of [] = {par}, expected 0");
        assert_eq!(
            seq,
            Exact::zero(),
            "sequential sum of [] = {seq}, expected 0"
        );
    }
}

mod dispatch {
    use std::collections::BTreeSet;

    use peluang::error::Result;
    use peluang::expectation::expectation;
    use peluang::finset::FinObj;
    use peluang::kernel::Kernel;
    use peluang::markov::Compose;
    use peluang::prob::{PAR_THRESHOLD, sum, sum_with};

    use crate::probe::{
        AddLog, ROUTES, add_sites, names, off_worker, point_mass, thread_name, unit_terms,
    };

    /// Runs `sum` over `len` unit terms; whether any `add` ran on a rayon
    /// worker. Panics when no `add` was recorded.
    fn sum_ran_on_worker(len: usize) -> bool {
        let sites = add_sites(len, sum);
        assert!(
            !sites.is_empty(),
            "sum over {len} terms: expected a non-empty record, observed {sites:?}"
        );
        sites.iter().any(|site| site.on_worker)
    }

    /// Clears `log`, runs `op`; whether any `add` ran on a rayon worker.
    fn ran_on_worker<T>(log: &AddLog, op: impl FnOnce() -> Result<T>) -> Result<bool> {
        log.lock().unwrap().clear();
        op()?;
        let sites = log.lock().unwrap();
        assert!(
            !sites.is_empty(),
            "expected a non-empty record, observed {sites:?}"
        );
        Ok(sites.iter().any(|site| site.on_worker))
    }

    /// `(on a worker below PAR_THRESHOLD, on a worker at PAR_THRESHOLD)`.
    fn dispatch(op: impl Fn(&AddLog, usize) -> Result<bool>) -> Result<(bool, bool)> {
        let log = AddLog::default();
        Ok((op(&log, PAR_THRESHOLD - 1)?, op(&log, PAR_THRESHOLD)?))
    }

    #[test]
    fn compose_dispatches_at_threshold() -> Result<()> {
        let observed = dispatch(|log, m| {
            let middle = FinObj::new(m);
            let f = point_mass(log, middle.clone())?;
            let (units, _) = unit_terms(log, m);
            let g = Kernel::new(middle, FinObj::unit(), units)?;
            ran_on_worker(log, || f.compose(&g))
        })?;
        assert_eq!(
            observed,
            (false, true),
            "expected no worker add below PAR_THRESHOLD and one at it, observed on the left"
        );
        Ok(())
    }

    #[test]
    fn marginal_fst_dispatches_at_threshold() -> Result<()> {
        let observed = dispatch(|log, m| {
            let (x, y) = (FinObj::new(2), FinObj::new(m));
            let joint = point_mass(log, x.tensor(&y)?)?;
            ran_on_worker(log, || joint.marginal_fst(&x, &y))
        })?;
        assert_eq!(
            observed,
            (false, true),
            "expected no worker add below PAR_THRESHOLD and one at it, observed on the left"
        );
        Ok(())
    }

    #[test]
    fn marginal_snd_dispatches_at_threshold() -> Result<()> {
        let observed = dispatch(|log, m| {
            let (x, y) = (FinObj::new(m), FinObj::new(2));
            let joint = point_mass(log, x.tensor(&y)?)?;
            ran_on_worker(log, || joint.marginal_snd(&x, &y))
        })?;
        assert_eq!(
            observed,
            (false, true),
            "expected no worker add below PAR_THRESHOLD and one at it, observed on the left"
        );
        Ok(())
    }

    #[test]
    fn marginal_dispatches_at_threshold() -> Result<()> {
        let observed = dispatch(|log, m| {
            let (x, y) = (FinObj::new(m), FinObj::new(2));
            let joint = point_mass(log, x.tensor(&y)?)?;
            ran_on_worker(log, || joint.marginal(&[1]))
        })?;
        assert_eq!(
            observed,
            (false, true),
            "expected no worker add below PAR_THRESHOLD and one at it, observed on the left"
        );
        Ok(())
    }

    #[test]
    fn expectation_dispatches_at_threshold() -> Result<()> {
        let observed = dispatch(|log, m| {
            let state = point_mass(log, FinObj::new(m))?;
            let (values, _) = unit_terms(log, m);
            ran_on_worker(log, || expectation(&state, &values))
        })?;
        assert_eq!(
            observed,
            (false, true),
            "expected no worker add below PAR_THRESHOLD and one at it, observed on the left"
        );
        Ok(())
    }

    #[test]
    fn sum_below_threshold_runs_sequentially() {
        let len = PAR_THRESHOLD - 1;
        let on_worker = sum_ran_on_worker(len);
        assert!(
            !on_worker,
            "sum over {len} terms (< PAR_THRESHOLD = {PAR_THRESHOLD}): expected no add on a rayon worker, observed on_worker = {on_worker}"
        );
    }

    #[test]
    fn sum_at_threshold_runs_on_rayon() {
        let len = PAR_THRESHOLD;
        let on_worker = sum_ran_on_worker(len);
        assert!(
            on_worker,
            "sum over {len} terms (= PAR_THRESHOLD): expected an add on a rayon worker, observed on_worker = {on_worker}"
        );
    }

    #[test]
    fn sum_outside_pool_combines_on_caller() {
        for (route, reduce) in ROUTES {
            let observed = off_worker(&add_sites(PAR_THRESHOLD, reduce));
            assert_eq!(
                observed,
                (1, BTreeSet::from([thread_name()]), true),
                "{route} over {PAR_THRESHOLD} terms: expected one add off a worker, on the calling thread, as the last record, observed (adds off a worker, their thread names, last record off a worker) on the left"
            );
        }
    }

    #[test]
    fn sum_with_two_terms_combines_on_caller() {
        let sites = add_sites(2, |terms| sum_with(terms, true));
        assert!(
            sites.iter().any(|site| site.on_worker),
            "sum_with over 2 terms: expected at least one add on a worker, observed {sites:?}"
        );
        assert_eq!(
            off_worker(&sites),
            (1, BTreeSet::from([thread_name()]), true),
            "sum_with over 2 terms: expected one add off a worker, on the calling thread, as the last record, observed (adds off a worker, their thread names, last record off a worker) on the left"
        );
    }

    #[test]
    fn sum_with_one_term_stays_on_caller() {
        let sites = add_sites(1, |terms| sum_with(terms, true));
        let on_worker = sites.iter().filter(|site| site.on_worker).count();
        let all_names = names(&sites, |_| true);
        assert!(
            !sites.is_empty(),
            "sum_with over 1 term: expected a non-empty record, observed {sites:?}"
        );
        assert_eq!(
            (on_worker, all_names),
            (0, BTreeSet::from([thread_name()])),
            "sum_with over 1 term: expected no add on a worker and every name the caller, observed (adds on a worker, thread names) on the left"
        );
    }
}
