//! Canonical integration tests. On `Exact` weights in every feature lane: the
//! `Prob` trait (law verification, checked division, normalization and the
//! default body of `Prob::approx_eq_scaled`), the rejections of each `Kernel`
//! constructor and operation, `Kernel::approx_eq`,
//! composition and tensor at literals, `is_deterministic`, `is_independent` at
//! a two-input kernel and at a 3×2 state, the rejection of a
//! wrong split by `is_independent` and of misaligned domains by
//! `cond_indep_form`, the rejections of `Kernel::select`,
//! `cond_indep_asym_form` and `is_cond_independent_asym` in their order,
//! `Kernel::select` at an empty domain and at the empty list, the rejections
//! of `GsDiagram::validate` and `GsDiagram::d_separates` and their order,
//! `GsDiagram::is_causal_model` and `GsDiagram::is_pure_bloom` at five
//! diagrams, `GsDiagram::box_order` at literals, the rejections of
//! `GsDiagram::box_order`, `GsDiagram::interp_in_order` and
//! `GsDiagram::interp` and their order, `GsDiagram::interp` at literals and
//! against a sum of products over the elements of all wires, the `Display`
//! texts of `Error::NotAFactorList` and of the
//! diagram errors, results across `PAR_THRESHOLD`, size
//! errors, the post's eq. (9), and the rejections of `rollout::trajectory`,
//! `Kernel::from_states`, `rollout::table`, `expectation::expectation` and
//! `filter::step`, each with its fields and in the order of its tests, and
//! `rollout::table` with no policy returning the kernel with no column on a
//! model that it rejects with `Error::NotAState` under one policy. In every
//! feature lane: the `FinObj` object laws and rejections, and on weights with
//! a left-projection `add`, `verify_prob_axioms` returning
//! `AxiomViolation { law: "add_comm" }`, `bayesian_inverse` returning
//! `Error::NoUniformWeight`, and `filter::step` returning
//! `Error::NoUniformWeight` and, on inputs that also fail a test before it,
//! the error of that test. On `f64` weights
//! under `f64-prob`: the `Prob` trait,
//! `Kernel::approx_eq`, the input tests of `Kernel::new`, worked `compose`,
//! `tensor`, marginals and `is_deterministic` under `Kernel::approx_eq`,
//! `is_independent` under `Prob::approx_eq`, `Prob::approx_eq_scaled` on `f64`
//! weights, `is_cond_independent_state` at a `w` of mass `1e-6` and at a `w`
//! of mass `5e-171 + 5e-171` under `Prob::approx_eq_scaled`,
//! `bayesian_inverse`,
//! `is_bayesian_inverse`, `is_state_preserving` and `is_as_deterministic`,
//! and `expectation::expectation`: values of both signs against a fold of the
//! products under `Prob::approx_eq_scaled`, `Error::NotFinite` with the index
//! of a NaN, of `+∞` and of `−∞`, and a slice of finite values.

mod common;
#[path = "formalization_lean/fixtures.rs"]
mod fixtures;

mod rejection {
    use std::fmt::Debug;

    use peluang::bayes::bayesian_inverse;
    use peluang::error::{Error, Result};
    use peluang::expectation::expectation;
    use peluang::filter::step;
    use peluang::finset::FinObj;
    use peluang::kernel::Kernel;
    use peluang::prob::{Exact, Prob, verify_prob_axioms};
    use peluang::rollout::{ModelRefs, table, trajectory};

    /// The state on `[card]` with weight 1 at output 0.
    fn state(card: usize) -> Result<Kernel<Exact>> {
        Kernel::from_fn(FinObj::unit(), FinObj::new(card), |_| 0)
    }

    /// The kernel `[dom] → [cod]` sending each input to output 0.
    fn constant(dom: usize, cod: usize) -> Result<Kernel<Exact>> {
        Kernel::from_fn(FinObj::new(dom), FinObj::new(cod), |_| 0)
    }

    /// Asserts `got` is `Error::StateCount` with the two fields, naming `call`.
    #[track_caller]
    fn assert_state_count<T: Debug>(call: &str, got: &Result<T>, expected: usize, found: usize) {
        assert!(
            matches!(got, Err(Error::StateCount { expected: e, found: f })
                if *e == expected && *f == found),
            "{call}: expected StateCount {{ expected: {expected}, found: {found} }}, observed \
             {got:?}"
        );
    }

    /// Asserts `got` is `Error::NotAState` with the domain `[card]`, naming
    /// `call`.
    #[track_caller]
    fn assert_not_a_state<T: Debug>(call: &str, got: &Result<T>, card: usize) {
        let expected = FinObj::new(card);
        assert!(
            matches!(got, Err(Error::NotAState { domain }) if *domain == expected),
            "{call}: expected NotAState {{ domain: {expected:?} }}, observed {got:?}"
        );
    }

    /// Asserts `got` is `Error::NotComposable` with the codomain `[cod]` and
    /// the domain `[dom]`, naming `call`.
    #[track_caller]
    fn assert_not_composable<T: Debug>(call: &str, got: &Result<T>, cod: usize, dom: usize) {
        let (cod, dom) = (FinObj::new(cod), FinObj::new(dom));
        assert!(
            matches!(got, Err(Error::NotComposable { codomain, domain })
                if *codomain == cod && *domain == dom),
            "{call}: expected NotComposable {{ codomain: {cod:?}, domain: {dom:?} }}, observed \
             {got:?}"
        );
    }

    /// Asserts `got` is `Error::NotParallel` with `fst` the pair of
    /// `FinObj::unit()` and `[fst]` and `snd` the pair of `FinObj::unit()`
    /// and `[snd]`, naming `call`.
    #[track_caller]
    fn assert_not_parallel<T: Debug>(call: &str, got: &Result<T>, fst: usize, snd: usize) {
        let fst = (FinObj::unit(), FinObj::new(fst));
        let snd = (FinObj::unit(), FinObj::new(snd));
        assert!(
            matches!(got, Err(Error::NotParallel { fst: a, snd: b }) if **a == fst && **b == snd),
            "{call}: expected NotParallel {{ fst: {fst:?}, snd: {snd:?} }}, observed {got:?}"
        );
    }

    #[test]
    fn trajectory_rejects_the_first_step_that_does_not_compose() -> Result<()> {
        let start = state(2)?;
        let (to_three, on_two, on_four) = (constant(2, 3)?, constant(2, 2)?, constant(4, 4)?);
        assert_not_composable(
            "trajectory(I → [2], [[4] → [4]])",
            &trajectory(&start, &[&on_four]),
            2,
            4,
        );
        assert_not_composable(
            "trajectory(I → [2], [[2] → [2], [2] → [3], [2] → [2], [4] → [4]])",
            &trajectory(&start, &[&on_two, &to_three, &on_two, &on_four]),
            3,
            2,
        );
        Ok(())
    }

    #[test]
    fn from_states_rejects_each_input_in_order() -> Result<()> {
        let (index, cod) = (FinObj::new(3), FinObj::new(3));
        let (good, short, not_a_state) = (state(3)?, state(2)?, constant(2, 2)?);
        let from = |states: &[Kernel<Exact>]| Kernel::from_states(&index, &cod, states);

        assert_state_count(
            "from_states([3], [3], two kernels [2] → [2])",
            &from(&[not_a_state.clone(), not_a_state.clone()]),
            3,
            2,
        );
        assert_not_a_state(
            "from_states([3], [3], [I → [3], [2] → [2], I → [2]])",
            &from(&[good.clone(), not_a_state.clone(), short.clone()]),
            2,
        );
        assert_not_parallel(
            "from_states([3], [3], [I → [3], I → [2], [2] → [2]])",
            &from(&[good.clone(), short, not_a_state]),
            2,
            3,
        );
        let got = from(&[good.clone(), good.clone(), good]);
        assert!(
            got.is_ok(),
            "from_states([3], [3], three states I → [3]): expected Ok, observed {got:?}"
        );
        Ok(())
    }

    #[test]
    fn table_rejects_each_input_in_order() -> Result<()> {
        let (one, two, three) = (FinObj::new(1), FinObj::new(2), FinObj::new(3));
        let start = state(2)?;
        let steps = [constant(2, 2)?, constant(2, 3)?];
        let (obs, obs_on_three, not_a_state) = (constant(2, 2)?, constant(3, 2)?, constant(2, 2)?);
        let good: ModelRefs<'_, Exact> = (&start, &steps, &obs);
        let no_start: ModelRefs<'_, Exact> = (&not_a_state, &steps, &obs);
        let other_obs: ModelRefs<'_, Exact> = (&start, &steps, &obs_on_three);

        assert_state_count(
            "table([2], [3], [2], one model, two policies)",
            &table(&two, &three, &two, &[no_start], &[&[9], &[]]),
            2,
            1,
        );
        assert_state_count(
            "table([1], [3], [2], one model, two policies)",
            &table(&one, &three, &two, &[no_start], &[&[9], &[]]),
            3,
            2,
        );
        assert_not_a_state(
            "table, a start [2] → [2] under the policies [9] and []",
            &table(&one, &two, &two, &[no_start], &[&[9], &[]]),
            2,
        );
        let got = table(&one, &one, &two, &[good], &[&[0, 2, 1, 0]]);
        assert!(
            matches!(
                got,
                Err(Error::NoSuchAction {
                    action: 2,
                    actions: 2
                })
            ),
            "table, the policy [0, 2, 1, 0] over two transitions: expected NoSuchAction {{ \
             action: 2, actions: 2 }}, observed {got:?}"
        );
        assert_not_composable(
            "table, the policy [1, 0, 2] with the transitions [2] → [2] and [2] → [3]",
            &table(&one, &one, &two, &[good], &[&[1, 0, 2]]),
            3,
            2,
        );
        assert_not_composable(
            "table, the policy [1] with the observation kernel [2] → [2]",
            &table(&one, &one, &two, &[good], &[&[1]]),
            3,
            2,
        );
        assert_not_composable(
            "table, the policy [] with the observation kernel [3] → [2]",
            &table(&one, &one, &three, &[other_obs], &[&[]]),
            2,
            3,
        );
        assert_not_parallel(
            "table, the observation kernel [2] → [2] and the outcomes [3]",
            &table(&one, &one, &three, &[good], &[&[0]]),
            2,
            3,
        );
        let got = table(&two, &two, &two, &[good, no_start], &[&[], &[2]]);
        assert!(
            matches!(
                got,
                Err(Error::NoSuchAction {
                    action: 2,
                    actions: 2
                })
            ),
            "table, the policy [2] at the pair (0, 1) and a start [2] → [2] at the pair (1, 0): \
             expected NoSuchAction {{ action: 2, actions: 2 }}, observed {got:?}"
        );
        let got = table(&one, &two, &two, &[good], &[&[2], &[1, 0]]);
        assert!(
            matches!(
                got,
                Err(Error::NoSuchAction {
                    action: 2,
                    actions: 2
                })
            ),
            "table, one model, the policy [2] at the pair (0, 0) and the policy [1, 0] at the pair \
             (0, 1): expected NoSuchAction {{ action: 2, actions: 2 }}, observed {got:?}"
        );
        assert_not_composable(
            "table, one model, the policy [1, 0] at the pair (0, 0) and the policy [2] at the pair \
             (0, 1)",
            &table(&one, &two, &two, &[good], &[&[1, 0], &[2]]),
            3,
            2,
        );
        let got = table(&one, &two, &two, &[good], &[&[], &[0, 0]]);
        assert!(
            got.is_ok(),
            "table, one model and the policies [] and [0, 0]: expected Ok, observed {got:?}"
        );
        Ok(())
    }

    /// With one model of the start `[2] → [2]`, the transitions `[2] → [2]`
    /// and `[2] → [3]` and the observation kernel `[3] → [2]`, and the
    /// outcomes `[3]`: `table` on the `policies_obj` `[0]` and no policy
    /// returns the kernel `[1] ⊗ [0] → [3]` with no column, and on the
    /// `policies_obj` `[1]` and the policy `[9]` it returns
    /// `Error::NotAState`.
    #[test]
    fn table_with_no_policy_tests_no_model() -> Result<()> {
        let (zero, one, three) = (FinObj::new(0), FinObj::new(1), FinObj::new(3));
        let steps = [constant(2, 2)?, constant(2, 3)?];
        let (not_a_state, obs_on_three) = (constant(2, 2)?, constant(3, 2)?);
        let model: ModelRefs<'_, Exact> = (&not_a_state, &steps, &obs_on_three);

        let expected = Kernel::<Exact>::new(one.tensor(&zero)?, three.clone(), Vec::new())?;
        let got = table(&one, &zero, &three, &[model], &[]);
        assert!(
            got.as_ref().is_ok_and(|kernel| *kernel == expected),
            "table, a start [2] → [2] and an observation kernel [3] → [2] under no policy: \
             expected {expected:?}, observed {got:?}"
        );
        assert_not_a_state(
            "table, a start [2] → [2] and an observation kernel [3] → [2] under the policy [9]",
            &table(&one, &one, &three, &[model], &[&[9]]),
            2,
        );
        Ok(())
    }

    /// Asserts `got` is `Error::NoSuchObservation` with the two fields, naming
    /// `call`.
    #[track_caller]
    fn assert_no_such_observation<T: Debug>(
        call: &str,
        got: &Result<T>,
        observation: usize,
        observations: usize,
    ) {
        assert!(
            matches!(got, Err(Error::NoSuchObservation { observation: o, observations: n })
                if *o == observation && *n == observations),
            "{call}: expected NoSuchObservation {{ observation: {observation}, observations: \
             {observations} }}, observed {got:?}"
        );
    }

    /// With `prior = I → [2]`, `f = [2] → [3]`, `g = [3] → [2]` and the
    /// observation 0, `step` returns `Ok`. Each of its four tests fails on
    /// one change of these inputs: the prior `[2] → [2]`, the prior
    /// `I → [4]`, the observation kernel `[5] → [2]`, the observation 2. On
    /// each pair of these changes, `step` returns the error of the test that
    /// comes first.
    #[test]
    fn step_rejects_each_input_in_order() -> Result<()> {
        let (prior, f, g) = (state(2)?, constant(2, 3)?, constant(3, 2)?);
        let (not_a_state, far, wide) = (constant(2, 2)?, state(4)?, constant(5, 2)?);
        let both = constant(4, 4)?;
        assert_not_a_state(
            "step([2] → [2], f, g, 0)",
            &step(&not_a_state, &f, &g, 0),
            2,
        );
        assert_not_composable("step(I → [4], f, g, 0)", &step(&far, &f, &g, 0), 4, 2);
        assert_not_composable(
            "step(prior, f, [5] → [2], 0)",
            &step(&prior, &f, &wide, 0),
            3,
            5,
        );
        assert_no_such_observation("step(prior, f, g, 2)", &step(&prior, &f, &g, 2), 2, 2);

        assert_not_a_state(
            "step([4] → [4], f, g, 0), not a state and not composable with f",
            &step(&both, &f, &g, 0),
            4,
        );
        assert_not_a_state(
            "step([2] → [2], f, [5] → [2], 0)",
            &step(&not_a_state, &f, &wide, 0),
            2,
        );
        assert_not_a_state(
            "step([2] → [2], f, g, 2)",
            &step(&not_a_state, &f, &g, 2),
            2,
        );
        assert_not_composable(
            "step(I → [4], f, [5] → [2], 0)",
            &step(&far, &f, &wide, 0),
            4,
            2,
        );
        assert_not_composable("step(I → [4], f, g, 2)", &step(&far, &f, &g, 2), 4, 2);
        assert_not_composable(
            "step(prior, f, [5] → [2], 2)",
            &step(&prior, &f, &wide, 2),
            3,
            5,
        );
        let got = step(&prior, &f, &g, 0);
        assert!(
            got.is_ok(),
            "step(I → [2], [2] → [3], [3] → [2], 0): expected Ok, observed {got:?}"
        );
        Ok(())
    }

    #[test]
    fn expectation_rejects_a_value_slice_of_another_length() -> Result<()> {
        let f = constant(2, 3)?;
        let one = Exact::one();
        for found in [2, 4] {
            let got = expectation(&f, &vec![one.clone(); found]);
            assert!(
                matches!(got, Err(Error::ValueLength { expected: 3, found: f }) if f == found),
                "expectation([2] → [3], {found} values): expected ValueLength {{ expected: 3, \
                 found: {found} }}, observed {got:?}"
            );
        }
        let got = expectation(&f, &[one.clone(), one.clone(), one]);
        assert!(
            matches!(&got, Ok(entries) if entries.len() == 2),
            "expectation([2] → [3], 3 values): expected Ok of 2 entries, observed {got:?}"
        );
        Ok(())
    }

    /// Exact weights whose `add` is left projection: associative, with `zero`
    /// as right identity, non-commutative.
    #[derive(Clone, Debug, PartialEq)]
    struct LeftProj(Exact);

    impl Prob for LeftProj {
        fn zero() -> Self {
            LeftProj(Exact::zero())
        }

        fn one() -> Self {
            LeftProj(Exact::one())
        }

        fn add(&self, _other: &Self) -> Self {
            self.clone()
        }

        fn mul(&self, other: &Self) -> Self {
            LeftProj(self.0.mul(&other.0))
        }

        fn div_checked(&self, other: &Self) -> Option<Self> {
            self.0.div_checked(&other.0).map(LeftProj)
        }

        fn is_nonneg(&self) -> bool {
            self.0.is_nonneg()
        }

        fn approx_eq(&self, other: &Self) -> bool {
            self.0.approx_eq(&other.0)
        }
    }

    #[test]
    fn verify_prob_axioms_rejects_noncommutative_add() {
        let a = LeftProj(Exact::new(7.into(), 10.into()));
        let b = LeftProj(Exact::new(3.into(), 10.into()));
        let c = LeftProj(Exact::new(1.into(), 2.into()));
        let got = verify_prob_axioms(&a, &b, &c);
        assert!(
            matches!(got, Err(Error::AxiomViolation { law: "add_comm" })),
            "expected Err(AxiomViolation {{ law: \"add_comm\" }}) on left-projection add, got {got:?}"
        );
    }

    /// On `LeftProj` weights, `bayesian_inverse` of the point state at 0 of
    /// `[3]` and the constant kernel `[3] → [2]` at 0 returns
    /// `Error::NoUniformWeight { card: 3 }`.
    #[test]
    fn bayesian_inverse_reports_no_uniform_weight_on_left_projection_add() -> Result<()> {
        let (x, y) = (FinObj::new(3), FinObj::new(2));
        let p = Kernel::<LeftProj>::from_fn(FinObj::unit(), x.clone(), |_| 0)?;
        let f = Kernel::<LeftProj>::from_fn(x, y, |_| 0)?;
        let got = bayesian_inverse(&p, &f);
        assert!(
            matches!(got, Err(Error::NoUniformWeight { card: 3 })),
            "bayesian_inverse(point at 0 of [3], constant 0 : [3] → [2]) on left-projection add: \
             expected Err(NoUniformWeight {{ card: 3 }}), observed {got:?}"
        );
        Ok(())
    }

    /// On `LeftProj` weights, with `prior` the point at 0 of `[2]`, `f` and
    /// `g` the constant kernels `[2] → [3]` and `[3] → [2]` at 0, and the
    /// observation 1, whose weights sum to 0: `step` returns
    /// `Error::NoUniformWeight { card: 3 }`. With the prior on the domain
    /// `[1]` it returns `Error::NotAState`, with the prior `I → [3]`
    /// `Error::NotComposable`, and with `g` on the domain `[4]`
    /// `Error::NotComposable`.
    #[test]
    fn step_reports_no_uniform_weight_after_its_tests_on_left_projection_add() -> Result<()> {
        let unit = FinObj::unit();
        let on =
            |dom: FinObj, cod: usize| Kernel::<LeftProj>::from_fn(dom, FinObj::new(cod), |_| 0);
        let (prior, f, g) = (
            on(unit.clone(), 2)?,
            on(FinObj::new(2), 3)?,
            on(FinObj::new(3), 2)?,
        );
        let got = step(&prior, &f, &g, 1);
        assert!(
            matches!(got, Err(Error::NoUniformWeight { card: 3 })),
            "step(point at 0 of [2], constant 0 : [2] → [3], constant 0 : [3] → [2], 1) on \
             left-projection add: expected Err(NoUniformWeight {{ card: 3 }}), observed {got:?}"
        );
        let (one_domain, far, wide) =
            (on(FinObj::new(1), 2)?, on(unit, 3)?, on(FinObj::new(4), 2)?);
        assert_not_a_state(
            "step([1] → [2], f, g, 1) on left-projection add",
            &step(&one_domain, &f, &g, 1),
            1,
        );
        assert_not_composable(
            "step(I → [3], f, g, 1) on left-projection add",
            &step(&far, &f, &g, 1),
            3,
            2,
        );
        assert_not_composable(
            "step(prior, f, [4] → [2], 1) on left-projection add",
            &step(&prior, &f, &wide, 1),
            3,
            4,
        );
        Ok(())
    }
}

mod exact {
    use crate::common::{closed_form, telescoping};
    use crate::fixtures::r;
    use peluang::error::Error;
    use peluang::prob::{Exact, PAR_THRESHOLD, Prob, sum, verify_prob_axioms};

    #[test]
    fn verify_prob_axioms_holds_on_nonzero_triple() {
        let (a, b, c) = (r(7, 10), r(3, 10), r(1, 2));
        let got = verify_prob_axioms(&a, &b, &c);
        assert!(
            got.is_ok(),
            "expected Ok(()) on (7/10, 3/10, 1/2), got {got:?}"
        );
    }

    #[test]
    fn verify_prob_axioms_holds_with_zero_sample() {
        let (a, b, c) = (r(0, 1), r(1, 1), r(2, 3));
        let got = verify_prob_axioms(&a, &b, &c);
        assert!(got.is_ok(), "expected Ok(()) on (0, 1, 2/3), got {got:?}");
    }

    #[test]
    fn axiom_violation_displays_law() {
        let err = Error::AxiomViolation { law: "add_comm" };
        let shown = err.to_string();
        assert_eq!(
            shown, "Prob axiom violated: add_comm",
            "expected Display to name the law, got {shown:?}"
        );
    }

    #[test]
    fn div_checked_by_zero_is_none() {
        let got = r(3, 5).div_checked(&Exact::zero());
        assert_eq!(got, None, "expected None for 3/5 ÷ 0, got {got:?}");
    }

    #[test]
    fn div_checked_rain_given_cold() {
        let got = r(3, 5).div_checked(&r(4, 5));
        let want = Some(r(3, 4));
        assert_eq!(got, want, "expected 3/5 ÷ 4/5 = Some(3/4), got {got:?}");
    }

    #[test]
    fn is_normalized_true_on_complementary_pair() {
        let got = Exact::is_normalized([r(7, 10), r(3, 10)]);
        assert!(got, "expected [7/10, 3/10] normalized (sum 1), got {got}");
    }

    #[test]
    fn is_normalized_false_when_sum_exceeds_one() {
        let got = Exact::is_normalized([r(7, 10), r(3, 10), r(1, 10)]);
        assert!(
            !got,
            "expected [7/10, 3/10, 1/10] not normalized (sum 11/10), got {got}"
        );
    }

    #[test]
    fn is_normalized_false_on_empty() {
        let got = Exact::is_normalized(Vec::<Exact>::new());
        assert!(!got, "expected [] not normalized (sum 0), got {got}");
    }

    #[test]
    fn sum_telescopes_across_threshold() {
        for n in [
            0,
            1,
            PAR_THRESHOLD - 1,
            PAR_THRESHOLD,
            3 * PAR_THRESHOLD + 7,
        ] {
            let got = sum(&telescoping(n));
            let want = closed_form(n);
            assert_eq!(
                got, want,
                "expected sum of 1/((i+1)(i+2)) over i in 0..{n} = {want}, got {got}"
            );
        }
    }

    #[test]
    fn is_nonneg_sign() {
        let pos = r(3, 5).is_nonneg();
        let zero = Exact::zero().is_nonneg();
        let neg = r(-1, 5).is_nonneg();
        assert!(pos, "expected 3/5 nonneg, got {pos}");
        assert!(zero, "expected 0 nonneg, got {zero}");
        assert!(!neg, "expected -1/5 not nonneg, got {neg}");
    }

    #[test]
    fn approx_eq_scaled_default_body_is_approx_eq_at_each_scale() {
        let (big, tiny) = (1_000_000_000_000_000_000, r(1, 1_000_000_000_000_000_000));
        for (name, a, b, scale, expected) in [
            (
                "1/3 against 1/3 at scale 0",
                r(1, 3),
                r(1, 3),
                r(0, 1),
                true,
            ),
            (
                "1/3 + 1/10^18 against 1/3 at scale 10^18",
                r(1, 3) + tiny,
                r(1, 3),
                r(big, 1),
                false,
            ),
        ] {
            let observed = a.approx_eq_scaled(&b, &scale);
            assert_eq!(
                observed, expected,
                "Exact approx_eq_scaled, {name}: expected {expected}, observed {observed}"
            );
        }
    }
}

mod objects {
    use crate::fixtures::labels;
    use peluang::error::{Error, Result};
    use peluang::finset::FinObj;

    #[test]
    fn tensor_is_concatenation() -> Result<()> {
        let (x, y, z) = (FinObj::new(2), labels(&["a", "b", "c"])?, FinObj::new(5));
        let i = FinObj::unit();
        let left = x.tensor(&y)?.tensor(&z)?;
        let right = x.tensor(&y.tensor(&z)?)?;
        assert_eq!(left, right, "expected (X ⊗ Y) ⊗ Z == X ⊗ (Y ⊗ Z)");
        assert_eq!(x.tensor(&i)?, x, "expected X ⊗ I == X");
        assert_eq!(i.tensor(&x)?, x, "expected I ⊗ X == X");
        let observed = (left.card(), left.factors().to_vec());
        let expected = (30, [x.factors(), y.factors(), z.factors()].concat());
        assert_eq!(
            observed, expected,
            "expected card 30 and the factors of X, Y, Z in order, observed on the left"
        );
        Ok(())
    }

    #[test]
    fn one_element_object_is_not_unit() {
        let (one, unit) = (FinObj::new(1), FinObj::unit());
        assert_ne!(one, unit, "expected FinObj::new(1) != FinObj::unit()");
        assert_eq!(
            (one.card(), unit.card()),
            (1, 1),
            "expected card 1 on both, observed on the left"
        );
    }

    #[test]
    fn tensor_overflow_is_too_large() {
        let got = FinObj::new(usize::MAX).tensor(&FinObj::new(2));
        assert!(
            matches!(
                got,
                Err(Error::TooLarge {
                    fst: usize::MAX,
                    snd: 2,
                    source: None
                })
            ),
            "expected TooLarge {{ fst: usize::MAX, snd: 2, source: None }}, observed {got:?}"
        );
    }

    #[test]
    fn labeled_rejects_a_repeat() {
        let got = labels(&["idle", "on", "off", "on", "off"]);
        assert!(
            matches!(&got, Err(Error::DuplicateLabel { label }) if label == "on"),
            "expected DuplicateLabel {{ label: \"on\" }}, observed {got:?}"
        );
    }

    #[test]
    fn labels_are_part_of_identity() -> Result<()> {
        let abc = labels(&["a", "b", "c"])?;
        let xyz = labels(&["x", "y", "z"])?;
        assert_eq!(
            (abc.card(), xyz.card()),
            (3, 3),
            "expected equal cardinalities, observed on the left"
        );
        assert_ne!(abc, xyz, "expected different labels to compare unequal");
        assert_ne!(abc, FinObj::new(3), "expected labels to count against none");
        Ok(())
    }
}

mod diagrams {
    use std::collections::BTreeSet;
    use std::fmt::Debug;

    use peluang::diagram::GsDiagram;
    use peluang::error::{Error, FactorListFault, Result};
    use peluang::finset::FinObj;
    use peluang::kernel::Kernel;
    use peluang::prob::{Exact, Prob};

    use crate::fixtures::{assert_kernel, labels, lit, r};

    /// A diagram from its six fields.
    fn diagram(
        wires: &[usize],
        boxes: &[usize],
        inp: &[&[usize]],
        out: &[&[usize]],
        ins: &[usize],
        outs: &[usize],
    ) -> GsDiagram {
        GsDiagram {
            wires: wires.iter().copied().collect(),
            boxes: boxes.iter().copied().collect(),
            inp: inp.iter().map(|list| list.to_vec()).collect(),
            out: out.iter().map(|list| list.to_vec()).collect(),
            ins: ins.to_vec(),
            outs: outs.to_vec(),
        }
    }

    /// The fork of Fritz–Klingler, Example 25 (i), wires `X = 0`, `Z = 1`,
    /// `Y = 2`, with the global outputs `outs`.
    fn fork(outs: &[usize]) -> GsDiagram {
        diagram(
            &[0, 1, 2],
            &[0, 1, 2],
            &[&[], &[1], &[1]],
            &[&[1], &[0], &[2]],
            &[],
            outs,
        )
    }

    /// Wire 0 from a box with no input, and wires 1 and 2 on a cycle of the
    /// boxes 1 and 2; every wire a global output.
    fn cyclic() -> GsDiagram {
        diagram(
            &[0, 1, 2],
            &[0, 1, 2],
            &[&[], &[2], &[1]],
            &[&[0], &[1], &[2]],
            &[],
            &[0, 1, 2],
        )
    }

    /// Asserts that the `Debug` text of `got` is `expected`, naming `call`.
    #[track_caller]
    fn assert_debug<T: Debug>(call: &str, got: &T, expected: &str) {
        let observed = format!("{got:?}");
        assert_eq!(
            observed, expected,
            "{call}: observed on the left, expected on the right"
        );
    }

    /// A box id not below `inp.len()` has no input wire, and one not below
    /// `out.len()` has no output wire, in `validate` as in the rest of the
    /// module.
    #[test]
    fn validate_reads_a_box_past_the_port_lists_as_portless() {
        let no_inp = GsDiagram {
            wires: [0].into(),
            boxes: [0].into(),
            inp: vec![],
            out: vec![vec![0]],
            ins: vec![],
            outs: vec![0],
        };
        assert_debug("inp = [], box 0", &no_inp.validate(), "Ok(())");
        assert!(
            no_inp.is_causal_model(),
            "inp = [], box 0 producing the output wire 0: is_causal_model observed false, \
             expected true"
        );
        let extra_box = diagram(&[0], &[0, 5], &[&[]], &[&[0]], &[], &[0]);
        assert_debug("box 5 past inp and out", &extra_box.validate(), "Ok(())");
        assert!(
            !extra_box.is_normalized(),
            "box 5 past inp and out: is_normalized observed true, expected false"
        );
        assert_debug(
            "box 5 past inp and out, d_separates([0], [], [])",
            &extra_box.d_separates(&[0], &[], &[]),
            "Err(DiagramNotNormalized { box_id: 5 })",
        );
    }

    #[test]
    fn validate_rejects_a_wire_out_of_the_diagram() {
        let mut d = fork(&[0, 1, 2, 5]);
        assert_debug(
            "fork with outs [0, 1, 2, 5]",
            &d.validate(),
            "Err(WireOutOfDiagram { wire: 5 })",
        );
        d.ins.push(7);
        assert_debug(
            "fork with ins [7] and outs [0, 1, 2, 5]",
            &d.validate(),
            "Err(WireOutOfDiagram { wire: 7 })",
        );
        d.out[2].push(8);
        assert_debug(
            "fork with out[2] = [2, 8], ins [7]",
            &d.validate(),
            "Err(WireOutOfDiagram { wire: 8 })",
        );
        d.inp[1].push(6);
        assert_debug(
            "fork with inp[1] = [1, 6], out[2] = [2, 8]",
            &d.validate(),
            "Err(WireOutOfDiagram { wire: 6 })",
        );
        let both_ports = diagram(&[0], &[0], &[&[9]], &[&[8]], &[], &[]);
        assert_debug(
            "a box with input wire 9 and output wire 8, neither in wires",
            &both_ports.validate(),
            "Err(WireOutOfDiagram { wire: 9 })",
        );
    }

    #[test]
    fn validate_rejects_a_cycle() {
        assert_debug(
            "wires 1 and 2 on a cycle",
            &cyclic().validate(),
            "Err(DiagramCyclic { wire: 1 })",
        );
        let self_loop = diagram(&[0], &[0], &[&[0]], &[&[0]], &[], &[0]);
        assert_debug(
            "a box from wire 0 to wire 0",
            &self_loop.validate(),
            "Err(DiagramCyclic { wire: 0 })",
        );
    }

    #[test]
    fn validate_rejects_a_wire_not_produced_once() {
        let two_producers = diagram(&[0], &[0, 1], &[&[], &[]], &[&[0], &[0]], &[], &[0]);
        assert_debug(
            "two boxes producing wire 0",
            &two_producers.validate(),
            "Err(NotLeftMonogamous { wire: 0, count: 2 })",
        );
        let mut unproduced = fork(&[0, 1, 2]);
        unproduced.wires.insert(3);
        assert_debug(
            "fork with wire 3",
            &unproduced.validate(),
            "Err(NotLeftMonogamous { wire: 3, count: 0 })",
        );
        let mut two_unproduced = fork(&[0, 1, 2]);
        two_unproduced.wires.extend([3, 4]);
        assert_debug(
            "fork with wires 3 and 4",
            &two_unproduced.validate(),
            "Err(NotLeftMonogamous { wire: 3, count: 0 })",
        );
        let input_and_output = diagram(&[0], &[0], &[&[]], &[&[0]], &[0], &[0]);
        assert_debug(
            "wire 0 a global input and a box output",
            &input_and_output.validate(),
            "Err(NotLeftMonogamous { wire: 0, count: 2 })",
        );
    }

    #[test]
    fn d_separates_rejects_a_diagram_not_normalized() {
        assert_debug(
            "fork with outs [1]",
            &fork(&[1]).d_separates(&[1], &[], &[]),
            "Err(DiagramNotNormalized { box_id: 1 })",
        );
    }

    #[test]
    fn d_separates_rejects_a_duplicate_output() {
        assert_debug(
            "fork with outs [0, 1, 2, 1, 0]",
            &fork(&[0, 1, 2, 1, 0]).d_separates(&[0], &[2], &[1]),
            "Err(DuplicateOutput { wire: 1 })",
        );
    }

    #[test]
    fn d_separates_rejects_a_wire_not_an_output() {
        assert_debug(
            "fork with outs [0, 2], z = [1]",
            &fork(&[0, 2]).d_separates(&[0], &[2], &[1]),
            "Err(NotAnOutput { wire: 1 })",
        );
        let d = fork(&[0, 1, 2]);
        for (x, y, z, expected) in [
            (
                &[0, 5][..],
                &[3][..],
                &[4][..],
                "Err(NotAnOutput { wire: 5 })",
            ),
            (&[0], &[3], &[4], "Err(NotAnOutput { wire: 3 })"),
            (&[0], &[2], &[1, 4], "Err(NotAnOutput { wire: 4 })"),
        ] {
            assert_debug(
                &format!("fork.d_separates({x:?}, {y:?}, {z:?})"),
                &d.d_separates(x, y, z),
                expected,
            );
        }
    }

    #[test]
    fn d_separates_rejects_sets_that_meet() {
        let d = fork(&[0, 1, 2]);
        for (x, y, z, expected) in [
            (
                &[0][..],
                &[2][..],
                &[2][..],
                "Err(WireSetsMeet { wire: 2 })",
            ),
            (&[0, 2], &[2], &[1, 0], "Err(WireSetsMeet { wire: 0 })"),
            (&[1], &[1], &[], "Err(WireSetsMeet { wire: 1 })"),
        ] {
            assert_debug(
                &format!("fork.d_separates({x:?}, {y:?}, {z:?})"),
                &d.d_separates(x, y, z),
                expected,
            );
        }
    }

    /// The chain `0 → 1 → 2 → 3`, with the global outputs `outs`.
    fn chain4(outs: &[usize]) -> GsDiagram {
        diagram(
            &[0, 1, 2, 3],
            &[0, 1, 2, 3],
            &[&[], &[0], &[1], &[2]],
            &[&[0], &[1], &[2], &[3]],
            &[],
            outs,
        )
    }

    /// The wires `0`, `1`, `2`, the global inputs `ins` and a box `0` from
    /// the wires `[0, 2]` to the wire `1`; every wire a global output.
    fn with_inputs(ins: &[usize]) -> GsDiagram {
        diagram(&[0, 1, 2], &[0], &[&[0, 2]], &[&[1]], ins, &[0, 1, 2])
    }

    /// Box `0` with no input and the outputs `[0, 1]`, box `1` from `[0]` to
    /// `[2]`, box `2` from `[2]` to `[3, 4, 5]`; every wire a global output.
    fn many_outputs() -> GsDiagram {
        diagram(
            &[0, 1, 2, 3, 4, 5],
            &[0, 1, 2],
            &[&[], &[0], &[2]],
            &[&[0, 1], &[2], &[3, 4, 5]],
            &[],
            &[0, 1, 2, 3, 4, 5],
        )
    }

    #[test]
    fn classical_d_separates_rejects_a_latent_wire() {
        assert_debug(
            "chain 0 → 1 → 2 → 3 with outs [3, 0]",
            &chain4(&[3, 0]).classical_d_separates(&[0], &[3], &[]),
            "Err(NotPureBloom { wire: 1 })",
        );
    }

    #[test]
    fn classical_d_separates_rejects_a_global_input() {
        assert_debug(
            "ins [2, 0]",
            &with_inputs(&[2, 0]).classical_d_separates(&[0], &[1], &[]),
            "Err(GlobalInput { wire: 2 })",
        );
    }

    #[test]
    fn classical_d_separates_rejects_a_box_without_one_output() {
        assert_debug(
            "boxes with 2, 1 and 3 outputs",
            &many_outputs().classical_d_separates(&[0], &[3], &[]),
            "Err(BoxOutputCount { box_id: 0, count: 2 })",
        );
        let mut later = many_outputs();
        later.inp = vec![vec![], vec![], vec![2]];
        later.out = vec![vec![0], vec![1, 2], vec![3, 4, 5]];
        assert_debug(
            "boxes with 1, 2 and 3 outputs",
            &later.classical_d_separates(&[0], &[3], &[]),
            "Err(BoxOutputCount { box_id: 1, count: 2 })",
        );
    }

    #[test]
    fn classical_d_separates_rejects_sets_that_meet() {
        let d = fork(&[0, 1, 2]);
        for (x, y, z, expected) in [
            (
                &[0][..],
                &[2][..],
                &[2][..],
                "Err(WireSetsMeet { wire: 2 })",
            ),
            (&[0, 2], &[2], &[1, 0], "Err(WireSetsMeet { wire: 0 })"),
            (&[1], &[1], &[], "Err(WireSetsMeet { wire: 1 })"),
        ] {
            assert_debug(
                &format!("fork.classical_d_separates({x:?}, {y:?}, {z:?})"),
                &d.classical_d_separates(x, y, z),
                expected,
            );
        }
    }

    #[test]
    fn u_path_joins_each_wire_to_itself() {
        let d = fork(&[0, 1, 2]);
        for wire in [0, 1, 2, 7] {
            assert!(
                d.u_path(wire, wire),
                "fork.u_path({wire}, {wire}): observed false, expected true"
            );
        }
    }

    /// On inputs that fail two checks, the earlier check's error.
    #[test]
    fn diagram_checks_run_in_order() {
        let mut wire_and_cycle = cyclic();
        wire_and_cycle.outs.push(9);
        let mut cycle_and_count = cyclic();
        cycle_and_count.wires.insert(3);
        let mut count_and_normal = fork(&[1]);
        count_and_normal.wires.insert(3);
        let cases = [
            (
                "outs [.., 9], a cycle",
                wire_and_cycle.validate(),
                "Err(WireOutOfDiagram { wire: 9 })",
            ),
            (
                "a cycle, wire 3 not produced",
                cycle_and_count.validate(),
                "Err(DiagramCyclic { wire: 1 })",
            ),
        ];
        for (call, got, expected) in &cases {
            assert_debug(call, got, expected);
        }
        let cases = [
            (
                "wire 3 not produced, not normalized",
                count_and_normal.d_separates(&[1], &[], &[]),
                "Err(NotLeftMonogamous { wire: 3, count: 0 })",
            ),
            (
                "not normalized, outs [1, 1]",
                fork(&[1, 1]).d_separates(&[1], &[], &[]),
                "Err(DiagramNotNormalized { box_id: 1 })",
            ),
            (
                "outs [0, 1, 2, 0], x = [5]",
                fork(&[0, 1, 2, 0]).d_separates(&[5], &[2], &[1]),
                "Err(DuplicateOutput { wire: 0 })",
            ),
            (
                "z = [5], x and y meet",
                fork(&[0, 1, 2]).d_separates(&[0], &[0], &[5]),
                "Err(NotAnOutput { wire: 5 })",
            ),
        ];
        for (call, got, expected) in &cases {
            assert_debug(call, got, expected);
        }
        let mut dup_and_input = with_inputs(&[2, 0]);
        dup_and_input.outs.push(0);
        let mut dup_and_count = many_outputs();
        dup_and_count.outs.push(5);
        let mut latent_and_input = with_inputs(&[2, 0]);
        latent_and_input.outs = vec![1];
        let mut latent_and_count = many_outputs();
        latent_and_count.outs = vec![3, 4, 5];
        let input_and_count = diagram(&[0, 1, 2], &[0], &[&[0]], &[&[1, 2]], &[0], &[0, 1, 2]);
        let cases = [
            (
                "classical, wire 3 not produced, not normalized",
                count_and_normal.classical_d_separates(&[1], &[], &[]),
                "Err(NotLeftMonogamous { wire: 3, count: 0 })",
            ),
            (
                "classical, not normalized, outs [1, 1]",
                fork(&[1, 1]).classical_d_separates(&[1], &[], &[]),
                "Err(DiagramNotNormalized { box_id: 1 })",
            ),
            (
                "classical, outs [3, 0, 3], wires 1 and 2 latent",
                chain4(&[3, 0, 3]).classical_d_separates(&[0], &[3], &[]),
                "Err(DuplicateOutput { wire: 3 })",
            ),
            (
                "classical, outs [0, 1, 2, 0], ins [2, 0]",
                dup_and_input.classical_d_separates(&[0], &[1], &[]),
                "Err(DuplicateOutput { wire: 0 })",
            ),
            (
                "classical, outs [.., 5, 5], box 0 with 2 outputs",
                dup_and_count.classical_d_separates(&[0], &[3], &[]),
                "Err(DuplicateOutput { wire: 5 })",
            ),
            (
                "classical, wires 0 and 2 latent, ins [2, 0]",
                latent_and_input.classical_d_separates(&[1], &[1], &[]),
                "Err(NotPureBloom { wire: 0 })",
            ),
            (
                "classical, wires 0, 1, 2 latent, box 0 with 2 outputs",
                latent_and_count.classical_d_separates(&[3], &[4], &[]),
                "Err(NotPureBloom { wire: 0 })",
            ),
            (
                "classical, ins [0], box 0 with 2 outputs",
                input_and_count.classical_d_separates(&[1], &[2], &[]),
                "Err(GlobalInput { wire: 0 })",
            ),
            (
                "classical, wires 1 and 2 latent, x = [5]",
                chain4(&[3, 0]).classical_d_separates(&[5], &[3], &[]),
                "Err(NotPureBloom { wire: 1 })",
            ),
            (
                "classical, ins [2, 0], x = [5]",
                with_inputs(&[2, 0]).classical_d_separates(&[5], &[1], &[]),
                "Err(GlobalInput { wire: 2 })",
            ),
            (
                "classical, box 0 with 2 outputs, x = [9]",
                many_outputs().classical_d_separates(&[9], &[3], &[]),
                "Err(BoxOutputCount { box_id: 0, count: 2 })",
            ),
            (
                "classical, z = [5], x and y meet",
                fork(&[0, 1, 2]).classical_d_separates(&[0], &[0], &[5]),
                "Err(NotAnOutput { wire: 5 })",
            ),
        ];
        for (call, got, expected) in &cases {
            assert_debug(call, got, expected);
        }
    }

    #[test]
    fn causal_model_and_pure_bloom() {
        let pure = fork(&[0, 1, 2]);
        let with_input = diagram(
            &[0, 1, 2, 3, 4],
            &[0, 1, 2, 3],
            &[&[], &[1], &[1], &[3]],
            &[&[1], &[0], &[2], &[4]],
            &[3],
            &[0, 1, 2, 4],
        );
        let observed = [
            (pure.is_causal_model(), pure.is_pure_bloom()),
            (with_input.is_causal_model(), with_input.is_pure_bloom()),
            (cyclic().is_causal_model(), cyclic().is_pure_bloom()),
            (fork(&[1]).is_causal_model(), fork(&[1]).is_pure_bloom()),
            (
                fork(&[0, 1, 2, 1]).is_causal_model(),
                fork(&[0, 1, 2, 1]).is_pure_bloom(),
            ),
        ];
        let expected = [
            (true, true),
            (true, false),
            (false, false),
            (false, false),
            (false, false),
        ];
        assert_eq!(
            observed, expected,
            "(is_causal_model, is_pure_bloom) of fork, forkInput, a cycle, fork with outs [1], \
             fork with outs [0, 1, 2, 1]: observed on the left"
        );
    }

    /// The DAG models of `n` wires: wires `0..n`, box `i` with output list
    /// `[i]` and, as input list, the increasing list of a subset of `0..i`;
    /// `ins` empty, `outs = [0, …, n − 1]`.
    fn dag_models(n: usize) -> Vec<GsDiagram> {
        let mut models = vec![GsDiagram {
            wires: (0..n).collect(),
            boxes: (0..n).collect(),
            inp: Vec::new(),
            out: (0..n).map(|i| vec![i]).collect(),
            ins: Vec::new(),
            outs: (0..n).collect(),
        }];
        for i in 0..n {
            models = models
                .into_iter()
                .flat_map(|d| {
                    (0..1_usize << i).map(move |mask| {
                        let mut longer = d.clone();
                        longer
                            .inp
                            .push((0..i).filter(|j| mask >> j & 1 == 1).collect());
                        longer
                    })
                })
                .collect();
        }
        models
    }

    /// Every sublist of `list`, in its order.
    fn sublists(list: &[usize]) -> Vec<Vec<usize>> {
        (0..1_usize << list.len())
            .map(|mask| {
                list.iter()
                    .enumerate()
                    .filter(|(i, _)| mask >> i & 1 == 1)
                    .map(|(_, &wire)| wire)
                    .collect()
            })
            .collect()
    }

    /// The wire ids `u` with a chain of zero or more arrows from `a` to `u`,
    /// an arrow `A → C` being a box of `boxes` with `A` among its input wires
    /// and `C` among its output wires.
    fn reach_from(d: &GsDiagram, a: usize) -> BTreeSet<usize> {
        let mut reached = BTreeSet::from([a]);
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &d.boxes {
                let inputs = d.inp.get(b).map_or(&[][..], Vec::as_slice);
                let outputs = d.out.get(b).map_or(&[][..], Vec::as_slice);
                if inputs.iter().any(|w| reached.contains(w)) {
                    for &c in outputs {
                        changed |= reached.insert(c);
                    }
                }
            }
        }
        reached
    }

    /// `Dec(s)` and `An(s)` of p. 28 from `reach_from`, each filtered by
    /// `wires`.
    fn dec_and_an(d: &GsDiagram, s: &[usize]) -> (BTreeSet<usize>, BTreeSet<usize>) {
        let dec = d
            .wires
            .iter()
            .copied()
            .filter(|&u| s.iter().any(|&x| reach_from(d, x).contains(&u)))
            .collect();
        let an = d
            .wires
            .iter()
            .copied()
            .filter(|&u| s.iter().any(|&x| reach_from(d, u).contains(&x)))
            .collect();
        (dec, an)
    }

    #[test]
    fn descendants_and_ancestors_follow_arrow_chains() {
        for n in 0..=4 {
            for d in dag_models(n) {
                let wires: Vec<usize> = d.wires.iter().copied().collect();
                for mut s in sublists(&wires) {
                    s.push(9);
                    let (dec, an) = dec_and_an(&d, &s);
                    assert_eq!(
                        d.descendants(&s),
                        dec,
                        "{d:?}, s = {s:?}: descendants observed on the left, expected on the right"
                    );
                    assert_eq!(
                        d.ancestors(&s),
                        an,
                        "{d:?}, s = {s:?}: ancestors observed on the left, expected on the right"
                    );
                }
            }
        }
        let through = diagram(&[0, 1], &[0, 1], &[&[0], &[5]], &[&[5], &[1]], &[], &[1]);
        for (s, dec, an) in [
            (&[0][..], &[0, 1][..], &[0][..]),
            (&[1], &[1], &[0, 1]),
            (&[5], &[1], &[0]),
        ] {
            let observed = (through.descendants(s), through.ancestors(s));
            let expected = (
                dec.iter().copied().collect::<BTreeSet<_>>(),
                an.iter().copied().collect::<BTreeSet<_>>(),
            );
            assert_eq!(
                observed, expected,
                "0 → 5 → 1 with wire 5 not in wires, s = {s:?}: (descendants, ancestors) \
                 observed on the left, expected on the right"
            );
        }
        let looped = diagram(
            &[0, 1, 2],
            &[0, 1, 2],
            &[&[0], &[1], &[1]],
            &[&[1], &[0], &[2]],
            &[],
            &[0, 1, 2],
        );
        for (s, dec, an) in [
            (&[0][..], &[0, 1, 2][..], &[0, 1][..]),
            (&[2], &[2], &[0, 1, 2]),
        ] {
            let observed = (looped.descendants(s), looped.ancestors(s));
            let expected = (
                dec.iter().copied().collect::<BTreeSet<_>>(),
                an.iter().copied().collect::<BTreeSet<_>>(),
            );
            assert_eq!(
                observed, expected,
                "0 → 1 → 0 and 1 → 2, a cycle, s = {s:?}: (descendants, ancestors) \
                 observed on the left, expected on the right"
            );
        }
    }

    #[test]
    fn is_dag_model_needs_each_conjunct() {
        let chain = diagram(
            &[0, 1, 2],
            &[0, 1, 2],
            &[&[], &[0], &[1]],
            &[&[0], &[1], &[2]],
            &[],
            &[0, 1, 2],
        );
        let collider = diagram(
            &[0, 1, 2, 3],
            &[0, 1, 2, 3],
            &[&[], &[], &[0, 1], &[2]],
            &[&[0], &[1], &[2], &[3]],
            &[],
            &[0, 2, 3, 1],
        );
        for (name, d) in [
            ("fork", fork(&[0, 1, 2])),
            ("chain", chain),
            ("collider", collider),
        ] {
            assert!(
                d.is_dag_model(),
                "{name}: is_dag_model observed false, expected true"
            );
        }
        let global_input = diagram(&[0, 1], &[0], &[&[0]], &[&[1]], &[0], &[0, 1]);
        let two_outputs = diagram(&[0, 1], &[0], &[&[]], &[&[0, 1]], &[], &[0, 1]);
        for (name, d) in [
            ("a global input", global_input),
            ("a box with 2 outputs", two_outputs),
        ] {
            let observed = (d.is_pure_bloom(), d.is_dag_model());
            assert_eq!(
                observed,
                (true, false),
                "{name}: (is_pure_bloom, is_dag_model) observed on the left, expected on the right"
            );
        }
        let past_out = diagram(&[0], &[0, 1], &[&[], &[0]], &[&[0]], &[], &[0]);
        let latent = diagram(&[0, 1], &[0, 1], &[&[], &[0]], &[&[0], &[1]], &[], &[1]);
        for (name, d) in [
            ("box 1 past out.len()", past_out),
            ("chain 0 → 1 with outs [1]", latent),
            ("wires 1 and 2 on a cycle", cyclic()),
            ("fork with outs [0, 1, 2, 1]", fork(&[0, 1, 2, 1])),
        ] {
            let observed = (d.is_pure_bloom(), d.is_dag_model());
            assert_eq!(
                observed,
                (false, false),
                "{name}: (is_pure_bloom, is_dag_model) observed on the left, expected on the right"
            );
        }
    }

    /// On every DAG model of at most 4 wires and every assignment of its
    /// wires to `x`, `y`, `z` or none with `x` and `y` nonempty,
    /// `bayes_ball_d_separates` gives the answer of `classical_d_separates`.
    #[test]
    fn bayes_ball_d_separates_agrees_with_classical_d_separates() {
        let (mut compared, mut separated) = (0_usize, 0_usize);
        for n in 0..=4 {
            for d in dag_models(n) {
                for code in 0..1_usize << (2 * n) {
                    let (mut x, mut y, mut z) = (Vec::new(), Vec::new(), Vec::new());
                    for wire in 0..n {
                        match code >> (2 * wire) & 3 {
                            1 => x.push(wire),
                            2 => y.push(wire),
                            3 => z.push(wire),
                            _ => {}
                        }
                    }
                    if x.is_empty() || y.is_empty() {
                        continue;
                    }
                    let observed = format!("{:?}", d.bayes_ball_d_separates(&x, &y, &z));
                    let expected = format!("{:?}", d.classical_d_separates(&x, &y, &z));
                    assert_eq!(
                        observed, expected,
                        "{d:?}, x = {x:?}, y = {y:?}, z = {z:?}: bayes_ball_d_separates observed \
                         on the left, classical_d_separates on the right"
                    );
                    compared += 1;
                    separated += usize::from(expected == "Ok(true)");
                }
            }
        }
        assert_eq!(
            compared, 7188,
            "inputs compared: observed on the left, expected on the right"
        );
        assert!(
            separated > 0 && separated < compared,
            "Ok(true) answers: observed {separated} of {compared}, expected some and not all"
        );
    }

    /// On the DAG model of `n` wires with an arrow from each wire `i` to each
    /// wire `j` with `i < j < n − 1`, `bayes_ball_d_separates` and
    /// `d_separates` both separate `[0]` and `[n − 1]` given `[]` and given
    /// `[n / 2]`.
    #[test]
    fn bayes_ball_d_separates_on_a_complete_dag_with_an_isolated_wire() {
        for n in (6..=20).step_by(2) {
            let d = GsDiagram {
                wires: (0..n).collect(),
                boxes: (0..n).collect(),
                inp: (0..n)
                    .map(|i| {
                        if i + 1 == n {
                            Vec::new()
                        } else {
                            (0..i).collect()
                        }
                    })
                    .collect(),
                out: (0..n).map(|i| vec![i]).collect(),
                ins: Vec::new(),
                outs: (0..n).collect(),
            };
            for z in [vec![], vec![n / 2]] {
                let observed = (
                    format!("{:?}", d.bayes_ball_d_separates(&[0], &[n - 1], &z)),
                    format!("{:?}", d.d_separates(&[0], &[n - 1], &z)),
                );
                assert_eq!(
                    observed,
                    ("Ok(true)".to_string(), "Ok(true)".to_string()),
                    "n = {n}, x = [0], y = [{}], z = {z:?}: (bayes_ball_d_separates, \
                     d_separates) observed on the left, expected on the right",
                    n - 1
                );
            }
        }
    }

    /// For `n = 6, 8, …, 20`, `x = [0]` and `y = [n − 1]`: on the chain
    /// `0 → 1 → … → n − 1`, `[n / 2]` separates and `[]` does not; on the
    /// chain `0 → … → n − 2` with the arrow `n − 1 → n − 2`, `[]` separates
    /// and `[n − 2]` does not. `bayes_ball_d_separates` and `d_separates`
    /// give these answers.
    #[test]
    fn bayes_ball_d_separates_blocks_at_size() {
        for n in (6..=20).step_by(2) {
            let model = |inp: Vec<Vec<usize>>| GsDiagram {
                wires: (0..n).collect(),
                boxes: (0..n).collect(),
                inp,
                out: (0..n).map(|i| vec![i]).collect(),
                ins: Vec::new(),
                outs: (0..n).collect(),
            };
            let chain = model(
                (0..n)
                    .map(|i| if i == 0 { Vec::new() } else { vec![i - 1] })
                    .collect(),
            );
            let collider = model(
                (0..n)
                    .map(|i| match i {
                        0 => Vec::new(),
                        i if i + 2 == n => vec![n - 3, n - 1],
                        i if i + 1 == n => Vec::new(),
                        i => vec![i - 1],
                    })
                    .collect(),
            );
            for (name, d) in [("chain", &chain), ("collider", &collider)] {
                assert!(
                    d.is_dag_model(),
                    "n = {n}, {name}: is_dag_model observed false, expected true"
                );
            }
            for (name, d, z, expected) in [
                ("chain", &chain, vec![n / 2], "Ok(true)"),
                ("chain", &chain, vec![], "Ok(false)"),
                ("collider", &collider, vec![], "Ok(true)"),
                ("collider", &collider, vec![n - 2], "Ok(false)"),
            ] {
                let observed = (
                    format!("{:?}", d.bayes_ball_d_separates(&[0], &[n - 1], &z)),
                    format!("{:?}", d.d_separates(&[0], &[n - 1], &z)),
                );
                assert_eq!(
                    observed,
                    (expected.to_string(), expected.to_string()),
                    "n = {n}, {name}, x = [0], y = [{}], z = {z:?}: (bayes_ball_d_separates, \
                     d_separates) observed on the left, expected on the right",
                    n - 1
                );
            }
        }
    }

    /// On each input of the error cases of `classical_d_separates` in the
    /// tests above, `bayes_ball_d_separates` returns the same error.
    #[test]
    fn bayes_ball_d_separates_runs_the_checks_of_classical_d_separates() {
        /// A name, a diagram, `x`, `y`, `z` and the expected `Debug` text.
        type Case<'a> = (
            &'a str,
            GsDiagram,
            &'a [usize],
            &'a [usize],
            &'a [usize],
            &'a str,
        );
        let mut later = many_outputs();
        later.inp = vec![vec![], vec![], vec![2]];
        later.out = vec![vec![0], vec![1, 2], vec![3, 4, 5]];
        let mut wire_and_cycle = cyclic();
        wire_and_cycle.outs.push(9);
        let mut cycle_and_count = cyclic();
        cycle_and_count.wires.insert(3);
        let mut count_and_normal = fork(&[1]);
        count_and_normal.wires.insert(3);
        let mut dup_and_input = with_inputs(&[2, 0]);
        dup_and_input.outs.push(0);
        let mut dup_and_count = many_outputs();
        dup_and_count.outs.push(5);
        let mut latent_and_input = with_inputs(&[2, 0]);
        latent_and_input.outs = vec![1];
        let mut latent_and_count = many_outputs();
        latent_and_count.outs = vec![3, 4, 5];
        let input_and_count = diagram(&[0, 1, 2], &[0], &[&[0]], &[&[1, 2]], &[0], &[0, 1, 2]);
        let cases: [Case; 22] = [
            (
                "chain 0 → 1 → 2 → 3 with outs [3, 0]",
                chain4(&[3, 0]),
                &[0],
                &[3],
                &[],
                "Err(NotPureBloom { wire: 1 })",
            ),
            (
                "ins [2, 0]",
                with_inputs(&[2, 0]),
                &[0],
                &[1],
                &[],
                "Err(GlobalInput { wire: 2 })",
            ),
            (
                "boxes with 2, 1 and 3 outputs",
                many_outputs(),
                &[0],
                &[3],
                &[],
                "Err(BoxOutputCount { box_id: 0, count: 2 })",
            ),
            (
                "boxes with 1, 2 and 3 outputs",
                later,
                &[0],
                &[3],
                &[],
                "Err(BoxOutputCount { box_id: 1, count: 2 })",
            ),
            (
                "fork",
                fork(&[0, 1, 2]),
                &[0],
                &[2],
                &[2],
                "Err(WireSetsMeet { wire: 2 })",
            ),
            (
                "fork",
                fork(&[0, 1, 2]),
                &[0, 2],
                &[2],
                &[1, 0],
                "Err(WireSetsMeet { wire: 0 })",
            ),
            (
                "fork",
                fork(&[0, 1, 2]),
                &[1],
                &[1],
                &[],
                "Err(WireSetsMeet { wire: 1 })",
            ),
            (
                "outs [.., 9], a cycle",
                wire_and_cycle,
                &[0],
                &[],
                &[],
                "Err(WireOutOfDiagram { wire: 9 })",
            ),
            (
                "a cycle, wire 3 not produced",
                cycle_and_count,
                &[0],
                &[],
                &[],
                "Err(DiagramCyclic { wire: 1 })",
            ),
            (
                "wire 3 not produced, not normalized",
                count_and_normal,
                &[1],
                &[],
                &[],
                "Err(NotLeftMonogamous { wire: 3, count: 0 })",
            ),
            (
                "not normalized, outs [1, 1]",
                fork(&[1, 1]),
                &[1],
                &[],
                &[],
                "Err(DiagramNotNormalized { box_id: 1 })",
            ),
            (
                "outs [0, 1, 2, 0], x = [5]",
                fork(&[0, 1, 2, 0]),
                &[5],
                &[2],
                &[1],
                "Err(DuplicateOutput { wire: 0 })",
            ),
            (
                "outs [3, 0, 3], wires 1 and 2 latent",
                chain4(&[3, 0, 3]),
                &[0],
                &[3],
                &[],
                "Err(DuplicateOutput { wire: 3 })",
            ),
            (
                "outs [0, 1, 2, 0], ins [2, 0]",
                dup_and_input,
                &[0],
                &[1],
                &[],
                "Err(DuplicateOutput { wire: 0 })",
            ),
            (
                "outs [.., 5, 5], box 0 with 2 outputs",
                dup_and_count,
                &[0],
                &[3],
                &[],
                "Err(DuplicateOutput { wire: 5 })",
            ),
            (
                "wires 0 and 2 latent, ins [2, 0]",
                latent_and_input,
                &[1],
                &[1],
                &[],
                "Err(NotPureBloom { wire: 0 })",
            ),
            (
                "wires 0, 1, 2 latent, box 0 with 2 outputs",
                latent_and_count,
                &[3],
                &[4],
                &[],
                "Err(NotPureBloom { wire: 0 })",
            ),
            (
                "ins [0], box 0 with 2 outputs",
                input_and_count,
                &[1],
                &[2],
                &[],
                "Err(GlobalInput { wire: 0 })",
            ),
            (
                "wires 1 and 2 latent, x = [5]",
                chain4(&[3, 0]),
                &[5],
                &[3],
                &[],
                "Err(NotPureBloom { wire: 1 })",
            ),
            (
                "ins [2, 0], x = [5]",
                with_inputs(&[2, 0]),
                &[5],
                &[1],
                &[],
                "Err(GlobalInput { wire: 2 })",
            ),
            (
                "box 0 with 2 outputs, x = [9]",
                many_outputs(),
                &[9],
                &[3],
                &[],
                "Err(BoxOutputCount { box_id: 0, count: 2 })",
            ),
            (
                "z = [5], x and y meet",
                fork(&[0, 1, 2]),
                &[0],
                &[0],
                &[5],
                "Err(NotAnOutput { wire: 5 })",
            ),
        ];
        for (name, d, x, y, z, expected) in &cases {
            let observed = (
                format!("{:?}", d.bayes_ball_d_separates(x, y, z)),
                format!("{:?}", d.classical_d_separates(x, y, z)),
            );
            assert_eq!(
                observed,
                (expected.to_string(), expected.to_string()),
                "{name}, x = {x:?}, y = {y:?}, z = {z:?}: (bayes_ball_d_separates, \
                 classical_d_separates) observed on the left, expected on the right"
            );
        }
    }

    /// At each step the smallest box id whose input wires are made: from the
    /// boxes `0 : [1] → [2]`, `1 : [] → [0]`, `2 : [] → [1]`, `3 : [0] → [3]`
    /// the order `[1, 2, 0, 3]`. The ids need not be consecutive, and a
    /// diagram with no box has the empty order.
    #[test]
    fn box_order_takes_the_smallest_runnable_box() -> Result<()> {
        let four = diagram(
            &[0, 1, 2, 3],
            &[0, 1, 2, 3],
            &[&[1], &[], &[], &[0]],
            &[&[2], &[0], &[1], &[3]],
            &[],
            &[],
        );
        let past_ports = diagram(&[0, 1], &[1, 5], &[&[], &[0]], &[&[], &[1]], &[0], &[1]);
        let no_box = diagram(&[0], &[], &[], &[], &[0], &[0]);
        for (name, d, expected) in [
            ("four boxes", four, vec![1, 2, 0, 3]),
            ("boxes 1 and 5", past_ports, vec![1, 5]),
            ("no box", no_box, vec![]),
        ] {
            assert_eq!(
                d.box_order()?,
                expected,
                "{name}: box_order observed on the left, expected on the right"
            );
        }
        Ok(())
    }

    /// The fork on wires of 2 states: the objects of the wires and the kernels
    /// of the boxes, `Z ~ (1/4, 3/4)`, `X | Z` with the columns `(1/2, 1/2)`,
    /// `(1/3, 2/3)` and `Y | Z` with the columns `(1, 0)`, `(1/5, 4/5)`.
    fn fork_model() -> Result<(Vec<FinObj>, Vec<Kernel<Exact>>)> {
        let two = FinObj::new(2);
        let on_two = |z0: [Exact; 2], z1: [Exact; 2]| lit(two.clone(), two.clone(), &[&z0, &z1]);
        let kernels = vec![
            Kernel::state(two.clone(), vec![r(1, 4), r(3, 4)])?,
            on_two([r(1, 2), r(1, 2)], [r(1, 3), r(2, 3)])?,
            on_two([r(1, 1), r(0, 1)], [r(1, 5), r(4, 5)])?,
        ];
        Ok((vec![two.clone(); 3], kernels))
    }

    /// Asserts that `interp` and `interp_in_order` at `order` on `d`, `objects`
    /// and `kernels` both have the `Debug` text `expected`, naming `call`.
    #[track_caller]
    fn assert_interp_debug(
        call: &str,
        d: &GsDiagram,
        objects: &[FinObj],
        kernels: &[Kernel<Exact>],
        order: &[usize],
        expected: &str,
    ) {
        assert_debug(
            &format!("{call}, interp"),
            &d.interp(objects, kernels),
            expected,
        );
        assert_debug(
            &format!("{call}, interp_in_order at {order:?}"),
            &d.interp_in_order(objects, kernels, order),
            expected,
        );
    }

    #[test]
    fn box_order_and_interp_return_the_error_of_validate() -> Result<()> {
        let (objects, kernels) = fork_model()?;
        let mut unproduced = fork(&[0, 1, 2]);
        unproduced.wires.insert(3);
        for (name, d, expected) in [
            (
                "fork with outs [0, 5]",
                fork(&[0, 5]),
                "Err(WireOutOfDiagram { wire: 5 })",
            ),
            (
                "wires 1 and 2 on a cycle",
                cyclic(),
                "Err(DiagramCyclic { wire: 1 })",
            ),
            (
                "fork with wire 3",
                unproduced,
                "Err(NotLeftMonogamous { wire: 3, count: 0 })",
            ),
        ] {
            assert_debug(&format!("{name}, box_order"), &d.box_order(), expected);
            assert_interp_debug(name, &d, &objects, &kernels, &[0, 1, 2], expected);
        }
        Ok(())
    }

    #[test]
    fn interp_rejects_a_wire_without_an_object() -> Result<()> {
        let (objects, kernels) = fork_model()?;
        for (count, expected) in [
            (0, "Err(WireWithoutObject { wire: 0 })"),
            (1, "Err(WireWithoutObject { wire: 1 })"),
            (2, "Err(WireWithoutObject { wire: 2 })"),
        ] {
            assert_interp_debug(
                &format!("fork with {count} objects"),
                &fork(&[0, 1, 2]),
                &objects[..count],
                &kernels,
                &[0, 1, 2],
                expected,
            );
        }
        assert_interp_debug(
            "wires 0 and 5 with 1 object",
            &diagram(&[0, 5], &[], &[], &[], &[0, 5], &[0, 5]),
            &objects[..1],
            &[],
            &[],
            "Err(WireWithoutObject { wire: 5 })",
        );
        Ok(())
    }

    #[test]
    fn interp_rejects_a_box_without_a_kernel() -> Result<()> {
        let (objects, kernels) = fork_model()?;
        for (count, expected) in [
            (0, "Err(BoxWithoutKernel { box_id: 0 })"),
            (1, "Err(BoxWithoutKernel { box_id: 1 })"),
            (2, "Err(BoxWithoutKernel { box_id: 2 })"),
        ] {
            assert_interp_debug(
                &format!("fork with {count} kernels"),
                &fork(&[0, 1, 2]),
                &objects,
                &kernels[..count],
                &[0, 1, 2],
                expected,
            );
        }
        assert_interp_debug(
            "boxes 0 and 5 with 1 kernel",
            &diagram(&[0], &[0, 5], &[&[]], &[&[0]], &[], &[0]),
            &objects,
            &kernels[..1],
            &[0, 5],
            "Err(BoxWithoutKernel { box_id: 5 })",
        );
        Ok(())
    }

    /// The factors are compared, not the cardinalities, and with their
    /// labels. The last case has two input wires whose tensor overflows
    /// `usize`.
    #[test]
    fn interp_rejects_a_kernel_between_other_objects() -> Result<()> {
        let (objects, kernels) = fork_model()?;
        let (one, two, three) = (FinObj::new(1), FinObj::new(2), FinObj::new(3));
        let constant =
            |dom: &FinObj, cod: &FinObj| Kernel::<Exact>::from_fn(dom.clone(), cod.clone(), |_| 0);
        for (name, at, kernel, expected) in [
            (
                "kernel 0 on [2] and not on the unit object",
                0,
                constant(&two, &two)?,
                "Err(BoxKernelMismatch { box_id: 0 })",
            ),
            (
                "kernel 1 on [3]",
                1,
                constant(&three, &two)?,
                "Err(BoxKernelMismatch { box_id: 1 })",
            ),
            (
                "kernel 1 into [3]",
                1,
                constant(&two, &three)?,
                "Err(BoxKernelMismatch { box_id: 1 })",
            ),
            (
                "kernel 2 on [2] ⊗ [1]",
                2,
                constant(&two.tensor(&one)?, &two)?,
                "Err(BoxKernelMismatch { box_id: 2 })",
            ),
            (
                "kernel 2 into {a, b}",
                2,
                constant(&two, &labels(&["a", "b"])?)?,
                "Err(BoxKernelMismatch { box_id: 2 })",
            ),
        ] {
            let mut kernels = kernels.clone();
            kernels[at] = kernel;
            let d = fork(&[0, 1, 2]);
            assert_interp_debug(name, &d, &objects, &kernels, &[0, 1, 2], expected);
        }

        let mut two_wrong = kernels.clone();
        two_wrong[1] = constant(&three, &two)?;
        two_wrong[2] = constant(&three, &two)?;
        assert_interp_debug(
            "kernels 1 and 2 on [3]",
            &fork(&[0, 1, 2]),
            &objects,
            &two_wrong,
            &[0, 1, 2],
            "Err(BoxKernelMismatch { box_id: 1 })",
        );

        let wide = FinObj::new(usize::MAX);
        assert_interp_debug(
            "a kernel on [1] at the box [0, 1] → [2], wires 0 and 1 of usize::MAX states",
            &diagram(&[0, 1, 2], &[0], &[&[0, 1]], &[&[2]], &[0, 1], &[2]),
            &[wide.clone(), wide, two.clone()],
            &[constant(&one, &two)?],
            &[0],
            "Err(BoxKernelMismatch { box_id: 0 })",
        );
        Ok(())
    }

    /// Lists that leave a box out, repeat one, hold an id not in `boxes`, or
    /// list a box before the box that makes its input wire.
    #[test]
    fn interp_in_order_rejects_a_list_that_is_no_box_order() -> Result<()> {
        let (objects, kernels) = fork_model()?;
        for order in [
            &[][..],
            &[0, 1],
            &[0, 1, 1],
            &[0, 1, 2, 2],
            &[0, 1, 3],
            &[0, 1, 2, 3],
            &[1, 0, 2],
        ] {
            assert_debug(
                &format!("fork, interp_in_order at {order:?}"),
                &fork(&[0, 1, 2]).interp_in_order(&objects, &kernels, order),
                &format!("Err(NotABoxOrder {{ order: {order:?} }})"),
            );
        }
        Ok(())
    }

    /// On inputs that fail two checks, the earlier check's error, and
    /// `Error::TooLarge` after every check.
    #[test]
    fn interp_checks_run_in_order() -> Result<()> {
        let (objects, kernels) = fork_model()?;
        let wrong = Kernel::<Exact>::identity(&FinObj::new(3))?;
        let d = fork(&[0, 1, 2]);
        assert_interp_debug(
            "a cycle, no object",
            &cyclic(),
            &[],
            &kernels,
            &[0, 1, 2],
            "Err(DiagramCyclic { wire: 1 })",
        );
        assert_interp_debug(
            "2 objects, 1 kernel",
            &d,
            &objects[..2],
            &kernels[..1],
            &[0, 1, 2],
            "Err(WireWithoutObject { wire: 2 })",
        );
        assert_interp_debug(
            "1 kernel, on [3]",
            &d,
            &objects,
            std::slice::from_ref(&wrong),
            &[0, 1, 2],
            "Err(BoxWithoutKernel { box_id: 1 })",
        );
        assert_debug(
            "kernel 2 on [3], order []",
            &d.interp_in_order(
                &objects,
                &[kernels[0].clone(), kernels[1].clone(), wrong],
                &[],
            ),
            "Err(BoxKernelMismatch { box_id: 2 })",
        );

        let through = diagram(&[0], &[], &[], &[], &[0], &[]);
        let wide = [FinObj::new(usize::MAX)];
        assert_debug(
            "wire 0 of usize::MAX states, order [0]",
            &through.interp_in_order::<Exact>(&wide, &[], &[0]),
            "Err(NotABoxOrder { order: [0] })",
        );
        let max = usize::MAX;
        assert_interp_debug(
            "wire 0 of usize::MAX states",
            &through,
            &wide,
            &[],
            &[],
            &format!("Err(TooLarge {{ fst: {max}, snd: {max}, source: None }})"),
        );
        Ok(())
    }

    /// Wire 0 on `[2] ⊗ [3]`, wire 1 on `[2]`, both global inputs, and a box
    /// from the wires `[1, 0]` to wire 2 on `[12]` that sends `(r, p, q)` to
    /// its index: with `outs = [2, 0]`, the input `(p, q, r)` goes to
    /// `(6r + 3p + q, p, q)`.
    #[test]
    fn interp_reads_an_object_of_two_factors() -> Result<()> {
        let (two, three, twelve) = (FinObj::new(2), FinObj::new(3), FinObj::new(12));
        let pair = two.tensor(&three)?;
        let index = Kernel::<Exact>::from_fn(two.tensor(&pair)?, twelve.clone(), |i| i)?;
        let d = diagram(&[0, 1, 2], &[0], &[&[1, 0]], &[&[2]], &[0, 1], &[2, 0]);
        let got = d.interp(&[pair.clone(), two.clone(), twelve.clone()], &[index])?;
        let expected = Kernel::from_fn(pair.tensor(&two)?, twelve.tensor(&pair)?, |i| {
            let (pq, r) = (i / 2, i % 2);
            (6 * r + pq) * 6 + pq
        })?;
        assert_kernel("interp with wire 0 on [2] ⊗ [3]", &got, &expected);
        Ok(())
    }

    /// The fork with `outs = [0, 0]`: `X ~ (3/8, 5/8)` copied, with the wires
    /// 1 and 2 summed out.
    #[test]
    fn interp_repeats_and_drops_wires_of_outs() -> Result<()> {
        let (objects, kernels) = fork_model()?;
        let two = FinObj::new(2);
        assert_kernel(
            "fork with outs [0, 0]",
            &fork(&[0, 0]).interp(&objects, &kernels)?,
            &Kernel::state(two.tensor(&two)?, vec![r(3, 8), r(0, 1), r(0, 1), r(5, 8)])?,
        );
        Ok(())
    }

    /// Wire 0 with weights `(1/4, 3/4)` read twice by a box whose columns at
    /// `00, 01, 10, 11` are `(1/2, 1/2)`, `(1, 0)`, `(0, 1)`, `(1/3, 2/3)`.
    #[test]
    fn interp_of_a_box_that_reads_one_wire_twice() -> Result<()> {
        let two = FinObj::new(2);
        let kernels = [
            Kernel::state(two.clone(), vec![r(1, 4), r(3, 4)])?,
            lit(
                two.tensor(&two)?,
                two.clone(),
                &[
                    &[r(1, 2), r(1, 2)],
                    &[r(1, 1), r(0, 1)],
                    &[r(0, 1), r(1, 1)],
                    &[r(1, 3), r(2, 3)],
                ],
            )?,
        ];
        let d = diagram(
            &[0, 1],
            &[0, 1],
            &[&[], &[0, 0]],
            &[&[0], &[1]],
            &[],
            &[0, 1],
        );
        assert_kernel(
            "a box from the wires [0, 0]",
            &d.interp(&[two.clone(), two.clone()], &kernels)?,
            &Kernel::state(two.tensor(&two)?, vec![r(1, 8), r(1, 8), r(1, 4), r(1, 2)])?,
        );
        Ok(())
    }

    /// The diagram with no box: the identity of the unit object on no wire,
    /// and with `ins = [0, 1]`, `outs = [1, 0]` the swap.
    #[test]
    fn interp_of_a_diagram_with_no_box() -> Result<()> {
        let (two, three) = (FinObj::new(2), FinObj::new(3));
        let empty = diagram(&[], &[], &[], &[], &[], &[]);
        assert_kernel(
            "no wire and no box",
            &empty.interp(&[], &[])?,
            &Kernel::state(FinObj::unit(), vec![r(1, 1)])?,
        );
        let crossed = diagram(&[0, 1], &[], &[], &[], &[0, 1], &[1, 0]);
        assert_kernel(
            "ins [0, 1], outs [1, 0] and no box",
            &crossed.interp(&[two.clone(), three.clone()], &[])?,
            &Kernel::from_fn(two.tensor(&three)?, three.tensor(&two)?, |i| {
                (i % 3) * 2 + i / 3
            })?,
        );
        Ok(())
    }

    /// A box with no output leaves the joint of the other boxes, and a global
    /// input on the empty object gives the kernel with no column.
    #[test]
    fn interp_of_an_effect_and_of_an_empty_object() -> Result<()> {
        let (empty, two) = (FinObj::new(0), FinObj::new(2));
        let state = Kernel::state(two.clone(), vec![r(1, 4), r(3, 4)])?;
        let effect = diagram(&[0], &[0, 1], &[&[], &[0]], &[&[0], &[]], &[], &[0]);
        assert_kernel(
            "a state and a box with no output",
            &effect.interp(
                std::slice::from_ref(&two),
                &[state.clone(), Kernel::del(&two)?],
            )?,
            &state,
        );
        let from_empty = diagram(&[0, 1], &[0], &[&[0]], &[&[1]], &[0], &[1]);
        let no_column = Kernel::new(empty.clone(), two.clone(), vec![])?;
        assert_kernel(
            "a box from the empty object",
            &from_empty.interp(&[empty, two], std::slice::from_ref(&no_column))?,
            &no_column,
        );
        Ok(())
    }

    /// The kernel of `d`, whose wires are `0..objects.len()`: the weight at
    /// `(y | x)` is the sum, over the elements of all wires that agree with
    /// `x` on `ins` and with `y` on `outs`, of the product of the weights of
    /// the boxes.
    fn joint_by_sum(
        d: &GsDiagram,
        objects: &[FinObj],
        kernels: &[Kernel<Exact>],
    ) -> Result<Kernel<Exact>> {
        let tensor_over = |wires: &[usize]| {
            wires.iter().try_fold(FinObj::unit(), |object, &wire| {
                object.tensor(&objects[wire])
            })
        };
        let (dom, cod) = (tensor_over(&d.ins)?, tensor_over(&d.outs)?);
        let mut data = vec![Exact::zero(); dom.card() * cod.card()];
        for code in 0..objects.iter().map(FinObj::card).product::<usize>() {
            let mut rest = code;
            let mut elements = Vec::new();
            for object in objects {
                elements.push(rest % object.card());
                rest /= object.card();
            }
            let index = |wires: &[usize]| {
                wires.iter().fold(0, |index, &wire| {
                    index * objects[wire].card() + elements[wire]
                })
            };
            let weight = d.boxes.iter().fold(Exact::one(), |weight, &b| {
                let column = kernels[b]
                    .column(index(&d.inp[b]))
                    .expect("invariant: the kernel of b has the objects of b");
                weight * &column[index(&d.out[b])]
            });
            data[index(&d.ins) * cod.card() + index(&d.outs)] += weight;
        }
        Kernel::new(dom, cod, data)
    }

    /// `interp` and `interp_in_order` against `joint_by_sum`, at four lists
    /// `outs` and every box order, on the wires `0 : [2]`, `1 : [3]`,
    /// `2 : [2] ⊗ [2]`, `3 : [2]`, `4 : [2]` with `ins = [3, 0]`, the boxes
    /// `[0] → [1, 2]`, `[2, 3, 2] → [4]` and one with no wire.
    #[test]
    fn interp_is_the_sum_of_the_products_of_the_boxes() -> Result<()> {
        let two = FinObj::new(2);
        let objects = [
            two.clone(),
            FinObj::new(3),
            two.tensor(&two)?,
            two.clone(),
            two.clone(),
        ];
        let graded = |dom: FinObj, cod: FinObj| {
            let (inputs, outputs) = (dom.card(), cod.card());
            let data = (0..inputs)
                .flat_map(|x| {
                    let ratios: Vec<usize> = (0..outputs).map(|y| 1 + (x + 1) * y).collect();
                    let total: usize = ratios.iter().sum();
                    ratios
                        .into_iter()
                        .map(move |ratio| Exact::new(ratio.into(), total.into()))
                })
                .collect();
            Kernel::new(dom, cod, data)
        };
        let kernels = [
            graded(two.clone(), objects[1].tensor(&objects[2])?)?,
            graded(objects[2].tensor(&two)?.tensor(&objects[2])?, two.clone())?,
            Kernel::identity(&FinObj::unit())?,
        ];
        for outs in [&[4, 2, 1, 4, 3][..], &[0, 1, 2, 3, 4], &[1], &[]] {
            let d = diagram(
                &[0, 1, 2, 3, 4],
                &[0, 1, 2],
                &[&[0], &[2, 3, 2], &[]],
                &[&[1, 2], &[4], &[]],
                &[3, 0],
                outs,
            );
            let expected = joint_by_sum(&d, &objects, &kernels)?;
            assert_kernel(
                &format!("outs {outs:?}, interp"),
                &d.interp(&objects, &kernels)?,
                &expected,
            );
            for order in [[0, 1, 2], [0, 2, 1], [2, 0, 1]] {
                assert_kernel(
                    &format!("outs {outs:?}, interp_in_order at {order:?}"),
                    &d.interp_in_order(&objects, &kernels, &order)?,
                    &expected,
                );
            }
        }
        Ok(())
    }

    #[test]
    fn diagram_and_factor_list_errors_name_their_fields() {
        for (error, expected) in [
            (
                Error::NotAFactorList {
                    arg: "idx",
                    codomain: FinObj::new(2),
                    list: vec![1],
                    reason: FactorListFault::OutOfRange,
                },
                "idx = [1] is refused as a list of factor indices of FinObj { factors: [Factor \
                 { card: 2, labels: None }], card: 2 }: an index is not below the factor count",
            ),
            (
                Error::NotAFactorList {
                    arg: "keep",
                    codomain: FinObj::new(2),
                    list: vec![0, 0],
                    reason: FactorListFault::NotIncreasing,
                },
                "keep = [0, 0] is refused as a list of factor indices of FinObj { factors: \
                 [Factor { card: 2, labels: None }], card: 2 }: it is not strictly increasing",
            ),
            (
                Error::WireOutOfDiagram { wire: 5 },
                "wire 5 is a port or a global input or output, and is not in wires",
            ),
            (
                Error::DiagramCyclic { wire: 1 },
                "wire 1 reaches itself by one or more arrows of the boxes",
            ),
            (
                Error::NotLeftMonogamous { wire: 0, count: 2 },
                "wire 0 is a global input or a box output 2 times, expected once",
            ),
            (
                Error::DiagramNotNormalized { box_id: 1 },
                "box 1 is eliminable, so the diagram is not normalized",
            ),
            (
                Error::DuplicateOutput { wire: 1 },
                "wire 1 occurs more than once among the global outputs",
            ),
            (
                Error::NotAnOutput { wire: 4 },
                "wire 4 is not a global output",
            ),
            (
                Error::WireSetsMeet { wire: 2 },
                "wire 2 lies in two of x, y and z",
            ),
            (
                Error::NotPureBloom { wire: 1 },
                "wire 1 is not a global output, so the model is not a pure bloom",
            ),
            (Error::GlobalInput { wire: 2 }, "wire 2 is a global input"),
            (
                Error::BoxOutputCount {
                    box_id: 0,
                    count: 2,
                },
                "box 0 has 2 output wires, expected 1",
            ),
            (
                Error::WireWithoutObject { wire: 3 },
                "wire 3 has no object in the list of objects",
            ),
            (
                Error::BoxWithoutKernel { box_id: 2 },
                "box 2 has no kernel in the list of kernels",
            ),
            (
                Error::BoxKernelMismatch { box_id: 1 },
                "the kernel of box 1 does not go from its input objects to its output objects",
            ),
            (
                Error::NotABoxOrder { order: vec![1, 0] },
                "[1, 0] is not a box order of the diagram",
            ),
        ] {
            let shown = error.to_string();
            assert_eq!(
                shown, expected,
                "Display of {error:?}: observed on the left, expected on the right"
            );
        }
    }
}

mod kernels {
    use std::collections::TryReserveError;
    use std::error::Error as StdError;

    use crate::c_tensor_s;
    use crate::common::{closed_form, telescoping};
    use crate::fixtures::{
        assert_kernel, c, d, e, f, h, labels, lit, obj_s, obj_t, obj_w, points, psi_t, r, s, show,
    };
    use peluang::deterministic::is_deterministic;
    use peluang::error::{Error, FactorListFault, Result};
    use peluang::finset::FinObj;
    use peluang::independence::{
        cond_indep_asym_form, cond_indep_form, is_cond_independent_asym, is_independent,
    };
    use peluang::kernel::Kernel;
    use peluang::markov::{Compose, Tensor};
    use peluang::prob::{Exact, PAR_THRESHOLD, Prob};

    #[test]
    fn compose_across_labels_is_not_composable() -> Result<()> {
        let abc = FinObj::labeled(vec!["a".to_owned(), "b".to_owned(), "c".to_owned()])?;
        let f = Kernel::state(abc.clone(), vec![r(1, 1), r(0, 1), r(0, 1)])?;
        let got = f.compose(&s()?);
        assert!(
            matches!(&got, Err(Error::NotComposable { codomain, domain })
                if *codomain == abc && *domain == obj_w()?),
            "expected NotComposable from abc to W, observed {got:?}"
        );
        Ok(())
    }

    #[test]
    fn new_rejects_each_input_in_order() {
        let got = Kernel::<Exact>::new(FinObj::new(usize::MAX), FinObj::new(2), Vec::new());
        assert!(
            matches!(
                got,
                Err(Error::TooLarge {
                    fst: usize::MAX,
                    snd: 2,
                    source: None
                })
            ),
            "expected TooLarge {{ fst: usize::MAX, snd: 2, source: None }} ahead of DataLength, observed {got:?}"
        );

        let (dom, cod) = (FinObj::new(2), FinObj::new(3));
        let got = Kernel::new(dom.clone(), cod.clone(), vec![r(1, 1); 5]);
        assert!(
            matches!(
                got,
                Err(Error::DataLength {
                    expected: 6,
                    found: 5
                })
            ),
            "expected DataLength {{ expected: 6, found: 5 }}, observed {got:?}"
        );

        let negative = vec![r(1, 2), r(1, 1), r(1, 1), r(-1, 3), r(0, 1), r(4, 3)];
        let got = Kernel::new(dom.clone(), cod.clone(), negative);
        assert!(
            matches!(
                got,
                Err(Error::NegativeWeight {
                    input: 1,
                    output: 0
                })
            ),
            "expected NegativeWeight at input 1, output 0 ahead of the unnormalized column 0, observed {got:?}"
        );

        let unnormalized = vec![r(1, 1), r(0, 1), r(0, 1), r(1, 2), r(1, 2), r(1, 2)];
        let got = Kernel::new(dom, cod, unnormalized);
        assert!(
            matches!(got, Err(Error::NotNormalized { input: 1 })),
            "expected NotNormalized at input 1, observed {got:?}"
        );
    }

    #[test]
    fn empty_domain_is_accepted_and_empty_codomain_rejected() -> Result<()> {
        let empty = Kernel::<Exact>::new(FinObj::new(0), FinObj::new(3), Vec::new())?;
        assert_eq!(
            empty.column(0),
            None,
            "expected no column on ∅ → Y, observed on the left"
        );
        let got = Kernel::<Exact>::new(FinObj::new(2), FinObj::new(0), Vec::new());
        assert!(
            matches!(got, Err(Error::NotNormalized { input: 0 })),
            "expected NotNormalized at input 0 on X → ∅, observed {got:?}"
        );
        Ok(())
    }

    #[test]
    fn state_has_unit_domain() -> Result<()> {
        let state = psi_t()?;
        assert_eq!(
            state.domain(),
            &FinObj::unit(),
            "expected domain FinObj::unit(), observed on the left"
        );
        assert_kernel(
            "psi_t",
            &state,
            &Kernel::new(FinObj::unit(), obj_t()?, vec![r(1, 5), r(4, 5)])?,
        );
        Ok(())
    }

    #[test]
    fn from_fn_rejects_an_output_out_of_range() -> Result<()> {
        let got = Kernel::<Exact>::from_fn(FinObj::new(3), FinObj::new(4), |x| 2 * x + 1);
        assert!(
            matches!(
                got,
                Err(Error::NotAFunction {
                    input: 2,
                    output: 5
                })
            ),
            "expected NotAFunction at input 2, output 5, observed {got:?}"
        );
        let got = Kernel::<Exact>::from_fn(obj_w()?, obj_s()?, |x| usize::from(x > 0))?;
        assert_kernel("from_fn", &got, &d()?);
        Ok(())
    }

    #[test]
    fn compose_is_chapman_kolmogorov_in_diagrammatic_order() -> Result<()> {
        let t = obj_t()?;
        let a = lit(
            t.clone(),
            t.clone(),
            &[&[r(1, 2), r(1, 2)], &[r(1, 4), r(3, 4)]],
        )?;
        let b = lit(
            t.clone(),
            t.clone(),
            &[&[r(1, 3), r(2, 3)], &[r(1, 1), r(0, 1)]],
        )?;
        let a_then_b = lit(
            t.clone(),
            t.clone(),
            &[&[r(2, 3), r(1, 3)], &[r(5, 6), r(1, 6)]],
        )?;
        let b_then_a = lit(
            t.clone(),
            t.clone(),
            &[&[r(1, 3), r(2, 3)], &[r(1, 2), r(1, 2)]],
        )?;
        assert_kernel("a ≫ b", &a.compose(&b)?, &a_then_b);
        assert_kernel("b ≫ a", &b.compose(&a)?, &b_then_a);
        assert_kernel("c ≫ s", &c()?.compose(&s()?)?, &h()?);

        let got = s()?.compose(&c()?);
        assert!(
            matches!(&got, Err(Error::NotComposable { codomain, domain })
                if *codomain == obj_s()? && *domain == t),
            "expected NotComposable from S to T, observed {got:?}"
        );
        let got = s()?.composable(&c()?);
        assert!(
            matches!(got, Err(Error::NotComposable { .. })),
            "expected composable to report NotComposable, observed {got:?}"
        );
        Ok(())
    }

    #[test]
    fn tensor_is_the_product_with_the_first_factor_major() -> Result<()> {
        let t = obj_t()?;
        let a = lit(
            t.clone(),
            t.clone(),
            &[&[r(1, 2), r(1, 2)], &[r(1, 4), r(3, 4)]],
        )?;
        let b = lit(
            t.clone(),
            t.clone(),
            &[&[r(1, 3), r(2, 3)], &[r(1, 1), r(0, 1)]],
        )?;
        let tt = t.tensor(&t)?;
        let expected = lit(
            tt.clone(),
            tt,
            &[
                &[r(1, 6), r(1, 3), r(1, 6), r(1, 3)],
                &[r(1, 2), r(0, 1), r(1, 2), r(0, 1)],
                &[r(1, 12), r(1, 6), r(1, 4), r(1, 2)],
                &[r(1, 4), r(0, 1), r(3, 4), r(0, 1)],
            ],
        )?;
        assert_kernel("a ⊗ₘ b", &a.tensor(&b)?, &expected);

        let mixed = c()?.tensor(&psi_t()?)?;
        let expected = lit(
            obj_t()?,
            obj_w()?.tensor(&obj_t()?)?,
            &[
                &[r(1, 10), r(2, 5), r(1, 10), r(2, 5), r(0, 1), r(0, 1)],
                &[r(0, 1), r(0, 1), r(1, 20), r(1, 5), r(3, 20), r(3, 5)],
            ],
        )?;
        assert_kernel("c ⊗ₘ psi_t", &mixed, &expected);

        assert_kernel("c ⊗ₘ s", &c()?.tensor(&s()?)?, &c_tensor_s()?);
        Ok(())
    }

    #[test]
    fn tensor_overflow_is_too_large() -> Result<()> {
        let huge = FinObj::new(usize::MAX);
        let empty = Kernel::<Exact>::new(FinObj::new(0), huge, Vec::new())?;
        let got = empty.tensor(&empty);
        assert!(
            matches!(
                got,
                Err(Error::TooLarge {
                    fst: usize::MAX,
                    snd: usize::MAX,
                    source: None
                })
            ),
            "expected TooLarge from the codomain product, observed {got:?}"
        );
        Ok(())
    }

    #[test]
    fn approx_eq_compares_objects_and_entries() -> Result<()> {
        let first = |cod: FinObj| points(FinObj::unit(), cod, &[0]);
        let on_off = first(obj_s()?)?;
        for (name, other, expected) in [
            ("itself", first(obj_s()?)?, true),
            (
                "another entry",
                Kernel::state(obj_s()?, vec![r(0, 1), r(1, 1)])?,
                false,
            ),
            ("other labels", first(obj_t()?)?, false),
            ("other cardinality", first(obj_w()?)?, false),
        ] {
            let observed = on_off.approx_eq(&other);
            assert_eq!(
                observed, expected,
                "codomain, {name}: expected {expected}, observed {observed}"
            );
        }
        let del_s = Kernel::<Exact>::del(&obj_s()?)?;
        for (name, other) in [
            ("other labels", Kernel::del(&obj_t()?)?),
            ("other cardinality", Kernel::del(&obj_w()?)?),
        ] {
            let observed = del_s.approx_eq(&other);
            assert!(
                !observed,
                "domain, {name}: expected false, observed {observed}"
            );
        }
        Ok(())
    }

    #[track_caller]
    fn assert_not_a_tensor(
        route: &str,
        got: &Result<Kernel<Exact>>,
        cod: &FinObj,
        x: &FinObj,
        y: &FinObj,
    ) {
        assert!(
            matches!(got, Err(Error::NotATensor { codomain, fst, snd })
                if codomain == cod && fst == x && snd == y),
            "{route}: expected NotATensor {{ codomain: {cod:?}, fst: {x:?}, snd: {y:?} }}, observed {got:?}"
        );
    }

    #[test]
    fn marginals_reject_a_wrong_split() -> Result<()> {
        let (one, two, three) = (FinObj::new(1), FinObj::new(2), FinObj::new(3));
        let point = vec![r(1, 1), r(0, 1), r(0, 1), r(0, 1), r(0, 1), r(0, 1)];
        let cod = two.tensor(&three)?;
        let joint = Kernel::state(cod.clone(), point.clone())?;
        for (route, got, x, y) in [
            (
                "marginal_fst, 3·2 split",
                joint.marginal_fst(&three, &two),
                &three,
                &two,
            ),
            (
                "marginal_snd, 3·2 split",
                joint.marginal_snd(&three, &two),
                &three,
                &two,
            ),
            (
                "marginal_fst, mismatch only on snd",
                joint.marginal_fst(&two, &two),
                &two,
                &two,
            ),
            (
                "marginal_snd, mismatch only on fst",
                joint.marginal_snd(&one, &three),
                &one,
                &three,
            ),
        ] {
            assert_not_a_tensor(route, &got, &cod, x, y);
        }

        let (abc, xyz) = (labels(&["a", "b", "c"])?, labels(&["x", "y", "z"])?);
        let labeled_cod = abc.tensor(&two)?;
        let labeled = Kernel::state(labeled_cod.clone(), point.clone())?;
        assert_not_a_tensor(
            "marginal_fst, labels differ at equal cardinalities",
            &labeled.marginal_fst(&xyz, &two),
            &labeled_cod,
            &xyz,
            &two,
        );

        let flat = FinObj::new(6);
        let joint = Kernel::state(flat.clone(), point)?;
        let got = joint.marginal_fst(&two, &three);
        assert!(
            matches!(got, Err(Error::NotATensor { .. })),
            "expected NotATensor on a single 6-element factor, observed {got:?}"
        );
        let longer = two.tensor(&three)?;
        assert_not_a_tensor(
            "marginal_fst, x has more factors than the codomain",
            &joint.marginal_fst(&longer, &FinObj::unit()),
            &flat,
            &longer,
            &FinObj::unit(),
        );
        let huge = FinObj::new(usize::MAX);
        let got = joint.marginal_snd(&huge, &huge);
        assert!(
            matches!(got, Err(Error::NotATensor { .. })),
            "expected NotATensor on a split whose product overflows, observed {got:?}"
        );
        Ok(())
    }

    #[test]
    fn marginals_of_an_empty_domain_compute_no_terms() -> Result<()> {
        let (empty, one, huge) = (FinObj::new(0), FinObj::new(1), FinObj::new(usize::MAX));

        let joint = Kernel::<Exact>::new(empty.clone(), one.tensor(&huge)?, Vec::new())?;
        let expected = Kernel::new(empty.clone(), one.clone(), Vec::new())?;
        let got = joint.marginal_fst(&one, &huge);
        assert!(
            got.as_ref().is_ok_and(|kernel| *kernel == expected),
            "marginal_fst summing a factor of usize::MAX: expected {expected:?}, observed {got:?}"
        );

        let joint = Kernel::<Exact>::new(empty.clone(), huge.tensor(&one)?, Vec::new())?;
        let expected = Kernel::new(empty, one.clone(), Vec::new())?;
        let got = joint.marginal_snd(&huge, &one);
        assert!(
            got.as_ref().is_ok_and(|kernel| *kernel == expected),
            "marginal_snd summing a factor of usize::MAX: expected {expected:?}, observed {got:?}"
        );
        Ok(())
    }

    #[test]
    fn is_deterministic_at_the_fixtures() -> Result<()> {
        for (name, kernel, expected) in [
            ("psi_t", psi_t()?, false),
            ("s", s()?, false),
            ("d", d()?, true),
            ("e", e()?, true),
        ] {
            let observed = is_deterministic(&kernel)?;
            assert_eq!(
                observed,
                expected,
                "is_deterministic({name}) on {}: expected {expected}, observed {observed}",
                show(&kernel)
            );
        }
        Ok(())
    }

    #[test]
    fn is_deterministic_on_an_empty_domain_builds_no_copy() -> Result<()> {
        let empty = Kernel::<Exact>::new(FinObj::new(0), FinObj::new(1 << 32), Vec::new())?;
        let got = is_deterministic(&empty);
        assert!(
            matches!(got, Ok(true)),
            "expected Ok(true) on ∅ → 2^32 elements, observed {got:?}"
        );
        Ok(())
    }

    #[test]
    fn is_independent_rejects_a_wrong_split() -> Result<()> {
        let (w, sp, t) = (obj_w()?, obj_s()?, obj_t()?);
        let joint = f()?;
        let cod = w.tensor(&sp)?;
        for (route, x, y) in [
            ("factors swapped", &sp, &w),
            ("mismatch only on snd", &w, &t),
        ] {
            let got = is_independent(&joint, x, y);
            assert!(
                matches!(&got, Err(Error::NotATensor { codomain, fst, snd })
                    if *codomain == cod && fst == x && snd == y),
                "is_independent(f), {route}: expected NotATensor {{ codomain: {cod:?}, fst: {x:?}, snd: {y:?} }}, observed {got:?}"
            );
        }
        Ok(())
    }

    #[test]
    fn is_independent_reads_every_input() -> Result<()> {
        let (sp, t) = (obj_s()?, obj_t()?);
        let cod = t.tensor(&sp)?;
        let quarters: &[Exact] = &[r(1, 4), r(1, 4), r(1, 4), r(1, 4)];
        let product: &[Exact] = &[r(1, 6), r(1, 2), r(1, 12), r(1, 4)];
        let diagonal: &[Exact] = &[r(1, 2), r(0, 1), r(0, 1), r(1, 2)];
        for (name, columns, expected) in [
            ("product at both inputs", [quarters, product], true),
            ("product at input 0 only", [quarters, diagonal], false),
        ] {
            let kernel = lit(sp.clone(), cod.clone(), &columns)?;
            let observed = is_independent(&kernel, &t, &sp)?;
            assert_eq!(
                observed,
                expected,
                "is_independent({name}) on {}: expected {expected}, observed {observed}",
                show(&kernel)
            );
        }
        Ok(())
    }

    #[test]
    fn is_independent_reads_every_output() -> Result<()> {
        let cod = obj_w()?.tensor(&obj_s()?)?;
        for (name, weights, expected) in [
            (
                "product of (1/2, 1/4, 1/4) and (1/2, 1/2)",
                vec![r(1, 4), r(1, 4), r(1, 8), r(1, 8), r(1, 8), r(1, 8)],
                true,
            ),
            (
                "same marginals, factors at (sunny, on) only",
                vec![r(1, 4), r(1, 4), r(1, 4), r(0, 1), r(0, 1), r(1, 4)],
                false,
            ),
        ] {
            let state = Kernel::state(cod.clone(), weights)?;
            let observed = is_independent(&state, &obj_w()?, &obj_s()?)?;
            assert_eq!(
                observed,
                expected,
                "is_independent({name}) on {}: expected {expected}, observed {observed}",
                show(&state)
            );
        }
        Ok(())
    }

    #[test]
    fn cond_indep_form_rejects_misaligned_domains() -> Result<()> {
        let (sp, t) = (obj_s()?, obj_t()?);
        let (ts, st) = (t.tensor(&sp)?, sp.tensor(&t)?);
        let ssst = sp.tensor(&st)?;
        let g = h()?;
        for (route, h_dom, k_dom, codomain, domain) in [
            ("h on W ⊗ A", &st, &st, &ts, &st),
            ("k on A ⊗ W", &ts, &ts, &st, &ts),
            ("split shifted from h to k", &t, &ssst, &ts, &t),
        ] {
            let got = cond_indep_form(&g, &Kernel::del(h_dom)?, &Kernel::del(k_dom)?);
            assert!(
                matches!(&got, Err(Error::NotComposable { codomain: cod, domain: dom })
                    if cod == codomain && dom == domain),
                "cond_indep_form(h, del, del), {route}: expected NotComposable {{ codomain: {codomain:?}, domain: {domain:?} }}, observed {got:?}"
            );
        }
        Ok(())
    }

    /// `TooLarge` for `fst * snd` with no reservation source, naming `call`.
    #[track_caller]
    fn assert_overflow<T: std::fmt::Debug>(call: &str, got: &Result<T>, fst: usize, snd: usize) {
        assert!(
            matches!(got, Err(Error::TooLarge { fst: a, snd: b, source: None }) if *a == fst && *b == snd),
            "{call}: expected TooLarge {{ fst: {fst}, snd: {snd}, source: None }}, observed {got:?}"
        );
    }

    /// `NotAFactorList` with `arg`, `cod`, `list` and the reason
    /// `FactorListFault::OutOfRange`, naming `call`.
    #[track_caller]
    fn assert_factor_list<T: std::fmt::Debug>(
        call: &str,
        got: &Result<T>,
        arg: &str,
        cod: &FinObj,
        list: &[usize],
    ) {
        assert!(
            matches!(got, Err(Error::NotAFactorList { arg: name, codomain, list: found, reason })
                if *name == arg && codomain == cod && found == list
                    && *reason == FactorListFault::OutOfRange),
            "{call}: expected NotAFactorList {{ arg: {arg:?}, codomain: {cod:?}, list: {list:?}, \
             reason: OutOfRange }}, observed {got:?}"
        );
    }

    /// With `huge = 2^40`: `Kernel::select` returns `Error::NotAFactorList`
    /// with `"idx"`, the codomain and the whole list on `T ⊗ S` at `[1, 2]` and on the
    /// empty-domain kernel to `[huge]` at `[0, 0, 1]`, where `[0, 0]` alone
    /// overflows, and `Error::TooLarge` for `huge * huge` on that kernel at
    /// `[0, 0]`.
    #[test]
    fn select_rejects_each_input_in_order() -> Result<()> {
        let ts = obj_t()?.tensor(&obj_s()?)?;
        let joint = Kernel::state(ts.clone(), vec![r(1, 4); 4])?;
        assert_factor_list(
            "select(I → T ⊗ S, [1, 2])",
            &joint.select(&[1, 2]),
            "idx",
            &ts,
            &[1, 2],
        );
        let huge = 1_usize << 40;
        let wide = FinObj::new(huge);
        let empty = Kernel::<Exact>::new(FinObj::new(0), wide.clone(), Vec::new())?;
        assert_factor_list(
            "select(∅ → [2^40], [0, 0, 1])",
            &empty.select(&[0, 0, 1]),
            "idx",
            &wide,
            &[0, 0, 1],
        );
        assert_overflow(
            "select(∅ → [2^40], [0, 0])",
            &empty.select(&[0, 0]),
            huge,
            huge,
        );
        Ok(())
    }

    /// With `huge = 2^40`: `Kernel::select` on the empty-domain kernel to
    /// `[huge]` at `[0]` is that kernel, with no weight; on a kernel
    /// `[2] → [3]` at the empty list it is the kernel into `FinObj::unit()`
    /// whose weight at each input is 1, its column's sum.
    #[test]
    fn select_at_an_empty_domain_and_at_the_empty_list() -> Result<()> {
        let huge = 1_usize << 40;
        let empty = Kernel::<Exact>::new(FinObj::new(0), FinObj::new(huge), Vec::new())?;
        match empty.select(&[0]) {
            Ok(got) => assert_kernel("select(∅ → [2^40], [0])", &got, &empty),
            Err(e) => panic!(
                "select(∅ → [2^40], [0]): expected Ok({}), observed Err({e:?})",
                show(&empty)
            ),
        }
        let k = lit(
            FinObj::new(2),
            FinObj::new(3),
            &[&[r(1, 2), r(1, 4), r(1, 4)], &[r(0, 1), r(1, 3), r(2, 3)]],
        )?;
        let expected = Kernel::new(FinObj::new(2), FinObj::unit(), vec![r(1, 1), r(1, 1)])?;
        match k.select(&[]) {
            Ok(got) => assert_kernel("select([2] → [3], [])", &got, &expected),
            Err(e) => panic!(
                "select([2] → [3], []): expected Ok({}), observed Err({e:?})",
                show(&expected)
            ),
        }
        Ok(())
    }

    /// `cond_indep_asym_form` returns `Error::NotComposable` with the codomain
    /// of `b` and the domain of `h` on `b : I → T ⊗ S` with `h` on `S`, on `T`
    /// with an extra factor, and, ahead of an overflow of `2 * 2^63`, on the
    /// empty-domain `b : ∅ → [2^63]` with `h : [2] → [2]`; then
    /// `Error::TooLarge` for `2 * 2^63` on that `b` with the state
    /// `h : I → [2]`.
    #[test]
    fn cond_indep_asym_form_rejects_each_input_in_order() -> Result<()> {
        let (t, sp) = (obj_t()?, obj_s()?);
        let ts = t.tensor(&sp)?;
        let b = Kernel::state(ts.clone(), vec![r(1, 4); 4])?;
        let tsw = ts.tensor(&obj_w()?)?;
        for (route, h_dom) in [("h on S", &sp), ("h on T ⊗ S ⊗ W", &tsw)] {
            let hk = Kernel::<Exact>::del(h_dom)?;
            let got = cond_indep_asym_form(&b, &hk);
            assert!(
                matches!(&got, Err(Error::NotComposable { codomain, domain })
                    if *codomain == ts && domain == h_dom),
                "cond_indep_asym_form(I → T ⊗ S, del), {route}: expected NotComposable {{ \
                 codomain: {ts:?}, domain: {h_dom:?} }}, observed {got:?}"
            );
        }
        let (huge, two) = (1_usize << 63, FinObj::new(2));
        let wide = FinObj::new(huge);
        let empty = Kernel::<Exact>::new(FinObj::new(0), wide.clone(), Vec::new())?;
        let got = cond_indep_asym_form(&empty, &Kernel::identity(&two)?);
        assert!(
            matches!(&got, Err(Error::NotComposable { codomain, domain })
                if *codomain == wide && *domain == two),
            "cond_indep_asym_form(∅ → [2^63], 𝟙 [2]): expected NotComposable {{ codomain: \
             {wide:?}, domain: {two:?} }} ahead of the overflow, observed {got:?}"
        );
        let state = Kernel::state(two, vec![r(1, 2), r(1, 2)])?;
        assert_overflow(
            "cond_indep_asym_form(∅ → [2^63], I → [2])",
            &cond_indep_asym_form(&empty, &state),
            2,
            huge,
        );
        Ok(())
    }

    /// `is_cond_independent_asym` on `T ⊗ S ⊗ W` returns
    /// `Error::NotAFactorList` with the name, the codomain and the list of the
    /// first of `xs`, `zs`, `ys` with an index not below 3, and on the
    /// empty-domain kernel to `[2^40]`, `Error::NotAFactorList` with `"ys"` at
    /// `[0]`, `[0]`, `[1]`, where `[0]`,
    /// `[0]`, `[]` alone overflows, then `Error::TooLarge` for `2^40 * 2^40` at
    /// `[0]`, `[0]`, `[]`.
    #[test]
    fn is_cond_independent_asym_rejects_each_input_in_order() -> Result<()> {
        let tsw = obj_t()?.tensor(&obj_s()?)?.tensor(&obj_w()?)?;
        let state = Kernel::state(tsw.clone(), vec![r(1, 12); 12])?;
        for (route, xs, zs, ys, list) in [
            (
                "xs",
                &[3_usize, 0][..],
                &[5_usize][..],
                &[7_usize][..],
                &[3_usize, 0][..],
            ),
            ("zs", &[0], &[1, 4], &[9], &[1, 4]),
            ("ys", &[0, 0], &[], &[2, 3], &[2, 3]),
        ] {
            assert_factor_list(
                &format!(
                    "is_cond_independent_asym(I → T ⊗ S ⊗ W, {xs:?}, {zs:?}, {ys:?}), {route}"
                ),
                &is_cond_independent_asym(&state, xs, zs, ys),
                route,
                &tsw,
                list,
            );
        }
        let huge = 1_usize << 40;
        let wide = FinObj::new(huge);
        let empty = Kernel::<Exact>::new(FinObj::new(0), wide.clone(), Vec::new())?;
        assert_factor_list(
            "is_cond_independent_asym(∅ → [2^40], [0], [0], [1])",
            &is_cond_independent_asym(&empty, &[0], &[0], &[1]),
            "ys",
            &wide,
            &[1],
        );
        assert_overflow(
            "is_cond_independent_asym(∅ → [2^40], [0], [0], [])",
            &is_cond_independent_asym(&empty, &[0], &[0], &[]),
            huge,
            huge,
        );
        Ok(())
    }

    /// `(on, off)` weights of the first `k` terms against the rest.
    fn split_weight(k: usize) -> Result<Kernel<Exact>> {
        let denominator = i64::try_from(k + 1).expect("invariant: test sizes fit in i64");
        Kernel::state(obj_s()?, vec![closed_form(k), r(1, denominator)])
    }

    #[test]
    fn composites_match_closed_forms_across_threshold() -> Result<()> {
        for m in [PAR_THRESHOLD - 1, PAR_THRESHOLD, 3 * PAR_THRESHOLD + 7] {
            let k = m / 2;
            let middle = FinObj::new(m);
            let denominator = i64::try_from(m).expect("invariant: test sizes fit in i64");
            let mut weights = telescoping(m - 1);
            weights.push(r(1, denominator));
            let expected = split_weight(k)?;

            let outputs: Vec<usize> = (0..m).map(|y| usize::from(y >= k)).collect();
            let f = Kernel::state(middle.clone(), weights.clone())?;
            let g = points(middle.clone(), obj_s()?, &outputs)?;
            assert_kernel(
                &format!("compose over {m} terms"),
                &f.compose(&g)?,
                &expected,
            );

            let zero = Exact::zero();
            let on_off: Vec<(Exact, Exact)> = weights
                .into_iter()
                .enumerate()
                .map(|(y, weight)| {
                    if y < k {
                        (weight, zero.clone())
                    } else {
                        (zero.clone(), weight)
                    }
                })
                .collect();
            let by_s: Vec<Exact> = on_off
                .iter()
                .map(|(on, _)| on.clone())
                .chain(on_off.iter().map(|(_, off)| off.clone()))
                .collect();
            let by_m: Vec<Exact> = on_off
                .iter()
                .flat_map(|(on, off)| [on.clone(), off.clone()])
                .collect();
            let s_then_m = Kernel::state(obj_s()?.tensor(&middle)?, by_s)?;
            let m_then_s = Kernel::state(middle.tensor(&obj_s()?)?, by_m)?;
            assert_kernel(
                &format!("marginal_fst over {m} terms"),
                &s_then_m.marginal_fst(&obj_s()?, &middle)?,
                &expected,
            );
            assert_kernel(
                &format!("marginal_snd over {m} terms"),
                &m_then_s.marginal_snd(&middle, &obj_s()?)?,
                &expected,
            );
        }
        Ok(())
    }

    #[test]
    fn oversized_kernels_are_too_large_errors() {
        let n = 1_usize << 31;
        let got = Kernel::<Exact>::identity(&FinObj::new(n));
        assert!(
            matches!(got, Err(Error::TooLarge { fst, snd, source: Some(_) }) if fst == n && snd == n),
            "expected TooLarge with a source on 2^62 entries past isize::MAX bytes, observed {got:?}"
        );
        let n = 1_usize << 46;
        let got = Kernel::<Exact>::del(&FinObj::new(n));
        assert!(
            matches!(got, Err(Error::TooLarge { fst, snd: 1, source: Some(_) }) if fst == n),
            "expected TooLarge with a source from the allocator on 2^46 entries, observed {got:?}"
        );
        let n = 1_usize << 32;
        let got = Kernel::<Exact>::copy(&FinObj::new(n));
        assert!(
            matches!(got, Err(Error::TooLarge { fst, snd, source: None }) if fst == n && snd == n),
            "expected TooLarge from an overflowing n·n with no source, observed {got:?}"
        );
        let m = 1_usize << 33;
        let got = Kernel::<Exact>::swap(&FinObj::new(n), &FinObj::new(m));
        assert!(
            matches!(got, Err(Error::TooLarge { fst, snd, source: None }) if fst == n && snd == m),
            "expected TooLarge from an overflowing n·m with fst = n, snd = m and no source, observed {got:?}"
        );
    }

    #[test]
    fn too_large_reports_its_source_through_the_error_trait() {
        let reservation = Kernel::<Exact>::identity(&FinObj::new(1_usize << 31));
        let source = reservation.as_ref().err().and_then(StdError::source);
        assert!(
            source.is_some_and(|source| source.is::<TryReserveError>()),
            "expected a TryReserveError source on a failed reservation, observed {source:?}"
        );
        let overflow = FinObj::new(usize::MAX).tensor(&FinObj::new(2));
        let source = overflow.as_ref().err().and_then(StdError::source);
        assert!(
            source.is_none(),
            "expected no source on an overflowing product, observed {source:?}"
        );
    }

    /// The observations of the post's table as `(W, H, T3, sprinkler on)`, each
    /// component an index into its object.
    const TABLE: [(usize, usize, usize, bool); 7] = [
        (0, 1, 1, false),
        (0, 0, 0, true),
        (1, 0, 0, true),
        (1, 1, 1, true),
        (2, 1, 2, false),
        (1, 0, 2, true),
        (0, 1, 2, false),
    ];

    fn climate_index(w: usize, h: usize, t: usize) -> usize {
        w * 6 + h * 3 + t
    }

    #[test]
    fn sprinkler_eq_9_is_exact_at_either_fill() -> Result<()> {
        let hum = FinObj::labeled(vec!["dry".to_owned(), "humid".to_owned()])?;
        let t3 = FinObj::labeled(vec!["hot".to_owned(), "mild".to_owned(), "cold".to_owned()])?;
        let climate = obj_w()?.tensor(&hum)?.tensor(&t3)?;

        let mut atoms = vec![Exact::zero(); climate.card()];
        atoms[climate_index(0, 0, 0)] = r(1, 5);
        atoms[climate_index(2, 1, 2)] = r(3, 10);
        atoms[climate_index(1, 1, 1)] = r(3, 10);
        atoms[climate_index(1, 0, 0)] = r(1, 5);
        let p = Kernel::state(climate.clone(), atoms)?;

        let expected = Kernel::state(obj_s()?, vec![r(7, 10), r(3, 10)])?;
        for fill_on in [false, true] {
            let mut on = vec![fill_on; climate.card()];
            for (w, h, t, row_on) in TABLE {
                on[climate_index(w, h, t)] = row_on;
            }
            let outputs: Vec<usize> = on.iter().map(|&row_on| usize::from(!row_on)).collect();
            let f = points(climate.clone(), obj_s()?, &outputs)?;
            assert_kernel(
                &format!("f ∘ p with fill_on = {fill_on}"),
                &p.compose(&f)?,
                &expected,
            );
        }
        Ok(())
    }
}

/// `c ⊗ₘ s : T ⊗ W → W ⊗ S`, the literal.
fn c_tensor_s() -> peluang::error::Result<peluang::kernel::Kernel<peluang::prob::Exact>> {
    use crate::fixtures::{lit, obj_s, obj_t, obj_w, r};

    lit(
        obj_t()?.tensor(&obj_w()?)?,
        obj_w()?.tensor(&obj_s()?)?,
        &[
            &[r(1, 6), r(1, 3), r(1, 6), r(1, 3), r(0, 1), r(0, 1)],
            &[r(1, 2), r(0, 1), r(1, 2), r(0, 1), r(0, 1), r(0, 1)],
            &[r(0, 1), r(1, 2), r(0, 1), r(1, 2), r(0, 1), r(0, 1)],
            &[r(0, 1), r(0, 1), r(1, 12), r(1, 6), r(1, 4), r(1, 2)],
            &[r(0, 1), r(0, 1), r(1, 4), r(0, 1), r(3, 4), r(0, 1)],
            &[r(0, 1), r(0, 1), r(0, 1), r(1, 4), r(0, 1), r(3, 4)],
        ],
    )
}

#[cfg(feature = "f64-prob")]
mod float_kernels {
    use crate::c_tensor_s;
    use crate::fixtures::{c, d, f, h, hot, k, obj_p, obj_s, obj_t, obj_w, psi_t, s};
    use num_traits::ToPrimitive;
    use peluang::almost_sure::as_equal;
    use peluang::bayes::{bayesian_inverse, is_bayesian_inverse};
    use peluang::deterministic::{is_as_deterministic, is_deterministic};
    use peluang::error::{Error, Result};
    use peluang::finset::FinObj;
    use peluang::independence::{is_cond_independent_state, is_independent};
    use peluang::kernel::Kernel;
    use peluang::markov::{Compose, Tensor};
    use peluang::prob::{Exact, F64_TOLERANCE, Prob};
    use peluang::prob_space::is_state_preserving;

    fn column(weights: Vec<f64>) -> Result<Kernel<f64>> {
        Kernel::new(FinObj::new(1), FinObj::new(weights.len()), weights)
    }

    /// `k` with each weight of each `Kernel::column` converted to `f64`,
    /// through `Kernel::new`.
    fn floats(k: &Kernel<Exact>) -> Result<Kernel<f64>> {
        let data: Vec<f64> = (0..k.domain().card())
            .filter_map(|x| k.column(x))
            .flatten()
            .map(|weight| {
                weight
                    .to_f64()
                    .expect("invariant: fixture weights are finite")
            })
            .collect();
        Kernel::new(k.domain().clone(), k.codomain().clone(), data)
    }

    #[track_caller]
    fn assert_approx(side: &str, observed: &Kernel<f64>, expected: &Kernel<f64>) {
        assert!(
            observed.approx_eq(expected),
            "{side}: expected {expected:?} within {F64_TOLERANCE}, observed {observed:?}"
        );
    }

    #[test]
    fn approx_eq_holds_within_tolerance_only() -> Result<()> {
        let base = column(vec![0.5, 0.5])?;
        let within = column(vec![0.5 + F64_TOLERANCE / 4.0, 0.5 - F64_TOLERANCE / 4.0])?;
        let beyond = column(vec![0.5 + 2.0 * F64_TOLERANCE, 0.5 - 2.0 * F64_TOLERANCE])?;
        assert_ne!(base, within, "expected the pair to differ as values");
        assert_approx("within tolerance", &within, &base);
        let observed = beyond.approx_eq(&base);
        assert!(
            !observed,
            "expected false beyond F64_TOLERANCE, observed {observed}"
        );
        Ok(())
    }

    #[test]
    fn compose_is_chapman_kolmogorov() -> Result<()> {
        assert_approx(
            "c ≫ s",
            &floats(&c()?)?.compose(&floats(&s()?)?)?,
            &floats(&h()?)?,
        );
        Ok(())
    }

    #[test]
    fn tensor_has_the_first_factor_major() -> Result<()> {
        assert_approx(
            "c ⊗ₘ s",
            &floats(&c()?)?.tensor(&floats(&s()?)?)?,
            &floats(&c_tensor_s()?)?,
        );
        Ok(())
    }

    #[test]
    fn marginals_of_the_joint() -> Result<()> {
        let (w, sp) = (obj_w()?, obj_s()?);
        let joint = floats(&f()?)?;
        assert_approx(
            "marginal_fst",
            &joint.marginal_fst(&w, &sp)?,
            &floats(&c()?)?,
        );
        assert_approx(
            "marginal_snd",
            &joint.marginal_snd(&w, &sp)?,
            &floats(&h()?)?,
        );
        Ok(())
    }

    #[test]
    fn is_deterministic_under_approx_eq() -> Result<()> {
        let tilt = F64_TOLERANCE / 4.0;
        let near = Kernel::new(obj_s()?, obj_t()?, vec![1.0 - tilt, tilt, 0.0, 1.0])?;
        for (name, kernel, expected) in [
            ("d", floats(&d()?)?, true),
            ("within tolerance of a function", near, true),
            ("s", floats(&s()?)?, false),
        ] {
            let observed = is_deterministic(&kernel)?;
            assert_eq!(
                observed, expected,
                "is_deterministic({name}) on {kernel:?}: expected {expected}, observed {observed}"
            );
        }
        Ok(())
    }

    #[test]
    fn is_independent_under_approx_eq() -> Result<()> {
        let tp = obj_t()?.tensor(&obj_p()?)?;
        let tilted =
            |tilt: f64| Kernel::state(tp.clone(), vec![0.25 + tilt, 0.25 - tilt, 0.25, 0.25]);
        let (within, beyond) = (F64_TOLERANCE / 4.0, 4.0 * F64_TOLERANCE);
        let two_inputs = Kernel::new(
            FinObj::new(2),
            tp.clone(),
            vec![
                0.25 + within,
                0.25 - within,
                0.25,
                0.25,
                0.1 + beyond,
                0.4 - beyond,
                0.1,
                0.4,
            ],
        )?;
        for (name, kernel, expected) in [
            ("uniform product", tilted(0.0)?, true),
            ("tilted by F64_TOLERANCE / 4", tilted(within)?, true),
            ("tilted by 4 · F64_TOLERANCE", tilted(beyond)?, false),
            (
                "input 0 tilted by F64_TOLERANCE / 4, input 1 by 4 · F64_TOLERANCE",
                two_inputs,
                false,
            ),
        ] {
            let observed = is_independent(&kernel, &obj_t()?, &obj_p()?)?;
            assert_eq!(
                observed, expected,
                "is_independent({name}) on {kernel:?}: expected {expected}, observed {observed}"
            );
        }
        Ok(())
    }

    /// On states on `[2] ⊗ [2] ⊗ [2]` with weight index `x * 4 + w * 2 + y`,
    /// `p(w0) = 1 - 1e-6` and `p(w1) = 1e-6`, and the lists `[0]`, `[1]`,
    /// `[2]`: `false` where the two products at `(x0, w1, y0)` differ by
    /// `2.5e-13`, `true` where they are equal at each `w`, and `false` where
    /// they differ at `(x0, w1, y0)` by `1e-21`, which is between
    /// `F64_TOLERANCE * p(w1)²`, `1e-24`, and `F64_TOLERANCE * p(w1)`, `1e-18`.
    #[test]
    fn is_cond_independent_state_scales_the_tolerance_by_the_mass_of_w() -> Result<()> {
        let two = FinObj::new(2);
        let cod = two.tensor(&two)?.tensor(&two)?;
        let quarter = (1.0 - 1e-6) / 4.0;
        let dependent = Kernel::state(
            cod.clone(),
            vec![quarter, quarter, 5e-7, 0.0, quarter, quarter, 0.0, 5e-7],
        )?;
        let independent = Kernel::state(
            cod.clone(),
            vec![
                quarter, quarter, 1.25e-7, 1.25e-7, quarter, quarter, 3.75e-7, 3.75e-7,
            ],
        )?;
        assert_flag(
            &format!(
                "is_cond_independent_state(x = y at w1, [0], [1], [2]) on {dependent:?}, where \
                 p(x0, w1, y0) · p(w1) = 5e-13 and p(x0, w1) · p(w1, y0) = 2.5e-13 differ by more \
                 than {F64_TOLERANCE} · p(w1)² = 1e-24"
            ),
            &is_cond_independent_state(&dependent, &[0], &[1], &[2]),
            false,
        );
        assert_flag(
            &format!(
                "is_cond_independent_state(product at w0 and at w1, [0], [1], [2]) on \
                 {independent:?}, within {F64_TOLERANCE} · p(w)² at each w"
            ),
            &is_cond_independent_state(&independent, &[0], &[1], &[2]),
            true,
        );

        // At (x0, w1, y0), with p(x0, w1, y0) = p(x1, w1, y1) = 2.50000001e-7
        // and p(x0, w1, y1) = p(x1, w1, y0) = 2.49999999e-7:
        //   p(w1)                    = 2 · 2.50000001e-7 + 2 · 2.49999999e-7 = 1e-6
        //   p(x0, w1, y0) · p(w1)    = 2.50000001e-7 · 1e-6 = 2.50000001e-13
        //   p(x0, w1) · p(w1, y0)    = 5e-7 · 5e-7          = 2.5e-13
        //   difference               = 1e-21
        //   F64_TOLERANCE · p(w1)²   = 1e-12 · 1e-12        = 1e-24
        //   F64_TOLERANCE · p(w1)    = 1e-12 · 1e-6         = 1e-18
        let (high, low) = (2.500_000_01e-7_f64, 2.499_999_99e-7_f64);
        let mass = high + low + low + high;
        let difference = (high * mass - (high + low) * (high + low)).abs();
        let (square_bound, linear_bound) = (F64_TOLERANCE * mass * mass, F64_TOLERANCE * mass);
        assert!(
            100.0 * square_bound < difference && 100.0 * difference < linear_bound,
            "|p(x0, w1, y0) · p(w1) − p(x0, w1) · p(w1, y0)| with p(w1) = {mass:e}: expected \
             about 1e-21, above 100 · {square_bound:e} and below {linear_bound:e} / 100, observed \
             {difference:e}"
        );
        let slight = Kernel::state(
            cod,
            vec![quarter, quarter, high, low, quarter, quarter, low, high],
        )?;
        assert_flag(
            &format!(
                "is_cond_independent_state(slightly dependent at w1, [0], [1], [2]) on \
                 {slight:?}, where p(x0, w1, y0) · p(w1) = 2.50000001e-13 and p(x0, w1) · \
                 p(w1, y0) = 2.5e-13 differ by {difference:e}, more than {F64_TOLERANCE} · p(w1)² \
                 = {square_bound:e} and less than {F64_TOLERANCE} · p(w1) = {linear_bound:e}"
            ),
            &is_cond_independent_state(&slight, &[0], &[1], &[2]),
            false,
        );
        Ok(())
    }

    /// On the state on `[2] ⊗ [2] ⊗ [2]` with weight index `x * 4 + w * 2 + y`,
    /// weight `0.25` at each `(x, w0, y)`, weight `5e-171` at `(x0, w1, y0)`
    /// and at `(x1, w1, y1)` and weight `0` at `(x0, w1, y1)` and at
    /// `(x1, w1, y0)`, and the lists `[0]`, `[1]`, `[2]`: `p(w1)` is
    /// `5e-171 + 5e-171`, the scale `p(w1) · p(w1)`, about `1e-340`, is `0` in
    /// `f64`, as are `p(x0, w1, y0) · p(w1)`, about `5e-341`, and
    /// `p(x0, w1) · p(w1, y0)`, about `2.5e-341`, so the comparison at `w1` is
    /// `0 == 0`.
    #[test]
    fn is_cond_independent_state_compares_with_bound_zero_where_the_scale_underflows() -> Result<()>
    {
        let two = FinObj::new(2);
        let cod = two.tensor(&two)?.tensor(&two)?;
        let half = 5e-171_f64;
        let mass = half + half;
        for (name, observed) in [
            ("scale p(w1) · p(w1)", mass * mass),
            ("p(x0, w1, y0) · p(w1)", half * mass),
            ("p(x0, w1) · p(w1, y0)", half * half),
        ] {
            assert!(
                observed == 0.0,
                "{name} with p(w1) = {mass:e}: expected 0 in f64, observed {observed:e}"
            );
        }
        let dependent = Kernel::state(cod, vec![0.25, 0.25, half, 0.0, 0.25, 0.25, 0.0, half])?;
        assert_flag(
            &format!(
                "is_cond_independent_state(x = y at w1, [0], [1], [2]) on {dependent:?}, where \
                 the bound {F64_TOLERANCE} · p(w1)² and both products at w1 are 0 in f64"
            ),
            &is_cond_independent_state(&dependent, &[0], &[1], &[2]),
            true,
        );
        Ok(())
    }

    #[test]
    fn approx_eq_scaled_multiplies_the_tolerance_by_the_scale() {
        for (name, a, b, scale, expected) in [
            (
                "5e-13 against 2.5e-13 at scale 1e-12",
                5e-13_f64,
                2.5e-13,
                1e-12,
                false,
            ),
            (
                "5e-13 + 5e-25 against 5e-13 at scale 1e-12",
                5e-13 + 5e-25,
                5e-13,
                1e-12,
                true,
            ),
            (
                "5e-13 against 2.5e-13 at scale 1",
                5e-13,
                2.5e-13,
                1.0,
                true,
            ),
            ("0.25 against 0.25 at scale 0", 0.25, 0.25, 0.0, true),
            ("1e-300 against 0 at scale 0", 1e-300, 0.0, 0.0, false),
        ] {
            let observed = a.approx_eq_scaled(&b, &scale);
            assert_eq!(
                observed, expected,
                "f64 approx_eq_scaled, {name}, bound {F64_TOLERANCE} · {scale}: expected \
                 {expected}, observed {observed}"
            );
        }
    }

    #[track_caller]
    fn assert_flag(call: &str, got: &Result<bool>, expected: bool) {
        assert!(
            matches!(got, Ok(observed) if *observed == expected),
            "{call}: expected Ok({expected}), observed {got:?}"
        );
    }

    #[track_caller]
    fn assert_inverse(call: &str, got: &Result<Kernel<f64>>, expected: &Kernel<f64>) {
        assert!(
            matches!(got, Ok(observed) if observed.approx_eq(expected)),
            "{call}: expected Ok({expected:?}) within {F64_TOLERANCE}, observed {got:?}"
        );
    }

    #[test]
    fn bayesian_inverse_under_approx_eq() -> Result<()> {
        let (w, t, c) = (obj_w()?, obj_t()?, floats(&c()?)?);
        let third = 1.0 / 3.0;
        let plain = Kernel::new(
            w.clone(),
            t.clone(),
            vec![1.0, 0.0, third, 1.0 - third, 0.0, 1.0],
        )?;
        let filled = Kernel::new(w, t, vec![1.0, 0.0, 1.0, 0.0, 0.5, 0.5])?;
        for (name, p, expected) in [
            ("psi_t", floats(&psi_t()?)?, plain),
            ("hot, no mass at rainy", floats(&hot()?)?, filled),
        ] {
            assert_inverse(
                &format!("bayesian_inverse({name}, c)"),
                &bayesian_inverse(&p, &c),
                &expected,
            );
        }
        Ok(())
    }

    #[test]
    fn is_bayesian_inverse_under_approx_eq() -> Result<()> {
        let (psi_t, c) = (floats(&psi_t()?)?, floats(&c()?)?);
        let (third, tilt) = (1.0 / 3.0, F64_TOLERANCE / 4.0);
        let inverse = |hot_at_cloudy: f64| {
            Kernel::new(
                obj_w()?,
                obj_t()?,
                vec![1.0, 0.0, hot_at_cloudy, 1.0 - hot_at_cloudy, 0.0, 1.0],
            )
        };
        for (name, g, expected) in [
            ("cloudy (1/3, 2/3)", inverse(third)?, true),
            (
                "cloudy tilted by F64_TOLERANCE / 4",
                inverse(third + tilt)?,
                true,
            ),
            ("cloudy (2/3, 1/3)", inverse(1.0 - third)?, false),
        ] {
            assert_flag(
                &format!("is_bayesian_inverse(psi_t, c, {name}) on {g:?}"),
                &is_bayesian_inverse(&psi_t, &c, &g),
                expected,
            );
        }
        Ok(())
    }

    #[test]
    fn is_state_preserving_under_approx_eq() -> Result<()> {
        let (psi_t, c) = (floats(&psi_t()?)?, floats(&c()?)?);
        let (within, beyond) = (F64_TOLERANCE / 4.0, 4.0 * F64_TOLERANCE);
        let state = |tilt: f64| Kernel::state(obj_w()?, vec![0.1 + tilt, 0.3 - tilt, 0.6]);
        let (composite, tilted) = (psi_t.compose(&c)?, state(within)?);
        assert_ne!(
            composite, tilted,
            "expected psi_t ≫ c and (1/10, 3/10, 3/5) tilted by F64_TOLERANCE / 4 to differ as \
             values"
        );
        for (name, phi, expected) in [
            ("(1/10, 3/10, 3/5)", state(0.0)?, true),
            ("tilted by F64_TOLERANCE / 4", tilted, true),
            ("tilted by 4 · F64_TOLERANCE", state(beyond)?, false),
        ] {
            assert_flag(
                &format!("is_state_preserving(psi_t, c, {name}) on {phi:?}"),
                &is_state_preserving(&psi_t, &c, &phi),
                expected,
            );
        }
        Ok(())
    }

    /// The expected values are those of a measured run.
    #[test]
    fn is_bayesian_inverse_passes_two_kernels_that_fail_as_equal_measured() -> Result<()> {
        let two = FinObj::new(2);
        let p = Kernel::state(two.clone(), vec![1.0 - 1e-13, 1e-13])?;
        let id = Kernel::<f64>::identity(&two)?;
        let constant = Kernel::<f64>::from_fn(two.clone(), two, |_| 0)?;
        assert_flag(
            "measured: is_bayesian_inverse((1 - 1e-13, 1e-13), 𝟙, 𝟙)",
            &is_bayesian_inverse(&p, &id, &id),
            true,
        );
        assert_flag(
            "measured: is_bayesian_inverse((1 - 1e-13, 1e-13), 𝟙, constant 0)",
            &is_bayesian_inverse(&p, &id, &constant),
            true,
        );
        assert_flag(
            "measured: as_equal((1 - 1e-13, 1e-13) ≫ 𝟙, 𝟙, constant 0)",
            &as_equal(&p.compose(&id)?, &id, &constant),
            false,
        );
        Ok(())
    }

    /// The expected column at `y0` is that of a measured run: the joint weight
    /// `1e-200 * 1e-200` at `(y0, x0)` is `0.0`.
    #[test]
    fn bayesian_inverse_fills_an_underflowed_column_uniformly_measured() -> Result<()> {
        let (two, three) = (FinObj::new(2), FinObj::new(3));
        let p = Kernel::state(two.clone(), vec![1e-200, 1.0])?;
        let f = Kernel::new(
            two.clone(),
            three.clone(),
            vec![1e-200, 0.5, 0.5, 0.0, 0.5, 0.5],
        )?;
        let expected = Kernel::new(three, two, vec![0.5, 0.5, 1e-200, 1.0, 1e-200, 1.0])?;
        assert_inverse(
            "measured: bayesian_inverse((1e-200, 1), x0 → (1e-200, 1/2, 1/2), x1 → (0, 1/2, 1/2))",
            &bayesian_inverse(&p, &f),
            &expected,
        );
        Ok(())
    }

    /// The expected values of the last two cases are those of a measured run.
    /// In the fourth case the weight `1e-200` of `tiny` at `x1` is below
    /// `F64_TOLERANCE` and `!= 0.0`, so `x1` counts as reached. In the fifth
    /// case the weight `1e-200 * 1e-200` of `under` at `x1` is `0.0`, so `x1`
    /// counts as unreached.
    #[test]
    fn is_as_deterministic_under_approx_eq() -> Result<()> {
        let (two, tilt) = (FinObj::new(2), F64_TOLERANCE / 4.0);
        let k = floats(&k()?)?;
        let near = Kernel::new(two.clone(), two.clone(), vec![1.0 - tilt, tilt, 0.5, 0.5])?;
        let tiny = Kernel::state(two.clone(), vec![1.0, 1e-200])?;
        let step = Kernel::new(
            two.clone(),
            two.clone(),
            vec![1.0, 0.0, 1.0 - 1e-200, 1e-200],
        )?;
        let under = tiny.compose(&step)?;
        assert_eq!(
            under.column(0),
            Some(&[1.0, 0.0][..]),
            "measured: expected (1, 1e-200) ≫ step = (1, 0), observed on the left"
        );
        for (name, p, f, expected) in [
            ("hot, k", floats(&hot()?)?, &k, true),
            ("psi_t, k", floats(&psi_t()?)?, &k, false),
            (
                "(1, 0), x0 within F64_TOLERANCE / 4 of a function",
                Kernel::state(two.clone(), vec![1.0, 0.0])?,
                &near,
                true,
            ),
            ("measured: (1, 1e-200), x1 → (1/2, 1/2)", tiny, &near, false),
            (
                "measured: (1, 1e-200) ≫ step, x1 → (1/2, 1/2)",
                under,
                &near,
                true,
            ),
        ] {
            assert_flag(
                &format!("is_as_deterministic({name}) on p = {p:?}, f = {f:?}"),
                &is_as_deterministic(&p, f),
                expected,
            );
        }
        Ok(())
    }

    #[test]
    fn new_rejects_nan_and_infinite_entries() {
        let got = column(vec![0.5, f64::NAN]);
        assert!(
            matches!(
                got,
                Err(Error::NegativeWeight {
                    input: 0,
                    output: 1
                })
            ),
            "expected NegativeWeight at the NaN entry, observed {got:?}"
        );
        let got = column(vec![f64::INFINITY, 0.0]);
        assert!(
            matches!(got, Err(Error::NotNormalized { input: 0 })),
            "expected NotNormalized on an infinite entry, observed {got:?}"
        );
    }

    #[test]
    fn new_accepts_a_column_within_tolerance() {
        let within = vec![0.5, 0.5 + F64_TOLERANCE / 2.0];
        let got = column(within);
        assert!(
            got.is_ok(),
            "expected Ok within F64_TOLERANCE of 1, observed {got:?}"
        );
        let beyond = vec![0.5, 0.5 + 2.0 * F64_TOLERANCE];
        let got = column(beyond);
        assert!(
            matches!(got, Err(Error::NotNormalized { input: 0 })),
            "expected NotNormalized beyond F64_TOLERANCE of 1, observed {got:?}"
        );
    }
}

#[cfg(feature = "f64-prob")]
mod float {
    use peluang::error::{Error, Result};
    use peluang::expectation::expectation;
    use peluang::finset::FinObj;
    use peluang::kernel::Kernel;
    use peluang::prob::{F64_TOLERANCE, Prob, verify_prob_axioms};

    /// On `[2] → [3]` with the columns `(0.2, 0.3, 0.5)` and
    /// `(0.6, 0.1, 0.3)` and the values `(-1.5, 2.25, -0.75)`: each entry
    /// against the fold of its three products from `0.0` in output order and
    /// against its decimal value, `0` and `-0.9`, within `F64_TOLERANCE`
    /// times the sum of the absolute products, `1.35` at each input.
    #[test]
    fn expectation_of_signed_values_is_the_hand_fold_within_the_scaled_tolerance() -> Result<()> {
        let weights = [[0.2, 0.3, 0.5], [0.6, 0.1, 0.3]];
        let values = [-1.5, 2.25, -0.75];
        let f = Kernel::new(FinObj::new(2), FinObj::new(3), weights.concat())?;
        let got = expectation(&f, &values)?;
        assert_eq!(
            got.len(),
            2,
            "expectation([2] → [3], 3 values): expected 2 entries, observed {got:?}"
        );
        for (x, (column, decimal)) in weights.iter().zip([0.0, -0.9]).enumerate() {
            let products = || {
                column
                    .iter()
                    .zip(values)
                    .map(|(weight, value)| weight * value)
            };
            let fold = products().fold(0.0, |acc, product| acc + product);
            let scale = products().fold(0.0, |acc, product: f64| acc + product.abs());
            assert!(
                (scale - 1.35).abs() <= F64_TOLERANCE,
                "the sum of the absolute products at input {x}: expected 1.35, observed {scale}"
            );
            for (name, expected) in [("the fold", fold), ("the decimal value", decimal)] {
                assert!(
                    got[x].approx_eq_scaled(&expected, &scale),
                    "expectation at input {x} against {name}: expected {expected:e} within \
                     {F64_TOLERANCE} · {scale}, observed {:e}",
                    got[x]
                );
            }
        }
        Ok(())
    }

    #[test]
    fn expectation_refuses_a_nan_and_each_infinity_with_its_index() -> Result<()> {
        let f = Kernel::new(FinObj::new(1), FinObj::new(3), vec![0.2, 0.3, 0.5])?;
        for (name, values, index) in [
            ("a NaN at 1", [0.5, f64::NAN, 1.0], 1),
            ("+∞ at 2", [0.5, -1.0, f64::INFINITY], 2),
            ("−∞ at 0", [f64::NEG_INFINITY, 0.0, 1.0], 0),
            ("+∞ at 1 and a NaN at 2", [0.0, f64::INFINITY, f64::NAN], 1),
        ] {
            let got = expectation(&f, &values);
            assert!(
                matches!(got, Err(Error::NotFinite { index: at }) if at == index),
                "expectation with {name}: expected NotFinite {{ index: {index} }}, observed \
                 {got:?}"
            );
        }
        let got = expectation(&f, &[f64::NAN, 1.0]);
        assert!(
            matches!(
                got,
                Err(Error::ValueLength {
                    expected: 3,
                    found: 2
                })
            ),
            "expectation with a NaN in 2 values over 3 outcomes: expected ValueLength {{ \
             expected: 3, found: 2 }} ahead of NotFinite, observed {got:?}"
        );
        Ok(())
    }

    #[test]
    fn expectation_accepts_a_finite_slice() -> Result<()> {
        let f = Kernel::new(FinObj::new(1), FinObj::new(4), vec![0.25; 4])?;
        let values = [f64::MAX, f64::MIN_POSITIVE, 5e-324, -0.0];
        let fold = values.iter().fold(0.0, |acc, value| acc + 0.25 * value);
        let got = expectation(&f, &values);
        assert!(
            matches!(&got, Ok(entries) if entries[..] == [fold]),
            "expectation with the values (f64::MAX, f64::MIN_POSITIVE, 5e-324, -0.0) at the \
             weight 0.25 each: expected Ok([{fold:e}]), observed {got:?}"
        );
        Ok(())
    }

    #[test]
    fn verify_prob_axioms_holds_on_nonzero_triple() {
        let got = verify_prob_axioms(&0.7_f64, &0.3, &0.5);
        assert!(
            got.is_ok(),
            "expected Ok(()) on (0.7, 0.3, 0.5), got {got:?}"
        );
    }

    #[test]
    fn verify_prob_axioms_holds_with_zero_sample() {
        let got = verify_prob_axioms(&0.0_f64, &1.0, &(2.0 / 3.0));
        assert!(got.is_ok(), "expected Ok(()) on (0, 1, 2/3), got {got:?}");
    }

    #[test]
    fn div_checked_by_zero_is_none() {
        let got = 0.6_f64.div_checked(&0.0);
        assert_eq!(got, None, "expected None for 0.6 ÷ 0.0, got {got:?}");
    }

    #[test]
    fn div_checked_rain_given_cold() {
        let got = 0.6_f64.div_checked(&0.8);
        let holds = matches!(got, Some(q) if q.approx_eq(&0.75));
        assert!(holds, "expected 0.6 ÷ 0.8 ≈ Some(0.75), got {got:?}");
    }

    #[test]
    fn is_normalized_true_on_complementary_pair() {
        let got = f64::is_normalized([0.7, 0.3]);
        assert!(got, "expected [0.7, 0.3] normalized (sum 1.0), got {got}");
    }

    #[test]
    fn is_normalized_true_within_tolerance() {
        let got = f64::is_normalized([0.1; 10]);
        assert!(
            got,
            "expected [0.1; 10] normalized within F64_TOLERANCE, got {got}"
        );
    }

    #[test]
    fn is_normalized_false_when_sum_exceeds_one() {
        let got = f64::is_normalized([0.7, 0.3, 0.1]);
        assert!(
            !got,
            "expected [0.7, 0.3, 0.1] not normalized (sum 1.1), got {got}"
        );
    }

    #[test]
    fn is_normalized_false_on_empty() {
        let got = f64::is_normalized(Vec::<f64>::new());
        assert!(!got, "expected [] not normalized (sum 0.0), got {got}");
    }

    #[test]
    fn is_nonneg_sign() {
        let pos = 0.6_f64.is_nonneg();
        let zero = 0.0_f64.is_nonneg();
        let neg = (-0.2_f64).is_nonneg();
        assert!(pos, "expected 0.6 nonneg, got {pos}");
        assert!(zero, "expected 0.0 nonneg, got {zero}");
        assert!(!neg, "expected -0.2 not nonneg, got {neg}");
    }
}
