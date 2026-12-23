//! `Compose::compose`, `Tensor::tensor`, `FinObj::tensor`,
//! `Kernel::marginal_fst` and `Kernel::marginal_snd`, on `Exact` weights, under
//! an allocator that refuses allocations of at least the bytes of 64 `Exact`
//! weights: each returns `Error::TooLarge` with the sizes of the refused
//! reservation and a `TryReserveError` source, for the buffer of the result,
//! the buffer of the terms of `compose` and `marginal_snd`, and the three factor
//! list routes, the factor list of `FinObj::tensor` and the domain and codomain
//! factor lists of `Tensor::tensor`, which reserve `Factor`s of that byte size. `compose` on
//! an empty domain and `marginal_fst` reserve no terms under it. Under it,
//! `prob_space::coupling` and `prob_space::is_state_preserving` return their
//! `Error::NotAState`, `Error::NotComposable` and, for `is_state_preserving`,
//! `Error::NotParallel` on kernels whose result buffer it refuses, each before
//! a reservation of that buffer, and `Error::TooLarge` for that buffer on the
//! same kernels with no rejection. Under it, `coupling` returns the
//! `Error::TooLarge` of the factor list of `X ⊗ Y` on an `f : X → Y` whose
//! `X.card() * Y.card()` weights it does not refuse. Under it,
//! `conditional::conditional_snd` returns `Error::TooLarge` for the buffer of
//! the result on an `f : I → [2] ⊗ Y`, and the `Error::TooLarge` of the factor
//! list of `Y ⊗ A` on an `f : A → [2] ⊗ Y` whose result buffer it does not
//! refuse. Under it, `Kernel::marginal` returns `Error::TooLarge` for its list
//! of factor cardinalities, for the factor list of the object of the kept
//! factors, for the table of `factor_offsets` of the kept factors and of the
//! other factors, and for the buffers of the result and of the terms, and
//! `independence::is_cond_independent_state` returns it for the list of the
//! indices of its three lists and for the result buffer of its first marginal.
//! Under it, `Kernel::select` and `independence::cond_indep_asym_form` return
//! `Error::TooLarge` for the buffer of the result, and
//! `independence::is_cond_independent_asym` for the buffer of the result of
//! its `select`. Under it, `rollout::trajectory` returns `Error::TooLarge` for the list of
//! its entries and for the copy of the start, `Kernel::from_states` for the
//! buffer of the result, `rollout::table` for the list of the steps of a
//! policy and for the list of its columns, and `expectation::expectation` for
//! the buffer of the result and for the buffer of the terms; `expectation` on
//! an empty domain reserves no terms under it. Under it, on inputs whose first
//! reservation it refuses, `trajectory` returns its `Error::NotComposable`,
//! `Kernel::from_states` its `Error::NotAState`, `table` its
//! `Error::NotParallel` and `expectation` its `Error::ValueLength`, each
//! before that reservation: the list of the entries of `trajectory`, the
//! factor list of `models_obj ⊗ policies_obj` of `table`, and the buffer of
//! the result of `Kernel::from_states` and of `expectation`. Under it,
//! `trajectory` returns its `Error::NotComposable` on a start whose copy it
//! refuses, and `table` its `Error::NotParallel` on a policy whose list of
//! steps it refuses. Under it, `filter::step` returns `Error::TooLarge` for
//! the buffer of its weights and for the buffer of the terms of a sum, and on
//! inputs whose buffer of weights it refuses, `step` returns its
//! `Error::NotAState`, its two `Error::NotComposable` and its
//! `Error::NoSuchObservation`, each before that reservation; on weights with
//! a left-projection `add` and an input whose weights sum to 0, `step`
//! returns `Error::NoUniformWeight` with no refusal and `Error::TooLarge`
//! under it. Under it, `information_flow::copy_then`,
//! `information_flow::copy_comp_natural` and `bayes::bayesian_inverse` return
//! `Error::TooLarge` for the buffer of the result of `copy_then` on the state
//! `g : I → [8]` at 0 and `h = 𝟙 [8]`, where `8 * 8` is `REFUSED`. Under it,
//! `GsDiagram::interp_in_order` returns `Error::TooLarge` for the buffer of
//! the joint kernel after a box into `[REFUSED]` whose output wire is not in
//! `outs`, and its `Error::NotABoxOrder` before that reservation. Under it,
//! `decision::hurwicz` returns `Error::TooLarge` for the buffer of the result
//! on a table of `REFUSED` alternatives, and its `Error::OptimismOutOfRange`
//! on that table before that reservation.
//! `refusing` restores the limit when `op` panics.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::TryReserveError;
use std::error::Error as StdError;
use std::fmt::Debug;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::ptr;

use peluang::bayes::bayesian_inverse;
use peluang::conditional::conditional_snd;
use peluang::decision::{ValueTable, hurwicz};
use peluang::diagram::GsDiagram;
use peluang::error::{Error, Result};
use peluang::expectation::expectation;
use peluang::filter::step;
use peluang::finset::{Factor, FinObj};
use peluang::independence::{
    cond_indep_asym_form, is_cond_independent_asym, is_cond_independent_state,
};
use peluang::information_flow::{copy_comp_natural, copy_then};
use peluang::kernel::Kernel;
use peluang::markov::{Compose, Tensor};
use peluang::prob::{Exact, Prob};
use peluang::prob_space::{coupling, is_state_preserving};
use peluang::rollout::{table, trajectory};

const REFUSED: usize = 64;

thread_local! {
    /// The allocation size in bytes at or above which this thread's allocations
    /// return null.
    static LIMIT: Cell<usize> = const { Cell::new(usize::MAX) };
}

/// The system allocator, refusing allocations at or above `LIMIT`.
struct Refusing;

// SAFETY: `alloc` returns null or the result of `System.alloc` for the same
// layout, and `dealloc` passes a pointer from `System.alloc` back to `System`
// with its layout. `LIMIT` is a const-initialized `Cell<usize>`, so reading it
// allocates nothing.
unsafe impl GlobalAlloc for Refusing {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if layout.size() >= LIMIT.get() {
            ptr::null_mut()
        } else {
            // SAFETY: the caller of `alloc` guarantees a layout of non-zero
            // size, the one precondition of `System.alloc`.
            unsafe { System.alloc(layout) }
        }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        // SAFETY: the caller passes a block of `layout` from `alloc`, which got
        // it from `System.alloc`.
        unsafe { System.dealloc(block, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Refusing = Refusing;

/// Sets `LIMIT` to `usize::MAX` when dropped.
struct LimitReset;

impl Drop for LimitReset {
    fn drop(&mut self) {
        LIMIT.set(usize::MAX);
    }
}

/// Runs `op` while this thread's allocations of `REFUSED` weights or more fail.
fn refusing<T>(op: impl FnOnce() -> Result<T>) -> Result<T> {
    let _reset = LimitReset;
    LIMIT.set(REFUSED * size_of::<Exact>());
    op()
}

/// Asserts `got` is `Error::TooLarge` for `rows * cols` with a
/// `TryReserveError` source, naming `route`.
#[track_caller]
fn assert_refused<T: Debug>(route: &str, got: &Result<T>, rows: usize, cols: usize) {
    let source = got.as_ref().err().and_then(StdError::source);
    assert!(
        matches!(got, Err(Error::TooLarge { fst, snd, source: Some(_) }) if *fst == rows && *snd == cols)
            && source.is_some_and(|source| source.is::<TryReserveError>()),
        "{route}: expected TooLarge {{ fst: {rows}, snd: {cols} }} with a TryReserveError source, observed {got:?}"
    );
}

/// The state on `cod` with weight 1 at output 0.
fn point_mass(cod: FinObj) -> Result<Kernel<Exact>> {
    Kernel::from_fn(FinObj::unit(), cod, |_| 0)
}

#[test]
fn compose_reports_a_refused_reservation() -> Result<()> {
    let wide = FinObj::new(REFUSED);

    let f = point_mass(FinObj::new(2))?;
    let g = Kernel::from_fn(FinObj::new(2), wide.clone(), |x| x)?;
    assert_refused("result buffer", &refusing(|| f.compose(&g)), 1, REFUSED);

    let f = point_mass(wide.clone())?;
    let g = Kernel::del(&wide)?;
    assert_refused("terms buffer", &refusing(|| f.compose(&g)), REFUSED, 1);
    Ok(())
}

#[test]
fn compose_of_an_empty_domain_computes_no_terms() -> Result<()> {
    let (empty, wide) = (FinObj::new(0), FinObj::new(REFUSED));
    let f = Kernel::<Exact>::new(empty.clone(), wide.clone(), Vec::new())?;
    let g = Kernel::del(&wide)?;
    let expected = Kernel::new(empty, FinObj::unit(), Vec::new())?;
    let got = refusing(|| f.compose(&g));
    assert!(
        got.as_ref().is_ok_and(|kernel| *kernel == expected),
        "compose over a middle object of {REFUSED} elements: expected {expected:?}, observed {got:?}"
    );
    Ok(())
}

#[test]
fn tensors_report_a_refused_reservation() -> Result<()> {
    let (one, wide) = (FinObj::new(1), FinObj::new(REFUSED));

    let f = point_mass(wide)?;
    let g = point_mass(one.clone())?;
    assert_refused(
        "Tensor::tensor, result buffer",
        &refusing(|| f.tensor(&g)),
        1,
        REFUSED,
    );

    let factors = (REFUSED * size_of::<Exact>()).div_ceil(size_of::<Factor>());
    let list = (1..factors).try_fold(one.clone(), |list, _| list.tensor(&one))?;
    assert_refused(
        "FinObj::tensor, factor list",
        &refusing(|| list.tensor(&FinObj::unit())),
        factors,
        1,
    );

    let f = Kernel::del(&list)?;
    let g = point_mass(FinObj::unit())?;
    assert_refused(
        "Tensor::tensor, domain factor list",
        &refusing(|| f.tensor(&g)),
        factors,
        1,
    );

    let f = point_mass(list)?;
    let g = point_mass(FinObj::unit())?;
    assert_refused(
        "Tensor::tensor, codomain factor list",
        &refusing(|| f.tensor(&g)),
        factors,
        1,
    );
    Ok(())
}

/// Asserts `got` is `Error::NotAState` with `expected`, naming `call`.
#[track_caller]
fn assert_not_a_state<T: Debug>(call: &str, got: &Result<T>, expected: &FinObj) {
    assert!(
        matches!(got, Err(Error::NotAState { domain }) if domain == expected),
        "{call}: expected NotAState {{ domain: {expected:?} }}, observed {got:?}"
    );
}

/// Asserts `got` is `Error::NotComposable` with `cod` and `dom`, naming `call`.
#[track_caller]
fn assert_not_composable<T: Debug>(call: &str, got: &Result<T>, cod: &FinObj, dom: &FinObj) {
    assert!(
        matches!(got, Err(Error::NotComposable { codomain, domain })
            if codomain == cod && domain == dom),
        "{call}: expected NotComposable {{ codomain: {cod:?}, domain: {dom:?} }}, observed {got:?}"
    );
}

/// With `f : [2] → [REFUSED]`, whose coupling holds `2 * REFUSED` weights:
/// `coupling` returns `Error::NotAState` on `(𝟙 [2], f)`,
/// `Error::NotComposable` on `(I → [3], f)` and `Error::TooLarge` for
/// `1 * (2 * REFUSED)` on `(I → [2], f)`.
#[test]
fn coupling_rejects_before_it_reserves_and_reports_a_refused_reservation() -> Result<()> {
    let (two, three) = (FinObj::new(2), FinObj::new(3));
    let f = Kernel::<Exact>::from_fn(two.clone(), FinObj::new(REFUSED), |x| x)?;
    let id = Kernel::<Exact>::identity(&two)?;
    let (on_two, on_three) = (point_mass(two.clone())?, point_mass(three.clone())?);
    assert_not_a_state("coupling(𝟙 [2], f)", &refusing(|| coupling(&id, &f)), &two);
    assert_not_composable(
        "coupling(I → [3], f)",
        &refusing(|| coupling(&on_three, &f)),
        &three,
        &two,
    );
    assert_refused(
        "coupling(I → [2], f), result buffer",
        &refusing(|| coupling(&on_two, &f)),
        1,
        2 * REFUSED,
    );
    Ok(())
}

/// With `f : [2] → [REFUSED]` and `phi : I → [REFUSED]`: `is_state_preserving`
/// returns `Error::NotAState` on `(𝟙 [2], f, phi)`, `Error::NotComposable` on
/// `(I → [3], f, phi)` and `Error::NotParallel` on `(I → [2], f, I → [2])`,
/// each before a reservation of `1 * REFUSED` weights, and `Error::TooLarge`
/// for `1 * REFUSED` on `(I → [2], f, phi)`.
#[test]
fn is_state_preserving_rejects_before_it_reserves_and_reports_a_refused_reservation() -> Result<()>
{
    let (unit, two, wide) = (FinObj::unit(), FinObj::new(2), FinObj::new(REFUSED));
    let three = FinObj::new(3);
    let f = Kernel::<Exact>::from_fn(two.clone(), wide.clone(), |x| x)?;
    let phi = point_mass(wide.clone())?;
    let id = Kernel::<Exact>::identity(&two)?;
    let (on_two, on_three) = (point_mass(two.clone())?, point_mass(three.clone())?);
    assert_not_a_state(
        "is_state_preserving(𝟙 [2], f, phi)",
        &refusing(|| is_state_preserving(&id, &f, &phi)),
        &two,
    );
    assert_not_composable(
        "is_state_preserving(I → [3], f, phi)",
        &refusing(|| is_state_preserving(&on_three, &f, &phi)),
        &three,
        &two,
    );
    let got = refusing(|| is_state_preserving(&on_two, &f, &on_two));
    let (fst, snd) = ((&unit, &wide), (&unit, &two));
    assert!(
        matches!(&got, Err(Error::NotParallel { fst: a, snd: b })
            if (&a.0, &a.1) == fst && (&b.0, &b.1) == snd),
        "is_state_preserving(I → [2], f, I → [2]): expected NotParallel {{ fst: {fst:?}, snd: \
         {snd:?} }}, observed {got:?}"
    );
    assert_refused(
        "is_state_preserving(I → [2], f, phi), result buffer",
        &refusing(|| is_state_preserving(&on_two, &f, &phi)),
        1,
        REFUSED,
    );
    Ok(())
}

/// With `X` of `factors` factors of one element, `factors * size_of::<Factor>()`
/// at or above the refused byte size, and `f : X → [2]`, whose coupling holds
/// `1 * 2` weights: `coupling` returns the `Error::TooLarge` of the factor list
/// of `X ⊗ [2]`, for `(factors + 1) * 1`, on `(I → X, f)`.
#[test]
fn coupling_reports_a_refused_factor_list_reservation() -> Result<()> {
    let (one, two) = (FinObj::new(1), FinObj::new(2));
    let factors = (REFUSED * size_of::<Exact>()).div_ceil(size_of::<Factor>());
    let list = (1..factors).try_fold(one.clone(), |list, _| list.tensor(&one))?;
    let psi = point_mass(list.clone())?;
    let f = Kernel::<Exact>::from_fn(list, two, |_| 0)?;
    assert_refused(
        "coupling(I → X, f), factor list of X ⊗ [2]",
        &refusing(|| coupling(&psi, &f)),
        factors + 1,
        1,
    );
    Ok(())
}

/// With `f : I → [2] ⊗ [REFUSED]`, whose conditional on `[REFUSED]` holds
/// `REFUSED * 2` weights: `conditional_snd` returns `Error::TooLarge` for
/// `REFUSED * 2`. With `Y` of `factors` factors of one element,
/// `factors * size_of::<Factor>()` at or above the refused byte size, and
/// `f : [1] → [2] ⊗ Y`, whose conditional on `Y` holds `1 * 2` weights:
/// `conditional_snd` returns the `Error::TooLarge` of the factor list of
/// `Y ⊗ [1]`, for `(factors + 1) * 1`.
#[test]
fn conditional_snd_reports_a_refused_reservation() -> Result<()> {
    let (one, two, wide) = (FinObj::new(1), FinObj::new(2), FinObj::new(REFUSED));
    let f = point_mass(two.tensor(&wide)?)?;
    assert_refused(
        "conditional_snd(I → [2] ⊗ [REFUSED]), result buffer",
        &refusing(|| conditional_snd(&f, &two, &wide)),
        REFUSED,
        2,
    );

    let factors = (REFUSED * size_of::<Exact>()).div_ceil(size_of::<Factor>());
    let list = (1..factors).try_fold(one.clone(), |list, _| list.tensor(&one))?;
    let f = Kernel::<Exact>::from_fn(one, two.tensor(&list)?, |_| 0)?;
    assert_refused(
        "conditional_snd([1] → [2] ⊗ Y), factor list of Y ⊗ [1]",
        &refusing(|| conditional_snd(&f, &two, &list)),
        factors + 1,
        1,
    );
    Ok(())
}

#[test]
fn refusing_restores_the_limit_when_op_panics() {
    let armed = Cell::new(0);
    let got = catch_unwind(AssertUnwindSafe(|| {
        refusing(|| -> Result<()> {
            armed.set(LIMIT.get());
            resume_unwind(Box::new("op panics"))
        })
    }));
    let restored = LIMIT.replace(usize::MAX);
    assert!(got.is_err(), "expected op to panic, observed {got:?}");
    assert_eq!(
        (armed.get(), restored),
        (REFUSED * size_of::<Exact>(), usize::MAX),
        "expected the limit armed during op and usize::MAX after its panic, observed on the left"
    );
}

#[test]
fn marginal_fst_reserves_no_terms() -> Result<()> {
    let (one, wide) = (FinObj::new(1), FinObj::new(REFUSED));
    let joint = point_mass(one.tensor(&wide)?)?;
    let expected = point_mass(one.clone())?;
    let got = refusing(|| joint.marginal_fst(&one, &wide));
    assert!(
        got.as_ref().is_ok_and(|kernel| *kernel == expected),
        "marginal_fst summing {REFUSED} terms: expected {expected:?}, observed {got:?}"
    );
    Ok(())
}

#[test]
fn marginals_report_a_refused_reservation() -> Result<()> {
    let (one, wide) = (FinObj::new(1), FinObj::new(REFUSED));
    let wide_first = point_mass(wide.tensor(&one)?)?;
    let wide_last = point_mass(one.tensor(&wide)?)?;
    for (route, got, rows, cols) in [
        (
            "marginal_fst, result buffer",
            refusing(|| wide_first.marginal_fst(&wide, &one)),
            1,
            REFUSED,
        ),
        (
            "marginal_snd, result buffer",
            refusing(|| wide_last.marginal_snd(&one, &wide)),
            1,
            REFUSED,
        ),
        (
            "marginal_snd, terms buffer",
            refusing(|| wide_first.marginal_snd(&wide, &one)),
            REFUSED,
            1,
        ),
    ] {
        assert_refused(route, &got, rows, cols);
    }
    Ok(())
}

/// The object of `count` factors of one element, for `count` at least 1.
fn ones(count: usize) -> Result<FinObj> {
    let one = FinObj::new(1);
    (1..count).try_fold(one.clone(), |list, _| list.tensor(&one))
}

/// With `indices` the number of `usize` whose bytes reach the refused byte
/// size and `factors` the number of `Factor`s whose bytes reach it:
/// `Kernel::marginal` returns `Error::TooLarge` for `indices * 1` on a state
/// with `indices` factors, for `factors * 1` on a state with `factors` factors
/// and every index kept, for `1 * indices` on `I → [indices] ⊗ [1]` at the
/// lists `[0]` and `[1]`, and for `1 * REFUSED` and `REFUSED * 1` on
/// `I → [REFUSED] ⊗ [1]` at the lists `[0]` and `[1]`.
#[test]
fn marginal_reports_a_refused_reservation() -> Result<()> {
    let (one, wide) = (FinObj::new(1), FinObj::new(REFUSED));
    let indices = (REFUSED * size_of::<Exact>()).div_ceil(size_of::<usize>());
    let factors = (REFUSED * size_of::<Exact>()).div_ceil(size_of::<Factor>());
    let every: Vec<usize> = (0..factors).collect();
    let many_indices = point_mass(ones(indices)?)?;
    let many_factors = point_mass(ones(factors)?)?;
    let long_first = point_mass(FinObj::new(indices).tensor(&one)?)?;
    let wide_first = point_mass(wide.tensor(&one)?)?;
    for (route, got, rows, cols) in [
        (
            "marginal, list of factor cardinalities",
            refusing(|| many_indices.marginal(&[])),
            indices,
            1,
        ),
        (
            "marginal, factor list of the object of the kept factors",
            refusing(|| many_factors.marginal(&every)),
            factors,
            1,
        ),
        (
            "marginal, table of the kept factors",
            refusing(|| long_first.marginal(&[0])),
            1,
            indices,
        ),
        (
            "marginal, table of the other factors",
            refusing(|| long_first.marginal(&[1])),
            1,
            indices,
        ),
        (
            "marginal, result buffer",
            refusing(|| wide_first.marginal(&[0])),
            1,
            REFUSED,
        ),
        (
            "marginal, terms buffer",
            refusing(|| wide_first.marginal(&[1])),
            REFUSED,
            1,
        ),
    ] {
        assert_refused(route, &got, rows, cols);
    }
    Ok(())
}

/// With `indices` the number of `usize` whose bytes reach the refused byte
/// size: `is_cond_independent_state` returns `Error::TooLarge` for
/// `indices * 1` on a state with `indices` factors and every index in `xs`,
/// and for `1 * REFUSED` on `I → [REFUSED] ⊗ [1] ⊗ [1]` at the lists `[0]`,
/// `[1]`, `[2]`.
#[test]
fn is_cond_independent_state_reports_a_refused_reservation() -> Result<()> {
    let (one, wide) = (FinObj::new(1), FinObj::new(REFUSED));
    let indices = (REFUSED * size_of::<Exact>()).div_ceil(size_of::<usize>());
    let every: Vec<usize> = (0..indices).collect();
    let many_indices = point_mass(ones(indices)?)?;
    assert_refused(
        "is_cond_independent_state, list of the indices of the three lists",
        &refusing(|| is_cond_independent_state(&many_indices, &every, &[], &[])),
        indices,
        1,
    );
    let wide_first = point_mass(wide.tensor(&one)?.tensor(&one)?)?;
    assert_refused(
        "is_cond_independent_state, result buffer of the marginal on the three lists",
        &refusing(|| is_cond_independent_state(&wide_first, &[0], &[1], &[2])),
        1,
        REFUSED,
    );
    Ok(())
}

/// On inputs whose first reservation the allocator refuses, with `entries`
/// the number of `Kernel<Exact>` whose bytes reach the refused byte size and
/// `factors` that number for `Factor`: `trajectory` returns
/// `Error::NotComposable` on a start `I → [1]` and `entries - 1` steps,
/// `entries - 2` of `𝟙 [1]` followed by `𝟙 [2]`; `Kernel::from_states` returns
/// `Error::NotAState` on `REFUSED - 1` states `I → [1]` followed by `𝟙 [1]`;
/// `table` returns `Error::NotParallel` on a `models_obj` of `factors - 1`
/// factors of one element, the `policies_obj` `[1]`, one model on `[1]`, one
/// policy with no action and the outcomes `[2]`; `expectation` returns
/// `Error::ValueLength` on `[REFUSED] → I` and no value. On inputs whose
/// first reservation it does not refuse: `trajectory` returns
/// `Error::NotComposable` on a start `I → [REFUSED]`, whose copy it refuses,
/// and the step `𝟙 [2]`; `table` returns `Error::NotParallel` on one model on
/// `[1]`, one policy of as many actions as `&Kernel<Exact>` reach the refused
/// byte size, whose list of steps it refuses, and the outcomes `[2]`.
#[test]
fn trajectory_from_states_table_and_expectation_reject_before_they_reserve() -> Result<()> {
    let (unit, one, two) = (FinObj::unit(), FinObj::new(1), FinObj::new(2));
    let wide = FinObj::new(REFUSED);
    let refused = REFUSED * size_of::<Exact>();
    let id_one = Kernel::<Exact>::identity(&one)?;
    let id_two = Kernel::<Exact>::identity(&two)?;

    let wide_start = point_mass(wide.clone())?;
    assert_not_composable(
        "trajectory(I → [REFUSED], [𝟙 [2]])",
        &refusing(|| trajectory(&wide_start, &[&id_two])),
        &wide,
        &two,
    );

    let entries = refused.div_ceil(size_of::<Kernel<Exact>>());
    let start = point_mass(one.clone())?;
    let mut walk = vec![&id_one; entries - 2];
    walk.push(&id_two);
    assert_not_composable(
        "trajectory(I → [1], entries - 2 of 𝟙 [1] followed by 𝟙 [2])",
        &refusing(|| trajectory(&start, &walk)),
        &one,
        &two,
    );

    let mut states = (1..REFUSED)
        .map(|_| point_mass(one.clone()))
        .collect::<Result<Vec<_>>>()?;
    states.push(id_one.clone());
    assert_not_a_state(
        "from_states([REFUSED], [1], REFUSED - 1 states and 𝟙 [1])",
        &refusing(|| Kernel::from_states(&wide, &one, &states)),
        &one,
    );

    let actions = refused.div_ceil(size_of::<&Kernel<Exact>>());
    let factors = refused.div_ceil(size_of::<Factor>());
    let (steps, long, many) = ([id_one], vec![0; actions], ones(factors - 1)?);
    let models = [(&start, &steps[..], &steps[0])];
    let (fst, snd) = ((&unit, &one), (&unit, &two));
    for (input, got) in [
        (
            format!("the models_obj [1], one policy of {actions} actions"),
            refusing(|| table(&one, &one, &two, &models, &[&long])),
        ),
        (
            format!(
                "a models_obj of {} factors, one policy with no action",
                factors - 1
            ),
            refusing(|| table(&many, &one, &two, &models, &[&[]])),
        ),
    ] {
        assert!(
            matches!(&got, Err(Error::NotParallel { fst: a, snd: b })
                if (&a.0, &a.1) == fst && (&b.0, &b.1) == snd),
            "table, {input} and the outcomes [2]: expected NotParallel {{ fst: {fst:?}, snd: \
             {snd:?} }}, observed {got:?}"
        );
    }

    let to_unit = Kernel::<Exact>::del(&wide)?;
    let got = refusing(|| expectation(&to_unit, &[]));
    assert!(
        matches!(
            got,
            Err(Error::ValueLength {
                expected: 1,
                found: 0
            })
        ),
        "expectation([REFUSED] → I, no value): expected ValueLength {{ expected: 1, found: 0 }}, \
         observed {got:?}"
    );
    Ok(())
}

/// `Kernel::select` at `[0]` and `is_cond_independent_asym` at `[0]`, `[]`,
/// `[1]` on `I → [REFUSED] ⊗ [1]`, and `cond_indep_asym_form` on
/// `b : I → [REFUSED]` and `h : I → [1]`, return `Error::TooLarge` for
/// `1 * REFUSED`, the buffer of the result of `select` and of
/// `cond_indep_asym_form`.
#[test]
fn select_and_def_20_report_a_refused_reservation() -> Result<()> {
    let (one, wide) = (FinObj::new(1), FinObj::new(REFUSED));
    let wide_first = point_mass(wide.tensor(&one)?)?;
    let (b, h) = (point_mass(wide)?, point_mass(one)?);
    for (route, got) in [
        (
            "select, result buffer",
            refusing(|| wide_first.select(&[0])),
        ),
        (
            "cond_indep_asym_form, result buffer",
            refusing(|| cond_indep_asym_form(&b, &h)),
        ),
    ] {
        assert_refused(route, &got, 1, REFUSED);
    }
    assert_refused(
        "is_cond_independent_asym, result buffer of select",
        &refusing(|| is_cond_independent_asym(&wide_first, &[0], &[], &[1])),
        1,
        REFUSED,
    );
    Ok(())
}

/// With `entries` the number of `Kernel<Exact>` whose bytes reach the refused
/// byte size: `trajectory` returns `Error::TooLarge` for `entries * 1` on a
/// start `I → [1]` and `entries - 1` identities of `[1]`, and for
/// `1 * REFUSED` on a start `I → [REFUSED]` and no step.
#[test]
fn trajectory_reports_a_refused_reservation() -> Result<()> {
    let one = FinObj::new(1);
    let entries = (REFUSED * size_of::<Exact>()).div_ceil(size_of::<Kernel<Exact>>());
    let id = Kernel::<Exact>::identity(&one)?;
    let start = point_mass(one)?;
    let steps = vec![&id; entries - 1];
    assert_refused(
        "trajectory, list of the entries",
        &refusing(|| trajectory(&start, &steps)),
        entries,
        1,
    );

    let wide = point_mass(FinObj::new(REFUSED))?;
    assert_refused(
        "trajectory, copy of the start",
        &refusing(|| trajectory(&wide, &[])),
        1,
        REFUSED,
    );
    Ok(())
}

/// `Kernel::from_states` returns `Error::TooLarge` for `REFUSED * 1` on
/// `REFUSED` states `I → [1]`.
#[test]
fn from_states_reports_a_refused_reservation() -> Result<()> {
    let (index, one) = (FinObj::new(REFUSED), FinObj::new(1));
    let states = (0..REFUSED)
        .map(|_| point_mass(one.clone()))
        .collect::<Result<Vec<_>>>()?;
    assert_refused(
        "from_states, result buffer",
        &refusing(|| Kernel::from_states(&index, &one, &states)),
        REFUSED,
        1,
    );
    Ok(())
}

/// With one model on `[1]`, `actions` the number of `&Kernel<Exact>` whose
/// bytes reach the refused byte size and `entries` that number for
/// `Kernel<Exact>`: `table` returns `Error::TooLarge` for `actions * 1` on
/// one policy of `actions` actions, and for `1 * entries` on `entries`
/// policies with no action.
#[test]
fn table_reports_a_refused_reservation() -> Result<()> {
    let one = FinObj::new(1);
    let refused = REFUSED * size_of::<Exact>();
    let actions = refused.div_ceil(size_of::<&Kernel<Exact>>());
    let entries = refused.div_ceil(size_of::<Kernel<Exact>>());
    let start = point_mass(one.clone())?;
    let id = [Kernel::<Exact>::identity(&one)?];
    let models = [(&start, &id[..], &id[0])];

    let long = vec![0; actions];
    assert_refused(
        "table, list of the steps of a policy",
        &refusing(|| table(&one, &one, &one, &models, &[&long])),
        actions,
        1,
    );

    let empty: Vec<&[usize]> = vec![&[]; entries];
    let policies = FinObj::new(entries);
    assert_refused(
        "table, list of the columns",
        &refusing(|| table(&one, &policies, &one, &models, &empty)),
        1,
        entries,
    );
    Ok(())
}

/// `expectation` returns `Error::TooLarge` for `REFUSED * 1` on
/// `[REFUSED] → I` and one value, the buffer of the result, and for
/// `REFUSED * 1` on `I → [REFUSED]` and `REFUSED` values, the buffer of the
/// terms. On `[0] → [REFUSED]` and `REFUSED` values it returns no entry.
#[test]
fn expectation_reports_a_refused_reservation() -> Result<()> {
    let (empty, wide) = (FinObj::new(0), FinObj::new(REFUSED));
    let values = vec![Exact::one(); REFUSED];

    let to_unit = Kernel::<Exact>::del(&wide)?;
    assert_refused(
        "expectation, result buffer",
        &refusing(|| expectation(&to_unit, &values[..1])),
        REFUSED,
        1,
    );

    let state = point_mass(wide.clone())?;
    assert_refused(
        "expectation, terms buffer",
        &refusing(|| expectation(&state, &values)),
        REFUSED,
        1,
    );

    let no_input = Kernel::<Exact>::new(empty, wide, Vec::new())?;
    let got = refusing(|| expectation(&no_input, &values));
    assert!(
        got.as_ref().is_ok_and(Vec::is_empty),
        "expectation over {REFUSED} outcomes on an empty domain: expected no entry, observed \
         {got:?}"
    );
    Ok(())
}

/// `filter::step` returns `Error::TooLarge` for `1 * REFUSED` on the prior
/// `I → [1]`, `f : [1] → [REFUSED]` and `g : [REFUSED] → [2]`, the buffer of
/// its weights, and for `REFUSED * 1` on the prior `I → [REFUSED]`,
/// `f : [REFUSED] → [2]` and `g = 𝟙 [2]`, the buffer of the terms of a sum.
#[test]
fn step_reports_a_refused_reservation() -> Result<()> {
    let (one, two, wide) = (FinObj::new(1), FinObj::new(2), FinObj::new(REFUSED));
    let prior = point_mass(one.clone())?;
    let f = Kernel::<Exact>::from_fn(one, wide.clone(), |_| 0)?;
    let g = Kernel::<Exact>::from_fn(wide.clone(), two.clone(), |_| 0)?;
    assert_refused(
        "step, buffer of the weights",
        &refusing(|| step(&prior, &f, &g, 0)),
        1,
        REFUSED,
    );
    let prior = point_mass(wide.clone())?;
    let f = Kernel::<Exact>::from_fn(wide, two.clone(), |_| 0)?;
    let g = Kernel::<Exact>::identity(&two)?;
    assert_refused(
        "step, buffer of the terms",
        &refusing(|| step(&prior, &f, &g, 0)),
        REFUSED,
        1,
    );
    Ok(())
}

/// With `g` the state `I → [8]` at 0 and `h = 𝟙 [8]`, where `8 * 8` is
/// `REFUSED`: `copy_then`, `copy_comp_natural` and `bayesian_inverse` on
/// `(g, h)` return `Error::TooLarge` for `1 * (8 * 8)`, the buffer of the
/// result of `copy_then`.
#[test]
fn copy_then_reports_a_refused_reservation() -> Result<()> {
    let eight = FinObj::new(8);
    let g = point_mass(eight.clone())?;
    let h = Kernel::<Exact>::identity(&eight)?;
    assert_refused(
        "copy_then, result buffer",
        &refusing(|| copy_then(&g, &h)),
        1,
        8 * 8,
    );
    assert_refused(
        "copy_comp_natural, result buffer of copy_then",
        &refusing(|| copy_comp_natural(&g, &h)),
        1,
        8 * 8,
    );
    assert_refused(
        "bayesian_inverse, result buffer of copy_then",
        &refusing(|| bayesian_inverse(&g, &h)),
        1,
        8 * 8,
    );
    Ok(())
}

/// On the diagram with one box, from no wire to wire 0 on `[REFUSED]`, and
/// `outs` empty: `interp_in_order` returns `Error::TooLarge` for
/// `1 * REFUSED` at the order `[0]`, the buffer of the joint kernel after the
/// box, and `Error::NotABoxOrder` at `[0, 0]`.
#[test]
fn interp_in_order_reports_a_refused_reservation() -> Result<()> {
    let wide = FinObj::new(REFUSED);
    let kernels = [point_mass(wide.clone())?];
    let objects = [wide];
    let d = GsDiagram {
        wires: [0].into(),
        boxes: [0].into(),
        inp: vec![vec![]],
        out: vec![vec![0]],
        ins: vec![],
        outs: vec![],
    };
    assert_refused(
        "interp_in_order, buffer of the joint kernel after a box",
        &refusing(|| d.interp_in_order(&objects, &kernels, &[0])),
        1,
        REFUSED,
    );
    let got = refusing(|| d.interp_in_order(&objects, &kernels, &[0, 0]));
    assert!(
        matches!(&got, Err(Error::NotABoxOrder { order }) if *order == [0, 0]),
        "interp_in_order at [0, 0]: expected NotABoxOrder {{ order: [0, 0] }}, observed {got:?}"
    );
    Ok(())
}

/// On the table of 1 scenario by `REFUSED` alternatives, each value 1:
/// `hurwicz` returns `Error::OptimismOutOfRange` at the optimism 3/2, before
/// a reservation of `REFUSED * 1` scores, and `Error::TooLarge` for
/// `REFUSED * 1` at the optimism 1/2, the buffer of the result.
#[test]
fn hurwicz_rejects_before_it_reserves_and_reports_a_refused_reservation() -> Result<()> {
    let table = ValueTable::new(1, REFUSED, vec![Exact::one(); REFUSED])?;
    let (half, above) = (
        Exact::new(1.into(), 2.into()),
        Exact::new(3.into(), 2.into()),
    );
    let got = refusing(|| hurwicz(&table, &above));
    assert!(
        matches!(&got, Err(Error::OptimismOutOfRange { optimism }) if *optimism == above),
        "hurwicz at 3/2: expected OptimismOutOfRange {{ optimism: 3/2 }}, observed {got:?}"
    );
    assert_refused(
        "hurwicz at 1/2, result buffer",
        &refusing(|| hurwicz(&table, &half)),
        REFUSED,
        1,
    );
    Ok(())
}

/// With `f : [1] → [REFUSED]` and `g : [REFUSED] → [2]`, on which `step`
/// refuses the buffer of its weights: `step` returns `Error::NotAState` on
/// the prior `[1] → [1]`, `Error::NotComposable` on the prior `I → [2]`,
/// `Error::NotComposable` on the observation kernel `[3] → [2]` and
/// `Error::NoSuchObservation` on the observation 2, each before that
/// reservation.
#[test]
fn step_rejects_before_it_reserves() -> Result<()> {
    let (one, two, three) = (FinObj::new(1), FinObj::new(2), FinObj::new(3));
    let wide = FinObj::new(REFUSED);
    let prior = point_mass(one.clone())?;
    let f = Kernel::<Exact>::from_fn(one.clone(), wide.clone(), |_| 0)?;
    let g = Kernel::<Exact>::from_fn(wide.clone(), two.clone(), |_| 0)?;
    let not_a_state = Kernel::<Exact>::identity(&one)?;
    let far = point_mass(two.clone())?;
    let narrow = Kernel::<Exact>::from_fn(three.clone(), two, |_| 0)?;
    assert_not_a_state(
        "step([1] → [1], f, g, 0)",
        &refusing(|| step(&not_a_state, &f, &g, 0)),
        &one,
    );
    assert_not_composable(
        "step(I → [2], f, g, 0)",
        &refusing(|| step(&far, &f, &g, 0)),
        &FinObj::new(2),
        &one,
    );
    assert_not_composable(
        "step(prior, f, [3] → [2], 0)",
        &refusing(|| step(&prior, &f, &narrow, 0)),
        &wide,
        &three,
    );
    let got = refusing(|| step(&prior, &f, &g, 2));
    assert!(
        matches!(
            got,
            Err(Error::NoSuchObservation {
                observation: 2,
                observations: 2
            })
        ),
        "step(prior, f, g, 2): expected NoSuchObservation {{ observation: 2, observations: 2 }}, \
         observed {got:?}"
    );
    Ok(())
}

/// Exact weights whose `add` is left projection.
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

/// On `LeftProj` weights, with the prior the point at 0 of `[1]`, `f` and
/// `g` the constant kernels `[1] → [REFUSED]` and `[REFUSED] → [2]` at 0,
/// and the observation 1, whose weights sum to 0: `step` returns
/// `Error::NoUniformWeight { card: REFUSED }`, and under the refusing
/// allocator `Error::TooLarge` for `1 * REFUSED`.
#[test]
fn step_reports_a_refused_reservation_before_no_uniform_weight() -> Result<()> {
    let (unit, one, wide) = (FinObj::unit(), FinObj::new(1), FinObj::new(REFUSED));
    let prior = Kernel::<LeftProj>::from_fn(unit, one.clone(), |_| 0)?;
    let f = Kernel::<LeftProj>::from_fn(one, wide.clone(), |_| 0)?;
    let g = Kernel::<LeftProj>::from_fn(wide, FinObj::new(2), |_| 0)?;
    let got = step(&prior, &f, &g, 1);
    assert!(
        matches!(got, Err(Error::NoUniformWeight { card }) if card == REFUSED),
        "step on left-projection add with no refusal: expected NoUniformWeight {{ card: \
         {REFUSED} }}, observed {got:?}"
    );
    assert_refused(
        "step on left-projection add, buffer of the weights",
        &refusing(|| step(&prior, &f, &g, 1)),
        1,
        REFUSED,
    );
    Ok(())
}
