//! Error type returned by every fallible function in the crate.

use crate::finset::FinObj;
use crate::prob::Exact;

/// Failure of a crate operation; `law` names the violated axiom as the
/// verifier's identifier string.
#[derive(Debug, thiserror::Error)]
#[non_exhaustive]
pub enum Error {
    /// A `prob::Prob` law check failed for the given sample values.
    #[error("Prob axiom violated: {law}")]
    AxiomViolation {
        /// The verifier's identifier for the violated law.
        law: &'static str,
    },

    /// Building an `exec::Executor` thread pool failed.
    #[cfg(feature = "async")]
    #[error("thread pool build failed")]
    ThreadPool {
        /// The rayon builder's error.
        #[source]
        source: tokio_rayon::rayon::ThreadPoolBuildError,
    },

    /// `kernel::Kernel::new` or `decision::ValueTable::new` received data, or
    /// `gaussian::Gaussian::new` a covariance, or
    /// `gaussian::Gaussian::with_mean` a mean, of the wrong length.
    #[error("data has length {found}, expected {expected}")]
    DataLength {
        /// `dom.card() * cod.card()` in `kernel::Kernel::new`,
        /// `scenarios * alternatives` in `decision::ValueTable::new`, the
        /// square of the length of the mean in `gaussian::Gaussian::new`, the
        /// count of the coordinates in `gaussian::Gaussian::with_mean`.
        expected: usize,
        /// The length received.
        found: usize,
    },

    /// `kernel::Kernel::new` received an entry, or `credal::CredalSet::new`
    /// a state with an entry, that fails `Prob::is_nonneg`.
    #[error("kernel weight at input {input}, output {output} fails is_nonneg")]
    NegativeWeight {
        /// The input index of the entry; in `credal::CredalSet::new`, the
        /// index of the state in the list.
        input: usize,
        /// The output index of the entry.
        output: usize,
    },

    /// `kernel::Kernel::new` received a column, or `credal::CredalSet::new`
    /// a state with a column, that fails `Prob::is_normalized`.
    #[error("kernel column of input {input} fails is_normalized")]
    NotNormalized {
        /// The input index of the column; in `credal::CredalSet::new`, the
        /// index of the state in the list.
        input: usize,
    },

    /// A composition whose first codomain differs from its second domain.
    #[error("not composable: codomain {codomain:?}, domain {domain:?}")]
    NotComposable {
        /// The codomain of the first morphism.
        codomain: FinObj,
        /// The domain of the second morphism.
        domain: FinObj,
    },

    /// Two morphisms compared as parallel whose domains or codomains differ.
    /// `kernel::Kernel::from_states` and `credal::CredalSet::new` return it
    /// for a state whose codomain is not the codomain given, and
    /// `rollout::table` for an observation kernel whose codomain is not the
    /// object of outcomes.
    #[error("not parallel: {:?} → {:?} and {:?} → {:?}", .fst.0, .fst.1, .snd.0, .snd.1)]
    NotParallel {
        /// The domain and codomain of the first morphism: of `f` in
        /// `almost_sure::as_equal`, of `psi ≫ f` in
        /// `prob_space::is_state_preserving`, of the state in
        /// `kernel::Kernel::from_states` and in `credal::CredalSet::new`; in
        /// `rollout::table`, `FinObj::unit()` and the codomain of the
        /// observation kernel.
        fst: Box<(FinObj, FinObj)>,
        /// The domain and codomain of the second morphism: of `g` in
        /// `almost_sure::as_equal`, of `phi` in
        /// `prob_space::is_state_preserving`; `FinObj::unit()` and the
        /// codomain given in `kernel::Kernel::from_states` and in
        /// `credal::CredalSet::new`, `FinObj::unit()` and the object of
        /// outcomes in `rollout::table`.
        snd: Box<(FinObj, FinObj)>,
    },

    /// A marginal or conditional whose codomain is not `fst ⊗ snd`.
    #[error("codomain {codomain:?} is not the tensor of {fst:?} and {snd:?}")]
    NotATensor {
        /// The codomain of the kernel.
        codomain: FinObj,
        /// The first factor requested.
        fst: FinObj,
        /// The second factor requested.
        snd: FinObj,
    },

    /// `bayes::bayesian_inverse` received a `p`, or `prob_space::coupling`,
    /// `prob_space::is_state_preserving` or
    /// `independence::is_cond_independent_state` a `psi`, or
    /// `kernel::Kernel::from_states` or `credal::CredalSet::new` a state, or
    /// `rollout::table` a start state, or `filter::step` a `prior`, whose
    /// domain is not the unit object.
    #[error("domain {domain:?} is not the unit object")]
    NotAState {
        /// The domain of that kernel.
        domain: FinObj,
    },

    /// `markov::Kernel::marginal` or
    /// `independence::is_cond_independent_state` received a list that is not
    /// strictly increasing or holds an index that is not below the number of
    /// factors of the codomain. `markov::Kernel::select` or
    /// `independence::is_cond_independent_asym` received a list that holds an
    /// index that is not below the number of factors of the codomain. `reason`
    /// is `FactorListFault::OutOfRange` when an index is not below the number
    /// of factors, and `FactorListFault::NotIncreasing` otherwise.
    #[error("{arg} = {list:?} is refused as a list of factor indices of {codomain:?}: {reason}")]
    NotAFactorList {
        /// The name of the argument that holds the list: `keep` of
        /// `markov::Kernel::marginal`, `idx` of `markov::Kernel::select`,
        /// `xs`, `ws` or `ys` of `independence::is_cond_independent_state`,
        /// `xs`, `zs` or `ys` of `independence::is_cond_independent_asym`.
        arg: &'static str,
        /// The codomain of the kernel.
        codomain: FinObj,
        /// The list received.
        list: Vec<usize>,
        /// Why the list is refused.
        reason: FactorListFault,
    },

    /// `independence::is_cond_independent_state` received two lists that
    /// share an index.
    #[error("the lists {fst:?} and {snd:?} of factor indices of {codomain:?} share an index")]
    SharedFactorIndex {
        /// The codomain of the kernel.
        codomain: FinObj,
        /// The list of the pair that comes first in the argument order.
        fst: Vec<usize>,
        /// The list of the pair that comes later in the argument order.
        snd: Vec<usize>,
    },

    /// `conditional::conditional` or `conditional::conditional_snd` met a
    /// zero-mass column, or `filter::step` a zero sum of its weights, and
    /// `Prob::div_checked` returned `None` on `P::one()` over `P::one()` added
    /// `card` times.
    #[error("no uniform weight over {card} outputs")]
    NoUniformWeight {
        /// The cardinality of the codomain of the conditional, or of the
        /// state that `filter::step` returns.
        card: usize,
    },

    /// `finset::FinObj::labeled` received a repeated label.
    #[error("duplicate label {label:?}")]
    DuplicateLabel {
        /// The label that repeats.
        label: String,
    },

    /// A product `fst * snd` overflows `usize`, or reserving the `Vec` capacity
    /// of that many elements failed. No other allocation reports this error.
    #[error("size {fst} * {snd} is too large")]
    TooLarge {
        /// The first operand.
        fst: usize,
        /// The second operand.
        snd: usize,
        /// The error of the reservation, `None` on an overflowing product.
        #[source]
        source: Option<std::collections::TryReserveError>,
    },

    /// `kernel::Kernel::from_fn` received a function with an output out of
    /// range.
    #[error("input {input} maps to output {output}, out of range")]
    NotAFunction {
        /// The input index.
        input: usize,
        /// The output index returned.
        output: usize,
    },

    /// `expectation::expectation` received a value slice whose length is not
    /// the cardinality of the codomain of the kernel, or
    /// `credal::CredalSet::lower` or `credal::CredalSet::upper` one whose
    /// length is not the cardinality of the object of the states, or
    /// `credal::CredalSet::table` a table whose count of scenarios is not
    /// that cardinality.
    #[error("received {found} values or scenarios, expected {expected}")]
    ValueLength {
        /// The cardinality of the codomain, or of the object of the states.
        expected: usize,
        /// The length received; in `credal::CredalSet::table`, the count of
        /// scenarios received.
        found: usize,
    },

    /// `kernel::Kernel::from_states` received a list of states, or
    /// `rollout::table` a list of models or a list of policies, whose length
    /// is not the cardinality of its index object.
    #[error("list has length {found}, expected the cardinality {expected} of its index object")]
    StateCount {
        /// The cardinality of the index object.
        expected: usize,
        /// The length received.
        found: usize,
    },

    /// `rollout::table` received a policy with an action that is not below
    /// the count of transitions of a model.
    #[error("action {action} is not below the count {actions} of transitions")]
    NoSuchAction {
        /// The action received.
        action: usize,
        /// The count of transitions of the model.
        actions: usize,
    },

    /// `filter::step` received an observation that is not below the
    /// cardinality of the codomain of the observation kernel.
    #[error("observation {observation} is not below the count {observations} of observations")]
    NoSuchObservation {
        /// The observation received.
        observation: usize,
        /// The cardinality of the codomain of the observation kernel.
        observations: usize,
    },

    /// `gaussian::Gaussian::read` received an `index`, or
    /// `gaussian::Gaussian::variance_after` an `index` or a `target`, that is
    /// not below the count of the coordinates.
    #[error("coordinate {coordinate} is not below the count {coordinates} of coordinates")]
    NoSuchCoordinate {
        /// The coordinate received.
        coordinate: usize,
        /// The count of the coordinates of the Gaussian.
        coordinates: usize,
    },

    /// `gaussian::Gaussian::new` received a covariance whose entry at
    /// (`row`, `column`) is not its entry at (`column`, `row`).
    #[error("covariance is not symmetric at row {row}, column {column}")]
    NotSymmetric {
        /// The row of the first such pair in row-major order.
        row: usize,
        /// The column of that pair, which is above `row`.
        column: usize,
    },

    /// `gaussian::Gaussian::new` received a symmetric covariance that is not
    /// positive semidefinite. After a reading of each coordinate below
    /// `coordinate` whose variance is then positive, the variance of
    /// `coordinate` is negative, or it is 0 and its covariance with another
    /// coordinate is not 0.
    #[error("covariance is not positive semidefinite, found at coordinate {coordinate}")]
    NotPositiveSemidefinite {
        /// The least such coordinate.
        coordinate: usize,
    },

    /// `gaussian::Gaussian::read` or `gaussian::Gaussian::variance_after`
    /// received an `index` whose variance is 0.
    #[error("the variance of coordinate {coordinate} is 0")]
    ZeroVariance {
        /// The `index` received.
        coordinate: usize,
    },

    /// `expectation::expectation` received a value that fails
    /// `Prob::approx_eq` with itself.
    #[error("value at index {index} fails approx_eq with itself")]
    NotFinite {
        /// The index of the first such value in the slice.
        index: usize,
    },

    /// `diagram::GsDiagram::validate`, or `diagram::GsDiagram::d_separates`,
    /// `diagram::GsDiagram::classical_d_separates`,
    /// `diagram::GsDiagram::bayes_ball_d_separates`,
    /// `diagram::GsDiagram::box_order`, `diagram::GsDiagram::interp_in_order`
    /// or `diagram::GsDiagram::interp` through it, met a wire
    /// that is a port of a box of `boxes`, a global input or a global output,
    /// and is not in `wires`.
    #[error("wire {wire} is a port or a global input or output, and is not in wires")]
    WireOutOfDiagram {
        /// The first such wire, in the order of `GsDiagram::validate`.
        wire: usize,
    },

    /// `diagram::GsDiagram::validate`, or `diagram::GsDiagram::d_separates`,
    /// `diagram::GsDiagram::classical_d_separates`,
    /// `diagram::GsDiagram::bayes_ball_d_separates`,
    /// `diagram::GsDiagram::box_order`, `diagram::GsDiagram::interp_in_order`
    /// or `diagram::GsDiagram::interp` through it, met a wire
    /// that reaches itself by one or more arrows of the boxes of `boxes`.
    #[error("wire {wire} reaches itself by one or more arrows of the boxes")]
    DiagramCyclic {
        /// The smallest such wire.
        wire: usize,
    },

    /// `diagram::GsDiagram::validate`, or `diagram::GsDiagram::d_separates`,
    /// `diagram::GsDiagram::classical_d_separates`,
    /// `diagram::GsDiagram::bayes_ball_d_separates`,
    /// `diagram::GsDiagram::box_order`, `diagram::GsDiagram::interp_in_order`
    /// or `diagram::GsDiagram::interp` through it, met a wire
    /// of `wires` whose count in `ins` plus its count in the output lists of
    /// the boxes of `boxes` is not 1.
    #[error("wire {wire} is a global input or a box output {count} times, expected once")]
    NotLeftMonogamous {
        /// The smallest such wire.
        wire: usize,
        /// Its count in `ins` and in the output lists of the boxes.
        count: usize,
    },

    /// `diagram::GsDiagram::d_separates`,
    /// `diagram::GsDiagram::classical_d_separates` or
    /// `diagram::GsDiagram::bayes_ball_d_separates` received a diagram with an
    /// eliminable box in `boxes`.
    #[error("box {box_id} is eliminable, so the diagram is not normalized")]
    DiagramNotNormalized {
        /// The smallest such box id.
        box_id: usize,
    },

    /// `diagram::GsDiagram::d_separates`,
    /// `diagram::GsDiagram::classical_d_separates` or
    /// `diagram::GsDiagram::bayes_ball_d_separates` received a diagram with a
    /// wire that occurs more than once in `outs`.
    #[error("wire {wire} occurs more than once among the global outputs")]
    DuplicateOutput {
        /// The first wire of `outs` that occurs earlier in `outs`.
        wire: usize,
    },

    /// `diagram::GsDiagram::d_separates`,
    /// `diagram::GsDiagram::classical_d_separates` or
    /// `diagram::GsDiagram::bayes_ball_d_separates` received in `x`, `y` or
    /// `z` a wire that is not in `outs`.
    #[error("wire {wire} is not a global output")]
    NotAnOutput {
        /// The first such wire of `x`, then of `y`, then of `z`.
        wire: usize,
    },

    /// `diagram::GsDiagram::d_separates`,
    /// `diagram::GsDiagram::classical_d_separates` or
    /// `diagram::GsDiagram::bayes_ball_d_separates` received a wire in two of
    /// `x`, `y` and `z`.
    #[error("wire {wire} lies in two of x, y and z")]
    WireSetsMeet {
        /// The smallest such wire.
        wire: usize,
    },

    /// `diagram::GsDiagram::classical_d_separates` or
    /// `diagram::GsDiagram::bayes_ball_d_separates` received a diagram with a
    /// wire of `wires` that is not in `outs`.
    #[error("wire {wire} is not a global output, so the model is not a pure bloom")]
    NotPureBloom {
        /// The smallest such wire.
        wire: usize,
    },

    /// `diagram::GsDiagram::classical_d_separates` or
    /// `diagram::GsDiagram::bayes_ball_d_separates` received a diagram with a
    /// global input.
    #[error("wire {wire} is a global input")]
    GlobalInput {
        /// The first wire of `ins`.
        wire: usize,
    },

    /// `diagram::GsDiagram::classical_d_separates` or
    /// `diagram::GsDiagram::bayes_ball_d_separates` received a diagram with a
    /// box of `boxes` whose output list does not have length 1.
    #[error("box {box_id} has {count} output wires, expected 1")]
    BoxOutputCount {
        /// The smallest such box id.
        box_id: usize,
        /// The length of its output list.
        count: usize,
    },

    /// `diagram::GsDiagram::interp_in_order` or `diagram::GsDiagram::interp`
    /// received a list of objects with no entry at a wire of `wires`.
    #[error("wire {wire} has no object in the list of objects")]
    WireWithoutObject {
        /// The smallest such wire.
        wire: usize,
    },

    /// `diagram::GsDiagram::interp_in_order` or `diagram::GsDiagram::interp`
    /// received a list of kernels with no entry at a box of `boxes`.
    #[error("box {box_id} has no kernel in the list of kernels")]
    BoxWithoutKernel {
        /// The smallest such box id.
        box_id: usize,
    },

    /// `diagram::GsDiagram::interp_in_order` or `diagram::GsDiagram::interp`
    /// received for a box of `boxes` a kernel that does not go from the
    /// tensor of the objects of its input wires to that of its output wires.
    #[error("the kernel of box {box_id} does not go from its input objects to its output objects")]
    BoxKernelMismatch {
        /// The smallest such box id.
        box_id: usize,
    },

    /// `diagram::GsDiagram::interp_in_order` received a list that does not
    /// hold the boxes of `boxes`, each once, each after the boxes that make
    /// its input wires.
    #[error("{order:?} is not a box order of the diagram")]
    NotABoxOrder {
        /// The list received.
        order: Vec<usize>,
    },

    /// `credal::CredalSet::new` received an empty list of states.
    #[error("the list of states of a credal set is empty")]
    EmptyCredalSet,

    /// `decision::ValueTable::new` received a count of scenarios or a count
    /// of alternatives that is 0.
    #[error("a table of {scenarios} scenarios by {alternatives} alternatives holds no value")]
    EmptyTable {
        /// The count of scenarios received.
        scenarios: usize,
        /// The count of alternatives received.
        alternatives: usize,
    },

    /// `decision::hurwicz` received an `optimism` below 0 or above 1.
    #[error("optimism {optimism} is not in [0, 1]")]
    OptimismOutOfRange {
        /// The `optimism` received.
        optimism: Exact,
    },
}

/// Why `Error::NotAFactorList` refuses a list of factor indices.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FactorListFault {
    /// Some index of the list is not below the number of factors of the
    /// codomain.
    OutOfRange,
    /// Every index of the list is below the number of factors of the
    /// codomain, and the list is not strictly increasing. Only
    /// `markov::Kernel::marginal` and
    /// `independence::is_cond_independent_state` return it.
    NotIncreasing,
}

impl core::fmt::Display for FactorListFault {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::OutOfRange => "an index is not below the factor count",
            Self::NotIncreasing => "it is not strictly increasing",
        })
    }
}

/// Result alias over the crate's `Error`.
pub type Result<T> = core::result::Result<T, Error>;
