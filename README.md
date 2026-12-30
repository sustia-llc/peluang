# peluang

Categorical probability with proofs: a Lean 4 library over Mathlib's
`MarkovCategory` and a Rust crate that computes the same structures on finite
stochastic kernels. The library also proves that standard Borel spaces with
Markov kernels form a Markov category with conditionals, and it proves the
conditional law of a Gaussian vector given one coordinate, whose mean and
covariance the crate computes on exact rationals. `THEOREM_MAP.md` is the bridge: each theorem of the Lean
library `Peluang` has a Rust witness test or a stated opt-out. A second Lean
library, `PeluangModel`, proves statements about a Lean translation of seven
functions of the crate.

Anchor of record: T. Fritz, *A synthetic approach to Markov kernels,
conditional independence and theorems on sufficient statistics*,
arXiv:1908.07021. Citations use definition and theorem numbers, or the
section number of a statement with no number of its own. A row of
`THEOREM_MAP.md` that cites no paper has the anchor `no paper anchor`.

## Results

[`RESULTS.md`](RESULTS.md) lists the results of release `v0.5.26`, each
with its hypotheses and, where it has one, its anchor. In short:

- Under `lean/Peluang/`, general statements: deterministic morphisms,
  almost-sure equality, conditionals and their rewrite rules, Bayesian
  inverses, independence and conditional independence with the
  semigraphoid and composition properties, causal and relatively positive
  categories, the category `ProbStoch` of states up to almost-sure
  equality, rollouts, one step of the Bayes filter, and string diagrams
  with d-separation and its soundness: on a pure bloom in a copy-discard
  category with conditionals, and on a generalized causal model in a Markov
  category with conditionals.
- Under `lean/Peluang/`, statements about `FinStoch`, the category of
  finite sets and stochastic matrices with entries in `ℚ≥0`: its
  Markov-category structure, a computable conditional and Bayesian inverse,
  expectations, and lower and upper expectations over a set of states
  given by finitely many states. For a table of values: the Wald, Hurwicz
  and Savage decision criteria.
- Under `lean/Peluang/`, three statements about Gaussian measures on a
  finite-dimensional real space: the law of a Gaussian vector given one
  scalar coordinate, the same after earlier readings, and the density of one
  coordinate. They are about measures.
- Under `lean/Peluang/`, statements about Mathlib's `Stoch`, the category of
  measurable spaces and Markov kernels: conditionals, almost-sure equality
  and Bayesian inverses as equations of measures. Its full subcategory
  `BorelStoch` of standard Borel spaces is a Markov category with
  conditionals. The conditional law of a Gaussian vector given one scalar
  coordinate is a conditional in `Stoch`. Each theorem of this item has an
  opt-out in place of a Rust witness.
- Under `model/lean/PeluangModel/`: statements about the Lean definitions
  that Aeneas generates from seven functions of `src/`.

The proofs of both libraries have no `sorry`, and they use only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

At `v0.5.26`, `THEOREM_MAP.md` has 239 rows that pair a Lean id with a Rust test.
The crate has 523 tests with all features on, and `crates/sensors` has 55.

[![Mathlib classes and the main peluang declarations](docs/diagrams/lean-1-classes.svg)](docs/diagrams/lean-1-classes.svg)

[![A Lean theorem, its row, its witness](docs/diagrams/lean-4-bridge.svg)](docs/diagrams/lean-4-bridge.svg)

## How the proofs meet the code

For a reader who is new to Lean or to verified Rust: what each part of the
repository establishes, and what it leaves open.

### Lean checks the mathematics

Lean 4 is a programming language and a proof checker. A statement is
written as a type and a proof as a term of that type, and `lake build`
fails when a proof does not check.
[Mathlib](https://github.com/leanprover-community/mathlib4) is the library
of mathematics that the Lean community maintains. The library `Peluang`,
under `lean/`, builds on its `CopyDiscardCategory` and `MarkovCategory`.

Two holes that a build lets pass are each caught by a script. `sorry`
stands for a missing proof: `scripts/check_lean_source.py` fails on it. An
`axiom` is a statement that is assumed: `scripts/print_axioms.py` reads the
axioms that each constant of the library depends on, and fails on one
outside `propext`, `Classical.choice` and `Quot.sound`, three axioms of
Lean's core library.

A statement that comes from a paper cites the numbered item that it
formalises, its anchor. A general statement is over each category of a
class, such as a copy-discard category, a Markov category or a category
with conditionals. The statements about `FinStoch` are over finite sets and
stochastic matrices with entries in `ℚ≥0`, where each entry can be
computed. Where a result is "not unique", the two distinct instances can
be a theorem: `FinStoch` has a morphism with two distinct conditionals.

### Witness tests tie the Rust crate to the theorems

A Lean theorem is about mathematical objects, and it says nothing about
Rust code. The crate computes the structures of `FinStoch` on kernels with
exact rational weights. `THEOREM_MAP.md` pairs a theorem of `Peluang` with
a Rust test, its witness, which checks the statement on the engine at
chosen inputs: an equality with `==`, and an almost-sure equality with the
engine's `as_equal`. A witness shows that the engine agrees with the
theorem at the inputs that it runs. It is a test, and not a proof about
the engine.

`scripts/check_theorem_map.py` fails on a theorem of `Peluang` that has
neither a row with a witness nor a line `-- WITNESS: none (<reason>)`.
`THEOREM_MAP.lock` holds a hash of each statement behind a row, and
`scripts/check_fingerprints.py` fails on a statement whose hash changed,
until its line is accepted again.

### Aeneas ties seven Rust functions to Lean definitions

For `prob::sum`, `Kernel::from_fn`, `Kernel::identity`, `Kernel::copy`,
`Kernel::del`, `Kernel::swap` and `Kernel::compose`, the theorems are about
a Lean translation of the code, and not about test inputs.
[Charon](https://github.com/AeneasVerif/charon) extracts the functions from
the crate through the Rust compiler, and
[Aeneas](https://github.com/AeneasVerif/aeneas) translates them into Lean
definitions: a Rust function becomes a Lean function with no mutable state,
whose result type `Result` also covers a failure such as a panic. The
definitions are in `model/lean/PeluangModelGen/`, and the theorems of
`model/lean/PeluangModel/` are about them. `PeluangModel.copy_spec_copy`,
for example, says that the definition generated from `Kernel::copy` returns
a kernel that holds the copy map `Δ[X]` of `FinStoch`, followed by a
numbering of the product carrier, for each object within two size bounds,
under four hypotheses on the carrier and on the allocator.

What such a theorem rests on:

- The translation. Charon and Aeneas are not verified in this repository.
  `model/generated.sha256` holds the hashes of the two generated files and
  of the five Rust files that they name, and `scripts/check_model.py` fails
  when one of the seven files no longer has its hash.
  `scripts/regenerate_model.py --check` runs the two tools again and
  compares their output with the tracked files.
- The external entries. Aeneas leaves ten functions to the user: nine of
  the Rust standard library, such as the `clone` of `Option`, and one of
  the crate that `model/model.toml` keeps opaque. `FunsExternal.lean` gives
  nine of them a body by hand, with one helper, `foldCallMut`. It makes
  `Vec::try_reserve_exact` an unspecified function of its type. A theorem
  that needs it has the hypothesis `hreserve`: for each vector and each
  capacity, the reservation returns `Ok` and the same vector.
- The carrier. The theorems of `model/MODEL_MAP.md` are over a type `P`
  with the operations of `Prob`. No theorem is about `Exact`, the carrier
  of exact rationals that the crate uses by default.
- The build. The definitions are generated from the crate with no Cargo
  feature on. With the feature `parallel`, `prob::sum` has another body,
  which the model does not hold, and `Kernel::compose` calls `prob::sum`:
  no theorem of the model is about `sum` or `compose` of such a build.

`PeluangModel.hreserve_model`, `PeluangModel.carrier_model` and
`PeluangModel.rel_pair_model` each show something that satisfies the
hypotheses on the allocator, on the carrier and on the two kernels of
`compose`. `model/MODEL_MAP.md` has a row for eleven of the theorems, with
the Rust item, the generated definition, the constants of the two external
files on its path and its hypotheses. [`RESULTS.md`](RESULTS.md) states
each of the eleven with every hypothesis.

## Architecture

- `src/`:
  - `prob.rs`: the `Prob` carrier trait and `sum`. Exact rationals are the
    default, and `f64` is behind the `f64-prob` feature.
  - `finset.rs`: finite objects, with `tensor` as concatenation of factors.
  - `kernel.rs`: `Kernel<P>`, a stochastic matrix. `Kernel::new` tests its input.
    `Kernel::from_states` joins a list of states into one kernel.
  - `markov.rs`: `Compose`, `Tensor`, the structure maps, the marginals and
    `Kernel::select`, the marginal at a list of positions in their order.
  - `deterministic.rs`: `is_deterministic` and `is_as_deterministic`.
  - `almost_sure.rs`: `as_equal`.
  - `conditional.rs`: `conditional` and `conditional_snd`.
  - `bayes.rs`: `bayesian_inverse` and `is_bayesian_inverse`.
  - `filter.rs`: `step`, one prediction and update step of the Bayes
    filter.
  - `independence.rs`: `is_independent`, `cond_indep_form`,
    `is_cond_independent_state`, `cond_indep_asym_form` and
    `is_cond_independent_asym`.
  - `information_flow.rs`: `copy_then`, `copy_comp_natural` and
    `copy_comp_natural_as`.
  - `prob_space.rs`: `is_state_preserving` and `coupling`.
  - `rollout.rs`: `trajectory`, `table` and the alias `ModelRefs`.
  - `expectation.rs`: `expectation`.
  - `decision.rs`: `ValueTable`, a table of `Exact` values by scenario and
    alternative, with `worst`, `best`, `hurwicz`, `regret`, `max_regret`,
    and `maximisers` and `minimisers`, the indices of the greatest and of
    the least score.
  - `credal.rs`: `CredalSet`, a nonempty list of states on `Exact` weights,
    with `lower` and `upper`, the least and the greatest expectation over
    the listed states, and `table`, the table of the expectations of each
    alternative under each listed state.
  - `diagram.rs`: `GsDiagram`, with `validate`, `normalize`, `marginal`,
    `cut`, `u_path`, `d_separates`, `is_dag_model`, `ancestors`,
    `descendants`, `classical_d_separates`, `bayes_ball_d_separates`,
    `box_order`, and `interp` and `interp_in_order`, the joint kernel of a
    diagram from an object for each wire and a kernel for each box.
  - `gaussian.rs`: `Gaussian`, a mean and a covariance on `Exact`, with
    `new`, `with_mean`, `read` and `variance_after`, and `Reading`, the
    residual and the variance of one reading.
  - `exec.rs` (behind `async`) and `error.rs`.
- `crates/sensors/`: the workspace member `peluang-sensors`, the experiment of
  the section "An experiment on sensors".
  - `folds`, `export` and `run`: the three stages.
  - `Ensemble`, `Request` and `Belief`: the models, the rules, and the
    weights and predictions after the readings of a row.
  - `distance_models`, `presence`, `values`, `accuracy` and `verdict`: the
    fit, the reads of the data file, the scores and the bars.
  - The error type `SensorsError`.
  - `examples/run.rs`: the stages on the files of the data.
  - `benches/sensor_rows.rs` and `benches/gaussian_calls.rs`: the two
    benches of the section "Benches".
- `lean/`: the Lake project (`Peluang`), pinned by `lean/lean-toolchain`,
  `lean/lakefile.lean` and `lean/lake-manifest.json`; `lean/Peluang.lean` is
  the library root and imports every file under `lean/Peluang/`.
- `model/`: the model root.
  - `model/lean/`: the Lake project (`PeluangModel`), pinned by
    `model/lean/lean-toolchain`, `model/lean/lakefile.lean` and
    `model/lean/lake-manifest.json`. It requires Mathlib, Aeneas and
    `Peluang` from `../../lean`.
  - `model/lean/PeluangModelGen/Types.lean` and `Funs.lean`: the files that
    Aeneas generates. `TypesExternal.lean` and `FunsExternal.lean`: the
    types and functions that Aeneas leaves to the user, written by hand.
    `alloc.vec.Vec.try_reserve_exact` is `Classical.arbitrary _` there, an
    unspecified function of its type. The nine other functions that Aeneas
    leaves have a body, and so has the helper `foldCallMut`.
  - `model/lean/PeluangModel/`: `Spec.lean`, the statements about
    `from_fn`, the four maps and `sum`; `Maps.lean`, the statements that
    name `Δ`, `ε` and `β`; `Compose.lean`, the statements about `compose`;
    `Model.lean`, the models of the hypotheses;
    `Resize.lean`, `List.resize` of the Aeneas library on the empty list,
    with `import all` of its module.
  - `model/lean/PeluangModelTest/`: each theorem of `PeluangModel` applied
    at variables, with the linter, the audit and the plants of the plugin.
  - `model/MODEL_MAP.md`: eleven rows, each with a theorem of
    `PeluangModel`, its Rust item, its generated definition, its external
    entries and its hypotheses.
  - `model/generated.sha256`: the sha256 hash of the two generated files
    and of the five Rust files that their docstrings name.
  - `model/model.toml`: the commit of Aeneas, the commit of Charon, and the
    preset, the opaque item and the start items of the Charon command.
- `scripts/regenerate_model.py`: with the paths of a `charon` and an
  `aeneas` binary at the commits of `model/model.toml`, it writes the two
  generated files and `model/generated.sha256`; with `--check` it prints
  the paths that such a write changes.
- `scripts/check_model.py`: `model/generated.sha256` against its seven
  files; `model/MODEL_MAP.md` against the theorems of `PeluangModel`; and
  the constants of `FunsExternal.lean` whose value is
  `Classical.arbitrary _` against the marks `(c)` of the rows. A theorem
  with no row, which no row names as a model theorem, has a
  `-- MODEL_MAP: none` opt-out.
- `scripts/model_selftest.py`: `check_model.py` against a planted module of
  five such constants, four of them of one type.
- `tests/formalization_lean/`: witness tests tagged `/// THEOREM_MAP: <id>`.
- `tests/laws.rs`: law tests on `proptest` kernels and on each cardinality
  from 0 to 4.
- `tests/oracle_pragmatic.rs`: the engine against
  `tests/fixtures/aif-v0.16.0-policy.tsv`, reference values of the crate
  `aif` 0.16.0 ([`sustia-llc/tira`](https://github.com/sustia-llc/tira), tag
  `aif-v0.16.0`) for 240 models.
- `tests/oracle_filter.rs`: `filter::step` against
  `tests/fixtures/aif-v0.16.0-filter.tsv`, 690 beliefs of the same crate
  after one step of its state update, within `1/10^12`.
- `tests/table_composite.rs`: `rollout::table` against a composite of
  structure maps at one size.
- `THEOREM_MAP.md`: Lean theorem → Rust test → anchor.
- `RESULTS.md`: the results of the two Lean libraries.
- `scripts/*.py`: copies of the gate scripts of the plugin `lean-bridge`.
  `scripts/lean-bridge.sha256` lists each one with its sha256 hash, and its
  first line holds the plugin version. The plugin also writes
  `lean/PeluangLint.lean`, `Audit.lean`, `Lint.lean` and `Plant/*.lean`
  under `lean/PeluangTest/`, the same six files under `model/lean/` with
  the name `PeluangModel`, and the workflow files
  `.github/workflows/lean.yml`, `.github/workflows/theorem-map.yml` and
  `.github/workflows/lean-model.yml`. The list holds these files too.
- `scripts/check_copies.py`: each file that `scripts/lean-bridge.sha256`
  lists has the hash of its line.
- `scripts/lakefile_names.py`: the module that reads the library names
  `Peluang`, `PeluangLint` and `PeluangTest` from `lean/lakefile.lean` for
  the other scripts.
- `scripts/check_theorem_map.py`: every theorem of the library has a
  `THEOREM_MAP.md` row with an existing witness, or a `-- WITNESS: none`
  opt-out.
- `lean-bridge.toml`: the forbidden witness text `f64-prob`, which
  `scripts/check_theorem_map.py` reads, and the model root `model`.
- `scripts/print_axioms.py`: the axioms of every constant defined in the
  `Peluang` library, allowlist `{propext, Classical.choice, Quot.sound}`,
  and the Lean id of each `THEOREM_MAP.md` row without the `mathlib:`
  prefix, which must name a constant of the library. The Lean id of a row
  with the `mathlib:` prefix must name a constant of the environment of its
  probe, which imports `Peluang` and `PeluangLint`. It also fails on a
  constant of a `Peluang` / `Peluang.*` module that has a declaration range
  and is opaque, unsafe or partial, or has the attribute `implemented_by`
  or `extern`.
- `scripts/probe_selftest.py`: `print_axioms.py` against a planted module
  of `sorry` and `native_decide` constants and of `opaque`, `partial`,
  `unsafe`, `implemented_by` and `extern` declarations.
- `scripts/check_lean_source.py`: `sorry`, `admit`, `native_decide` and
  `sorryAx` terms, the words `native`, `opaque`, `unsafe`, `partial`,
  `implemented_by` and `extern`, and `axiom` declarations in `lean/`
  sources, outside comments and literals. `sorryAx` is allowed under
  `lean/PeluangTest/Plant/`, and `partial` in `lean/PeluangLint.lean`.
- `scripts/check_lake_log.py`: `warning:` lines, `error:` lines and the
  count of audit lines in a `lake build` log, with the library names from
  `lean/lakefile.lean`; a log in which the audit module was replayed
  counts no audit line.
- `THEOREM_MAP.lock`: one line per statement of the closure of the
  `THEOREM_MAP.md` rows, with its id, its kind, a hash of the statement and
  its print, under a header with the Lean and Mathlib pin.
- `scripts/check_fingerprints.py`: the lines of the closure, computed from
  the built library, against `THEOREM_MAP.lock`. A difference is one
  failure line in the state `no tracked line`, `changed`, `stale`,
  `no statement` or `malformed`. `--init`, `--accept <id>[,<id>…]` and
  `--refresh` write the file; `--show <id>[,<id>…]` prints a statement. It
  also fails when the Mathlib tag of `lean/lakefile.lean` is not the
  `inputRev` of `mathlib` in `lean/lake-manifest.json`.
  Its hash functions are from CausalSmith, under Apache-2.0
  (`THIRD-PARTY.md`).
- `scripts/fingerprint_selftest.py`: `check_fingerprints.py` against a
  planted module whose hypothesis, binder kind and definition value are
  changed, each a `changed` line, and whose binder name is changed, no
  line.
- `lean/PeluangLint.lean`: build-time linter for `lean/PeluangTest`. In a
  `PeluangTest` module that imports it, an example with an axiom outside
  the allowlist is a build error. A command that adds a constant is also
  a build error. A hidden
  constant without an `_example` name component, such as the auxiliary
  definition of `#eval`, is also a build error.
  `lean/PeluangTest/Audit.lean` runs `#peluang_test_audit`. It reports a
  test file that is not imported or does not import the linter. It also
  reports a test module with a constant or with entries outside four
  allowed environment extensions. It reports an audit file that does not
  import `PeluangTest.Lint`, and a `lean/PeluangTest/Lint.lean` that is
  missing or does not hold exactly one `#lint checkType in Peluang`. The plants under
  `lean/PeluangTest/Plant/` hold errors of the linter under `#guard_msgs`.
  `Axiom.lean` holds the error for an axiom outside the allowlist and the
  error for a hidden constant without an `_example` name component.
  `ModuleTheorem.lean` and `PlainTheorem.lean` hold the error for a command
  that adds a constant. The audit allows the constants and entries of the
  plants.

## A Gaussian on exact rationals

`gaussian::Gaussian` holds a mean and a covariance on `Exact`.
`Gaussian::new` checks the length of the covariance, its symmetry and that it
is positive semidefinite. A singular covariance is accepted. `with_mean` gives
a Gaussian with another mean and the same covariance.

`read` conditions the vector on the value of one coordinate. It replaces the
mean and the covariance by those of `condMean` and `condCov` in
`lean/Peluang/Gaussian.lean`, and returns a `Reading`: the residual and the
variance of the coordinate before the reading. They are the two rational parts
of the log-density of the value. The crate computes no logarithm. At a
variance of 0, `read` returns `Error::ZeroVariance` and leaves the state as it
was.

`variance_after` gives the variance of one coordinate after a reading of
another one. That variance is the same for each value read. The three witness
tests compare `read` with hand values and with the formulas of one and of two
readings, on `Exact` with `==`. They compute no measure and no density.

## An experiment on sensors

`crates/sensors` holds the package `peluang-sensors`. Its data are the
temperatures of the
[Intel Berkeley Research Lab data](http://db.csail.mit.edu/labdata/labdata.html),
in bins of 10 minutes. They are not in this repository. The kept sensors are
12 targets, which no rule reads, and 25 readable ones. In each bin where each
kept sensor has a value, a rule names 5 readable sensors, one after the other,
and a mixture of six Gaussian models predicts the targets.

A model has a covariance `σ² exp(-d / ℓ)` of the distance `d`, plus noise, for
one of six lengths `ℓ` from 2 m to 64 m. The first part of the days fits the
models. The rule `adapt` names the next sensor at the current weights of the
models. The plans `fixed`, `pooled`, `spread` and `worst` are chosen before the
readings. The rule `bound` names the sensor with the least upper bound, over
all weights, of the variance of the mixture at the targets.

The example `run` has three stages. `folds` leaves out one day of the first
part in turn. `export` writes the input of a second implementation of the
conditioning. `run` compares the values of that implementation with its own,
and reads the accuracy on the second part of the days. When R² is below 0.8,
or the coverage of the 90 % interval is not from 0.85 to 0.95, it ends there.
Otherwise it reads the last days and compares the squared errors of the rules
day by day. No row of `THEOREM_MAP.md` is on a test of this crate.

```sh
cargo run --release -p peluang-sensors --example run -- folds <data> <locs>
```

## Benches

Both are in `crates/sensors/benches/`, on synthetic inputs.

- `sensor_rows`, with criterion: one row of 5 readings by
  `Ensemble::read_row`, for `adapt`, `bound` and a fixed plan, over six models
  of 12 sensors. Before a case is measured, its belief is compared with linear
  solves on `f64`, and a difference ends the bench. The check of the scores of
  `bound` calls the crate's own `greatest_mixture_variance`. CI runs each case
  once, as a test.
- `gaussian_calls`, with gungraun: the instruction counts of one call of
  `Gaussian::new`, `read` and `variance_after` at 6, 12 and 24 coordinates. It
  needs `valgrind` and the binary `gungraun-runner` of the version of
  `gungraun` in `Cargo.lock`. CI checks it with clippy and does not run it.

```sh
cargo bench -p peluang-sensors --bench sensor_rows
cargo bench -p peluang-sensors --bench gaussian_calls
```

## Features

All off by default.

- `f64-prob` — `Prob` for `f64` with a declared tolerance. Witness tests use
  `Exact` weights and also run in this lane.
- `parallel` — `prob::sum` runs on rayon (via `rayon-cond`) at or above
  `prob::PAR_THRESHOLD` terms. On a target with threads, it uses the rayon
  pool of the calling thread: the `exec::Executor` pool inside
  `Executor::run`, the global pool on a thread outside any rayon pool. On
  such a thread, the caller blocks until the workers finish and then runs the
  last combining `add`. `compose`, `marginal_fst`, `marginal_snd` and
  `marginal` compute each weight through `prob::sum`.
- `async` — implies `parallel`; `exec::Executor` owns a rayon pool and
  `Executor::run` awaits a closure on it (`tokio-rayon`). The crate creates
  no async runtime.

## WebAssembly

WASI first: `wasm32-wasip1-threads` with `parallel`/`async`,
`wasm32-wasip1` without them; `wasm32-unknown-unknown` builds the library
with default features. Browsers are out of scope. CI checks these with
`cargo check --lib`.

## Requirements

- Rust per `rust-toolchain.toml`; `cargo-nextest` recommended.
- Lean 4 via `elan`; the toolchain is read from `lean/lean-toolchain`, and
  from `model/lean/lean-toolchain` for the model.
- Python 3.12+ for the scripts.

## Test

```sh
# Rust
cargo nextest run
cargo nextest run --features f64-prob
cargo nextest run --features parallel
cargo nextest run --features async
cargo nextest run --all-features
# the member crates/sensors, which no command above tests
cargo nextest run -p peluang-sensors
cargo test --locked -p peluang-sensors --bench sensor_rows
# scripts and bridge (no Lean needed)
python3 -I scripts/check_copies.py
sha256sum --check --strict scripts/lean-bridge.sha256
python3 -I scripts/test_lakefile_names.py
python3 -I scripts/test_check_copies.py
python3 -I scripts/test_check_theorem_map.py
python3 -I scripts/test_print_axioms.py
python3 -I scripts/test_check_lean_source.py
python3 -I scripts/test_probe_selftest.py
python3 -I scripts/test_check_lake_log.py
python3 -I scripts/test_check_fingerprints.py
python3 -I scripts/test_fingerprint_selftest.py
python3 -I scripts/test_model_files.py
python3 -I scripts/test_regenerate_model.py
python3 -I scripts/test_check_model.py
python3 -I scripts/test_model_selftest.py
python3 -I scripts/check_lean_source.py
python3 -I scripts/check_theorem_map.py
# Lean (every lake command runs with lean/ as the working directory)
env -C lean lake exe cache get
env -C lean lake build --no-build Mathlib
rm -f lean/.lake/build/lib/lean/PeluangTest/Audit.trace
env -C lean lake build > /tmp/lake-build.log 2>&1
python3 -I scripts/check_lake_log.py /tmp/lake-build.log   # must exit 0
python3 -I scripts/print_axioms.py
python3 -I scripts/probe_selftest.py
python3 -I scripts/check_fingerprints.py
python3 -I scripts/fingerprint_selftest.py
# the model (every lake command runs with model/lean/ as the working directory)
env -C model/lean lake exe cache get
env -C model/lean lake build --no-build Mathlib
env -C model/lean lake build Aeneas
rm -f model/lean/.lake/build/lib/lean/PeluangModelTest/Audit.trace
env -C model/lean lake build > /tmp/lake-model-build.log 2>&1
python3 -I scripts/check_lake_log.py /tmp/lake-model-build.log model   # must exit 0
python3 -I scripts/check_lean_source.py model
python3 -I scripts/print_axioms.py model
python3 -I scripts/probe_selftest.py model
python3 -I scripts/check_model.py model
python3 -I scripts/model_selftest.py model
env -C model sha256sum --check --strict generated.sha256
# with a charon and an aeneas binary at the commits of model/model.toml
python3 -I scripts/regenerate_model.py --check <charon> <aeneas> model
```

## Examples

`examples/weather_sprinkler.rs` builds the running example on `Exact`
weights through the public API: the temperature state `psi_t : I → T`, the
weather kernel `c : T → W` and the sprinkler kernel `s : W → S`. It prints
the weather state, the sprinkler state, the joint state on `W ⊗ S` and its
two marginals. It returns an error when a marginal differs from its
composite. CI runs it.

```sh
cargo run --example weather_sprinkler
```

`examples/u1_model_choice.rs` takes six tables of 12 models, 6 policies
and 4 outcomes, built with `rollout::table` from the models with 4
outcomes of `tests/fixtures/aif-v0.16.0-policy.tsv`. A request names a
policy and returns one outcome of one fixed model. For each of seven rules
that pick the next request, it computes on `Exact` the probability that
the model of greatest weight after 0 to 8 requests is that model, with the
weights updated through `conditional::conditional`. Three of the rules
read the information gain about the model, which the example computes on
`f64`. It prints these probabilities, three comparisons of them between
rules, and the counts of its passed assertions. It returns an error when
an assertion fails. CI builds it and does not run it.

```sh
cargo run --release --example u1_model_choice
```

## Documentation

`cargo doc --no-deps --open`. The Lean library's statements are the
specification; `THEOREM_MAP.md` says which test pins which theorem.

## Users

[`sustia-llc/tendrel`](https://github.com/sustia-llc/tendrel), a
message-passing inference engine with a Lean 4 library, takes peluang at the
tag `v0.5.16`, for Lake and for Cargo, at its release `v0.6.15`.

## Acknowledgments

Trait shapes adapted from [`sustia-llc/catgraph`](https://github.com/sustia-llc/catgraph)
(MIT); see `THIRD-PARTY.md`. `lean/Peluang/Gaussian.lean`, `src/gaussian.rs`
and `crates/sensors` come from
[`sustia-llc/tendrel`](https://github.com/sustia-llc/tendrel) at `v0.6.15`
(MIT). The generated files of `model/lean/` are the
output of [Aeneas](https://github.com/AeneasVerif/aeneas) (Apache-2.0).
Mathlib's `CopyDiscardCategory`,
`MarkovCategory`, `PositiveCategory` and `Stoch` are the foundation the Lean
library builds on.

Related work: [`google-deepmind/formal-papers`](https://github.com/google-deepmind/formal-papers)
(Apache-2.0) also has `BorelStoch` in Lean 4, with its representability, which
this library does not have. No code is taken from it.

## License

MIT — see `LICENSE`.
