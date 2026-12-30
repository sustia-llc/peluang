# Changelog

All notable changes to this project are documented in this file. The format
follows [Keep a Changelog 1.1.0](https://keepachangelog.com/en/1.1.0/); the
git tag is the authoritative pin.

## [Unreleased]

## [0.5.26] - 2026-12-29

### Added

- `lean/Peluang/Markov/FullSubcategory.lean`: `ObjectProperty.fullCopyDiscard`
  and `ObjectProperty.fullMarkov`, for a monoidal property of the objects of a
  copy-discard and of a Markov category. Conditionals, almost-sure equality and
  Bayesian inverses in the subcategory are those of the ambient category.
- `lean/Peluang/Instances/Stoch/Conditional.lean`, for Mathlib's `Stoch`:
  `Stoch.isConditional_iff`; `Stoch.cond` and `Stoch.isConditional_cond`, for a
  nonempty standard Borel `Y`, and `Stoch.exists_isConditional`, for a standard
  Borel `Y`, each with `A` countable or `X` countably generated; for a state,
  `Stoch.isConditional_ofMeasure_iff`,
  `Stoch.isConditional_ofMeasure_iff_setLIntegral` (Fritz 2020, Example 11.3)
  and `Stoch.isConditional_of_hasCondDistrib`.
- `lean/Peluang/Instances/Stoch/AlmostSure.lean`:
  `Stoch.almostSurelyEq_iff_compProd`, `Stoch.almostSurelyEq_iff_setLIntegral`
  and `Stoch.almostSurelyEq_iff_forall_ae` (Example 13.3), and
  `Stoch.almostSurelyEq_iff`, for `X` countable or `Y` countably generated.
- `lean/Peluang/Instances/Stoch/BayesianInverse.lean`:
  `Stoch.isBayesianInverse_iff`, and `Stoch.posterior` with
  `Stoch.isBayesianInverse_posterior`, for a state on a nonempty standard Borel
  space.
- `lean/Peluang/Instances/Stoch/Borel.lean`: `BorelStoch`, the full subcategory
  of `Stoch` on the standard Borel spaces, with the instances
  `HasConditionals BorelStoch` (Example 11.7) and `CausalCategory BorelStoch`,
  and `BorelStoch.almostSurelyEq_iff`.
- `lean/Peluang/Instances/Stoch/Gaussian.lean`, for a positive semidefinite
  covariance and one scalar coordinate: `isConditional_condKernel`,
  `isConditional_condKernel_map_restrict` and `isConditional_gaussianKernel`, in
  `ProbabilityTheory.Gaussian`.
- `lean/Peluang/Gaussian.lean`: `map_gaussianKernel_eq_compProd`, taken out of
  the proof of `hasCondDistrib_read`.
- Each theorem of this release has an opt-out in place of a `THEOREM_MAP.md`
  row.

## [0.5.25] - 2026-12-29

### Added

- `lean/Peluang/Diagram/PureBloom.lean`: `restrict`, the diagram with given
  boxes, wires and global outputs and the ports and global inputs of another,
  and `marginal_eq_restrict`; `IsGsDiagram.isPureBloom_outs`;
  `dSeparates_marginal_iff` and `DSeparates.mono`;
  `IsCausalModel.exists_tripartition` (arXiv:2207.05740v3, Lemma 31), for a
  generalized causal model whose set of global outputs is `X ∪ Y ∪ Z`, with `Z`
  disjoint from `X` and from `Y` and `Z` d-separating `X` and `Y`, and a list
  whose members are its wires. The form `DSeparates.exists_superset` is for a
  normalized diagram whose global outputs are in `X ∪ Y ∪ Z`, with the same
  hypotheses on disjointness and d-separation, and any list.
- `lean/Peluang/Diagram/InterpMarginal.lean`, for gs-monoidal string diagrams:
  `interp_restrict`, in a Markov category, for a restriction to some of the
  boxes and of the global outputs, and `interp_outs_comp_posSel`, in a
  copy-discard category, for a list of wires that holds the global outputs
  (Corollary 32, proof); `Labeling.marginal` and `Compatible.marginal`.
- `lean/Peluang/Diagram/CausalSoundness.lean`, in a Markov category with
  conditionals: `IsCausalModel.displaysCondIndepAsym_interp`, for `interp`, and
  `Compatible.displaysCondIndepAt_of_isCausalModel`, for a morphism that is
  compatible with the model (Corollary 32), each for a generalized causal model
  and three pairwise disjoint sets of its global outputs with the global inputs
  in `Y ∪ Z`, where `Z` d-separates `X` and `Y`;
  `ClassicalDSeparates.displaysCondIndepState_interp`, for a DAG model over a
  finite type of wires and three sets of its global outputs with `Z` disjoint
  from `X` and from `Y`, where `Z` classically d-separates `X` and `Y` (the text
  after Corollary 32). The form
  `DSeparates.displaysCondIndepAsym_interp_of_discard` is in a copy-discard
  category with conditionals, for a gs-monoidal string diagram with `Z` in its
  global outputs and the global inputs in `Y ∪ Z`, where `Z` d-separates `X` and
  `Y` and the morphism of each box outside the marginal at `X ∪ Y ∪ Z` commutes
  with discard.
- `lean/Peluang/Instances/FinStoch/CausalSoundness.lean`: `forkPair`, and
  `FinStoch.exists_dSeparates_not_displaysCondIndepAsym_interp`, a countermodel
  to Corollary 32 for a `Z` that is not in the global outputs.
- `lean/Peluang/Monoidal/WireList.lean` and
  `lean/Peluang/Independence/WireSets.lean`: five lemmas on selections and
  steps, and `DisplaysCondIndepAsym.comp_copyPair_posSel`.
- `tests/formalization_lean/soundness_tests.rs`: seven witnesses on `Exact`
  weights, each with a control. Six read 80 causal models of at most 6 wires,
  the DAG models among them, or one of them; the two of Corollary 32 also read a
  causal model with a wire that is not a global output. The witness of the
  countermodel reads a fork with the global outputs `[0, 2]`.
- `THEOREM_MAP.md`: seven rows, 239 in all. The header admits the anchor form
  `Corollary N, the text after it (p. N)` for arXiv:2207.05740v3.

### Changed

- `witness_d_separates_of_ports_subset` reads a diagram that is no pure bloom,
  and `witness_displays_cond_indep_asym_interp_one_box_iff` compares the
  marginal of the interpretation on the outputs of the box with its kernel.

## [0.5.24] - 2026-12-29

### Added

- `lean/Peluang/Gaussian.lean`, from `sustia-llc/tendrel` `v0.6.15`: the
  definitions `condMean`, `condCov`, `residualMatrix`, `condKernel` and
  `gaussianKernel`, two instances of `IsMarkovKernel` and 15 theorems. The
  namespace is `ProbabilityTheory.Gaussian`, and two theorems on a positive
  semidefinite matrix are in `Matrix.PosSemidef`.
  `lean/PeluangTest/Gaussian.lean` applies each theorem at variables.
- `THEOREM_MAP.md`: three rows, 232 in all, for
  `hasCondDistrib_multivariateGaussian`, `hasCondDistrib_read` and
  `map_eval_multivariateGaussian_eq_withDensity`. The header admits the
  anchor form `Fritz 2020 §N (p. N)`. `THEOREM_MAP.lock` has eight more
  lines.
- `gaussian::Gaussian` and `gaussian::Reading`: a mean and a covariance on
  `Exact`, with `new`, `with_mean`, `read` and `variance_after`.
- `Error::NoSuchCoordinate`, `Error::NotSymmetric`,
  `Error::NotPositiveSemidefinite` and `Error::ZeroVariance`.
- `crates/sensors`, the workspace member `peluang-sensors`: the crate
  `tendrel-sensors` of the same release, with other names and imports, and
  the variant `SensorsError::Peluang` in place of `SensorsError::Gaussian`.
  Its benches `sensor_rows` (criterion) and `gaussian_calls` (gungraun) are
  new.
- `rust.yml`: clippy, the tests, the docs and the bench `sensor_rows` of
  `peluang-sensors`. The docstring guard also reads `crates/`.
- `clippy.toml`, with `allow-unwrap-in-tests = true`.

### Changed

- `Cargo.toml` is a workspace root. `[workspace.lints.clippy]` denies
  `unwrap_used` in both packages. `num-bigint` is built with `opt-level = 3`
  in the `dev` profile, and the `bench` profile has debug information.
- The docstring of `Exact` states the input space of the crate: a value
  whose denominator is not 0.
- The model is generated again: `Types.lean` has the four new constructors
  of `Error`, and the source lines and hashes move. No theorem of the model
  changes.
- `rust.yml` uses `actions/checkout@v7`. It installs `ripgrep`, and the
  docstring guard fails when `rg` is missing or returns an error.
- `scripts/lean-bridge.sha256` names lean-bridge `0.15.0`. Two listed files
  change: `scripts/check_theorem_map.py` and
  `scripts/test_check_theorem_map.py`.
- `THIRD-PARTY.md` names the origin of the Gaussian files and of
  `crates/sensors`, and counts seven functions in the row on Aeneas.

## [0.5.23] - 2026-12-26

### Added

- The model of `Kernel::compose`. `model/model.toml` has the start item
  `{impl crate::markov::Compose for _}::compose`, and `Types.lean`,
  `Funs.lean` and `model/generated.sha256` are generated again.
  `FunsExternal.lean` gives a body to four more functions of the Rust
  standard library: `Vec::clear`, the `eq` of `Option` and of `String`, and
  the `Debug::fmt` of `Option`.
- `model/lean/PeluangModel/Compose.lean`: the structure `ReadsMul` and 17
  theorems, 14 of them steps of the others: `compose_spec`,
  `compose_not_composable_spec` and `compose_too_large_spec`. `RESULTS.md`
  states the three with every hypothesis.
- `PeluangModel.rel_pair_model`, in `Model.lean`: two kernels over `ℚ≥0`
  with the hypotheses of `compose_spec` on its kernels.
- `model/lean/PeluangModelTest/Compose.lean`: each of the 17 theorems
  applied at variables.
- `model/MODEL_MAP.md`: three rows, eleven in all.

### Changed

- `Compose::compose` of `Kernel`: the inner loop pushes each term onto the
  buffer in a `for` loop, in place of `extend` over a `map`. `src/` has no
  other change.
- `PeluangModel.carrier_model` gains the conjunct `ReadsMul inst id`.
- `model/lean/PeluangModel/Spec.lean`: `agrind` in place of `scalar_tac` on
  five lines and of `simp_all` on one. No statement of the file changes.
- `README.md`, `RESULTS.md` and `CLAUDE.md` count seven functions and
  eleven rows, and say that no theorem of the model is about `sum` or
  `compose` of a build with the feature `parallel`.
- `THEOREM_MAP.md`: each anchor of Fritz 2020 has the PDF page of its
  item, and so have `Cho–Jacobs Example 3.8` and `arXiv:2211.02507 Remark
  2.27`. An item whose statement crosses a page has a range
  (`Remark 13.10 (pp. 77–78)`). The header and `CLAUDE.md` state the form,
  and `docs/diagrams/lean-4-bridge.svg` shows it.
- `THEOREM_MAP.md`, the anchors of seven rows:
  - `displaysIndep_iff_isConditional` gains the Café id `T17`, and
    `displaysIndep_iff_exists` cites Lemma 12.11 alone.
  - `tensorRev₃_eq_tensorLeftComm`, `tensorRev₃_hom_naturality` and
    `tensorTripleInterchange_hom_natural` read `no paper anchor`.
  - `AlmostSurelyEq.of_comp` also cites Remark 13.6 (p. 75).
  - `ofFun_id` and `ofFun_comp` also cite Example 2.5 (pp. 13–14).
- `scripts/lean-bridge.sha256` names lean-bridge `0.14.0`. Five listed
  files change: `scripts/test_check_fingerprints.py`,
  `test_check_lean_source.py`, `test_fingerprint_selftest.py`,
  `test_probe_selftest.py` and `test_regenerate_model.py`.

## [0.5.22] - 2026-12-26

### Added

- `model/lean/`, a second Lake project at the pair `v4.37.1`, with Aeneas
  at `5a1b6eb7abc81e3ec82724c23a4b027d5b7c0a91` and `Peluang` from
  `../../lean`. No Rust item and no statement of `lean/` changes.
  - `PeluangModelGen`: `Types.lean` and `Funs.lean`, which Aeneas generates
    from `prob::sum`, `Kernel::from_fn`, `Kernel::identity`,
    `Kernel::copy`, `Kernel::del` and `Kernel::swap`, and the hand-written
    `TypesExternal.lean` and `FunsExternal.lean`.
  - `PeluangModel`, 31 theorems, 16 of them steps of the others. About the
    generated definitions, over a carrier `P : Type` with a `Prob P`:
    `from_fn_spec`,
    `from_fn_too_large_spec`, `from_fn_not_a_function_spec`,
    `identity_spec`, `del_spec`, `copy_spec`, `swap_spec` and `sum_spec`;
    `del_spec_discard`, `copy_spec_copy` and `swap_spec_braiding`, whose
    conclusions name `ε`, `Δ` and `β` of `FinStoch`.
    `from_fn_no_result_of_clone_fail` gives a `Prob ℚ≥0` on which `from_fn`
    has no result. `hreserve_model` and `carrier_model` are the
    models of the hypotheses, and `resize_nil` is about `List.resize` of
    the Aeneas library. None is a statement about
    `Exact`. Each theorem with the hypothesis `hreserve` is about the runs
    in which `Vec::try_reserve_exact` returns `Ok`. The definitions are
    generated from the crate with no Cargo feature on.
  - `PeluangModelTest`: each of the 31 theorems applied at variables, with
    the linter, the audit and the plants of lean-bridge `0.12.0`.
- `model/MODEL_MAP.md`, eight rows; `model/generated.sha256`, the hashes of
  the two generated files and of `src/error.rs`, `src/finset.rs`,
  `src/kernel.rs`, `src/markov.rs` and `src/prob.rs`; `model/model.toml`,
  the commits of Aeneas and Charon and the arguments of the Charon command.
- `.github/workflows/lean-model.yml`, a copy of lean-bridge `0.12.0`: on a
  change under `model/`, `src/` or `lean/`, it builds the model and runs
  `check_lake_log.py`, `check_lean_source.py`, `print_axioms.py` and
  `check_model.py` on it.

### Changed

- `lean-bridge.toml` names the model root `model`, and
  `scripts/lean-bridge.sha256` lists 41 files.
- The list of results of `README.md` is in `RESULTS.md`, with the results
  of `PeluangModel`. `README.md` has the section "How the proofs
  meet the code": what the Lean library, the witness tests and the model
  each establish.

## [0.5.21] - 2026-12-26

### Changed

- The lean-bridge copies move to `0.12.0`. No Rust item and no Lean
  statement changes.
  - `check_theorem_map.py`, `check_lean_source.py`, `check_fingerprints.py`
    and `print_axioms.py` have the failure line
    `<path>: cannot be read (<class>)`.
  - `probe_selftest.py` runs `lake build --no-build Mathlib` first, and
    stops with one failure when that call does not exit 0.
  - `print_axioms.py` takes the source theorems that it compares with the
    scan of `check_theorem_map.py` from the modules `Peluang` and
    `Peluang.*`, and no longer from `PeluangLint`.
  - `probe_selftest.py` and `fingerprint_selftest.py` restore the tree on
    SIGHUP and SIGQUIT as on SIGTERM.
  - `check_theorem_map.py` and `check_fingerprints.py` accept a third key
    of `lean-bridge.toml`, `model_root`. This repo does not set it.
- `.github/workflows/theorem-map.yml` runs its job under Python `3.12` and
  under Python `3.14`, and runs four more test files. Both plugin workflow
  files use `actions/checkout@v7` and `actions/setup-python@v7`, and
  `lean.yml` uses `actions/cache@v6`.

### Added

- `scripts/check_model.py`, `scripts/model_files.py`,
  `scripts/model_selftest.py` and `scripts/regenerate_model.py`, copies of
  lean-bridge `0.12.0` for a model root, with their four test files.

## [0.5.20] - 2026-12-24

### Added

- `lean/Peluang/Diagram/BoxSides.lean`: in a pure bloom whose wires are in
  `X ∪ Y ∪ Z`, if `Z` d-separates `X` and `Y`, each box has all its input
  and output wires in `X ∪ Z` or all of them in `Y ∪ Z`
  (arXiv:2207.05740v3, Lemma 29), with the form for a normalized diagram
  and one box; the converse, for every diagram with `X` and `Y` disjoint;
  the two as an `↔` on a pure bloom; `DSeparates.disjoint`.
- `lean/Peluang/Independence/WireSets.lean`: `sel3W`, the selection of the
  wires of a list in three `Finset`s, and `filterPos`, their positions;
  `pairStep` and `posSelIso`;
  `displaysCondIndepAsym_boxStep_sel3W_right` and
  `displaysCondIndepAsym_boxStep_sel3W_left`, the steps of a box on the
  side of `Y` and on the side of `X` (Lemma 30, proof, cases (ii) and (i)),
  with `displaysCondIndepAsym_boxStep_sel3W_left_of_forall_mem` and the
  forms of the two steps for any lists of wires;
  `DisplaysCondIndepAsym.displaysCondIndepAt`, from `sel3W` to
  `DisplaysCondIndepAt` at the positions `filterPos`.
- `lean/Peluang/Diagram/Soundness.lean`:
  `displaysCondIndepAsym_interpFrom_sel3W`, the decomposition (20) of the
  proof of Lemma 30 for a list of boxes that are each on one side; Lemma 30
  for `interp` of a pure bloom and for a morphism that is `Compatible` with
  it, in a copy-discard category with conditionals.
- `lean/Peluang/Diagram/OneBox.lean`: `oneBox`, the diagram with one box
  from `[A]` to `[Z, X]`; in a Markov category its interpretation at `m`
  displays `X ⊥ ∅ | A, Z` if and only if `m` has a conditional on `Z`, and
  the direction from a conditional holds in a copy-discard category.
- `lean/Peluang/Markov/CopyPair.lean` and
  `lean/Peluang/Monoidal/WireList.lean`: `deterministic_copyPair`,
  `copyPair_discard`, `braiding_hom_eq_copyPair` with the braiding followed
  by each projection, and lemmas on `copyPair` with `projFst`, `projSnd`
  and `tensorLeftComm`.
- `tests/formalization_lean/soundness_tests.rs`: eight witnesses on `Exact`
  weights, on `GsDiagram::d_separates`, `GsDiagram::interp`,
  `is_cond_independent_asym` and `conditional`.

### Changed

- `THEOREM_MAP.md`: an anchor of arXiv:2207.05740v3 can carry a case or an
  equation number of a proof.

## [0.5.19] - 2026-12-24

### Changed

- `Cargo.lock` moves 13 packages: `tokio` to 1.55.0, `thiserror` and
  `thiserror-impl` to 2.0.24, `anyhow` to 1.0.105, and `autocfg`,
  `cpufeatures`, `getrandom`, `libc`, `pin-project-lite`, `r-efi`, `rand`,
  `regex-syntax` and `syn`.

## [0.5.18] - 2026-12-23

### Added

- `lean/Peluang/Instances/FinStoch/Expectation.lean`: `expectAt_add`,
  `expectAt_smul`, `expectAt_mono` and `expectAt_const`, with `expectAt_id`
  and `expectAt_neg`.
- `lean/Peluang/Instances/FinStoch/Credal.lean`: `lowerExpect` and
  `upperExpect`, the least and the greatest expectation under a column of
  `E : J ⟶ K`; they are the least and the greatest expectation over the
  states `w ≫ E` (arXiv:1807.03705 v1, p. 4), and lie between the least
  and the greatest value of the function; `upperExpect E` is monotone,
  preserves constants, is sub-additive and commutes with the multiplication
  by `t ≥ 0` (arXiv:1002.4546 v1, Def. 1.1), and `lowerExpect E g` is
  `-upperExpect E (-g)`; `credalExample`, with a strict lower bound and a
  strict sub-additivity on it; `credalTable`, with the least and the
  greatest expectation and the greatest regret of an alternative over the
  states `w ≫ E`, and `credalTable_expectAt`.
- `lean/Peluang/Decision/Rules.lean`: `worst`, `best`, `hurwicz`, `regret`,
  `maxRegret`, `maximisers` and `minimisers` on a table `N → A → ℚ`;
  `hurwicz_zero`, `hurwicz_one` and the two bounds of `hurwicz`;
  `regret_nonneg` and `exists_regret_eq_zero`;
  `inf'_sub_sup'_eq_neg_maxRegret`; the membership and the nonemptiness of
  `maximisers` and `minimisers`; `milnorTable`, the table of the example of
  Milnor, "Games against Nature", §1, with the maximisers of `worst` and of
  `hurwicz α` and the minimisers of `maxRegret` on it.
- `decision::ValueTable`, `decision::worst`, `best`, `hurwicz`, `regret`,
  `max_regret`, `maximisers` and `minimisers`, on `Exact` values.
- `credal::CredalSet`, with `lower`, `upper` and `table`, on `Exact`
  weights.
- The errors `EmptyCredalSet`, `EmptyTable` and `OptimismOutOfRange`.

### Changed

- `Error::DataLength` is also returned by `ValueTable::new`, and its text
  is "data has length {found}, expected {expected}". `Error::ValueLength`
  is also returned by `CredalSet::lower`, `upper` and `table`, and its text
  is "received {found} values or scenarios, expected {expected}".
  `Error::NegativeWeight`, `NotNormalized`, `NotAState` and `NotParallel`
  are also returned by `CredalSet::new`.

## [0.5.17] - 2026-12-22

### Added

- `lean/Peluang/Monoidal/WireList.lean`: `projFst` and `projSnd`;
  `wireTensor` and `wireAppend`, the tensor of the objects of a list of
  wires; `selectAt` and `posSel`, the selection of wires from it; `boxStep`,
  which copies the wires and appends the outputs of a morphism.
- `lean/Peluang/Diagram/BoxOrder.lean`: `Runnable`, `stateAfter`,
  `IsBoxOrder` and `IsFinalBox`; a pure bloom with a box has a final box
  (arXiv:2207.05740v3, Lemma 27, footnote 8); a gs-monoidal string diagram
  has a box order, and the global inputs with the outputs of a prefix of it
  are closed under ancestors (proof of Lemma 30); in a pure bloom, the
  global inputs with the outputs of all the boxes are the global outputs,
  and `initial`, a prefix with the global inputs and its own outputs as
  global outputs, is a pure bloom (the same proof).
- `lean/Peluang/Diagram/Interp.lean`: `interpFrom`, `interpOrder` and
  `interp`, the morphism of a diagram at an object for each wire and a
  morphism for each box; `interpOrder_eq` and `interpFrom_concat`;
  `interpFrom_append`, `IsBoxOrder.interp_eq_interp_initial_comp` and
  `interp_initial_nil` (proof of Lemma 30); `Signature`, `Labeling`,
  `Assignment` and `Compatible` (Def. 14); the diagram `twoBox`, with
  `displaysCondIndepAt_interp_twoBox`.
- `displaysCondIndepAsym_boxStep`: the outputs of a step are independent of
  the older wires given the wires that the step reads.
- `GsDiagram::box_order`, `GsDiagram::interp_in_order` and
  `GsDiagram::interp`, with the errors `WireWithoutObject`,
  `BoxWithoutKernel`, `BoxKernelMismatch` and `NotABoxOrder`.

## [0.5.16] - 2026-12-22

### Changed

- The Lean pin moves to `leanprover/lean4:v4.37.1` and Mathlib `v4.37.1`
  (rev `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`).
- The lean-bridge copies move to `0.10.0`: `check_fingerprints.py` fails
  when the Mathlib tag of the lakefile is not the `inputRev` of the
  manifest; `check_theorem_map.py` fails on a witness folder that is a
  symlink; `check_lean_source.py` reports `«implemented_by»`.
- The header of `THEOREM_MAP.lock` names the new pair.

## [0.5.15] - 2026-12-16

### Added

- `examples/u1_model_choice.rs`: on six tables of 12 models, 6 policies
  and 4 outcomes from `tests/fixtures/aif-v0.16.0-policy.tsv`, the
  probability that the model is identified after 0 to 8 requested
  outcomes, on `Exact`, under seven rules that pick the next request, with
  eight groups of assertions and three comparisons between rules. The
  gates build it, and no gate runs it: `cargo run --release --example
  u1_model_choice` does.

## [0.5.14] - 2026-12-16

### Changed

- The Lean pin moves to `leanprover/lean4:v4.37.0` and Mathlib `v4.37.0`
  (rev `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`).
- The lean-bridge copies move to `0.9.0`: `PeluangTest/Lint.lean` imports
  `Batteries.Linter` and runs `#lint checkType in Peluang`;
  `check_lake_log.py` fails a build log whose audit was replayed; the
  `lean` workflow removes the audit trace before the build.
- Numeric projections on `Subtype` and `InducedWideCategory.Hom` are
  written with their field names, as Mathlib's style linter requires at
  `v4.37.0`.
- `THEOREM_MAP.lock` names the new pair, with the 8 lines whose
  statements the pair moves accepted again.

## [0.5.13] - 2026-12-13

### Added

- `lean/Peluang/Diagram/Classical.lean`: `IsDagModel` (arXiv:2207.05740v3,
  Remark 11); `ancestors` and `descendants` (p. 28); `DagAdj`,
  `IsCollider`, `BlocksAt`, `Blocked`, `ClassicalDSeparates` over paths
  with no repeated wire and `ClassicalDSeparatesWalk` over walks (Def. 26),
  with `classicalDSeparatesWalk_iff_classicalDSeparates` on acyclic,
  well-formed diagrams; `mem_marginal_boxes_iff` on acyclic diagrams and
  `not_mem_marginal_boxes_iff` on pure blooms (Lemma 27);
  `dSeparates_iff_classicalDSeparates` on DAG models (Prop. 28); the six
  classical results of Example 25 on the fork, chain and collider.
- `diagram::GsDiagram::is_dag_model`, `ancestors`, `descendants` and
  `classical_d_separates`, which enumerates the paths with no repeated
  wire. It returns an error for a diagram that is not a causal model, is
  not a pure bloom, has a global input or has a box without exactly one
  output, then for a wire of `x`, `y` or `z` that is not a global output,
  and for a wire in two of them, in that order.
- `diagram::GsDiagram::bayes_ball_d_separates`: the d-separation of
  Def. 26 by a search over the states (wire, direction of arrival)
  (Koller–Friedman 2009, Alg. 3.1), with the checks and errors of
  `classical_d_separates`; tested equal to it on every DAG model of at
  most 4 wires.
- `Error` variants `NotPureBloom`, `GlobalInput` and `BoxOutputCount`.
- 10 `THEOREM_MAP.md` rows (174 in all) and their witnesses in
  `tests/formalization_lean/diagram_tests.rs`.
- Tests of `normalize` on repeated outputs and unused wires, of
  `d_separates` on a second wire of `y`, of `u_path` from a wire to
  itself, and of the order of the `validate` checks.

## [0.5.12] - 2026-12-13

### Added

- `lean/Peluang/Diagram/Reach.lean`: `Relation.reachSet r a`, the `Finset`
  of the elements that `a` reaches under a decidable relation `r` on a
  `Fintype`, with `mem_reachSet_iff` against `ReflTransGen`.
- `lean/Peluang/Diagram/Basic.lean`: `GsDiagram`, a gs-monoidal string
  diagram with ordered port lists (arXiv:2207.05740v3, Def. 4);
  `IsAcyclic`, `IsLeftMonogamous` and `IsGsDiagram`; `Eliminable`,
  `IsNormalized` and `normalize` (Def. 7), with `isNormalized_normalize`
  and `normalize_of_isNormalized`; `IsCausalModel` and `IsPureBloom`
  (Defs. 9, 10); `marginal`, the marginal `φ_W` of p. 25, with
  `isGsDiagram_marginal` and `isCausalModel_marginal`.
- `lean/Peluang/Diagram/DSeparation.lean`: `cut` (`Cut_Z`), `UPath`,
  `Arrow` and `Ancestor` (Def. 23), `DSeparates` (Def. 24) with
  `DSeparates.symm`; the fork, chain, collider and fork with an input of
  Example 25, and its seven d-separation results.
- `diagram::GsDiagram` with `validate`, `is_eliminable`, `is_normalized`,
  `is_causal_model`, `is_pure_bloom`, `normalize`, `marginal`, `cut`,
  `u_path` and `d_separates`, which returns an error for a diagram that is
  not a causal model, a wire that is not a global output, and a wire in two
  of its three sets, in that order.
- `Error` variants `WireOutOfDiagram`, `DiagramCyclic`,
  `NotLeftMonogamous`, `DiagramNotNormalized`, `DuplicateOutput`,
  `NotAnOutput` and `WireSetsMeet`.
- `error::FactorListFault`, the reason of `Error::NotAFactorList`:
  `OutOfRange` or `NotIncreasing`.
- 12 `THEOREM_MAP.md` rows (164 in all) and their witnesses in
  `tests/formalization_lean/diagram_tests.rs`.

### Changed

- `Error::NotAFactorList` has a field `arg`, the name of the argument that
  holds the list, and a field `reason`, a `FactorListFault`: `OutOfRange`
  when an index is not below the factor count, else `NotIncreasing` when
  the list is not strictly increasing (`marginal` and
  `is_cond_independent_state` only). Its text states that reason.

## [0.5.11] - 2026-12-13

### Added

- `lean/Peluang/Monoidal/TensorList.lean`: `tensorList`, the right-nested
  tensor of a list of objects, and `tensorListAppend`, in a monoidal
  category; `tensorListProj`, `select L idx`, the marginal at a list of
  positions in their order, `reidx`, and `select_comp_select`, in a
  copy-discard category.
- `lean/Peluang/Independence/Transitional.lean`: `DisplaysCondIndepAsym`
  (arXiv:2207.05740v3, Def. 20) in a copy-discard category;
  `displaysCondIndepAsym_iff_exists` (Remark 21) and
  `DisplaysCondIndepAsym.displaysCondIndep` (Fritz 2020, Def. 12.16) with
  conditionals; `displaysCondIndepAsym_iff_state` (Def. 17) with
  conditionals and `DisplaysCondIndepState.displaysCondIndepAsym` without;
  `DisplaysCondIndepAsym.comp_tensorHom` and `.marginal` (Corollary 32,
  proof); `sel3`, `DisplaysCondIndepAt` and `DisplaysCondIndepAt.reidx`
  (the convention of Corollary 32).
- `lean/Peluang/Instances/FinStoch/Independence.lean`:
  `exists_displaysCondIndep_not_displaysCondIndepAsym` and
  `exists_displaysCondIndepAsym_not_symm` (Remark 21).
- `Kernel::select(idx)`, `independence::cond_indep_asym_form(b, h)` and
  `independence::is_cond_independent_asym(f, xs, zs, ys)`.
- 10 `THEOREM_MAP.md` rows (152 in all) and their witnesses in
  `tests/formalization_lean/independence_tests.rs`; arXiv:2207.05740v3 in
  the anchor format.

## [0.5.10] - 2026-12-12

### Added

- `lean/Peluang/BayesFilter.lean`: one step of the Bayes filter of
  arXiv:2401.14669v3 with the observations before the step as one object.
  In a Markov category, `IsConditional.filterStep_as` (Prop. 4.2,
  eq. (4.3)) and `IsConditional.filterStep_zero_as` (eq. (4.4)). In a
  copy-discard category, `isBayesianInverse_of_isConditional_filterStep_zero`
  (the sentence after eq. (4.4)) and its converse in `isConditional_filterStep_zero_iff`, and
  `IsConditional.instFilterStep`, the step at a deterministic point
  (Prop. 4.7, eq. (4.5)). In a braided category,
  `filterStep_comp_tensorHom`, the evaluation at a point (Def. 4.6).
- `lean/Peluang/Instances/FinStoch/BayesFilter.lean`: `filterStep q f g y`,
  the state `point y ≫ bayesInv (q ≫ f) g`.
  `point_comp_isConditional_mass_of_sum_ne_zero` (eq. (4.8)) and
  `filterStep_eq_of_isConditional` (Prop. 4.7, eq. (4.5)) hold for every
  conditional where the sum of eq. (4.8) is not 0, and
  `filterStep_mass_of_sum_eq_zero` gives the uniform state where it is 0.
  `copy_unit_comp_whiskerRight_mass` in `AlmostSure.lean`.
- `lean/Peluang/Instances/FinStoch/Table.lean`: `Hom.ofFamily` and
  `family` with their two round trips, `rolloutParam` and `tableParam`
  with their equalities to `rollout` and `table`, and the instance
  `Deterministic (point k)`.
- `filter::step(prior, f, g, observation)`: the state after one prediction
  and update step, with the weights `g(y|x)·q(x)` for `q = prior ≫ f` over
  their sum, and the uniform state when the sum is zero. The new variant
  `Error::NoSuchObservation`.
- 14 `THEOREM_MAP.md` rows (142 in all) and their witnesses in
  `tests/formalization_lean/filter_tests.rs` and `table_tests.rs`.
- `tests/fixtures/aif-v0.16.0-filter.tsv` (sha256
  `320e9aa09f993082f6edbce9d5f9ef5b7c7befddaeb3380462bef0b369ecf3ea`), 690
  beliefs of the crate `aif` 0.16.0 after one step of its state update,
  and `tests/oracle_filter.rs`, which compares `filter::step` with each
  within `1/10^12` in every feature lane.
- `THEOREM_MAP.lock`: 207 lines, one per statement of the closure of the
  `THEOREM_MAP.md` rows, each with its id, its kind, a hash of the
  statement and its print, under a header with the Lean and Mathlib pin.
  Its first write is `scripts/check_fingerprints.py --init`, which accepts
  188 lines as found; the 19 lines of the statements above are written by
  `--accept`.
- `scripts/check_fingerprints.py`: compares the lines of the closure, from
  the built library, with `THEOREM_MAP.lock`. Its ok line is
  `check_fingerprints: ok (<n> line(s))`. `--init`, `--accept` and
  `--refresh` write the file, and `--show` prints a statement.
  `scripts/test_check_fingerprints.py` has 80 tests.
- `scripts/fingerprint_selftest.py`: a planted module with a changed
  hypothesis, binder kind and definition value gives three `changed`
  lines, and a changed binder name none. Its ok line is
  `fingerprint_selftest: ok (3 changed plants reported, 1 control kept)`.
  `scripts/test_fingerprint_selftest.py` has 58 tests.
- `THIRD-PARTY.md`: a row for the hash functions of CausalSmith in the
  probe text of `scripts/check_fingerprints.py`, under Apache-2.0.

### Changed

- `information_flow::copy_then` and the right side of
  `copy_comp_natural` and `copy_comp_natural_as` compute their weights
  into one reservation of the size of their result, with no `copy(X)`
  composite, and `bayes::bayesian_inverse` builds its joint with
  `copy_then` ([#41](https://github.com/sustia-llc/peluang/issues/41)).
  `copy_then`, `copy_comp_natural` and `copy_comp_natural_as` return `Ok`
  on a point into `[2^19]`, and `copy_comp_natural` and
  `copy_comp_natural_as` on the discard of `[2^19]`, where the `copy`
  composite returned `Error::TooLarge`.
- `THEOREM_MAP.md` admits anchors of arXiv:2401.14669v3, with the PDF page
  in parentheses.
- The 26 files that the plugin `lean-bridge` writes are those of version
  0.8.0 (`scripts/lean-bridge.sha256`), from 22 files of 0.6.0.
- `.github/workflows/lean.yml` runs `check_fingerprints.py` and
  `fingerprint_selftest.py` after the self-test of the axioms probe, and
  both of its `paths:` lists hold `THEOREM_MAP.lock`, `lean-bridge.toml`
  and the two scripts. Each `run` body with a pipe or more than one
  command has `shell: bash` and starts with `set -eo pipefail`.
- `.github/workflows/theorem-map.yml` runs the two new test files.
- `scripts/check_theorem_map.py` accepts the key `stack_libraries` of
  `lean-bridge.toml`. `scripts/test_check_theorem_map.py` has 193 tests.
- `CLAUDE.md`: Lean gate 6, the two new test files of the Bridge gate,
  and step 6 of the lifecycle of a proof and witness change.

## [0.5.9] - 2026-12-10

### Added

- `scripts/check_lake_log.py`: exits 1 on a `lake build` log with a line
  that contains `warning:`, with a line that contains `error:`, or with a
  count of audit lines other than 1. Its ok line is
  `check_lake_log: ok (1 audit line, 0 warning lines, 0 error lines)`.
  An audit line starts with
  `info: PeluangTest/Audit.lean:<n>:<n>: peluangTest audit: <n> files, <n> imported`.
  The script takes the names `Peluang`, `PeluangLint` and `PeluangTest` from
  the `lean_lib` lines of `lean/lakefile.lean`. `PeluangTest` is the one name
  that ends in `Test`. `scripts/test_check_lake_log.py` has 60 tests.
- `scripts/lean-bridge.sha256`: the list of the 22 files that the plugin
  `lean-bridge` writes, each with its sha256 hash. They are the 14 files
  `scripts/*.py`, `lean/PeluangLint.lean`, `Audit.lean`, `Lint.lean` and
  the three files of `Plant/` under `lean/PeluangTest/`, and the workflow
  files `.github/workflows/lean.yml` and
  `.github/workflows/theorem-map.yml`. Its first line holds the plugin
  version.
- `scripts/check_copies.py`: exits 1 when a file that
  `scripts/lean-bridge.sha256` lists is missing, is a symlink or does not
  have the hash of its line. `scripts/test_check_copies.py` has 44 tests.
- `scripts/lakefile_names.py`: the module that reads the three library names
  from `lean/lakefile.lean` for the other scripts.
  `scripts/test_lakefile_names.py` has 34 tests.
- `lean-bridge.toml`: the key `witness_forbidden_text` holds `f64-prob`.
  `scripts/check_theorem_map.py` reads it.
- `.gitattributes`: the `text` attribute is unset for
  `scripts/lean-bridge.sha256` and for each file that it lists.
- `lean/Peluang/Rollout.lean`, in `CategoryTheory`: `rollout s fs`, the
  composite of `s : I ⟶ X` with the endomorphisms of the list `fs` in the
  order of the list, and `trajectory s fs`, the list of the rollouts of the
  prefixes of `fs`. In a category: `rollout_append`, `rollout_concat`,
  `comp_rollout` and, for `i ≤ fs.length`, `getElem?_trajectory`. In a
  monoidal category, `rollout_tensorHom_map`: for a list of pairs of
  endomorphisms, the rollout of their tensors from `s ⊗ₘ s'` is the tensor of
  the two rollouts. `rollout_leftUnitor_inv_comp_tensorHom` is the same from
  `(λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ s')`, for `s` and `s'` out of the unit.
- `lean/Peluang/Instances/FinStoch/Table.lean`: `Hom.ofStates col`, the
  morphism `K ⟶ O` whose column at `k` is the state `col k`; `point k`, the
  state with mass 1 at `k`; `table s₀ B A pol : M ⊗ P ⟶ O`, whose column at
  `(k, π)` is the rollout from `s₀ k` of the transitions `B k u` for the
  actions `u` of `pol π`, followed by `A k`. Theorems: `point_comp_ofStates`,
  `ofStates_point_comp`, `point_comp_table`, `point_comp_table_take` for the
  policies cut to their first `t` actions, `getElem?_trajectory_map_comp` and
  `rollout_tensorHom_map_mass`.
- `lean/Peluang/Instances/FinStoch/Expectation.lean`: `expectAt f c x`, the
  sum over `y` of `f.mass x y * c y` for `c : Y.carrier → ℚ`, and `expect p c`
  for a state `p`. Theorems: `expectAt_comp`, `expectAt_ofFun`,
  `expect_point_comp_table`, `expect_comp` and `expect_tensor_point_comp`.
  For a nonempty `K` and `T : K ⟶ O`, `isLeast_expect_comp` and
  `isGreatest_expect_comp`: over the states `w` of `K`, the least and the
  greatest value of `expect (w ≫ T) c` are the least and the greatest of the
  values `expectAt T c k`.
- `lean/Peluang/Instances/FinStoch/Monoidal.lean`: `comp_ofFun_mass_eq_sum`,
  the entry of `f ≫ Hom.ofFun g` at `x` and `z` as the sum of `f.mass x y`
  over the `y` with `g y = z`, for every function `g`. Instances of
  `Nonempty` for the carrier of the unit and for the carrier of `X ⊗ Y` when
  the carriers of `X` and `Y` are nonempty.
- `lean/Peluang/Instances/FinStoch/Conditional.lean`:
  `cond_mass_of_sum_ne_zero` and `cond_mass_of_sum_eq_zero`, the entry of
  `cond f` at a row whose sum is not 0 and at a row whose sum is 0.
- `rollout::trajectory(start, steps)`: the kernels `s_0, …, s_T`, where entry
  `i` is `start` followed by the first `i` kernels of `steps`.
- `Kernel::from_states(index, cod, states)`: the kernel `index → cod` whose
  column at input `k` is the column of `states[k]`. It runs no column test of
  `Kernel::new`.
- `rollout::table(models_obj, policies_obj, outcomes, models, policies)`: the
  kernel `models_obj ⊗ policies_obj → outcomes` whose column at index
  `k * policies_obj.card() + π` is the last entry of `trajectory` of model
  `k` along the actions of policy `π`, followed by the observation kernel of
  model `k`. `rollout::ModelRefs` is the alias of a model as a triple of
  references: the start state, the transitions by action and the observation
  kernel.
- `expectation::expectation(f, values)`: for each input `x` of `f`, the sum
  over the outputs `y` of `f(y|x) · values[y]`.
- `Error::ValueLength`, `Error::StateCount`, `Error::NoSuchAction` and
  `Error::NotFinite`. `expectation` returns `NotFinite` with the index of the
  first value that fails `Prob::approx_eq` with itself, which on `f64` is a
  NaN or an infinity.
- `THEOREM_MAP.md`: 19 rows, each with a witness test on `Exact` weights
  under `tests/formalization_lean/`, in the new files `rollout_tests.rs`,
  `table_tests.rs` and `expectation_tests.rs` and in `finstoch_tests.rs` and
  `conditional_tests.rs`. 17 of them have the anchor cell `no paper anchor`.
- `tests/fixtures/aif-v0.16.0-policy.tsv`: reference values of the crate
  `aif` 0.16.0 (`sustia-llc/tira`, tag `aif-v0.16.0`) for 240 models, with
  the sha256
  `02b506f4bfce3380af060d7ede51d4c23d8c35f4ac995387cc9bf5e6ba82dd76`: 6,330
  values of `pragmatic` and 2,148 lines of the predicted state and outcome
  of each step. `tests/oracle_pragmatic.rs` rebuilds each model on `Exact`
  weights in every feature lane. It compares each `pragmatic` with the
  engine's value through `table` and `expectation` in rationals, within
  `1/10^12`, and each predicted state and outcome with `trajectory` and the
  observation kernel by `==`.
- `tests/table_composite.rs`: `table` at 2 models and the 9 policies of
  depth 2 over 3 actions equals a composite of structure maps, with the
  policy as an input of `U ⊗ U`.
- `.gitattributes`: the `text` attribute is unset for `tests/fixtures/*.tsv`.

### Changed

- `Error::NotAState` and `Error::NotParallel` are also returned by
  `Kernel::from_states` and by `rollout::table`.
- `THEOREM_MAP.md` and `CLAUDE.md` state the anchor cell `no paper anchor`
  for a row that cites no paper. `CLAUDE.md` states the lanes and the
  comparisons of `tests/oracle_pragmatic.rs`.

- The `lean` workflow runs `scripts/check_lake_log.py` on the build log in
  place of two `grep` commands. The `theorem-map` workflow runs
  `scripts/test_check_lake_log.py`.
- The `theorem-map` workflow runs `scripts/check_copies.py`,
  `sha256sum --check --strict scripts/lean-bridge.sha256`,
  `scripts/test_lakefile_names.py` and `scripts/test_check_copies.py`. The
  `lean` workflow also starts on a change of `scripts/check_lake_log.py`,
  of `scripts/lakefile_names.py`, of `THEOREM_MAP.md` and of a file under
  `tests/formalization_lean/`.
- `lean/PeluangLint.lean`, `lean/PeluangTest/Audit.lean` and the three
  files of `lean/PeluangTest/Plant/` have the text of the plugin
  `lean-bridge` 0.6.0. The audit command `#peluang_test_audit` has three
  more conditions, and each one is a build error:
  - The audit file imports `PeluangTest.Lint` directly.
  - `lean/PeluangTest/Lint.lean` exists.
  - After its header, that file holds only module docstrings and exactly
    one `#lint in Peluang`.
- The files `scripts/*.py` are copies of the gate scripts of the plugin
  `lean-bridge` 0.6.0. `scripts/test_check_lean_source.py` has 92 tests,
  `scripts/test_check_theorem_map.py` 189, `scripts/test_print_axioms.py` 91
  and `scripts/test_probe_selftest.py` 55. The changes of the gates, per
  script:
- `scripts/check_lean_source.py`, `scripts/check_theorem_map.py`,
  `scripts/print_axioms.py` and `scripts/probe_selftest.py`:
  - Each exits 2 with its usage line on a wrong argument count.
  - Each reads the library names from `lean/lakefile.lean`. The test library
    is the one `lean_lib` name that ends in `Test`. The library is that name
    without `Test`, and the linter is the library name with `Lint`. Each
    script fails with one line that names the lakefile when the file is
    missing, when the count of names that end in `Test` is not 1, and when
    the count of `lean_lib` lines for the library, or for the linter, is
    not 1.
- `scripts/check_lake_log.py`: it fails when the count of `lean_lib` lines
  for the library, or for the linter, is not 1.
- These five scripts:
  - The default root is the parent of the folder of the script, with
    symbolic links not resolved.
  - A `lean/` that is a symlink to a folder is one failure line.
- `scripts/check_lean_source.py`:
  - `sorryAx` is a hit, also written `«sorryAx»` or `_root_.sorryAx`. It is
    no hit under `lean/PeluangTest/Plant/`.
  - The words `opaque`, `unsafe`, `partial`, `implemented_by` and `extern`
    are hits. `partial` is no hit in `lean/PeluangLint.lean`.
  - `axiom` is a hit wherever it starts a command, and so `meta axiom` is a
    hit.
  - A file that ends inside a block comment, a string literal, a `{…}` hole
    or a raw string literal, or with a bracket open, is one failure line.
  - A `lean/` that holds no `.lean` file fails.
  - The `{…}` holes of a string are code only when the string directly
    follows an identifier that ends in `!`.
  - A symlink to a folder under `lean/`, a folder that cannot be listed and
    a file that is not UTF-8 are each one failure line.
  - The ok line holds the number of files. The last line of a failed run is
    `check_lean_source: <n> failure(s)`.
- `scripts/check_theorem_map.py`:
  - It reads the layout from the root `Cargo.toml`. A `[package]` table with
    no `[workspace]` table gives the witness folder
    `tests/formalization_lean/`. A file with both tables, or with neither,
    fails.
  - It reads the forbidden text `f64-prob` from `lean-bridge.toml`. A
    `lean-bridge.toml` that is not valid, or that holds another key, is one
    failure.
  - `theorem` and `lemma` are read wherever they start a command. A name can
    start with a letter outside ASCII. A scan keyword as the name of a
    declaration is one failure.
  - `namespace A.B` opens one scope per component, and `end A.B` closes one
    per component. `meta section` opens a scope.
  - A library with no file fails. A library file that ends inside a block
    comment or a string literal, or with a bracket open, is one failure
    line.
  - A tag in a `.rs` file outside `tests/formalization_lean/` fails. The
    search reads each `.rs` file under the repo root outside `target/` and
    outside each folder whose name starts with `.`.
  - A tag with no row fails. A tag in a file that its row does not name
    fails.
  - A tag line that starts inside a block comment or a string literal is
    not a tag.
  - `#[ignore]` and `#[should_panic]` are also found above the tag, in an
    attribute that spans lines, and as the second attribute of a line.
  - In the scan of the module tree, a file with an inner `#![cfg(…)]`
    attribute gives no `mod` line.
  - In a `.rs` file, `c"…"` and `cr"…"` are string literals.
  - The lines of `THEOREM_MAP.md` and of a `.rs` file are split at `"\n"`
    only.
  - A `.rs` file or a `Cargo.toml` that cannot be read or is not UTF-8, a
    `THEOREM_MAP.md` that is not UTF-8, and a symlink to a folder under the
    witness folder are each one failure line.
  - The ok line holds the number of theorems, the number of rows and the
    number of forbidden texts.
- `scripts/print_axioms.py`:
  - The Lean id of a row with the `mathlib:` prefix must be a Lean name of a
    constant that the probe environment holds.
  - A library constant that the probe environment does not hold fails.
  - An output row of the probe with a wrong field count fails.
  - A missing `Peluang.Linter.allowedAxioms` gives one line that names
    `lean/PeluangLint.lean` and the constant.
  - A constant of a `Peluang` / `Peluang.*` module that has a declaration
    range and is opaque, unsafe or partial, or has the attribute
    `implemented_by` or `extern`, fails. The `CONST` row of the probe has a
    seventh field.
- `scripts/probe_selftest.py`:
  - It reports a flagged name that starts with `_`.
  - It plants six kind plants: an `opaque` declaration, two `partial def`,
    an `unsafe def`, a definition with `@[implemented_by]` and a definition
    with `@[extern]`. It also plants two recursive definitions and two
    inductive types, which are no kind plants. Its ok line is
    `probe_selftest: ok (6 axiom plants, 6 kind plants reported)`.
  - It fails with one line when `lean/Peluang.lean` is missing, cannot be
    read, or has no `public import` line and no `module` line.
  - It writes `lean/Peluang.lean` through a temporary file, and it restores
    the tree when the process receives SIGTERM.

## [0.5.8] - 2026-11-27

### Added

- `lean/Peluang/Independence/Composition.lean`: `DisplaysCondIndep.tensor`,
  `DisplaysCondIndep.comp`, `DisplaysCondIndep.comp_tensorHom`,
  `IsConditional.condIndepForm` and `DisplaysCondIndep.exists_isConditional`
  (Fritz 2020 Prop. 12.18). The first three are for a copy-discard category.
  `IsConditional.condIndepForm` is for a Markov category.
  `DisplaysCondIndep.exists_isConditional` is for a Markov category with
  conditionals. The file has 21 helper theorems.
- `lean/Peluang/Markov/CopyPair.lean`: `copyPair x y`, the morphism
  `Δ[Z] ≫ (x ⊗ₘ y)` for `x : Z ⟶ P` and `y : Z ⟶ Q` in a copy-discard
  category, with 14 theorems.
- `lean/Peluang/Monoidal/Reorder.lean`: `tensorTripleInterchange_hom_natural`,
  for a braided monoidal category.
- `tests/formalization_lean/composition_tests.rs`: 12 tests, 6 of them with a
  `THEOREM_MAP` tag. `THEOREM_MAP.md` goes from 103 to 109 rows.

## [0.5.7] - 2026-11-27

### Added

- `lean/Peluang/Independence/Semigraphoid.lean`: `DisplaysCondIndep.symm`,
  `DisplaysCondIndep.decomposition`, `DisplaysCondIndep.contraction` and
  `DisplaysCondIndep.weak_union` (Fritz 2020 Prop. 12.17). Contraction is for
  a Markov category. Weak union is for a copy-discard category with
  conditionals. The others are for a copy-discard category. The file has
  eleven more helper theorems. Five of them are equations for
  `condIndepForm`.
- `tests/formalization_lean/semigraphoid_tests.rs`: 5 tests, 4 of them with
  a `THEOREM_MAP` tag. Each tagged test compares two `cond_indep_form`
  composites with `==`. It also runs `is_cond_independent_state` on the
  state at each input. `THEOREM_MAP.md` goes from 99 to 103 rows.

## [0.5.6] - 2026-11-26

### Added

- `lean/Peluang/Independence/Semigraphoid.lean`: `DisplaysIndep.symm` and
  `DisplaysIndep.decomposition` (Fritz 2020 Lemma 12.13), and
  `DisplaysCondIndepState.symm`, `DisplaysCondIndepState.decomposition`,
  `DisplaysCondIndepState.contraction` and
  `DisplaysCondIndepState.weak_union` (Lemma 12.5). Contraction is for a
  Markov category. Weak union is for a copy-discard category with
  conditionals. The others are for a copy-discard category. The file has
  eight helper theorems.
- `lean/Peluang/Conditional/Snd.lean`: `marginalSnd_comp_braiding_hom`
  (Notation 2.8).
- `Kernel::marginal`: the marginal on a strictly increasing list of factor
  indices of the codomain.
- `independence::is_cond_independent_state`: for a state and three lists of
  factor indices, whether `p(x,w,y) · p(w)` agrees with `p(x,w) · p(w,y)` at
  every output, under `Prob::approx_eq_scaled` with scale `p(w) · p(w)`.
- `Prob::approx_eq_scaled`, a trait method with a default body: `approx_eq`
  by default, and `|self - other| <= F64_TOLERANCE * scale` for `f64`.
- `Error::NotAFactorList` and `Error::SharedFactorIndex`.
- `tests/formalization_lean/semigraphoid_tests.rs`: 10 tests, 7 of them with
  a `THEOREM_MAP` tag. `THEOREM_MAP.md` goes from 92 to 99 rows.
- `tests/too_large.rs`: one test of `Kernel::marginal` and one of
  `is_cond_independent_state` under the refusing allocator.
- `tests/parallel.rs`: one test of `Kernel::marginal` at `PAR_THRESHOLD`.
- `tests/canonical.rs`: two tests of `is_cond_independent_state` on `f64`
  weights, and two of `Prob::approx_eq_scaled`.

### Changed

- The docstring of `Error::NotAState` names
  `independence::is_cond_independent_state`.

## [0.5.5] - 2026-11-26

### Added

- `lean/Peluang/Monoidal/Reorder.lean`: eight isomorphisms between tensor
  products. `tensorCompAssoc` is for a monoidal category. `tensorLeftComm`,
  `tensorμIso`, `tensorRev₃`, `tensorWeakUnionIso`, `tensorTripleInterchange`,
  `tensorCondReorder` and `tensorCompReorder` are for a braided monoidal
  category. Each has a `_hom` theorem. The file adds
  `tensorRev₃_eq_tensorLeftComm` and `tensorRev₃_hom_naturality`.
- `lean/Peluang/Conditional/Snd.lean`: `IsConditionalSnd`, the conditional of
  `f : A ⟶ X ⊗ Y` on `Y` in a copy-discard category (Fritz 2020 Def. 11.5),
  with `isConditionalSnd_iff`, `exists_isConditionalSnd` and
  `marginalFst_comp_braiding_hom` (Notation 2.8). Its helper is
  `conditional_form_comp_braiding_hom`.
- `conditional::conditional_snd`.
- `tests/formalization_lean/reorder_tests.rs`: 8 tests, 5 of them with a
  `THEOREM_MAP` tag. `THEOREM_MAP.md` goes from 87 to 92 rows.
- `tests/too_large.rs`: one test of `conditional_snd` under the refusing
  allocator.

### Changed

- The docstring of `Error::NoUniformWeight` names
  `conditional::conditional_snd`.

## [0.5.4] - 2026-11-25

### Added

- `lean/Peluang/ProbStoch/Basic.lean`: the relation `probStochRel` and the
  category `ProbStoch C` of a causal Markov category `C` (Fritz 2020
  Def. 13.8). `ProbStoch C` is the quotient of `Under (𝟙_ C)` by almost-sure
  equality with respect to the state of the domain. The file adds `AlmostSurelyEq.tensorHom`
  (the sentence after Lemma 13.5), the instances `probStochRel.congruence`
  (Prop. 13.9 (a)) and `probStochRel.isStableUnderWhisker`,
  `ProbStoch.functor_map_eq_iff` (Def. 13.8) and
  `ProbStoch.functor_map_tensorHom` (Prop. 13.9 (a)).
- `lean/Peluang/Monoidal/Under.lean`: the monoidal, braided and symmetric
  instances on `Under (𝟙_ C)` for a monoidal, braided or symmetric `C`.
- `lean/Peluang/Monoidal/Quotient.lean`: the class
  `HomRel.IsStableUnderWhisker`, the monoidal, braided and symmetric
  instances on `Quotient r` for a relation `r` of that class, and
  `Quotient.functor_map_tensorHom`.
- `lean/Peluang/ProbStoch/Dagger.lean`: `ProbStoch.dagger` on the hom-sets of
  `ProbStoch C` for a causal Markov category `C` with conditionals (Fritz
  2020 Remark 13.10), with `dagger_map`, `dagger_id`, `dagger_comp` and
  `dagger_dagger`. The file adds
  `IsBayesianInverse.almostSurelyEq_of_almostSurelyEq`. Its helpers are
  `ProbStoch.bayesInv` and `ProbStoch.isBayesianInverse_bayesInv`.
- `lean/Peluang/ProbStoch/Coupling.lean`: `ProbStoch.homEquivCoupling`, the
  bijection from a hom-set of `ProbStoch C` to the morphisms
  `𝟙_ C ⟶ X ⊗ Y` with the two given marginals (Fritz 2020 Prop. 13.9 (b)),
  and `ProbStoch.homEquivCoupling_map`. Its helpers are
  `marginalSnd_comp_copy_whiskerLeft`, `almostSurelyEq_iff_copy_whiskerLeft`,
  `isConditional_rightUnitor_comp_iff`,
  `MarkovCategory.marginalFst_comp_copy_whiskerLeft`, `ProbStoch.couplingHom`
  and `ProbStoch.couplingHom_spec`.
- `lean/Peluang/Instances/FinStoch/ProbStoch.lean`:
  `FinStoch.exists_ne_probStoch_map_eq` and
  `FinStoch.exists_probStoch_map_ne`.
- `prob_space::is_state_preserving` and `prob_space::coupling`.
- `tests/formalization_lean/prob_space_tests.rs`: 15 tests, 11 of them with a
  `THEOREM_MAP` tag. `THEOREM_MAP.md` goes from 76 to 87 rows.
- `tests/too_large.rs`: three tests of the two new functions under the
  refusing allocator. `tests/canonical.rs`: one `f64-prob` test of
  `is_state_preserving`.

### Changed

- The docstring of `Error::NotAState` names `prob_space::coupling` and
  `prob_space::is_state_preserving`. The field docstrings of
  `Error::NotParallel` name both of its callers.

## [0.5.3] - 2026-11-24

### Added

- `lean/Peluang/Causal.lean`: the class `CausalCategory`, which extends
  `MarkovCategory` with the causality axiom (Fritz 2020 Def. 11.31). The file
  adds `CausalCategory.causal_eq`, `AlmostSurelyEq.of_comp`,
  `IsAlmostSurelyDeterministic.comp` (Remark 13.14),
  `almostSurelyEq_copy_whiskerRight_of_hasConditionals` and the `abbrev`
  `CausalCategory.ofHasConditionals` (Prop. 11.34). Its helpers are
  `AlmostSurelyEq.comp_eq_comp`, `AlmostSurelyEq.precomp` and
  `copy_comp_fst_tensorHom_snd`.
- `lean/Peluang/Positive.lean`: the class `RelativelyPositiveCategory`
  (Fritz 2020 Def. 13.16; arXiv:2211.02507, equation (78)). The file adds the
  instances `instRelativelyPositiveCategoryOfCausalCategory` and
  `instPositiveCategoryOfRelativelyPositiveCategory`,
  `copy_comp_natural_of_relativelyPositive` and
  `IsAlmostSurelyDeterministic.of_comp` (Remark 13.17 (b)). Its helpers are
  `AlmostSurelyEq.copy_comp_tensorHom`, `AlmostSurelyEq.copy_comp_tensorHom'`,
  `almostSurelyEq_copy_fst_snd`, `copy_comp_whiskerRight_comp_whiskerLeft` and
  `copy_comp_copy_tensorHom_tensorHom`.
- `lean/Peluang/Markov/Fox.lean`: the definitions
  `cartesianMonoidalCategoryOfDeterministic` (Heunen–Vicary Theorem 4.28) and
  `cartesianMonoidalCategoryDeterministic` (Fritz 2020 Remark 10.13), and the
  helper `eq_copy_comp_tensorHom_of_deterministic`.
- `lean/Peluang/Instances/FinStoch/InformationFlow.lean`:
  `FinStoch.instCausalCategory`,
  `exists_deterministic_comp_not_deterministic` and
  `exists_almostSurelyEq_comp_ne`.
- `information_flow::copy_then`, `information_flow::copy_comp_natural` and
  `information_flow::copy_comp_natural_as`.
- `tests/formalization_lean/information_flow_tests.rs`: 17 tests, 9 of them
  with a `THEOREM_MAP` tag. `THEOREM_MAP.md` goes from 67 to 76 rows. One new
  row has the `mathlib:` prefix.

### Changed

- `docs/diagrams/lean-1-classes.svg`: the diagram shows `CausalCategory` and
  `RelativelyPositiveCategory`.

## [0.5.2] - 2026-11-24

### Added

- `lean/Peluang/BayesianInverse.lean`: `IsBayesianInverse p f g` for
  `p : A ⟶ X` in a copy-discard category (Fritz 2020 Remark 13.10, equation
  (13.2)). The file adds `unique_as`, `isBayesianInverse_id`, `comp`,
  `congr`, `tensor`, `isBayesianInverse_iff_isConditional` and
  `exists_isBayesianInverse`. In a Markov category, it adds `comp_eq` and
  `symm`. Its helpers are `copy_comp_whiskerLeft_eq`,
  `copy_comp_whiskerRight_eq` and `marginalFst_comp_copy_whiskerRight`.
- `lean/Peluang/AlmostSure/Deterministic.lean`:
  `IsAlmostSurelyDeterministic p f` (Def. 13.11). The file adds
  `isAlmostSurelyDeterministic_of_deterministic`, `congr` (Lemma 13.12),
  `comp_deterministic` and the helper `copy_comp_copy_tensorHom_whiskerRight`.
- `lean/Peluang/Instances/FinStoch/BayesianInverse.lean`: `FinStoch.bayesInv`,
  `isBayesianInverse_bayesInv`, `isBayesianInverse_not_unique` and the helper
  `isBayesianInverse_id_ofFun_const`.
- `lean/Peluang/Instances/FinStoch/AlmostSureDeterministic.lean`:
  `isAlmostSurelyDeterministic_iff`,
  `exists_isAlmostSurelyDeterministic_not_deterministic` and `halfDet`.
- `lean/Peluang/Instances/FinStoch/Basic.lean`:
  `eq_of_ofFun_const_mass_ne_zero`.
- `bayes::bayesian_inverse`, `bayes::is_bayesian_inverse` and
  `deterministic::is_as_deterministic`.
- `Error::NotAState`: `bayes::bayesian_inverse` returns it for a `p` whose
  domain is not the unit object.
- `tests/formalization_lean/bayes_tests.rs`: 15 witness tests. `THEOREM_MAP.md`
  goes from 52 to 67 rows.

### Changed

- The Rust channel moves from `1.99.1` to `1.100.0`: `rust-toolchain.toml`,
  `rust-version` in `Cargo.toml`, and both jobs of
  `.github/workflows/rust.yml`.

## [0.5.1] - 2026-11-23

### Changed

- The Lean pin moves to `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0`
  (rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
- `docs/diagrams/lean-1-classes.svg`: the description names
  `CopyDiscardCategory` as the hub. The file drops an unused style block and
  two unused markers.

## [0.5.0] - 2026-11-15

### Added

- `examples/weather_sprinkler.rs`: the running example composed and
  marginalized through the public API, and a README Examples section.
- `scripts/print_axioms.py` fails when the Lean id of a `THEOREM_MAP.md` row
  without the `mathlib:` prefix is not a constant of a `Peluang` /
  `Peluang.*` module.
- `scripts/check_theorem_map.py` fails when a `[[test]]` target with
  `required-features` holds a placed witness tag.
- `lean/PeluangTest/Markov/Derived.lean`: the generic `marginalFst` case at
  a nested tensor codomain `X ⊗ (Y₁ ⊗ Y₂)`.
- Pool tests: an `Exact` sum and compose inside `Executor::run`, and a sum
  at `PAR_THRESHOLD` on a 1-thread executor.
- Law tests: the associator law at cards `(2, 3, 4)`, and the `copy` and
  `del` laws at `FinObj::unit()`.
- `tests/too_large.rs`: the refused codomain reservation of
  `Tensor::tensor`.
- Witness test: same support with different weights at a reached input is
  not almost surely equal.
- Fixture tests: on an engine error, the assert helpers name the call and
  the expected value.
- `tests/formalization_lean/conditional_tests.rs`: `s_with_column` returns
  an error on an index outside the domain.
- Script tests: `#[path]` and `mod` inside an inline `mod` block resolve at
  the locations that rustc accepts; `print_axioms.py` reports a map with no
  `| Lean id` header.

### Changed

- Breaking: `Error` is `#[non_exhaustive]`. A downstream `match` on it
  needs a wildcard arm.
- `Kernel::approx_eq` returns `false` when the data lengths differ.
- The `Executor::run` docstring states that a future dropped before its
  first poll does not run `f`. A future dropped after its first poll
  discards the return value of `f`, and a panic of `f` then reaches only the
  panic hook.
- `Kernel` construction inside the crate checks the data length with
  `debug_assert_eq!`.
- `linter.peluangTest.verbose` turns on only when a top-level `set_option`
  sets it to `true`; `linter.all` does not set it. The `PeluangTest` audit names modules with
  `Lean.moduleNameOfFileName`.
- The CI Lean build step no longer removes `Audit.trace`.
- `docs/diagrams/lean-1-classes.svg`: `HasConditionals`, almost-sure
  equality and the independence definitions build on `CopyDiscardCategory`,
  which is now the hub. The badge counts match the arrows, and the legend
  has no "planned" entry.

## [0.4.2] - 2026-11-14

### Added

- `lean/Peluang/Independence.lean`: `DisplaysIndep` (Fritz 2020 Def. 12.12, in
  the form of Lemma 12.11 (a)), `DisplaysCondIndep` (Def. 12.16) and
  `DisplaysCondIndepState` (Def. 12.1), in a copy-discard category.
- `lean/Peluang/Independence.lean`: in a Markov category, `DisplaysIndep f`
  holds iff `f = Δ[A] ≫ (g ⊗ₘ h)` for some `g`, `h`
  (`MarkovCategory.displaysIndep_iff_exists`, Lemma 12.11), and Def. 12.16 at
  `W = 𝟙_ C` is Def. 12.12 (`MarkovCategory.displaysCondIndep_unit_iff`).
- `lean/Peluang/Independence.lean`: the Café post's D19 in a copy-discard
  category (`displaysIndep_iff_isConditional`). `DisplaysIndep f` holds iff
  `(ε[X] ▷ A) ≫ (λ_ A).hom ≫ marginalSnd f` is a conditional of `f` on `X`.
- `lean/Peluang/Independence.lean`: in a copy-discard category, Def. 12.16 at
  `A = 𝟙_ C` is Def. 12.1 (`displaysCondIndep_iff_state`).
- `lean/Peluang/Instances/FinStoch/Independence.lean`:
  `not_displaysIndep_coin_copy`: the copied fair coin does not display
  independence.
- `src/independence.rs`: `is_independent` and `cond_indep_form`.
- `tests/formalization_lean/independence_tests.rs` with 5 witness tests and
  `THEOREM_MAP.md` rows.

## [0.4.1] - 2026-11-14

### Added

- `lean/Peluang/Conditional.lean`: any two conditionals of `f : A ⟶ X ⊗ Y`
  are almost surely equal relative to `Δ[A] ≫ (marginalFst f ▷ A)`, in a
  copy-discard category (`isConditional_unique_as`). Its case `A = I`,
  `isConditional_unique_as_unit`, states Fritz 2020 Prop. 13.7: any two
  conditionals `X ⟶ Y` of `ψ : I ⟶ X ⊗ Y` are almost surely equal relative
  to the marginal of `ψ`.
- `lean/Peluang/Conditional.lean`: the three rewrite rules of conditionals.
  Nesting (`IsConditional.nest`, Lemma 11.11) and pre-composition by a
  deterministic morphism (`IsConditional.deterministic_comp`, the Café post's
  T16 and Def. 10.1) hold
  in a copy-discard category. Post-composition
  (`MarkovCategory.IsConditional.comp_whiskerLeft`, Lemma 11.12) holds in a
  Markov category.
- `lean/Peluang/Instances/FinStoch/Conditional.lean`:
  `not_isConditional_comp_of_coin`: pre-composition by the fair coin does not
  preserve a conditional.
- `tests/formalization_lean/conditional_rewrite_tests.rs` with 6 witness tests
  and `THEOREM_MAP.md` rows.

## [0.4.0] - 2026-11-13

### Added

- `lean/Peluang/AlmostSure.lean`: almost-sure equality in a copy-discard
  category (Fritz 2020 Def. 13.1), its equivalence relation, Lemma 13.4 and
  Lemma 13.5.
- `lean/Peluang/Conditional.lean`: `IsConditional` (Def. 11.5, input order
  `X ⊗ A`) and the class `HasConditionals`.
- `lean/Peluang/Instances/FinStoch/AlmostSure.lean`: almost-sure equality in
  FinStoch is equality of the rows that `p` reaches (Example 13.2).
- `lean/Peluang/Instances/FinStoch/Conditional.lean`: the computable
  conditional `FinStoch.cond`, uniform on rows of zero mass, with
  `isConditional_cond` and `instance : HasConditionals FinStoch`
  (Example 11.6), and `isConditional_not_unique`: one FinStoch morphism has
  two distinct conditionals (Prop. 11.15).
- `almost_sure::as_equal` and `conditional::conditional`.
- `tests/formalization_lean/conditional_tests.rs` with 9 witness tests and
  `THEOREM_MAP.md` rows.

### Changed

- `Error` has the new variants `NotParallel` and `NoUniformWeight`. A
  downstream exhaustive `match` on `Error` no longer compiles.

## [0.3.0] - 2026-11-01

### Added

- `lean/Peluang/Instances/FinStoch/`: the category of finite sets and
  stochastic matrices with entries in `ℚ≥0`, `instance : MarkovCategory
  FinStoch` (Fritz 2020 Example 2.5), the deterministic morphisms as functions
  (Example 10.3), and a Bernoulli state that is not deterministic.
- `tests/laws.rs`: law tests on `proptest` kernels and on each cardinality from
  0 to 4, in the `Exact` lane and under `f64-prob` in the `f64` lane.
- `tests/formalization_lean/finstoch_tests.rs` with 11 witness tests and
  `THEOREM_MAP.md` rows.

### Changed

- The witness tests in `tests/formalization_lean/` and the tests on `Exact`
  weights in `tests/canonical.rs` run in every feature lane, also under
  `f64-prob`. The tests on `Exact` weights in `tests/parallel.rs` run in each
  lane with `parallel`.
- If a `.rs` file under `tests/formalization_lean/` contains `f64-prob` or a
  word that starts with `cfg`, `scripts/check_theorem_map.py` fails.
- Tests pin the input order and the product of `tensor` on `f64` weights, the
  domain factor list of `Tensor::tensor`, and the reset of the test allocator
  limit after a panic.

## [0.2.3] - 2026-11-01

### Added

- `exec::Executor` implements `Debug`.
- `finset::FinObj`: a finite object as an ordered list of factors, each a
  cardinality with optional labels. `tensor` concatenates the lists, and
  `unit` is the empty list.
- `kernel::Kernel<P>`: a stochastic matrix stored by input. `Kernel::new`
  tests the data length, the sign of each entry and the sum of each column.
- `markov::Compose` and `markov::Tensor`, implemented by `Kernel<P>`, with
  `identity`, `copy`, `del`, `swap`, `associator`, `left_unitor`,
  `right_unitor`, `whisker_left`, `whisker_right`, `marginal_fst` and
  `marginal_snd`.
- `deterministic::is_deterministic`: Fritz 2020 Def. 10.1.
- `error::Error` variants `DataLength`, `NegativeWeight`, `NotNormalized`,
  `NotComposable`, `NotATensor`, `DuplicateLabel`, `TooLarge`, `NotAFunction`.
- `tests/formalization_lean/` with 21 witness tests and `THEOREM_MAP.md` rows.

### Removed

- The 12 `-- WITNESS: none (Phase 2R witness)` opt-outs in
  `lean/Peluang/Markov/Derived.lean`.

### Changed

- `prob::sum`, `prob::sum_with` and the README `parallel` entry state which
  rayon pool a parallel run uses.
- `prob::sum` and `prob::sum_with` state the effect of a parallel run on `f64`
  weights.

## [0.2.2] - 2026-10-25

### Added

- `lean/PeluangLint.lean` (`lean_lib PeluangLint`): command linters that
  run in every `PeluangTest` module that imports the module. A hidden
  constant with an axiom outside `{propext, Classical.choice, Quot.sound}`
  is an error. A hidden constant without an `_example` name component is
  an error. A command that adds a constant to the module is an error. The
  option `linter.peluangTest.verbose` logs each inspected hidden constant.
- `#peluang_test_audit`, run by `lean/PeluangTest/Audit.lean`. Each
  `.lean` file of `PeluangTest` is imported and imports `PeluangLint`
  directly. Each test module holds no constant and has entries only in
  four allowed environment extensions. The modules of the plant list are
  the only exception, and each file under `lean/PeluangTest/Plant/` is a
  listed plant. `Audit.lean` holds only its header, its module docstring
  and one audit command.
- In a `PeluangTest` module outside the plant list of `PeluangLint`,
  `#guard_msgs` and `#guard_panic` are build errors.
- Plants under `lean/PeluangTest/Plant/`: a `sorryAx` example in term form
  and in tactic form, an `#eval`, and a `theorem` in a `module` file and
  in a plain file. Each holds its linter error under `#guard_msgs`.

### Changed

- `scripts/print_axioms.py` reads the axiom allowlist from
  `Peluang.Linter.allowedAxioms` through its probe, which imports
  `PeluangLint`. It requires current builds of `Peluang` and
  `PeluangLint`.
- `scripts/probe_selftest.py` builds `PeluangLint` before it plants its
  module.
- Lean gate 2 removes `Audit.trace` before `lake build` and requires one
  `peluangTest audit:` line in the build log.

### Removed

- `scripts/check_peluangtest.py`, `scripts/test_check_peluangtest.py`,
  `scripts/lean/ExampleCheck.lean` and `scripts/lean/ImportCheck.lean`.

## [0.2.1] - 2026-10-24

### Added

- `scripts/check_peluangtest.py`, with `scripts/lean/ImportCheck.lean` and
  `scripts/lean/ExampleCheck.lean`, checks `lean/PeluangTest` in Lean. An
  import check finds constants and extension entries outside a baseline
  set. A per-file re-elaboration check finds disallowed axioms in
  examples and lakefile options that the file's imports do not register.
  It also counts examples and reports a planted `native_decide` example
  and a planted `theorem` in a `module` file and in a plain file. If the
  lakefile sets `moreLeanArgs`, `weakLeanArgs`, `moreServerOptions` or
  `moreServerArgs`, the check fails.
- `scripts/test_check_peluangtest.py`.
- `scripts/test_probe_selftest.py`: a unit test that pins the build
  target of `scripts/probe_selftest.py`.
- Lean `Peluang.Markov.Derived`: `@[simp]` lemmas
  `CopyDiscardCategory.marginalFst_whiskerRight`, `marginalSnd_whiskerLeft`
  and `MarkovCategory.marginalSnd_whiskerRight`, `marginalFst_whiskerLeft`
  (Fritz 2020 Notation 2.8).

### Changed

- `scripts/check_lean_source.py` no longer scans `lean/PeluangTest` for
  declarations.
- `scripts/check_theorem_map.py` accepts a `/// THEOREM_MAP:` tag only on
  the line directly above `#[test]` or `#[<path>::test]`. Between that
  line and the `fn`, only blank lines, comments other than a tag, and
  single-line attributes are allowed. `#[ignore]`, `#[should_panic]` and a
  `cfg` that enables `f64-prob` are not allowed. Every other tag is
  reported with its file and line.
- Lean `Peluang.Markov.Derived`: `marginalFst_comp`, `marginalSnd_comp`,
  `marginalFst_tensorHom` and `marginalSnd_tensorHom` are `@[simp]`. The
  `_copy_comp_tensorHom` lemmas are no longer `@[simp]`.

## [0.2.0] - 2026-10-20

### Added

- Lean `Peluang.Markov.Derived`: `CopyDiscardCategory.comonObj_tensor`,
  `MarkovCategory.discard_natural_tensor`,
  `MarkovCategory.comp_tensorHom_leftUnitor_hom_eq_discard`;
  `CopyDiscardCategory.marginalFst`/`marginalSnd` with `_comp` and
  `@[simp]` `_copy` lemmas; `MarkovCategory.marginalFst`/`Snd` `_tensorHom`
  and `@[simp]` `_copy_comp_tensorHom` lemmas (Fritz 2020 Notation 2.8).
- Lean `Peluang.Markov.Cartesian`: `MarkovCategory.ofCartesianMonoidalCategory`
  (Remark 2.4).
- Lean `Peluang.Deterministic.Lemmas`: `Deterministic` instances for `Δ`,
  `ε`, `⊗ₘ`, `▷`, `◁`, `α`, `λ`, `ρ`, `β` in any `CopyDiscardCategory`
  (Def. 10.1, Remark 10.2, Lemma 10.12); an `IsComonHom` instance at the
  tensor-product comonoid structure for `α`;
  `Comon.instIsComonHomTensorHom`, `Comon.instIsComonHomWhiskerRight`/`Left`
  for `⊗ₘ`, `▷`, `◁` at any comonoid structures in a braided monoidal
  category; `Deterministic.instIsComonHomOfTensorObjSource`/`…Target`
  (low priority).
- Lean `Peluang.Deterministic.Wide`: `MorphismProperty.deterministic`, its
  braiding and comonoid stability, and
  `WideSubcategory.instMarkovCategory` (Remark 10.13).
- Lean test library `PeluangTest` (a default target of `lean/lakefile.lean`),
  including `PeluangTest/Lint.lean` (`#lint in Peluang`).

### Changed

- `lake build` runs Mathlib's style linters
  (`weak.linter.mathlibStandardSet`, header linter off), whose findings
  are warnings, and `#lint in Peluang`, whose findings are build errors.
- `scripts/print_axioms.py` checks freshness with
  `lake build --no-build Peluang`; `scripts/probe_selftest.py` builds only
  the `Peluang` target, with its fixture and after restoring.
- `scripts/check_lean_source.py` also rejects `native_decide` and any
  standalone `native` word (`decide +native`, `native := true`) anywhere
  under `lean/`, and every declaration other than `example` under
  `lean/PeluangTest`.

## [0.1.1] - 2026-10-20

### Added

- Features `parallel` (`rayon-cond`) and `async` (`tokio-rayon`), both off
  by default.
- `prob::sum` and `prob::PAR_THRESHOLD`; `prob::sum_with` under `parallel`.
- `exec::Executor` (`new`, `with_num_threads`, `run`) under `async`;
  `Error::ThreadPool`.
- CI: clippy and nextest over the feature matrix; `wasm-check` job
  (`wasm32-wasip1`, `wasm32-wasip1-threads`, `wasm32-unknown-unknown`,
  `cargo check --lib`); `cargo tree --duplicates` guard.

### Changed

- `Prob` requires `Send + Sync`.
- Rust 1.99.1.

## [0.1.0] - 2026-10-17

### Added

- Crate scaffold: `error.rs` (`thiserror` enum, `Result<T>`), `prob.rs`
  (`Prob` trait, exact `Ratio<BigInt>` carrier, `f64` behind `f64-prob`,
  `verify_prob_axioms`), `tests/canonical.rs`.
- `THEOREM_MAP.md` schema and `scripts/check_theorem_map.py`.
- CI: `rust.yml`, `theorem-map.yml`.
- Lake project `lean/` pinned to `leanprover/lean4:v4.35.0` + Mathlib
  `v4.35.0`; root `Peluang.lean` imports
  `Mathlib.CategoryTheory.MarkovCategory.Basic` and
  `Mathlib.Probability.Kernel.Category.Stoch`.
- `scripts/print_axioms.py` (axioms of every constant in `Peluang.*`
  modules, allowlist `propext`, `Classical.choice`, `Quot.sound`; orphan
  files; scanned theorem names against the environment's source theorems;
  refuses a stale build)
  with `scripts/test_print_axioms.py` and the end-to-end
  `scripts/probe_selftest.py`.
- `scripts/check_lean_source.py` (`sorry`/`admit`/`axiom` scan outside
  comments and literals) with `scripts/test_check_lean_source.py`.
- CI: `lean.yml` (pinned elan, fail-closed cache fetch checked with
  `lake build --no-build Mathlib`, cached `~/.elan` and
  `lean/.lake/packages`, warning-free build, axioms probe and its
  self-test); `theorem-map.yml` runs the source scan, the THEOREM_MAP check
  and all script tests.
- `CLAUDE.md` (build and gate commands, gotchas), `README.md`, `LICENSE`
  (MIT), `THIRD-PARTY.md`, `rust-toolchain.toml`.

[Unreleased]: https://github.com/sustia-llc/peluang/compare/v0.5.23...HEAD
[0.5.23]: https://github.com/sustia-llc/peluang/compare/v0.5.22...v0.5.23
[0.5.22]: https://github.com/sustia-llc/peluang/compare/v0.5.21...v0.5.22
[0.5.21]: https://github.com/sustia-llc/peluang/compare/v0.5.20...v0.5.21
[0.5.20]: https://github.com/sustia-llc/peluang/compare/v0.5.19...v0.5.20
[0.5.19]: https://github.com/sustia-llc/peluang/compare/v0.5.18...v0.5.19
[0.5.18]: https://github.com/sustia-llc/peluang/compare/v0.5.17...v0.5.18
[0.5.17]: https://github.com/sustia-llc/peluang/compare/v0.5.16...v0.5.17
[0.5.16]: https://github.com/sustia-llc/peluang/compare/v0.5.15...v0.5.16
[0.5.15]: https://github.com/sustia-llc/peluang/compare/v0.5.14...v0.5.15
[0.5.14]: https://github.com/sustia-llc/peluang/compare/v0.5.13...v0.5.14
[0.5.13]: https://github.com/sustia-llc/peluang/compare/v0.5.12...v0.5.13
[0.5.12]: https://github.com/sustia-llc/peluang/compare/v0.5.11...v0.5.12
[0.5.11]: https://github.com/sustia-llc/peluang/compare/v0.5.10...v0.5.11
[0.5.10]: https://github.com/sustia-llc/peluang/compare/v0.5.9...v0.5.10
[0.5.9]: https://github.com/sustia-llc/peluang/compare/v0.5.8...v0.5.9
[0.5.8]: https://github.com/sustia-llc/peluang/compare/v0.5.7...v0.5.8
[0.5.7]: https://github.com/sustia-llc/peluang/compare/v0.5.6...v0.5.7
[0.5.6]: https://github.com/sustia-llc/peluang/compare/v0.5.5...v0.5.6
[0.5.5]: https://github.com/sustia-llc/peluang/compare/v0.5.4...v0.5.5
[0.5.4]: https://github.com/sustia-llc/peluang/compare/v0.5.3...v0.5.4
[0.5.3]: https://github.com/sustia-llc/peluang/compare/v0.5.2...v0.5.3
[0.5.2]: https://github.com/sustia-llc/peluang/compare/v0.5.1...v0.5.2
[0.5.1]: https://github.com/sustia-llc/peluang/compare/v0.5.0...v0.5.1
[0.5.0]: https://github.com/sustia-llc/peluang/compare/v0.4.2...v0.5.0
[0.4.2]: https://github.com/sustia-llc/peluang/compare/v0.4.1...v0.4.2
[0.4.1]: https://github.com/sustia-llc/peluang/compare/v0.4.0...v0.4.1
[0.4.0]: https://github.com/sustia-llc/peluang/compare/v0.3.0...v0.4.0
[0.3.0]: https://github.com/sustia-llc/peluang/compare/v0.2.3...v0.3.0
[0.2.3]: https://github.com/sustia-llc/peluang/compare/v0.2.2...v0.2.3
[0.2.2]: https://github.com/sustia-llc/peluang/compare/v0.2.1...v0.2.2
[0.2.1]: https://github.com/sustia-llc/peluang/compare/v0.2.0...v0.2.1
[0.2.0]: https://github.com/sustia-llc/peluang/compare/v0.1.1...v0.2.0
[0.1.1]: https://github.com/sustia-llc/peluang/compare/v0.1.0...v0.1.1
[0.1.0]: https://github.com/sustia-llc/peluang/releases/tag/v0.1.0
