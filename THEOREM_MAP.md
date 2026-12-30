# THEOREM_MAP

One row per Lean theorem under `lean/Peluang/`: the fully qualified Lean id,
the Rust witness test, and the anchor. Lean proves the universal statement.
The Rust test pins the engine at worked examples. `tests/laws.rs` pins identity,
associativity, interchange, naturality of `swap`, of the associator, of both
unitors and of `del` at property-generated inputs. It also tests the `copy` laws,
counit, `copy_tensor` and `discard_tensor` at each cardinality from 0 to 4.
It tests these five laws once at `FinObj::unit()`, the two tensor laws at the
pair of it with itself. It tests naturality of the associator at one fixed
triple of endomorphisms on the cardinalities (2, 3, 4).
`lean/Peluang/Instances/FinStoch/` proves the FinStoch instance of the abstract
statements in the `CategoryTheory.*` rows.
`scripts/check_theorem_map.py` enforces: every `theorem` or `lemma`
under `lean/Peluang/` has a row whose test exists (exactly one `#[test]` under
`tests/formalization_lean/` carrying `/// THEOREM_MAP: <id>`), or an opt-out
comment `-- WITNESS: none (<reason>)` separated from the declaration only by
blank lines, comments, docstrings and attributes. It also fails on a
malformed table line, and when a test target that holds a witness file has
`required-features`, `test = false` or `harness = false`. The module
docstring of the script states the full rule.

Comparison rule: a theorem stated up to almost-sure equality is witnessed with
`as_equal`; an equality theorem with `==` on the exact carrier. Witness tests
use `Exact` weights and run in every feature lane.
If a `.rs` file under `tests/formalization_lean/` contains `f64-prob` or a word
that starts with `cfg`, `scripts/check_theorem_map.py` fails. It reads the text
`f64-prob` from `lean-bridge.toml`. Rows for Mathlib-owned theorems are
prefixed `mathlib:` and are optional.

Anchor format: `Fritz 2020 Def./Prop./Thm./Lemma/Remark/Notation/Example N.M`
(arXiv:1908.07021), which can carry a part letter, a footnote number or "the
sentence after it", with its PDF page (`Lemma 12.5 (a) (p. 59)`,
`Remark 13.10 (pp. 77–78)`), or `Fritz 2020 §N (p. N)` for a statement of a
section with no number, `Cho–Jacobs Example N.M (p. N)`
(arXiv:1709.00322),
`arXiv:2211.02507 Remark N.M (p. N)`,
`arXiv:2401.14669v3 Def./Prop. N.M`, which can carry a part number in
parentheses, or `eq. (N.M)`,
`arXiv:2207.05740v3 Def./Lemma/Prop./Remark/Example/Corollary N`, which can
carry "proof", a case or an equation number of the proof, a footnote
number or "the text after it",
`arXiv:1002.4546 v1, Def. N.M`, which can carry a part number in
parentheses,
`arXiv:1807.03705 v1, eq. (N)` or `§N.M`, or the name of an item with no
number,
`Milnor 1954, §N` (Milnor, "Games against Nature") or
`Radner–Marschak 1954, eq. (N)` (Radner and Marschak, "Note on Some Proposed
Decision Criteria"), two chapters of one volume, with the page of a file of
the two chapters, which is the printed page minus 48,
and/or the
Café post's `D`/`T` id, or `no paper anchor` for a row that cites no paper.
A page in parentheses after a number, as in `Prop. 4.2, eq. (4.3) (p. 26)`,
is the PDF page of the statement.
A row can name an
instance. `scripts/print_axioms.py` fails when the Lean id of a row that is
not prefixed `mathlib:` is not a constant of a `Peluang` / `Peluang.*` module.
It also fails when the Lean id of a row prefixed `mathlib:` is not a constant
of the environment of its probe, which imports `Peluang` and `PeluangLint`.

| Lean id | Rust test | anchor |
|---|---|---|
| CategoryTheory.CopyDiscardCategory.marginalFst_comp | tests/formalization_lean/marginal_tests.rs::witness_marginal_fst_comp | Fritz 2020 Notation 2.8 (pp. 15–16) |
| CategoryTheory.CopyDiscardCategory.marginalSnd_comp | tests/formalization_lean/marginal_tests.rs::witness_marginal_snd_comp | Fritz 2020 Notation 2.8 (pp. 15–16) |
| CategoryTheory.CopyDiscardCategory.marginalFst_copy | tests/formalization_lean/marginal_tests.rs::witness_marginal_fst_copy | Fritz 2020 Notation 2.8 (pp. 15–16), Def. 2.1 (p. 10) |
| CategoryTheory.CopyDiscardCategory.marginalSnd_copy | tests/formalization_lean/marginal_tests.rs::witness_marginal_snd_copy | Fritz 2020 Notation 2.8 (pp. 15–16), Def. 2.1 (p. 10) |
| CategoryTheory.CopyDiscardCategory.marginalFst_whiskerRight | tests/formalization_lean/marginal_tests.rs::witness_marginal_fst_whisker_right | Fritz 2020 Notation 2.8 (pp. 15–16) |
| CategoryTheory.CopyDiscardCategory.marginalSnd_whiskerLeft | tests/formalization_lean/marginal_tests.rs::witness_marginal_snd_whisker_left | Fritz 2020 Notation 2.8 (pp. 15–16) |
| CategoryTheory.MarkovCategory.marginalFst_copy_comp_tensorHom | tests/formalization_lean/marginal_tests.rs::witness_marginal_fst_copy_comp_tensor_hom | Fritz 2020 Notation 2.8 (pp. 15–16) |
| CategoryTheory.MarkovCategory.marginalSnd_copy_comp_tensorHom | tests/formalization_lean/marginal_tests.rs::witness_marginal_snd_copy_comp_tensor_hom | Fritz 2020 Notation 2.8 (pp. 15–16) |
| CategoryTheory.MarkovCategory.marginalFst_tensorHom | tests/formalization_lean/marginal_tests.rs::witness_marginal_fst_tensor_hom | Fritz 2020 Notation 2.8 (pp. 15–16) |
| CategoryTheory.MarkovCategory.marginalSnd_tensorHom | tests/formalization_lean/marginal_tests.rs::witness_marginal_snd_tensor_hom | Fritz 2020 Notation 2.8 (pp. 15–16) |
| CategoryTheory.MarkovCategory.marginalSnd_whiskerRight | tests/formalization_lean/marginal_tests.rs::witness_marginal_snd_whisker_right | Fritz 2020 Notation 2.8 (pp. 15–16) |
| CategoryTheory.MarkovCategory.marginalFst_whiskerLeft | tests/formalization_lean/marginal_tests.rs::witness_marginal_fst_whisker_left | Fritz 2020 Notation 2.8 (pp. 15–16) |
| CategoryTheory.Deterministic.instCopy | tests/formalization_lean/deterministic_tests.rs::witness_inst_copy | Fritz 2020 Remark 10.2 (p. 31) |
| CategoryTheory.Deterministic.instDiscard | tests/formalization_lean/deterministic_tests.rs::witness_inst_discard | Fritz 2020 Remark 10.2 (p. 31) |
| CategoryTheory.Deterministic.instTensorHom | tests/formalization_lean/deterministic_tests.rs::witness_inst_tensor_hom | Fritz 2020 Lemma 10.12 (p. 33) |
| CategoryTheory.Deterministic.instWhiskerRight | tests/formalization_lean/deterministic_tests.rs::witness_inst_whisker_right | Fritz 2020 Lemma 10.12 (p. 33) |
| CategoryTheory.Deterministic.instWhiskerLeft | tests/formalization_lean/deterministic_tests.rs::witness_inst_whisker_left | Fritz 2020 Lemma 10.12 (p. 33) |
| CategoryTheory.Deterministic.instAssociator | tests/formalization_lean/deterministic_tests.rs::witness_inst_associator | Fritz 2020 Lemma 10.12 (p. 33) |
| CategoryTheory.Deterministic.instLeftUnitor | tests/formalization_lean/deterministic_tests.rs::witness_inst_left_unitor | Fritz 2020 Lemma 10.12 (p. 33) |
| CategoryTheory.Deterministic.instRightUnitor | tests/formalization_lean/deterministic_tests.rs::witness_inst_right_unitor | Fritz 2020 Lemma 10.12 (p. 33) |
| CategoryTheory.Deterministic.instBraiding | tests/formalization_lean/deterministic_tests.rs::witness_inst_braiding | Fritz 2020 Lemma 10.12 (p. 33) |
| FinStoch.comp_mass | tests/formalization_lean/finstoch_tests.rs::witness_comp_mass | Fritz 2020 Example 2.5 (pp. 13–14) |
| FinStoch.tensorHom_mass | tests/formalization_lean/finstoch_tests.rs::witness_tensor_hom_mass | Fritz 2020 Example 2.5 (pp. 13–14) |
| FinStoch.ofFun_id | tests/formalization_lean/finstoch_tests.rs::witness_of_fun_id | Fritz 2020 Example 2.5 (pp. 13–14), Example 10.3 (p. 31) |
| FinStoch.ofFun_comp | tests/formalization_lean/finstoch_tests.rs::witness_of_fun_comp | Fritz 2020 Example 2.5 (pp. 13–14), Example 10.3 (p. 31) |
| FinStoch.copy_eq_ofFun | tests/formalization_lean/finstoch_tests.rs::witness_copy_eq_of_fun | Fritz 2020 Example 2.5 (pp. 13–14) |
| FinStoch.discard_eq_ofFun | tests/formalization_lean/finstoch_tests.rs::witness_discard_eq_of_fun | Fritz 2020 Example 2.5 (pp. 13–14) |
| FinStoch.braiding_eq_ofFun | tests/formalization_lean/finstoch_tests.rs::witness_braiding_eq_of_fun | Fritz 2020 Example 2.5 (pp. 13–14) |
| FinStoch.deterministic_iff_mass | tests/formalization_lean/finstoch_tests.rs::witness_deterministic_iff_mass | Fritz 2020 Example 10.3 (p. 31), T12 |
| FinStoch.deterministic_iff_exists_ofFun | tests/formalization_lean/finstoch_tests.rs::witness_deterministic_iff_exists_of_fun | Fritz 2020 Example 10.3 (p. 31), T12 |
| FinStoch.not_deterministic_bernoulli | tests/formalization_lean/finstoch_tests.rs::witness_not_deterministic_bernoulli | Fritz 2020 Def. 10.1 (p. 30) |
| FinStoch.instMarkovCategory | tests/formalization_lean/finstoch_tests.rs::witness_markov_category | Fritz 2020 Example 2.5 (pp. 13–14), T1 |
| CategoryTheory.CopyDiscardCategory.almostSurelyEq_equivalence | tests/formalization_lean/conditional_tests.rs::witness_almost_surely_eq_equivalence | Fritz 2020 Def. 13.1 (p. 73) |
| CategoryTheory.CopyDiscardCategory.AlmostSurelyEq.comp | tests/formalization_lean/conditional_tests.rs::witness_almost_surely_eq_comp | Fritz 2020 Lemma 13.4 (p. 74) |
| CategoryTheory.CopyDiscardCategory.AlmostSurelyEq.copy_tensorHom | tests/formalization_lean/conditional_tests.rs::witness_almost_surely_eq_copy_tensor_hom | Fritz 2020 Lemma 13.5 (p. 75) |
| FinStoch.almostSurelyEq_iff | tests/formalization_lean/conditional_tests.rs::witness_almost_surely_eq_iff | Fritz 2020 Example 13.2 (p. 73) |
| FinStoch.copy_comp_whiskerRight_mass | tests/formalization_lean/conditional_tests.rs::witness_copy_comp_whisker_right_mass | Fritz 2020 Def. 13.1 (p. 73) |
| FinStoch.marginalFst_mass | tests/formalization_lean/conditional_tests.rs::witness_marginal_fst_mass | Fritz 2020 Notation 2.8 (pp. 15–16) |
| FinStoch.isConditional_cond | tests/formalization_lean/conditional_tests.rs::witness_is_conditional_cond | Fritz 2020 Def. 11.5 (p. 42), Example 11.6 (p. 42) |
| FinStoch.instHasConditionals | tests/formalization_lean/conditional_tests.rs::witness_has_conditionals | Fritz 2020 Example 11.6 (p. 42) |
| FinStoch.isConditional_not_unique | tests/formalization_lean/conditional_tests.rs::witness_is_conditional_not_unique | Fritz 2020 Prop. 11.15 (p. 47) |
| CategoryTheory.CopyDiscardCategory.isConditional_unique_as | tests/formalization_lean/conditional_rewrite_tests.rs::witness_is_conditional_unique_as | T13 |
| CategoryTheory.CopyDiscardCategory.isConditional_unique_as_unit | tests/formalization_lean/conditional_rewrite_tests.rs::witness_is_conditional_unique_as_unit | Fritz 2020 Prop. 13.7 (p. 75), T13 |
| CategoryTheory.CopyDiscardCategory.IsConditional.nest | tests/formalization_lean/conditional_rewrite_tests.rs::witness_is_conditional_nest | Fritz 2020 Lemma 11.11 (pp. 44–45), T16 |
| CategoryTheory.MarkovCategory.IsConditional.comp_whiskerLeft | tests/formalization_lean/conditional_rewrite_tests.rs::witness_is_conditional_comp_whisker_left | Fritz 2020 Lemma 11.12 (p. 46), T16 |
| CategoryTheory.CopyDiscardCategory.IsConditional.deterministic_comp | tests/formalization_lean/conditional_rewrite_tests.rs::witness_is_conditional_deterministic_comp | T16; Fritz 2020 Def. 10.1 (p. 30), Def. 11.5 (p. 42) |
| FinStoch.not_isConditional_comp_of_coin | tests/formalization_lean/conditional_rewrite_tests.rs::witness_not_is_conditional_comp_of_coin | T16; Fritz 2020 Def. 10.1 (p. 30) |
| CategoryTheory.MarkovCategory.displaysIndep_iff_exists | tests/formalization_lean/independence_tests.rs::witness_displays_indep_iff_exists | Fritz 2020 Lemma 12.11 (p. 64) |
| CategoryTheory.CopyDiscardCategory.displaysIndep_iff_isConditional | tests/formalization_lean/independence_tests.rs::witness_displays_indep_iff_is_conditional | D19, T17; Fritz 2020 Def. 11.5 (p. 42) |
| CategoryTheory.MarkovCategory.displaysCondIndep_unit_iff | tests/formalization_lean/independence_tests.rs::witness_displays_cond_indep_unit_iff | Fritz 2020 Def. 12.16 (p. 66), Def. 12.12 (p. 64) |
| CategoryTheory.CopyDiscardCategory.displaysCondIndep_iff_state | tests/formalization_lean/independence_tests.rs::witness_displays_cond_indep_iff_state | Fritz 2020 Def. 12.16 (p. 66), Def. 12.1 (p. 58) |
| FinStoch.not_displaysIndep_coin_copy | tests/formalization_lean/independence_tests.rs::witness_not_displays_indep_coin_copy | Fritz 2020 Def. 12.12 (p. 64), Lemma 12.11 (p. 64) |
| CategoryTheory.CopyDiscardCategory.select_comp_select | tests/formalization_lean/independence_tests.rs::witness_select_comp_select | no paper anchor |
| CategoryTheory.CopyDiscardCategory.displaysCondIndepAsym_iff_exists | tests/formalization_lean/independence_tests.rs::witness_displays_cond_indep_asym_iff_exists | arXiv:2207.05740v3 Def. 20, Remark 21 (p. 24) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndepAsym.displaysCondIndep | tests/formalization_lean/independence_tests.rs::witness_displays_cond_indep_asym_displays_cond_indep | no paper anchor |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndepState.displaysCondIndepAsym | tests/formalization_lean/independence_tests.rs::witness_displays_cond_indep_state_displays_cond_indep_asym | arXiv:2207.05740v3 Remark 21 (p. 24) |
| CategoryTheory.CopyDiscardCategory.displaysCondIndepAsym_iff_state | tests/formalization_lean/independence_tests.rs::witness_displays_cond_indep_asym_iff_state | arXiv:2207.05740v3 Def. 20, Remark 21 (p. 24) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndepAsym.comp_tensorHom | tests/formalization_lean/independence_tests.rs::witness_displays_cond_indep_asym_comp_tensor_hom | no paper anchor |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndepAsym.marginal | tests/formalization_lean/independence_tests.rs::witness_displays_cond_indep_asym_marginal | arXiv:2207.05740v3 Corollary 32, proof (p. 35) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndepAt.reidx | tests/formalization_lean/independence_tests.rs::witness_displays_cond_indep_at_reidx | arXiv:2207.05740v3 Corollary 32 (p. 34), proof (p. 35) |
| CategoryTheory.CopyDiscardCategory.displaysCondIndepAsym_boxStep | tests/formalization_lean/interp_tests.rs::witness_displays_cond_indep_asym_box_step | no paper anchor |
| FinStoch.exists_displaysCondIndep_not_displaysCondIndepAsym | tests/formalization_lean/independence_tests.rs::witness_exists_displays_cond_indep_not_displays_cond_indep_asym | no paper anchor |
| FinStoch.exists_displaysCondIndepAsym_not_symm | tests/formalization_lean/independence_tests.rs::witness_exists_displays_cond_indep_asym_not_symm | arXiv:2207.05740v3 Remark 21 (p. 24) |
| CategoryTheory.CopyDiscardCategory.IsBayesianInverse.unique_as | tests/formalization_lean/bayes_tests.rs::witness_is_bayesian_inverse_unique_as | Fritz 2020 Remark 13.10 (pp. 77–78) |
| CategoryTheory.CopyDiscardCategory.isBayesianInverse_id | tests/formalization_lean/bayes_tests.rs::witness_is_bayesian_inverse_id | Fritz 2020 Remark 13.10 (pp. 77–78) |
| CategoryTheory.CopyDiscardCategory.IsBayesianInverse.comp | tests/formalization_lean/bayes_tests.rs::witness_is_bayesian_inverse_comp | Fritz 2020 Remark 13.10 (pp. 77–78) |
| CategoryTheory.CopyDiscardCategory.IsBayesianInverse.congr | tests/formalization_lean/bayes_tests.rs::witness_is_bayesian_inverse_congr | Fritz 2020 Remark 13.10 (pp. 77–78) |
| CategoryTheory.CopyDiscardCategory.isBayesianInverse_iff_isConditional | tests/formalization_lean/bayes_tests.rs::witness_is_bayesian_inverse_iff_is_conditional | Fritz 2020 Remark 13.10 (pp. 77–78), Def. 11.5 (p. 42) |
| CategoryTheory.CopyDiscardCategory.IsBayesianInverse.tensor | tests/formalization_lean/bayes_tests.rs::witness_is_bayesian_inverse_tensor | Fritz 2020 Remark 13.10 (pp. 77–78) |
| CategoryTheory.CopyDiscardCategory.IsBayesianInverse.comp_eq | tests/formalization_lean/bayes_tests.rs::witness_is_bayesian_inverse_comp_eq | Fritz 2020 Remark 13.10 (pp. 77–78) |
| CategoryTheory.CopyDiscardCategory.IsBayesianInverse.symm | tests/formalization_lean/bayes_tests.rs::witness_is_bayesian_inverse_symm | Fritz 2020 Remark 13.10 (pp. 77–78) |
| FinStoch.isBayesianInverse_bayesInv | tests/formalization_lean/bayes_tests.rs::witness_is_bayesian_inverse_bayes_inv | Fritz 2020 Remark 13.10 (pp. 77–78); Cho–Jacobs Example 3.8 (p. 10) |
| FinStoch.isBayesianInverse_not_unique | tests/formalization_lean/bayes_tests.rs::witness_is_bayesian_inverse_not_unique | Fritz 2020 Remark 13.10 (pp. 77–78) |
| CategoryTheory.CopyDiscardCategory.isAlmostSurelyDeterministic_of_deterministic | tests/formalization_lean/bayes_tests.rs::witness_is_almost_surely_deterministic_of_deterministic | Fritz 2020 Def. 13.11 (p. 78), Def. 10.1 (p. 30) |
| CategoryTheory.CopyDiscardCategory.IsAlmostSurelyDeterministic.congr | tests/formalization_lean/bayes_tests.rs::witness_is_almost_surely_deterministic_congr | Fritz 2020 Lemma 13.12 (p. 78) |
| CategoryTheory.CopyDiscardCategory.IsAlmostSurelyDeterministic.comp_deterministic | tests/formalization_lean/bayes_tests.rs::witness_is_almost_surely_deterministic_comp_deterministic | Fritz 2020 Def. 13.11 (p. 78), Def. 10.1 (p. 30) |
| FinStoch.isAlmostSurelyDeterministic_iff | tests/formalization_lean/bayes_tests.rs::witness_is_almost_surely_deterministic_iff | Fritz 2020 Def. 13.11 (p. 78) |
| FinStoch.exists_isAlmostSurelyDeterministic_not_deterministic | tests/formalization_lean/bayes_tests.rs::witness_exists_is_almost_surely_deterministic_not_deterministic | Fritz 2020 Def. 13.11 (p. 78), Def. 10.1 (p. 30) |
| CategoryTheory.CausalCategory.causal_eq | tests/formalization_lean/information_flow_tests.rs::witness_causal_eq | Fritz 2020 Def. 11.31 (pp. 53–54) |
| CategoryTheory.CopyDiscardCategory.almostSurelyEq_copy_whiskerRight_of_hasConditionals | tests/formalization_lean/information_flow_tests.rs::witness_almost_surely_eq_copy_whisker_right_of_has_conditionals | Fritz 2020 Prop. 11.34 (p. 55) |
| CategoryTheory.CopyDiscardCategory.AlmostSurelyEq.of_comp | tests/formalization_lean/information_flow_tests.rs::witness_almost_surely_eq_of_comp | Fritz 2020 Def. 11.31 (pp. 53–54), Remark 13.6 (p. 75) |
| CategoryTheory.CopyDiscardCategory.IsAlmostSurelyDeterministic.comp | tests/formalization_lean/information_flow_tests.rs::witness_is_almost_surely_deterministic_comp | Fritz 2020 Remark 13.14 (pp. 79–80) |
| CategoryTheory.CopyDiscardCategory.copy_comp_natural_of_relativelyPositive | tests/formalization_lean/information_flow_tests.rs::witness_copy_comp_natural_of_relatively_positive | Fritz 2020 Def. 11.22 (p. 50); arXiv:2211.02507 Remark 2.27 (p. 26) |
| CategoryTheory.CopyDiscardCategory.IsAlmostSurelyDeterministic.of_comp | tests/formalization_lean/information_flow_tests.rs::witness_is_almost_surely_deterministic_of_comp | Fritz 2020 Remark 13.17 (b) (p. 81) |
| FinStoch.exists_deterministic_comp_not_deterministic | tests/formalization_lean/information_flow_tests.rs::witness_exists_deterministic_comp_not_deterministic | Fritz 2020 Def. 11.22 (p. 50) |
| FinStoch.exists_almostSurelyEq_comp_ne | tests/formalization_lean/information_flow_tests.rs::witness_exists_almost_surely_eq_comp_ne | Fritz 2020 Def. 11.31 (pp. 53–54) |
| mathlib:CategoryTheory.PositiveCategory.instDeterministicOfIsIso | tests/formalization_lean/information_flow_tests.rs::mutually_inverse_kernels_are_deterministic | Fritz 2020 Remark 11.28 (p. 52) |
| CategoryTheory.CopyDiscardCategory.AlmostSurelyEq.tensorHom | tests/formalization_lean/prob_space_tests.rs::witness_almost_surely_eq_tensor_hom | Fritz 2020 Lemma 13.5, the sentence after it (p. 75) |
| CategoryTheory.ProbStoch.functor_map_eq_iff | tests/formalization_lean/prob_space_tests.rs::witness_prob_stoch_functor_map_eq_iff | Fritz 2020 Def. 13.8 (p. 76) |
| CategoryTheory.ProbStoch.functor_map_tensorHom | tests/formalization_lean/prob_space_tests.rs::witness_prob_stoch_functor_map_tensor_hom | Fritz 2020 Prop. 13.9 (a) (p. 76) |
| FinStoch.exists_ne_probStoch_map_eq | tests/formalization_lean/prob_space_tests.rs::witness_exists_ne_prob_stoch_map_eq | Fritz 2020 Def. 13.8 (p. 76) |
| FinStoch.exists_probStoch_map_ne | tests/formalization_lean/prob_space_tests.rs::witness_exists_prob_stoch_map_ne | Fritz 2020 Def. 13.8 (p. 76) |
| CategoryTheory.CopyDiscardCategory.IsBayesianInverse.almostSurelyEq_of_almostSurelyEq | tests/formalization_lean/prob_space_tests.rs::witness_is_bayesian_inverse_almost_surely_eq_of_almost_surely_eq | Fritz 2020 Remark 13.10 (pp. 77–78) |
| CategoryTheory.ProbStoch.dagger_map | tests/formalization_lean/prob_space_tests.rs::witness_prob_stoch_dagger_map | Fritz 2020 Remark 13.10 (pp. 77–78) |
| CategoryTheory.ProbStoch.dagger_id | tests/formalization_lean/prob_space_tests.rs::witness_prob_stoch_dagger_id | Fritz 2020 Remark 13.10, footnote 28 (p. 77) |
| CategoryTheory.ProbStoch.dagger_comp | tests/formalization_lean/prob_space_tests.rs::witness_prob_stoch_dagger_comp | Fritz 2020 Remark 13.10, footnote 28 (p. 77) |
| CategoryTheory.ProbStoch.dagger_dagger | tests/formalization_lean/prob_space_tests.rs::witness_prob_stoch_dagger_dagger | Fritz 2020 Remark 13.10, footnote 28 (p. 77) |
| CategoryTheory.ProbStoch.homEquivCoupling_map | tests/formalization_lean/prob_space_tests.rs::witness_prob_stoch_hom_equiv_coupling_map | Fritz 2020 Prop. 13.9 (b) (p. 76) |
| CategoryTheory.MonoidalCategory.tensorRev₃_eq_tensorLeftComm | tests/formalization_lean/reorder_tests.rs::witness_tensor_rev3_eq_tensor_left_comm | no paper anchor |
| CategoryTheory.MonoidalCategory.tensorRev₃_hom_naturality | tests/formalization_lean/reorder_tests.rs::witness_tensor_rev3_hom_naturality | no paper anchor |
| CategoryTheory.MonoidalCategory.tensorTripleInterchange_hom_natural | tests/formalization_lean/composition_tests.rs::witness_tensor_triple_interchange_hom_natural | no paper anchor |
| CategoryTheory.CopyDiscardCategory.isConditionalSnd_iff | tests/formalization_lean/reorder_tests.rs::witness_is_conditional_snd_iff | Fritz 2020 Def. 11.5 (p. 42) |
| CategoryTheory.CopyDiscardCategory.exists_isConditionalSnd | tests/formalization_lean/reorder_tests.rs::witness_exists_is_conditional_snd | Fritz 2020 Def. 11.5 (p. 42) |
| CategoryTheory.CopyDiscardCategory.marginalFst_comp_braiding_hom | tests/formalization_lean/reorder_tests.rs::witness_marginal_fst_comp_braiding_hom | Fritz 2020 Notation 2.8 (pp. 15–16) |
| CategoryTheory.CopyDiscardCategory.marginalSnd_comp_braiding_hom | tests/formalization_lean/semigraphoid_tests.rs::witness_marginal_snd_comp_braiding_hom | Fritz 2020 Notation 2.8 (pp. 15–16) |
| CategoryTheory.CopyDiscardCategory.DisplaysIndep.symm | tests/formalization_lean/semigraphoid_tests.rs::witness_displays_indep_symm | Fritz 2020 Lemma 12.13 (a) (p. 65) |
| CategoryTheory.CopyDiscardCategory.DisplaysIndep.decomposition | tests/formalization_lean/semigraphoid_tests.rs::witness_displays_indep_decomposition | Fritz 2020 Lemma 12.13 (b) (p. 65) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndepState.symm | tests/formalization_lean/semigraphoid_tests.rs::witness_displays_cond_indep_state_symm | Fritz 2020 Lemma 12.5 (a) (p. 59) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndepState.decomposition | tests/formalization_lean/semigraphoid_tests.rs::witness_displays_cond_indep_state_decomposition | Fritz 2020 Lemma 12.5 (b) (p. 59) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndepState.contraction | tests/formalization_lean/semigraphoid_tests.rs::witness_displays_cond_indep_state_contraction | Fritz 2020 Lemma 12.5 (c) (p. 59) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndepState.weak_union | tests/formalization_lean/semigraphoid_tests.rs::witness_displays_cond_indep_state_weak_union | Fritz 2020 Lemma 12.5 (d) (p. 59) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndep.symm | tests/formalization_lean/semigraphoid_tests.rs::witness_displays_cond_indep_symm | Fritz 2020 Prop. 12.17 (a) (p. 66) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndep.decomposition | tests/formalization_lean/semigraphoid_tests.rs::witness_displays_cond_indep_decomposition | Fritz 2020 Prop. 12.17 (b) (p. 66) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndep.contraction | tests/formalization_lean/semigraphoid_tests.rs::witness_displays_cond_indep_contraction | Fritz 2020 Prop. 12.17 (c) (p. 66) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndep.weak_union | tests/formalization_lean/semigraphoid_tests.rs::witness_displays_cond_indep_weak_union | Fritz 2020 Prop. 12.17 (d) (p. 66) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndep.tensor | tests/formalization_lean/composition_tests.rs::witness_displays_cond_indep_tensor | Fritz 2020 Prop. 12.18 (a) (pp. 66–67) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndep.comp | tests/formalization_lean/composition_tests.rs::witness_displays_cond_indep_comp | Fritz 2020 Prop. 12.18 (b) (pp. 66–67) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndep.comp_tensorHom | tests/formalization_lean/composition_tests.rs::witness_displays_cond_indep_comp_tensor_hom | Fritz 2020 Prop. 12.18 (c) (pp. 66–67) |
| CategoryTheory.CopyDiscardCategory.IsConditional.condIndepForm | tests/formalization_lean/composition_tests.rs::witness_is_conditional_cond_indep_form | Fritz 2020 Prop. 12.18 (d) (pp. 66–67), Def. 11.5 (p. 42) |
| CategoryTheory.CopyDiscardCategory.DisplaysCondIndep.exists_isConditional | tests/formalization_lean/composition_tests.rs::witness_displays_cond_indep_exists_is_conditional | Fritz 2020 Prop. 12.18 (d) (pp. 66–67) |
| CategoryTheory.rollout_append | tests/formalization_lean/rollout_tests.rs::witness_rollout_append | no paper anchor |
| CategoryTheory.rollout_concat | tests/formalization_lean/rollout_tests.rs::witness_rollout_concat | no paper anchor |
| CategoryTheory.comp_rollout | tests/formalization_lean/rollout_tests.rs::witness_comp_rollout | no paper anchor |
| CategoryTheory.getElem?_trajectory | tests/formalization_lean/rollout_tests.rs::witness_get_elem_trajectory | no paper anchor |
| CategoryTheory.rollout_tensorHom_map | tests/formalization_lean/rollout_tests.rs::witness_rollout_tensor_hom_map | no paper anchor |
| FinStoch.point_comp_ofStates | tests/formalization_lean/table_tests.rs::witness_point_comp_of_states | no paper anchor |
| FinStoch.ofStates_point_comp | tests/formalization_lean/table_tests.rs::witness_of_states_point_comp | no paper anchor |
| FinStoch.point_comp_table | tests/formalization_lean/table_tests.rs::witness_point_comp_table | no paper anchor |
| FinStoch.point_comp_table_take | tests/formalization_lean/table_tests.rs::witness_point_comp_table_take | no paper anchor |
| FinStoch.expectAt_comp | tests/formalization_lean/expectation_tests.rs::witness_expect_at_comp | no paper anchor |
| FinStoch.expectAt_ofFun | tests/formalization_lean/expectation_tests.rs::witness_expect_at_of_fun | no paper anchor |
| FinStoch.expect_point_comp_table | tests/formalization_lean/expectation_tests.rs::witness_expect_point_comp_table | no paper anchor |
| FinStoch.expect_comp | tests/formalization_lean/expectation_tests.rs::witness_expect_comp | no paper anchor |
| FinStoch.expect_tensor_point_comp | tests/formalization_lean/expectation_tests.rs::witness_expect_tensor_point_comp | no paper anchor |
| FinStoch.isLeast_expect_comp | tests/formalization_lean/expectation_tests.rs::witness_is_least_expect_comp | no paper anchor |
| FinStoch.isGreatest_expect_comp | tests/formalization_lean/expectation_tests.rs::witness_is_greatest_expect_comp | no paper anchor |
| FinStoch.comp_ofFun_mass_eq_sum | tests/formalization_lean/finstoch_tests.rs::witness_comp_of_fun_mass_eq_sum | no paper anchor |
| FinStoch.cond_mass_of_sum_ne_zero | tests/formalization_lean/conditional_tests.rs::witness_cond_mass_of_sum_ne_zero | Fritz 2020 Example 11.6 (p. 42) |
| FinStoch.cond_mass_of_sum_eq_zero | tests/formalization_lean/conditional_tests.rs::witness_cond_mass_of_sum_eq_zero | Fritz 2020 Example 11.6 (p. 42) |
| CategoryTheory.MarkovCategory.IsConditional.filterStep_as | tests/formalization_lean/filter_tests.rs::witness_is_conditional_filter_step_as | arXiv:2401.14669v3 Prop. 4.2, eq. (4.3) (p. 26), Prop. 3.7 (iv), eq. (3.5) (p. 23) |
| CategoryTheory.MarkovCategory.IsConditional.filterStep_zero_as | tests/formalization_lean/filter_tests.rs::witness_is_conditional_filter_step_zero_as | arXiv:2401.14669v3 Prop. 4.2, eq. (4.4) (p. 26) |
| CategoryTheory.CopyDiscardCategory.isConditional_filterStep_zero_iff | tests/formalization_lean/filter_tests.rs::witness_is_conditional_filter_step_zero_iff | no paper anchor |
| CategoryTheory.CopyDiscardCategory.isBayesianInverse_of_isConditional_filterStep_zero | tests/formalization_lean/filter_tests.rs::witness_is_bayesian_inverse_of_is_conditional_filter_step_zero | arXiv:2401.14669v3 Prop. 4.2, eq. (4.4) (p. 26), the sentence after it |
| CategoryTheory.CopyDiscardCategory.IsConditional.instFilterStep | tests/formalization_lean/filter_tests.rs::witness_is_conditional_inst_filter_step | arXiv:2401.14669v3 Prop. 4.7, eq. (4.5) (p. 29) |
| CategoryTheory.BraidedCategory.filterStep_comp_tensorHom | tests/formalization_lean/filter_tests.rs::witness_filter_step_comp_tensor_hom | arXiv:2401.14669v3 Def. 4.6 (p. 29) |
| FinStoch.point_comp_isConditional_mass_of_sum_ne_zero | tests/formalization_lean/filter_tests.rs::witness_point_comp_is_conditional_mass_of_sum_ne_zero | arXiv:2401.14669v3 eq. (4.8) (p. 31) |
| FinStoch.filterStep_mass_of_sum_eq_zero | tests/formalization_lean/filter_tests.rs::witness_filter_step_mass_of_sum_eq_zero | no paper anchor |
| FinStoch.filterStep_eq_of_isConditional | tests/formalization_lean/filter_tests.rs::witness_filter_step_eq_of_is_conditional | arXiv:2401.14669v3 Prop. 4.7, eq. (4.5) (p. 29) |
| FinStoch.family_ofFamily | tests/formalization_lean/table_tests.rs::witness_family_of_family | no paper anchor |
| FinStoch.ofFamily_family | tests/formalization_lean/table_tests.rs::witness_of_family_family | no paper anchor |
| FinStoch.rolloutParam_eq_rollout | tests/formalization_lean/table_tests.rs::witness_rollout_param_eq_rollout | no paper anchor |
| FinStoch.tableParam_eq_table | tests/formalization_lean/table_tests.rs::witness_table_param_eq_table | no paper anchor |
| FinStoch.table_eq_tableParam | tests/formalization_lean/table_tests.rs::witness_table_eq_table_param | no paper anchor |
| CategoryTheory.GsDiagram.isNormalized_normalize | tests/formalization_lean/diagram_tests.rs::witness_is_normalized_normalize | arXiv:2207.05740v3 Def. 7 (p. 18) |
| CategoryTheory.GsDiagram.normalize_of_isNormalized | tests/formalization_lean/diagram_tests.rs::witness_normalize_of_is_normalized | arXiv:2207.05740v3 Def. 7 (p. 18) |
| CategoryTheory.GsDiagram.isCausalModel_marginal | tests/formalization_lean/diagram_tests.rs::witness_is_causal_model_marginal | arXiv:2207.05740v3 Def. 24 (p. 25) |
| CategoryTheory.GsDiagram.isGsDiagram_marginal | tests/formalization_lean/diagram_tests.rs::witness_is_gs_diagram_marginal | arXiv:2207.05740v3 Def. 24 (p. 25) |
| CategoryTheory.GsDiagram.DSeparates.symm | tests/formalization_lean/diagram_tests.rs::witness_d_separates_symm | arXiv:2207.05740v3 Def. 24 (p. 25) |
| CategoryTheory.GsDiagram.fork_dSeparates | tests/formalization_lean/diagram_tests.rs::witness_fork_d_separates | arXiv:2207.05740v3 Example 25 (p. 26) |
| CategoryTheory.GsDiagram.chain_dSeparates | tests/formalization_lean/diagram_tests.rs::witness_chain_d_separates | arXiv:2207.05740v3 Example 25 (p. 26) |
| CategoryTheory.GsDiagram.collider_not_dSeparates_Z | tests/formalization_lean/diagram_tests.rs::witness_collider_not_d_separates_z | arXiv:2207.05740v3 Example 25 (p. 27) |
| CategoryTheory.GsDiagram.collider_not_dSeparates_W | tests/formalization_lean/diagram_tests.rs::witness_collider_not_d_separates_w | arXiv:2207.05740v3 Example 25 (p. 27) |
| CategoryTheory.GsDiagram.collider_not_dSeparates_WZ | tests/formalization_lean/diagram_tests.rs::witness_collider_not_d_separates_wz | arXiv:2207.05740v3 Example 25 (p. 27) |
| CategoryTheory.GsDiagram.collider_dSeparates_empty | tests/formalization_lean/diagram_tests.rs::witness_collider_d_separates_empty | arXiv:2207.05740v3 Example 25 (p. 27) |
| CategoryTheory.GsDiagram.forkInput_dSeparates | tests/formalization_lean/diagram_tests.rs::witness_fork_input_d_separates | arXiv:2207.05740v3 Example 25 (p. 27), (p. 28) |
| CategoryTheory.GsDiagram.mem_marginal_boxes_iff | tests/formalization_lean/diagram_tests.rs::witness_mem_marginal_boxes_iff | arXiv:2207.05740v3 Lemma 27 (p. 29) |
| CategoryTheory.GsDiagram.not_mem_marginal_boxes_iff | tests/formalization_lean/diagram_tests.rs::witness_not_mem_marginal_boxes_iff | arXiv:2207.05740v3 Lemma 27 (p. 29) |
| CategoryTheory.GsDiagram.classicalDSeparatesWalk_iff_classicalDSeparates | tests/formalization_lean/diagram_tests.rs::witness_classical_d_separates_walk_iff_classical_d_separates | arXiv:2207.05740v3 Def. 26 (p. 28) |
| CategoryTheory.GsDiagram.dSeparates_iff_classicalDSeparates | tests/formalization_lean/diagram_tests.rs::witness_d_separates_iff_classical_d_separates | arXiv:2207.05740v3 Prop. 28 (p. 29) |
| CategoryTheory.GsDiagram.fork_classicalDSeparates | tests/formalization_lean/diagram_tests.rs::witness_fork_classical_d_separates | arXiv:2207.05740v3 Def. 26 (p. 28), Example 25 (p. 26) |
| CategoryTheory.GsDiagram.chain_classicalDSeparates | tests/formalization_lean/diagram_tests.rs::witness_chain_classical_d_separates | arXiv:2207.05740v3 Def. 26 (p. 28), Example 25 (p. 26) |
| CategoryTheory.GsDiagram.collider_not_classicalDSeparates_Z | tests/formalization_lean/diagram_tests.rs::witness_collider_not_classical_d_separates_z | arXiv:2207.05740v3 Def. 26 (p. 28), Example 25 (p. 27) |
| CategoryTheory.GsDiagram.collider_not_classicalDSeparates_W | tests/formalization_lean/diagram_tests.rs::witness_collider_not_classical_d_separates_w | arXiv:2207.05740v3 Def. 26 (p. 28), Example 25 (p. 27) |
| CategoryTheory.GsDiagram.collider_not_classicalDSeparates_WZ | tests/formalization_lean/diagram_tests.rs::witness_collider_not_classical_d_separates_wz | arXiv:2207.05740v3 Def. 26 (p. 28), Example 25 (p. 27) |
| CategoryTheory.GsDiagram.collider_classicalDSeparates_empty | tests/formalization_lean/diagram_tests.rs::witness_collider_classical_d_separates_empty | arXiv:2207.05740v3 Def. 26 (p. 28), Example 25 (p. 27) |
| CategoryTheory.GsDiagram.IsPureBloom.exists_isFinalBox | tests/formalization_lean/interp_tests.rs::witness_is_pure_bloom_exists_is_final_box | arXiv:2207.05740v3 Lemma 27, footnote 8 (p. 29) |
| CategoryTheory.GsDiagram.IsGsDiagram.exists_isBoxOrder | tests/formalization_lean/interp_tests.rs::witness_is_gs_diagram_exists_is_box_order | arXiv:2207.05740v3 Lemma 30, proof (p. 31) |
| CategoryTheory.GsDiagram.IsBoxOrder.perm_stateAfter_outs | tests/formalization_lean/interp_tests.rs::witness_is_box_order_perm_state_after_outs | arXiv:2207.05740v3 Lemma 30, proof (p. 31) |
| CategoryTheory.GsDiagram.IsBoxOrder.ancestors_stateAfter | tests/formalization_lean/interp_tests.rs::witness_is_box_order_ancestors_state_after | arXiv:2207.05740v3 Lemma 30, proof (p. 31) |
| CategoryTheory.GsDiagram.IsBoxOrder.isPureBloom_initial | tests/formalization_lean/interp_tests.rs::witness_is_box_order_is_pure_bloom_initial | arXiv:2207.05740v3 Lemma 30, proof (p. 31) |
| CategoryTheory.GsDiagram.interpOrder_eq | tests/formalization_lean/interp_tests.rs::witness_interp_order_eq | no paper anchor |
| CategoryTheory.GsDiagram.interpFrom_concat | tests/formalization_lean/interp_tests.rs::witness_interp_from_concat | no paper anchor |
| CategoryTheory.GsDiagram.interpFrom_append | tests/formalization_lean/interp_tests.rs::witness_interp_from_append | arXiv:2207.05740v3 Lemma 30, proof (p. 31) |
| CategoryTheory.GsDiagram.IsBoxOrder.interp_eq_interp_initial_comp | tests/formalization_lean/interp_tests.rs::witness_is_box_order_interp_eq_interp_initial_comp | arXiv:2207.05740v3 Lemma 30, proof (p. 31) |
| CategoryTheory.GsDiagram.interp_initial_nil | tests/formalization_lean/interp_tests.rs::witness_interp_initial_nil | arXiv:2207.05740v3 Lemma 30, proof (p. 31) |
| CategoryTheory.GsDiagram.displaysCondIndepAt_interp_twoBox | tests/formalization_lean/interp_tests.rs::witness_displays_cond_indep_at_interp_two_box | no paper anchor |
| FinStoch.expectAt_add | tests/formalization_lean/credal_tests.rs::witness_expect_at_add | no paper anchor |
| FinStoch.expectAt_smul | tests/formalization_lean/credal_tests.rs::witness_expect_at_smul | no paper anchor |
| FinStoch.expectAt_mono | tests/formalization_lean/credal_tests.rs::witness_expect_at_mono | no paper anchor |
| FinStoch.expectAt_const | tests/formalization_lean/credal_tests.rs::witness_expect_at_const | no paper anchor |
| FinStoch.isLeast_expect_comp_lowerExpect | tests/formalization_lean/credal_tests.rs::witness_is_least_expect_comp_lower_expect | arXiv:1807.03705 v1, the lower and upper expected utility (p. 4) |
| FinStoch.isGreatest_expect_comp_upperExpect | tests/formalization_lean/credal_tests.rs::witness_is_greatest_expect_comp_upper_expect | arXiv:1807.03705 v1, the lower and upper expected utility (p. 4) |
| FinStoch.inf'_le_lowerExpect | tests/formalization_lean/credal_tests.rs::witness_inf_le_lower_expect | no paper anchor |
| FinStoch.upperExpect_le_sup' | tests/formalization_lean/credal_tests.rs::witness_upper_expect_le_sup | no paper anchor |
| FinStoch.lowerExpect_id | tests/formalization_lean/credal_tests.rs::witness_lower_expect_id | no paper anchor |
| FinStoch.inf'_lt_lowerExpect_credalExample | tests/formalization_lean/credal_tests.rs::witness_inf_lt_lower_expect_credal_example | arXiv:1807.03705 v1, the example (p. 4) |
| FinStoch.upperExpect_mono | tests/formalization_lean/credal_tests.rs::witness_upper_expect_mono | arXiv:1002.4546 v1, Def. 1.1 (i) (p. 9) |
| FinStoch.upperExpect_const | tests/formalization_lean/credal_tests.rs::witness_upper_expect_const | arXiv:1002.4546 v1, Def. 1.1 (ii) (p. 9) |
| FinStoch.upperExpect_add_le | tests/formalization_lean/credal_tests.rs::witness_upper_expect_add_le | arXiv:1002.4546 v1, Def. 1.1 (iii) (p. 10) |
| FinStoch.upperExpect_smul | tests/formalization_lean/credal_tests.rs::witness_upper_expect_smul | arXiv:1002.4546 v1, Def. 1.1 (iv) (p. 10) |
| FinStoch.lowerExpect_eq_neg_upperExpect_neg | tests/formalization_lean/credal_tests.rs::witness_lower_expect_eq_neg_upper_expect_neg | arXiv:1807.03705 v1, the upper expected utility (p. 4) |
| FinStoch.exists_upperExpect_add_lt | tests/formalization_lean/credal_tests.rs::witness_exists_upper_expect_add_lt | no paper anchor |
| FinStoch.isLeast_expect_comp_worst | tests/formalization_lean/credal_tests.rs::witness_is_least_expect_comp_worst | arXiv:1807.03705 v1, eq. (6) (p. 5) |
| FinStoch.isGreatest_expect_comp_best | tests/formalization_lean/credal_tests.rs::witness_is_greatest_expect_comp_best | arXiv:1807.03705 v1, §3.1 (p. 5) |
| FinStoch.isGreatest_regret_expect_comp | tests/formalization_lean/credal_tests.rs::witness_is_greatest_regret_expect_comp | no paper anchor |
| FinStoch.credalTable_expectAt | tests/formalization_lean/credal_tests.rs::witness_credal_table_expect_at | no paper anchor |
| ProbabilityTheory.Gaussian.hasCondDistrib_multivariateGaussian | tests/formalization_lean/gaussian_tests.rs::witness_has_cond_distrib_multivariate_gaussian | Fritz 2020 Example 11.8 (p. 43) |
| ProbabilityTheory.Gaussian.hasCondDistrib_read | tests/formalization_lean/gaussian_tests.rs::witness_has_cond_distrib_read | Fritz 2020 Example 11.8 (p. 43) |
| ProbabilityTheory.Gaussian.map_eval_multivariateGaussian_eq_withDensity | tests/formalization_lean/gaussian_tests.rs::witness_map_eval_multivariate_gaussian_eq_with_density | Fritz 2020 §6 (p. 25) |
| Decision.hurwicz_zero | tests/formalization_lean/decision_tests.rs::witness_hurwicz_zero | Milnor 1954, §1 (p. 2) |
| Decision.hurwicz_one | tests/formalization_lean/decision_tests.rs::witness_hurwicz_one | no paper anchor |
| Decision.worst_le_hurwicz | tests/formalization_lean/decision_tests.rs::witness_worst_le_hurwicz | no paper anchor |
| Decision.hurwicz_le_best | tests/formalization_lean/decision_tests.rs::witness_hurwicz_le_best | no paper anchor |
| Decision.regret_nonneg | tests/formalization_lean/decision_tests.rs::witness_regret_nonneg | no paper anchor |
| Decision.exists_regret_eq_zero | tests/formalization_lean/decision_tests.rs::witness_exists_regret_eq_zero | no paper anchor |
| Decision.inf'_sub_sup'_eq_neg_maxRegret | tests/formalization_lean/decision_tests.rs::witness_inf_sub_sup_eq_neg_max_regret | Milnor 1954, §1 (p. 2); Radner–Marschak 1954, eq. (3) (p. 14), (p. 15) |
| Decision.mem_maximisers | tests/formalization_lean/decision_tests.rs::witness_mem_maximisers | no paper anchor |
| Decision.mem_minimisers | tests/formalization_lean/decision_tests.rs::witness_mem_minimisers | no paper anchor |
| Decision.maximisers_nonempty | tests/formalization_lean/decision_tests.rs::witness_maximisers_nonempty | no paper anchor |
| Decision.minimisers_nonempty | tests/formalization_lean/decision_tests.rs::witness_minimisers_nonempty | no paper anchor |
| Decision.maximisers_worst_milnorTable | tests/formalization_lean/decision_tests.rs::witness_maximisers_worst_milnor_table | Milnor 1954, §1 (p. 2) |
| Decision.maximisers_hurwicz_milnorTable | tests/formalization_lean/decision_tests.rs::witness_maximisers_hurwicz_milnor_table | Milnor 1954, §1 (p. 2) |
| Decision.maximisers_hurwicz_quarter_milnorTable | tests/formalization_lean/decision_tests.rs::witness_maximisers_hurwicz_quarter_milnor_table | no paper anchor |
| Decision.minimisers_maxRegret_milnorTable | tests/formalization_lean/decision_tests.rs::witness_minimisers_max_regret_milnor_table | Milnor 1954, §1 (p. 2) |
| CategoryTheory.GsDiagram.IsPureBloom.ports_subset_of_dSeparates | tests/formalization_lean/soundness_tests.rs::witness_is_pure_bloom_ports_subset_of_d_separates | arXiv:2207.05740v3 Lemma 29 (p. 30) |
| CategoryTheory.GsDiagram.dSeparates_of_ports_subset | tests/formalization_lean/soundness_tests.rs::witness_d_separates_of_ports_subset | no paper anchor |
| CategoryTheory.CopyDiscardCategory.displaysCondIndepAsym_boxStep_sel3W_right | tests/formalization_lean/soundness_tests.rs::witness_displays_cond_indep_asym_box_step_sel3w_right | arXiv:2207.05740v3 Lemma 30, proof, case (ii) (p. 34) |
| CategoryTheory.CopyDiscardCategory.displaysCondIndepAsym_boxStep_sel3W_left | tests/formalization_lean/soundness_tests.rs::witness_displays_cond_indep_asym_box_step_sel3w_left | arXiv:2207.05740v3 Lemma 30, proof, case (i) (p. 33), (p. 34) |
| CategoryTheory.GsDiagram.displaysCondIndepAsym_interpFrom_sel3W | tests/formalization_lean/soundness_tests.rs::witness_displays_cond_indep_asym_interp_from_sel3w | arXiv:2207.05740v3 Lemma 30, proof, (20) (p. 32) |
| CategoryTheory.GsDiagram.IsPureBloom.displaysCondIndepAsym_interp | tests/formalization_lean/soundness_tests.rs::witness_is_pure_bloom_displays_cond_indep_asym_interp | arXiv:2207.05740v3 Lemma 30 (p. 31) |
| CategoryTheory.GsDiagram.Compatible.displaysCondIndepAt_of_dSeparates | tests/formalization_lean/soundness_tests.rs::witness_compatible_displays_cond_indep_at_of_d_separates | arXiv:2207.05740v3 Lemma 30 (p. 31) |
| CategoryTheory.MarkovCategory.displaysCondIndepAsym_interp_oneBox_iff | tests/formalization_lean/soundness_tests.rs::witness_displays_cond_indep_asym_interp_one_box_iff | no paper anchor |
| CategoryTheory.GsDiagram.interp_restrict | tests/formalization_lean/soundness_tests.rs::witness_interp_restrict | arXiv:2207.05740v3 Corollary 32, proof (p. 34) |
| CategoryTheory.GsDiagram.interp_outs_comp_posSel | tests/formalization_lean/soundness_tests.rs::witness_interp_outs_comp_pos_sel | arXiv:2207.05740v3 Corollary 32, proof (p. 34) |
| CategoryTheory.GsDiagram.IsCausalModel.exists_tripartition | tests/formalization_lean/soundness_tests.rs::witness_is_causal_model_exists_tripartition | arXiv:2207.05740v3 Lemma 31 (p. 34) |
| CategoryTheory.GsDiagram.IsCausalModel.displaysCondIndepAsym_interp | tests/formalization_lean/soundness_tests.rs::witness_is_causal_model_displays_cond_indep_asym_interp | arXiv:2207.05740v3 Corollary 32 (p. 34) |
| CategoryTheory.GsDiagram.Compatible.displaysCondIndepAt_of_isCausalModel | tests/formalization_lean/soundness_tests.rs::witness_compatible_displays_cond_indep_at_of_is_causal_model | arXiv:2207.05740v3 Corollary 32 (p. 34) |
| CategoryTheory.GsDiagram.ClassicalDSeparates.displaysCondIndepState_interp | tests/formalization_lean/soundness_tests.rs::witness_classical_d_separates_displays_cond_indep_state_interp | arXiv:2207.05740v3 Corollary 32, the text after it (p. 35) |
| FinStoch.exists_dSeparates_not_displaysCondIndepAsym_interp | tests/formalization_lean/soundness_tests.rs::witness_exists_d_separates_not_displays_cond_indep_asym_interp | no paper anchor |
