/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Finset
public import Peluang.Decision.Rules
public import Peluang.Instances.FinStoch.Expectation
import Mathlib.Tactic.NormNum

/-!
# The lower and the upper expectation over a credal set in `FinStoch`

For `E : J ⟶ K`, the credal set of `E` is the set of the states `w ≫ E` of `K`, for `w` a state
of `J`: the mixtures of the columns of `E`. The credal set and its two bounds take their names from
Troffaes, "Decision making under uncertainty using imprecise probabilities" (arXiv:1807.03705 v1,
the lower and upper expected utility (p. 4)), and the four laws of `upperExpect` are the four
properties of a sublinear expectation of Peng, "Nonlinear Expectations and Stochastic Calculus
under Uncertainty, with Robust Central Limit Theorem and G-Brownian Motion" (arXiv:1002.4546 v1,
Def. 1.1 (i) and (ii) (p. 9), (iii) and (iv) (p. 10)).

## Main definitions

* `FinStoch.lowerExpect`, `FinStoch.upperExpect` - the least and the greatest of the expectations
  of `g : K.carrier → ℚ` under the columns of `E : J ⟶ K`.
* `FinStoch.credalExample` - the morphism `FinStoch.mk Bool ⟶ FinStoch.mk Bool` with the columns
  `(7/25, 18/25)` and `(7/10, 3/10)`.
* `FinStoch.credalTable` - the table `J.carrier → A → ℚ` of the expectations of
  `u : K.carrier → A → ℚ` under the columns of `E : J ⟶ K`.

## Main results

* `FinStoch.isLeast_expect_comp_lowerExpect`, `FinStoch.isGreatest_expect_comp_upperExpect` -
  over the states `w` of a nonempty `J`, the least and the greatest value of the expectation of
  `g` under `w ≫ E` are `lowerExpect E g` and `upperExpect E g`.
* `FinStoch.inf'_le_lowerExpect`, `FinStoch.upperExpect_le_sup'` - `lowerExpect E g` and
  `upperExpect E g` lie between the least and the greatest value of `g`.
* `FinStoch.lowerExpect_id`, `FinStoch.inf'_lt_lowerExpect_credalExample` - `lowerExpect (𝟙 K) g`
  is the least value of `g`, and `lowerExpect credalExample g` is greater than the least value
  of `g` for a `g`.
* `FinStoch.upperExpect_mono`, `FinStoch.upperExpect_const`, `FinStoch.upperExpect_add_le`,
  `FinStoch.upperExpect_smul` - `upperExpect E` is monotone, preserves constants, is
  sub-additive and commutes with the multiplication by `t ≥ 0`.
* `FinStoch.lowerExpect_eq_neg_upperExpect_neg` - `lowerExpect E g = -upperExpect E (-g)`.
* `FinStoch.exists_upperExpect_add_lt` - `upperExpect credalExample` is not additive.
* `FinStoch.isLeast_expect_comp_worst`, `FinStoch.isGreatest_expect_comp_best` - over the states
  `w` of a nonempty `J`, the least and the greatest value of the expectation of `fun k => u k a`
  under `w ≫ E` are `Decision.worst (credalTable E u) a` and `Decision.best (credalTable E u) a`.
* `FinStoch.isGreatest_regret_expect_comp` - over the states `w` of a nonempty `J`, the greatest
  value of the regret of `a` under `w ≫ E` is `Decision.maxRegret (credalTable E u) a`.
* `FinStoch.credalTable_expectAt` - for `T : K ⊗ P ⟶ O` and `u k π = expectAt T c (k, π)`,
  `credalTable E u j π` is the expectation of `c` under the column of `(E ⊗ₘ 𝟙 P) ≫ T` at
  `(j, π)`.

## References

* The lemmas `PositiveLinearMap.upperEnvelope_add_family_le` and
  `PositiveLinearMap.upperEnvelope_smul_family` of
  `PhyslibAlpha/Mathematics/Order/PositiveDual/UpperEnvelope.lean` in
  `leanprover-community/physlib` at the commit `133f3179`: the sub-additivity of the upper
  envelope of a finite family in an ordered real vector space, and its commutation with the
  multiplication by `t`, for `0 < t`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped NNRat

namespace FinStoch

variable {J K O P : FinStoch}

-- WITNESS: none (step of inf'_le_lowerExpect and of upperExpect_le_sup'; witnessed through them)
/-- For a nonempty `J` and `E : J ⟶ K`, the carrier of `K` is nonempty. -/
theorem nonempty_carrier_of_hom [Nonempty J.carrier] (E : J ⟶ K) : Nonempty K.carrier := by
  obtain ⟨j⟩ := ‹Nonempty J.carrier›
  by_contra h
  rw [not_nonempty_iff] at h
  have hE := E.sum_one j
  rw [Fintype.sum_empty] at hE
  exact zero_ne_one hE

/-- For a nonempty `J`, the least of the expectations of `g` under the columns of
`E : J ⟶ K`. -/
def lowerExpect [Nonempty J.carrier] (E : J ⟶ K) (g : K.carrier → ℚ) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty (expectAt E g)

/-- For a nonempty `J`, the greatest of the expectations of `g` under the columns of
`E : J ⟶ K`. -/
def upperExpect [Nonempty J.carrier] (E : J ⟶ K) (g : K.carrier → ℚ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (expectAt E g)

/-- For a nonempty `J` and `E : J ⟶ K`, the least value of the expectation of `g` under `w ≫ E`,
over the states `w` of `J`, is `lowerExpect E g` (Troffaes, arXiv:1807.03705 v1, the lower and
upper expected utility (p. 4)). The statement has the set of the states `w ≫ E`, the mixtures of
the columns of `E`, and the columns are any states of `K`; the page has a closed convex set `M`
of finitely additive probability measures `μ`, described by the linear inequalities
`P(f) ≤ E_μ(f)` of a lower prevision `P`. The statement has `lowerExpect E g` defined as the
least over the columns of `E`, and it is the least over the set; the page has the lower expected
utility `E_P(g)` defined "by minimising `E_μ(g)` subject to the above constraints". The statement
has a nonempty `J`, so its set has a state; the page's `M` can be empty, and `E_P` is then
undefined. The statement has values in `ℚ` on finite types; the page has real values. -/
theorem isLeast_expect_comp_lowerExpect [Nonempty J.carrier] (E : J ⟶ K) (g : K.carrier → ℚ) :
    IsLeast (Set.range fun w : 𝟙_ FinStoch ⟶ J => expect (w ≫ E) g) (lowerExpect E g) :=
  isLeast_expect_comp E g

/-- For a nonempty `J` and `E : J ⟶ K`, the greatest value of the expectation of `g` under
`w ≫ E`, over the states `w` of `J`, is `upperExpect E g` (Troffaes, arXiv:1807.03705 v1, the
lower and upper expected utility (p. 4)). The statement has the set of the states `w ≫ E`, the
mixtures of the columns of `E`, and the columns are any states of `K`; the page has a closed
convex set `M` of finitely additive probability measures `μ`, described by the linear
inequalities `P(f) ≤ E_μ(f)` of a lower prevision `P`. The statement has `upperExpect E g`
defined as the greatest over the columns of `E`, and it is the greatest over the set; the page
has the upper expected utility of `g` defined as `−E_P(−g)`, for the lower expected utility
`E_P`, "by maximising `E_μ(g)` over the above constraints". The statement has a nonempty `J`, so
its set has a state; the page's `M` can be empty, and `E_P` is then undefined. The statement has
values in `ℚ` on finite types; the page has real values. -/
theorem isGreatest_expect_comp_upperExpect [Nonempty J.carrier] (E : J ⟶ K)
    (g : K.carrier → ℚ) :
    IsGreatest (Set.range fun w : 𝟙_ FinStoch ⟶ J => expect (w ≫ E) g) (upperExpect E g) :=
  isGreatest_expect_comp E g

/-- For a nonempty `J` and `E : J ⟶ K`, the least value of `g` is at most `lowerExpect E g`. -/
theorem inf'_le_lowerExpect [Nonempty J.carrier] (E : J ⟶ K) (g : K.carrier → ℚ) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.2 (nonempty_carrier_of_hom E)) g ≤
      lowerExpect E g := by
  have := nonempty_carrier_of_hom E
  refine Finset.le_inf' _ _ fun j _ => ?_
  have h := inf'_le_expect_comp (point j ≫ E) (𝟙 K) g
  rwa [Category.comp_id, expect_point_comp, expectAt_id] at h

/-- For a nonempty `J` and `E : J ⟶ K`, `upperExpect E g` is at most the greatest value of
`g`. -/
theorem upperExpect_le_sup' [Nonempty J.carrier] (E : J ⟶ K) (g : K.carrier → ℚ) :
    upperExpect E g ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 (nonempty_carrier_of_hom E)) g := by
  have := nonempty_carrier_of_hom E
  refine Finset.sup'_le _ _ fun j _ => ?_
  have h := expect_comp_le_sup' (point j ≫ E) (𝟙 K) g
  rwa [Category.comp_id, expect_point_comp, expectAt_id] at h

/-- For a nonempty `K`, `lowerExpect (𝟙 K) g` is the least value of `g`. -/
theorem lowerExpect_id [Nonempty K.carrier] (g : K.carrier → ℚ) :
    lowerExpect (𝟙 K) g = Finset.univ.inf' Finset.univ_nonempty g := by
  rw [lowerExpect, expectAt_id]

/-- The morphism `FinStoch.mk Bool ⟶ FinStoch.mk Bool` with mass `7/25` at output `true` and
`18/25` at output `false` for input `true`, and mass `7/10` at output `true` and `3/10` at output
`false` for input `false`. Its two columns are the two measures of the formula
`E_P(f) = min{0.28 f(H) + 0.72 f(T), 0.7 f(H) + 0.3 f(T)}` of Troffaes, arXiv:1807.03705 v1, the
example (p. 4), with `true` for `H` and `false` for `T`. -/
def credalExample : FinStoch.mk Bool ⟶ FinStoch.mk Bool :=
  Hom.mk (fun (j k : Bool) => if j then (if k then 7 / 25 else 18 / 25) else
      (if k then 7 / 10 else 3 / 10))
    (show ∀ j : Bool, ∑ k : Bool, (if j then (if k then (7 / 25 : ℚ≥0) else 18 / 25) else
        (if k then 7 / 10 else 3 / 10)) = 1 from by
      intro j
      rw [Fintype.sum_bool]
      cases j <;> norm_num)

-- WITNESS: none (step of inf'_lt_lowerExpect_credalExample and of exists_upperExpect_add_lt)
/-- The expectation of `g` under the column of `credalExample` at `true` is
`7 / 25 * g true + 18 / 25 * g false`. -/
theorem expectAt_credalExample_true (g : Bool → ℚ) :
    expectAt credalExample g true = 7 / 25 * g true + 18 / 25 * g false := by
  change ∑ k : Bool, ((credalExample.mass true k : ℚ≥0) : ℚ) * g k = _
  rw [Fintype.sum_bool]
  norm_num [credalExample]

-- WITNESS: none (step of inf'_lt_lowerExpect_credalExample and of exists_upperExpect_add_lt)
/-- The expectation of `g` under the column of `credalExample` at `false` is
`7 / 10 * g true + 3 / 10 * g false`. -/
theorem expectAt_credalExample_false (g : Bool → ℚ) :
    expectAt credalExample g false = 7 / 10 * g true + 3 / 10 * g false := by
  change ∑ k : Bool, ((credalExample.mass false k : ℚ≥0) : ℚ) * g k = _
  rw [Fintype.sum_bool]
  norm_num [credalExample]

/-- For the function `g` on `Bool` with value `4` at `true` and `0` at `false`, the least value
of `g` is less than `lowerExpect credalExample g`, so equality fails in `inf'_le_lowerExpect`
(Troffaes, arXiv:1807.03705 v1, the example (p. 4)). The statement has one value of the lower
bound, at `g`, against the least value of `g`; the page has the formula
`E_P(f) = min{0.28 f(H) + 0.72 f(T), 0.7 f(H) + 0.3 f(T)}`, for any gamble `f`. The statement has
the set of the mixtures of the two columns of `credalExample`, with `true` for `H` and `false`
for `T`; the page has the set of the probability measures `μ` with `0.28 ≤ μ(H) ≤ 0.7`. -/
theorem inf'_lt_lowerExpect_credalExample :
    Finset.univ.inf' Finset.univ_nonempty (fun b : Bool => if b then (4 : ℚ) else 0) <
      lowerExpect credalExample (fun b : Bool => if b then (4 : ℚ) else 0) := by
  refine lt_of_le_of_lt (Finset.inf'_le _ (Finset.mem_univ false))
    ((Finset.lt_inf'_iff _).2 fun j _ => ?_)
  rcases j with _ | _
  · rw [expectAt_credalExample_false]
    norm_num
  · rw [expectAt_credalExample_true]
    norm_num

/-- For a nonempty `J`, `E : J ⟶ K` and `g ≤ h`, `upperExpect E g ≤ upperExpect E h` (Peng,
arXiv:1002.4546 v1, Def. 1.1 (i) (p. 9)). The statement has a theorem on the one functional
`upperExpect E`, on all functions `K.carrier → ℚ`; the page has the property
`E[X] ≥ E[Y] if X ≥ Y` in the definition of a sublinear expectation `E : H → ℝ`, for a linear
space `H` of real functions on a set `Ω`. The statement has values in `ℚ` and functions on a
finite type; the page has real values. -/
theorem upperExpect_mono [Nonempty J.carrier] (E : J ⟶ K) {g h : K.carrier → ℚ} (hgh : g ≤ h) :
    upperExpect E g ≤ upperExpect E h :=
  Finset.sup'_mono_fun fun j _ => expectAt_mono E hgh j

/-- For a nonempty `J` and `E : J ⟶ K`, `upperExpect E` of the constant function with value `a`
is `a` (Peng, arXiv:1002.4546 v1, Def. 1.1 (ii) (p. 9)). The statement has a theorem on the one
functional `upperExpect E`, on all functions `K.carrier → ℚ`; the page has the property
`E[c] = c for c ∈ ℝ` in the definition of a sublinear expectation `E : H → ℝ`, for a linear
space `H` of real functions on a set `Ω`. The statement has values in `ℚ` and functions on a
finite type; the page has real values. -/
theorem upperExpect_const [Nonempty J.carrier] (E : J ⟶ K) (a : ℚ) :
    upperExpect E (fun _ => a) = a :=
  Finset.sup'_eq_of_forall _ _ fun j _ => expectAt_const E a j

/-- For a nonempty `J` and `E : J ⟶ K`, `upperExpect E (g + h)` is at most
`upperExpect E g + upperExpect E h` (Peng, arXiv:1002.4546 v1, Def. 1.1 (iii) (p. 10)). The
statement has a theorem on the one functional `upperExpect E`, on all functions
`K.carrier → ℚ`; the page has the property `E[X + Y] ≤ E[X] + E[Y]` in the definition of a
sublinear expectation `E : H → ℝ`, for a linear space `H` of real functions on a set `Ω`. The
statement has values in `ℚ` and functions on a finite type; the page has real values. -/
theorem upperExpect_add_le [Nonempty J.carrier] (E : J ⟶ K) (g h : K.carrier → ℚ) :
    upperExpect E (g + h) ≤ upperExpect E g + upperExpect E h :=
  Finset.sup'_le _ _ fun j _ => (expectAt_add E g h j).le.trans
    (add_le_add (Finset.le_sup' _ (Finset.mem_univ j)) (Finset.le_sup' _ (Finset.mem_univ j)))

/-- For a nonempty `J`, `E : J ⟶ K` and `0 ≤ t`, `upperExpect E (t • g)` is
`t * upperExpect E g` (Peng, arXiv:1002.4546 v1, Def. 1.1 (iv) (p. 10)). The statement has a
theorem on the one functional `upperExpect E`, on all functions `K.carrier → ℚ`; the page has the
property `E[λX] = λE[X] for λ ≥ 0` in the definition of a sublinear expectation `E : H → ℝ`, for
a linear space `H` of real functions on a set `Ω`. The statement has values in `ℚ` and functions
on a finite type; the page has real values. -/
theorem upperExpect_smul [Nonempty J.carrier] (E : J ⟶ K) {t : ℚ} (ht : 0 ≤ t)
    (g : K.carrier → ℚ) : upperExpect E (t • g) = t * upperExpect E g := by
  rw [upperExpect, upperExpect, Finset.mul₀_sup' ht]
  exact Finset.sup'_congr _ rfl fun j _ => expectAt_smul E t g j

/-- For a nonempty `J` and `E : J ⟶ K`, `lowerExpect E g` is `-upperExpect E (-g)` (Troffaes,
arXiv:1807.03705 v1, the upper expected utility (p. 4)). The statement has a theorem on
`lowerExpect E` and `upperExpect E`, each defined over the columns of `E`; the page has the upper
expected utility of `g` defined as `−E_P(−g)`, for the lower expected utility `E_P`. The statement
has the lower expectation of `g` as the negative of the upper expectation of `-g`; the page has
the upper one as the negative of the lower one of `−g`. The statement has values in `ℚ` on finite
types; the page has real values. -/
theorem lowerExpect_eq_neg_upperExpect_neg [Nonempty J.carrier] (E : J ⟶ K)
    (g : K.carrier → ℚ) : lowerExpect E g = -upperExpect E (-g) := by
  refine le_antisymm (le_neg.2 (Finset.sup'_le _ _ fun j _ => ?_))
    (Finset.le_inf' _ _ fun j _ => ?_)
  · rw [expectAt_neg, neg_le_neg_iff]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  · rw [neg_le, ← expectAt_neg]
    exact Finset.le_sup' _ (Finset.mem_univ j)

/-- There are functions `g` and `h` on `Bool` with `upperExpect credalExample (g + h)` less than
`upperExpect credalExample g + upperExpect credalExample h`, so equality fails in
`upperExpect_add_le`. -/
theorem exists_upperExpect_add_lt :
    ∃ g h : Bool → ℚ, upperExpect credalExample (g + h) <
      upperExpect credalExample g + upperExpect credalExample h := by
  refine ⟨fun b : Bool => if b then 4 else 0, fun b : Bool => if b then 0 else 4, ?_⟩
  have hg := Finset.le_sup' (expectAt credalExample fun b : Bool => if b then (4 : ℚ) else 0)
    (Finset.mem_univ false)
  have hh := Finset.le_sup' (expectAt credalExample fun b : Bool => if b then (0 : ℚ) else 4)
    (Finset.mem_univ true)
  rw [expectAt_credalExample_false] at hg
  rw [expectAt_credalExample_true] at hh
  have hgh : upperExpect credalExample
      ((fun b : Bool => if b then (4 : ℚ) else 0) + fun b : Bool => if b then (0 : ℚ) else 4) ≤
        4 := by
    refine Finset.sup'_le _ _ fun j _ => ?_
    rcases j with _ | _
    · rw [expectAt_credalExample_false]
      norm_num
    · rw [expectAt_credalExample_true]
      norm_num
  refine lt_of_le_of_lt hgh (lt_of_lt_of_le ?_ (add_le_add hg hh))
  norm_num

section CredalTable

variable {A : Type*}

/-- For `E : J ⟶ K` and `u : K.carrier → A → ℚ`, the table whose value at `j` and `a` is the
expectation of `fun k => u k a` under the column of `E` at `j`. -/
def credalTable (E : J ⟶ K) (u : K.carrier → A → ℚ) : J.carrier → A → ℚ :=
  fun j a => expectAt E (fun k => u k a) j

/-- For a nonempty `J`, `E : J ⟶ K` and `u : K.carrier → A → ℚ`, the least value of the
expectation of `fun k => u k a` under `w ≫ E`, over the states `w` of `J`, is
`Decision.worst (credalTable E u) a` (Troffaes, arXiv:1807.03705 v1, eq. (6) (p. 5)). The
statement has the value of each alternative `a`, the lower expectation that eq. (6) maximizes;
the page has an `arg max` of the lower expected utility `E_P(J_d)` of the gain gamble `J_d`, the
Γ-maximin criterion. The statement is about each alternative; the page maximizes over the
decisions `d` of `opt_≥(D)`, the admissible decisions. The statement has the set of the states
`w ≫ E`, and the columns of `E` are any states of `K`; the page has the set `M` of the
probability measures of a lower prevision `P`. -/
theorem isLeast_expect_comp_worst [Nonempty J.carrier] (E : J ⟶ K) (u : K.carrier → A → ℚ)
    (a : A) :
    IsLeast (Set.range fun w : 𝟙_ FinStoch ⟶ J => expect (w ≫ E) fun k => u k a)
      (Decision.worst (credalTable E u) a) :=
  isLeast_expect_comp E fun k => u k a

/-- For a nonempty `J`, `E : J ⟶ K` and `u : K.carrier → A → ℚ`, the greatest value of the
expectation of `fun k => u k a` under `w ≫ E`, over the states `w` of `J`, is
`Decision.best (credalTable E u) a` (Troffaes, arXiv:1807.03705 v1, §3.1 (p. 5)). The statement
has the value of each alternative `a`, the upper expectation that Γ-maximax maximizes; the page
has "taking a decision that maximises the best expected gain", and the set of the "Γ-maximax"
solutions of its example. The statement is about each alternative; the page's criteria are over
the decisions of `opt_≥(D)`, the admissible decisions. The statement has the set of the states
`w ≫ E`, and the columns of `E` are any states of `K`; the page has the set `M` of the
probability measures of a lower prevision `P`. -/
theorem isGreatest_expect_comp_best [Nonempty J.carrier] (E : J ⟶ K) (u : K.carrier → A → ℚ)
    (a : A) :
    IsGreatest (Set.range fun w : 𝟙_ FinStoch ⟶ J => expect (w ≫ E) fun k => u k a)
      (Decision.best (credalTable E u) a) :=
  isGreatest_expect_comp E fun k => u k a

/-- For `T : K ⊗ P ⟶ O` and `u k π = expectAt T c (k, π)`, the value of `credalTable E u` at `j`
and `π` is the expectation of `c` under the column of `(E ⊗ₘ 𝟙 P) ≫ T` at `(j, π)`. -/
theorem credalTable_expectAt (E : J ⟶ K) (T : K ⊗ P ⟶ O) (c : O.carrier → ℚ) (j : J.carrier)
    (π : P.carrier) :
    credalTable E (fun k π' => expectAt T c (k, π')) j π =
      expectAt ((E ⊗ₘ 𝟙 P) ≫ T) c (j, π) := by
  rw [expectAt_comp, credalTable, expectAt, expectAt]
  refine ((Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun k _ => ?_)).symm
  rw [Finset.sum_eq_single π]
  · rw [tensorHom_mass]
    simp
  · intro p _ hp
    rw [tensorHom_mass]
    simp [Ne.symm hp]
  · simp

/-- For a nonempty `J`, a finite nonempty `A`, `E : J ⟶ K` and `u : K.carrier → A → ℚ`, the
greatest value over the states `w` of `J` of the greatest of the expectations of `fun k => u k a'`
under `w ≫ E` minus the expectation of `fun k => u k a` under `w ≫ E` is
`Decision.maxRegret (credalTable E u) a`. -/
theorem isGreatest_regret_expect_comp [Fintype A] [Nonempty A] [Nonempty J.carrier] (E : J ⟶ K)
    (u : K.carrier → A → ℚ) (a : A) :
    IsGreatest (Set.range fun w : 𝟙_ FinStoch ⟶ J =>
        Finset.univ.sup' Finset.univ_nonempty (fun a' => expect (w ≫ E) fun k => u k a') -
          expect (w ≫ E) fun k => u k a)
      (Decision.maxRegret (credalTable E u) a) := by
  constructor
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun j => Decision.regret (credalTable E u) j a
    refine ⟨point j, ?_⟩
    simp only [expect_point_comp]
    exact hj.symm
  · rintro _ ⟨w, rfl⟩
    have hw : ∑ j, (w.mass PUnit.unit j : ℚ) = 1 := by exact_mod_cast w.sum_one PUnit.unit
    rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro a' _
    rw [← sub_le_iff_le_add, expect_comp, expect_comp, ← Finset.sum_sub_distrib]
    simp only [expect_point_comp, ← mul_sub]
    calc ∑ j, (w.mass PUnit.unit j : ℚ) *
          (expectAt E (fun k => u k a') j - expectAt E (fun k => u k a) j)
        ≤ ∑ j, (w.mass PUnit.unit j : ℚ) * Decision.maxRegret (credalTable E u) a :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            ((sub_le_sub_right (Finset.le_sup' (credalTable E u j) (Finset.mem_univ a')) _).trans
              (Finset.le_sup' (fun j => Decision.regret (credalTable E u) j a)
                (Finset.mem_univ j)))
            (NNRat.coe_nonneg _)
      _ = Decision.maxRegret (credalTable E u) a := by rw [← Finset.sum_mul, hw, one_mul]

end CredalTable

end FinStoch
