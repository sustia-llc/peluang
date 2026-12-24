/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Decision rules on a table of utilities

A table is `v : N → A → ℚ`, for a type `N` of states of Nature and a type `A` of alternatives.
`worst` and `hurwicz` are the values that the Wald and the Hurwicz criterion of Milnor, "Games
against Nature" (Milnor 1954, §1 (p. 2), printed page 50), maximize, and `regret` is the regret
function of Radner and Marschak, "Note on Some Proposed Decision Criteria" (Radner–Marschak 1954,
eq. (3) (p. 15), printed page 63).

## Main definitions

* `Decision.worst`, `Decision.best` - the least and the greatest value of an alternative over the
  states.
* `Decision.hurwicz` - `α * best v a + (1 - α) * worst v a`.
* `Decision.regret` - the greatest value at a state minus the value of an alternative at that
  state.
* `Decision.maxRegret` - the greatest regret of an alternative over the states.
* `Decision.maximisers`, `Decision.minimisers` - the `Finset` of the alternatives with the
  greatest value of `s : A → ℚ`, and that of the alternatives with the least value.
* `Decision.milnorTable` - the table on `Fin 4` and `Fin 4` with the values `(2, 2, 0, 1)`,
  `(1, 1, 1, 1)`, `(0, 4, 0, 0)` and `(1, 3, 0, 0)` of the alternatives.

## Main results

* `Decision.hurwicz_zero`, `Decision.hurwicz_one` - `hurwicz 0 v a = worst v a` and
  `hurwicz 1 v a = best v a`.
* `Decision.worst_le_hurwicz`, `Decision.hurwicz_le_best` - for `0 ≤ α`, `worst v a` is at most
  `hurwicz α v a`, and for `α ≤ 1`, `hurwicz α v a` is at most `best v a`.
* `Decision.regret_nonneg`, `Decision.exists_regret_eq_zero` - a regret is nonnegative, and at
  each state some alternative has regret `0`.
* `Decision.inf'_sub_sup'_eq_neg_maxRegret` - the least over the states of the value of an
  alternative minus the greatest value at the state is `-maxRegret v a`.
* `Decision.mem_maximisers`, `Decision.mem_minimisers` - membership in `maximisers s` and in
  `minimisers s`.
* `Decision.maximisers_nonempty`, `Decision.minimisers_nonempty` - on a nonempty `A`,
  `maximisers s` and `minimisers s` are nonempty.
* `Decision.maximisers_worst_milnorTable`, `Decision.maximisers_hurwicz_milnorTable`,
  `Decision.minimisers_maxRegret_milnorTable` - on `milnorTable`, the maximisers of `worst` are
  `{1}`, the maximisers of `hurwicz α` for `1 / 4 < α` are `{2}`, and the minimisers of
  `maxRegret` are `{3}`.
* `Decision.maximisers_hurwicz_quarter_milnorTable` - on `milnorTable`, the maximisers of
  `hurwicz (1 / 4)` are `{1, 2}`.
-/

@[expose] public section

namespace Decision

variable {N A : Type*}

section Hurwicz

variable [Fintype N] [Nonempty N]

/-- The least value of the alternative `a` over the states: the least of the `v n a`. The Wald
criterion of Milnor 1954, §1 (p. 2), printed page 50, maximizes it. The definition has a table
`v : N → A → ℚ`, with the state first; the page has a matrix `(a_ij)` whose row `i` is the choice
of the player and whose column `j` is the state of Nature. The definition has the value of each
alternative; the page has "choose a row for which `Min_j a_ij` is maximized". The definition has
no mixture of alternatives; the page has the criterion also for a probability mixture of the rows.
The definition has values in `ℚ`; the page has real values. -/
def worst (v : N → A → ℚ) (a : A) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty fun n => v n a

/-- The greatest value of the alternative `a` over the states: the greatest of the `v n a`. -/
def best (v : N → A → ℚ) (a : A) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty fun n => v n a

/-- The value `α * best v a + (1 - α) * worst v a` of the alternative `a`. The Hurwicz criterion
maximizes it (Milnor 1954, §1 (p. 2), printed page 50; Radner–Marschak 1954, eq. (2) (p. 14),
printed page 62). The definition has each `α : ℚ`; Milnor's page has a constant `0 ≤ α ≤ 1`, and
Radner–Marschak's page has a fixed number `α` between `0` and `1`. The definition has a table
`v : N → A → ℚ`, with the state first; Milnor's page has a matrix whose row is the choice of the
player and whose column is the state of Nature, and Radner–Marschak's page has `U(s,n)`, with the
strategy `s` first. The definition has the value of each alternative; Milnor's page has "Choose a
row [or probability mixture of rows] for which `αA + (1−α)a` is maximized", for `a` the smallest
and `A` the largest component of the row. The definition has no mixture of alternatives; Milnor's
page has the criterion also for a probability mixture of the rows. The definition has values in
`ℚ` and the least and the greatest over a finite nonempty type of states; the pages have real
values, and Radner–Marschak's page has `Sup_n U(s,n)` and `Inf_n U(s,n)`. -/
def hurwicz (α : ℚ) (v : N → A → ℚ) (a : A) : ℚ :=
  α * best v a + (1 - α) * worst v a

/-- `hurwicz 0 v a` is `worst v a` (Milnor 1954, §1 (p. 2), printed page 50). The statement has
the equality of the two values of each alternative; the page has "For `α = 0` this reduces to the
Wald criterion". The statement has a table `v : N → A → ℚ`, with the state first; the page has a
matrix whose row is the choice of the player and whose column is the state of Nature. The
statement has `hurwicz α` defined for each `α : ℚ`; the page has a constant `0 ≤ α ≤ 1`. The
statement has values in `ℚ`; the page has real values. -/
theorem hurwicz_zero (v : N → A → ℚ) (a : A) : hurwicz 0 v a = worst v a := by
  rw [hurwicz, zero_mul, zero_add, sub_zero, one_mul]

/-- `hurwicz 1 v a` is `best v a`. -/
theorem hurwicz_one (v : N → A → ℚ) (a : A) : hurwicz 1 v a = best v a := by
  rw [hurwicz, one_mul, sub_self, zero_mul, add_zero]

-- WITNESS: none (step of worst_le_hurwicz and of hurwicz_le_best; witnessed through them)
/-- `worst v a` is at most `best v a`. -/
theorem worst_le_best (v : N → A → ℚ) (a : A) : worst v a ≤ best v a := by
  obtain ⟨n⟩ := ‹Nonempty N›
  exact (Finset.inf'_le _ (Finset.mem_univ n)).trans
    (Finset.le_sup' (fun n => v n a) (Finset.mem_univ n))

/-- For `0 ≤ α`, `worst v a` is at most `hurwicz α v a`. -/
theorem worst_le_hurwicz {α : ℚ} (h₀ : 0 ≤ α) (v : N → A → ℚ) (a : A) :
    worst v a ≤ hurwicz α v a := by
  have h := mul_le_mul_of_nonneg_left (worst_le_best v a) h₀
  rw [hurwicz]
  linarith

/-- For `α ≤ 1`, `hurwicz α v a` is at most `best v a`. -/
theorem hurwicz_le_best {α : ℚ} (h₁ : α ≤ 1) (v : N → A → ℚ) (a : A) :
    hurwicz α v a ≤ best v a := by
  have h := mul_le_mul_of_nonneg_left (worst_le_best v a) (sub_nonneg.2 h₁)
  rw [hurwicz]
  linarith

end Hurwicz

section Regret

variable [Fintype A] [Nonempty A]

/-- The regret of the alternative `a` at the state `n`: the greatest of the `v n a'` minus
`v n a`. It is the regret function of Radner–Marschak 1954, eq. (3) (p. 15), printed page 63, and
the negative of the regret `r_ij = a_ij − Max_k a_kj` of Milnor 1954, §1 (p. 2), printed page 50.
The definition has a table `v : N → A → ℚ`, with the state first; Radner–Marschak's page has
`R(s,n) = Sup_{s'} U(s',n) − U(s,n)`, with the strategy `s` first. The definition has values in
`ℚ` and the greatest over a finite nonempty type of alternatives; the page has real values and
`Sup_{s'}`. -/
def regret (v : N → A → ℚ) (n : N) (a : A) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty (v n) - v n a

/-- `regret v n a` is nonnegative. -/
theorem regret_nonneg (v : N → A → ℚ) (n : N) (a : A) : 0 ≤ regret v n a :=
  sub_nonneg.2 (Finset.le_sup' (v n) (Finset.mem_univ a))

/-- At each state `n`, some alternative has regret `0`. -/
theorem exists_regret_eq_zero (v : N → A → ℚ) (n : N) : ∃ a, regret v n a = 0 := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (v n)
  exact ⟨a, sub_eq_zero.2 ha⟩

variable [Fintype N] [Nonempty N]

/-- The greatest regret of the alternative `a` over the states. -/
def maxRegret (v : N → A → ℚ) (a : A) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty fun n => regret v n a

/-- The least over the states `n` of `v n a` minus the greatest of the `v n a'` is
`-maxRegret v a` (Milnor 1954, §1 (p. 2), printed page 50; Radner–Marschak 1954, eq. (3) (p. 14),
(p. 15), printed pages 62 and 63). The statement has the equality, up to the sign, of the value
that Milnor's Savage criterion maximizes and of the value that Radner–Marschak's criterion
minimizes; Milnor's page has "choose a row [or mixture of rows] for which `Min_j r_ij` … is
maximized", for the negative regret `r_ij = a_ij − Max_k a_kj`, and Radner–Marschak's pages have
"Choose that strategy which minimizes `Sup_n R(s,n)`" (p. 14), for
`R(s,n) = Sup_{s'} U(s',n) − U(s,n)` (p. 15). The statement has a
table `v : N → A → ℚ`, with the state first; Milnor's page has a matrix whose row is the choice of
the player and whose column is the state of Nature, and Radner–Marschak's page has `U(s,n)`, with
the strategy `s` first. The statement has values in `ℚ` and the least and the greatest over
finite nonempty types; the pages have real values, and Radner–Marschak's page has `Sup_n` and
`Sup_{s'}`. -/
theorem inf'_sub_sup'_eq_neg_maxRegret (v : N → A → ℚ) (a : A) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun n => v n a - Finset.univ.sup' Finset.univ_nonempty (v n)) =
      -maxRegret v a := by
  refine le_antisymm (le_neg.2 (Finset.sup'_le _ _ fun n _ => ?_))
    (Finset.le_inf' _ _ fun n _ => ?_)
  · rw [le_neg, regret, neg_sub]
    exact Finset.inf'_le _ (Finset.mem_univ n)
  · rw [← neg_sub, neg_le_neg_iff]
    exact Finset.le_sup' (fun n => regret v n a) (Finset.mem_univ n)

end Regret

section Maximisers

variable [Fintype A]

/-- The alternatives with the greatest value of `s`: the `a` with `s a' ≤ s a` for each `a'`. -/
def maximisers (s : A → ℚ) : Finset A :=
  Finset.univ.filter fun a => ∀ a', s a' ≤ s a

/-- The alternatives with the least value of `s`: the `a` with `s a ≤ s a'` for each `a'`. -/
def minimisers (s : A → ℚ) : Finset A :=
  Finset.univ.filter fun a => ∀ a', s a ≤ s a'

/-- `a` is in `maximisers s` if and only if `s a' ≤ s a` for each `a'`. -/
theorem mem_maximisers (s : A → ℚ) (a : A) : a ∈ maximisers s ↔ ∀ a', s a' ≤ s a := by
  simp [maximisers]

/-- `a` is in `minimisers s` if and only if `s a ≤ s a'` for each `a'`. -/
theorem mem_minimisers (s : A → ℚ) (a : A) : a ∈ minimisers s ↔ ∀ a', s a ≤ s a' := by
  simp [minimisers]

/-- On a finite nonempty `A`, `maximisers s` is nonempty. -/
theorem maximisers_nonempty [Nonempty A] (s : A → ℚ) : (maximisers s).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  exact ⟨a, (mem_maximisers s a).2 fun a' => ha a' (Finset.mem_univ a')⟩

/-- On a finite nonempty `A`, `minimisers s` is nonempty. -/
theorem minimisers_nonempty [Nonempty A] (s : A → ℚ) : (minimisers s).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
  exact ⟨a, (mem_minimisers s a).2 fun a' => ha a' (Finset.mem_univ a')⟩

end Maximisers

/-- The table on the states `Fin 4` and the alternatives `Fin 4` whose values of the alternatives
`0`, `1`, `2` and `3` over the states are `(2, 2, 0, 1)`, `(1, 1, 1, 1)`, `(0, 4, 0, 0)` and
`(1, 3, 0, 0)`: the four rows of the matrix of the example of Milnor 1954, §1 (p. 2), printed
page 50. -/
def milnorTable : Fin 4 → Fin 4 → ℚ :=
  fun n a => ![![2, 2, 0, 1], ![1, 1, 1, 1], ![0, 4, 0, 0], ![1, 3, 0, 0]] a n

-- WITNESS: none (step of maximisers_worst_milnorTable; witnessed through it)
/-- On `milnorTable`, each alternative has `worst` at most that of the alternative `1`, and an
alternative with the same `worst` is `1`. -/
theorem worst_milnorTable_le_and_unique :
    (∀ a, worst milnorTable a ≤ worst milnorTable 1) ∧
      ∀ a, worst milnorTable a = worst milnorTable 1 → a = 1 := by
  decide

-- WITNESS: none (step of maximisers_hurwicz_milnorTable, maximisers_hurwicz_quarter_milnorTable)
/-- On `milnorTable`, `hurwicz α` of the alternatives `0`, `1`, `2` and `3` is `2 * α`, `1`,
`4 * α` and `3 * α`. -/
theorem hurwicz_milnorTable (α : ℚ) (a : Fin 4) :
    hurwicz α milnorTable a = ![2 * α, 1, 4 * α, 3 * α] a := by
  have hb : ∀ a, best milnorTable a = ![2, 1, 4, 3] a := by decide
  have hw : ∀ a, worst milnorTable a = ![0, 1, 0, 0] a := by decide
  rw [hurwicz, hb, hw]
  revert a
  simp [Fin.forall_fin_succ, mul_comm]

-- WITNESS: none (step of maximisers_hurwicz_milnorTable; witnessed through it)
/-- On `milnorTable` and for `1 / 4 < α`, each alternative has `hurwicz α` at most that of the
alternative `2`, and an alternative with the same `hurwicz α` is `2`. -/
theorem hurwicz_milnorTable_le_and_unique {α : ℚ} (hα : 1 / 4 < α) :
    (∀ a, hurwicz α milnorTable a ≤ hurwicz α milnorTable 2) ∧
      ∀ a, hurwicz α milnorTable a = hurwicz α milnorTable 2 → a = 2 := by
  have h₀ : 0 < α := lt_trans (by norm_num) hα
  have h2 : 2 * α ≤ 4 * α := by linarith
  have h3 : 3 * α ≤ 4 * α := by linarith
  have h1 : 1 < 4 * α := by linarith
  simp [hurwicz_milnorTable, Fin.forall_fin_succ, h₀.ne', h2, h3, h1.le, h1.ne]

-- WITNESS: none (step of minimisers_maxRegret_milnorTable; witnessed through it)
/-- On `milnorTable`, each alternative has `maxRegret` at least that of the alternative `3`, and
an alternative with the same `maxRegret` is `3`. -/
theorem maxRegret_milnorTable_le_and_unique :
    (∀ a, maxRegret milnorTable 3 ≤ maxRegret milnorTable a) ∧
      ∀ a, maxRegret milnorTable a = maxRegret milnorTable 3 → a = 3 := by
  have hcol : ∀ n, Finset.univ.sup' Finset.univ_nonempty (milnorTable n) = ![2, 4, 1, 1] n := by
    decide
  have hreg : ∀ n a, regret milnorTable n a =
      ![![0, 2, 1, 0], ![1, 3, 0, 0], ![2, 0, 1, 1], ![1, 1, 1, 1]] a n := by
    intro n a
    rw [regret, hcol]
    revert n a
    norm_num [Fin.forall_fin_succ, milnorTable]
  simp only [maxRegret, hreg]
  decide

/-- On `milnorTable`, the set of the alternatives with the greatest `worst` is `{1}` (Milnor 1954,
§1 (p. 2), printed page 50). The statement has the set of the maximisers of `worst` equal to one
alternative; the page has the row `(1 1 1 1)` as "the preferred row" under the Wald criterion,
and "choose a row for which `Min_j a_ij` is maximized". The statement has the alternative `a`
with the values of the row `a` of the page's matrix, numbered from `0`, and the state first; the
page has a matrix whose row is the choice of the player and whose column is the state of Nature.
The statement has no mixture of alternatives; the page has the criterion also for a probability
mixture of the rows. The statement is for one criterion; the page's example has four rows, one
for each of the Laplace, the Wald, the Hurwicz and the Savage criterion. -/
theorem maximisers_worst_milnorTable : maximisers (worst milnorTable) = {1} := by
  ext a
  rw [mem_maximisers, Finset.mem_singleton]
  obtain ⟨hle, huniq⟩ := worst_milnorTable_le_and_unique
  exact ⟨fun h => huniq a (le_antisymm (hle a) (h 1)), fun h => h ▸ hle⟩

/-- On `milnorTable` and for `1 / 4 < α`, the set of the alternatives with the greatest
`hurwicz α` is `{2}` (Milnor 1954, §1 (p. 2), printed page 50). The statement has `1 / 4 < α` and
no upper bound on `α`, for `α : ℚ`; the page has "Hurwicz (for `α > 1/4`)", for a real constant
`0 ≤ α ≤ 1`. The
statement has the set of the maximisers of `hurwicz α` equal to one alternative; the page has the
row `(0 4 0 0)` as "the preferred row" under the Hurwicz criterion, and "Choose a row [or
probability mixture of rows] for which `αA + (1−α)a` is maximized". The statement has the
alternative `a` with the values of the row `a` of the page's matrix, numbered from `0`, and the
state first; the page has a matrix whose row is the choice of the player and whose column is the
state of Nature. The statement has no mixture of alternatives; the page has the criterion also
for a probability mixture of the rows. The statement is for one criterion; the page's example has
four rows, one for each of the Laplace, the Wald, the Hurwicz and the Savage criterion. -/
theorem maximisers_hurwicz_milnorTable {α : ℚ} (hα : 1 / 4 < α) :
    maximisers (hurwicz α milnorTable) = {2} := by
  ext a
  rw [mem_maximisers, Finset.mem_singleton]
  obtain ⟨hle, huniq⟩ := hurwicz_milnorTable_le_and_unique hα
  exact ⟨fun h => huniq a (le_antisymm (hle a) (h 2)), fun h => h ▸ hle⟩

/-- On `milnorTable`, the set of the alternatives with the greatest `hurwicz (1 / 4)` is
`{1, 2}`: at `α = 1 / 4` the alternatives `1` and `2` tie, and `maximisers_hurwicz_milnorTable`
fails without its strict inequality. -/
theorem maximisers_hurwicz_quarter_milnorTable :
    maximisers (hurwicz (1 / 4) milnorTable) = {1, 2} := by
  ext a
  rw [mem_maximisers]
  simp only [hurwicz_milnorTable]
  revert a
  norm_num [Fin.forall_fin_succ]

/-- On `milnorTable`, the set of the alternatives with the least `maxRegret` is `{3}` (Milnor
1954, §1 (p. 2), printed page 50). The statement has the set of the minimisers of `maxRegret`
equal to one alternative; the page has the row `(1 3 0 0)` as "the preferred row" under the
Savage criterion, and "choose a row [or mixture of rows] for which `Min_j r_ij` … is maximized",
for the negative regret `r_ij = a_ij − Max_k a_kj`. The statement has the alternative `a` with
the values of the row `a` of the page's matrix, numbered from `0`, and the state first; the page
has a matrix whose row is the choice of the player and whose column is the state of Nature. The
statement has no mixture of alternatives; the page has the criterion also for a mixture of the
rows. The statement is for one criterion; the page's example has four rows, one for each of the
Laplace, the Wald, the Hurwicz and the Savage criterion. -/
theorem minimisers_maxRegret_milnorTable : minimisers (maxRegret milnorTable) = {3} := by
  ext a
  rw [mem_minimisers, Finset.mem_singleton]
  obtain ⟨hle, huniq⟩ := maxRegret_milnorTable_le_and_unique
  exact ⟨fun h => huniq a (le_antisymm (h 3) (hle a)), fun h => h ▸ hle⟩

end Decision
