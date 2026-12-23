/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Decision.Rules
meta import Peluang.Decision.Rules
import PeluangLint

/-!
# Tests for `Peluang.Decision.Rules`

Each definition unfolded by `rfl`, each theorem applied at variables, instance search for the
`DecidablePred` instances that `maximisers` and `minimisers` use, and values on `milnorTable` by
`#guard`: the maximisers of `worst`, of `hurwicz (1 / 2)` and of `hurwicz (1 / 4)`, and the
minimisers of `maxRegret`.
-/

public section

namespace Decision

variable {N A : Type*}

section Hurwicz

variable [Fintype N] [Nonempty N]

example (v : N → A → ℚ) (a : A) :
    worst v a = Finset.univ.inf' Finset.univ_nonempty fun n => v n a :=
  rfl

example (v : N → A → ℚ) (a : A) :
    best v a = Finset.univ.sup' Finset.univ_nonempty fun n => v n a :=
  rfl

example (α : ℚ) (v : N → A → ℚ) (a : A) :
    hurwicz α v a = α * best v a + (1 - α) * worst v a :=
  rfl

example (v : N → A → ℚ) (a : A) : hurwicz 0 v a = worst v a :=
  hurwicz_zero v a

example (v : N → A → ℚ) (a : A) : hurwicz 1 v a = best v a :=
  hurwicz_one v a

example (v : N → A → ℚ) (a : A) : worst v a ≤ best v a :=
  worst_le_best v a

example {α : ℚ} (h₀ : 0 ≤ α) (v : N → A → ℚ) (a : A) : worst v a ≤ hurwicz α v a :=
  worst_le_hurwicz h₀ v a

example {α : ℚ} (h₁ : α ≤ 1) (v : N → A → ℚ) (a : A) : hurwicz α v a ≤ best v a :=
  hurwicz_le_best h₁ v a

end Hurwicz

section Regret

variable [Fintype A] [Nonempty A]

example (v : N → A → ℚ) (n : N) (a : A) :
    regret v n a = Finset.univ.sup' Finset.univ_nonempty (v n) - v n a :=
  rfl

example (v : N → A → ℚ) (n : N) (a : A) : 0 ≤ regret v n a :=
  regret_nonneg v n a

example (v : N → A → ℚ) (n : N) : ∃ a, regret v n a = 0 :=
  exists_regret_eq_zero v n

variable [Fintype N] [Nonempty N]

example (v : N → A → ℚ) (a : A) :
    maxRegret v a = Finset.univ.sup' Finset.univ_nonempty fun n => regret v n a :=
  rfl

example (v : N → A → ℚ) (a : A) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun n => v n a - Finset.univ.sup' Finset.univ_nonempty (v n)) =
      -maxRegret v a :=
  inf'_sub_sup'_eq_neg_maxRegret v a

end Regret

section Maximisers

variable [Fintype A]

example (s : A → ℚ) : DecidablePred fun a => ∀ a', s a' ≤ s a :=
  inferInstance

example (s : A → ℚ) : DecidablePred fun a => ∀ a', s a ≤ s a' :=
  inferInstance

example (s : A → ℚ) : maximisers s = Finset.univ.filter fun a => ∀ a', s a' ≤ s a :=
  rfl

example (s : A → ℚ) : minimisers s = Finset.univ.filter fun a => ∀ a', s a ≤ s a' :=
  rfl

example (s : A → ℚ) (a : A) : a ∈ maximisers s ↔ ∀ a', s a' ≤ s a :=
  mem_maximisers s a

example (s : A → ℚ) (a : A) : a ∈ minimisers s ↔ ∀ a', s a ≤ s a' :=
  mem_minimisers s a

example [Nonempty A] (s : A → ℚ) : (maximisers s).Nonempty :=
  maximisers_nonempty s

example [Nonempty A] (s : A → ℚ) : (minimisers s).Nonempty :=
  minimisers_nonempty s

end Maximisers

example :
    milnorTable = fun n a => ![![2, 2, 0, 1], ![1, 1, 1, 1], ![0, 4, 0, 0], ![1, 3, 0, 0]] a n :=
  rfl

example :
    (∀ a, worst milnorTable a ≤ worst milnorTable 1) ∧
      ∀ a, worst milnorTable a = worst milnorTable 1 → a = 1 :=
  worst_milnorTable_le_and_unique

example (α : ℚ) (a : Fin 4) : hurwicz α milnorTable a = ![2 * α, 1, 4 * α, 3 * α] a :=
  hurwicz_milnorTable α a

example {α : ℚ} (hα : 1 / 4 < α) :
    (∀ a, hurwicz α milnorTable a ≤ hurwicz α milnorTable 2) ∧
      ∀ a, hurwicz α milnorTable a = hurwicz α milnorTable 2 → a = 2 :=
  hurwicz_milnorTable_le_and_unique hα

example :
    (∀ a, maxRegret milnorTable 3 ≤ maxRegret milnorTable a) ∧
      ∀ a, maxRegret milnorTable a = maxRegret milnorTable 3 → a = 3 :=
  maxRegret_milnorTable_le_and_unique

example : maximisers (worst milnorTable) = {1} :=
  maximisers_worst_milnorTable

example {α : ℚ} (hα : 1 / 4 < α) : maximisers (hurwicz α milnorTable) = {2} :=
  maximisers_hurwicz_milnorTable hα

example : maximisers (hurwicz (1 / 4) milnorTable) = {1, 2} :=
  maximisers_hurwicz_quarter_milnorTable

example : minimisers (maxRegret milnorTable) = {3} :=
  minimisers_maxRegret_milnorTable

set_option linter.hashCommand false in
#guard maximisers (worst milnorTable) = {1}

set_option linter.hashCommand false in
#guard maximisers (hurwicz (1 / 2) milnorTable) = {2}

set_option linter.hashCommand false in
#guard maximisers (hurwicz (1 / 4) milnorTable) = {1, 2}

set_option linter.hashCommand false in
#guard minimisers (maxRegret milnorTable) = {3}

end Decision
