/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Rollout
import PeluangLint

/-!
# Tests for `Peluang.Rollout`

Each `simp` lemma on its own statement and its failure without that lemma, each theorem applied at
variables, `getElem?_trajectory` at the list `[f, g]` and each index `0`, `1` and `2`, the entry
`none` of that trajectory at index `3`, and the entry `none` of a trajectory at each index past
the length of the list.
-/

public section

universe v u

namespace CategoryTheory

section Category

variable {C : Type u} [Category.{v} C]

example {I X : C} (s : I ⟶ X) : rollout s [] = s := by
  simp

example {I X : C} (s : I ⟶ X) : rollout s [] = s := by
  fail_if_success simp [-rollout_nil]
  simp

example {I X : C} (s : I ⟶ X) (f : X ⟶ X) (fs : List (X ⟶ X)) :
    rollout s (f :: fs) = rollout (s ≫ f) fs := by
  simp

example {I X : C} (s : I ⟶ X) (f : X ⟶ X) (fs : List (X ⟶ X)) :
    rollout s (f :: fs) = rollout (s ≫ f) fs := by
  fail_if_success simp [-rollout_cons]
  simp

example {I X : C} (s : I ⟶ X) (fs : List (X ⟶ X)) (g : X ⟶ X) :
    rollout s (fs ++ [g]) = rollout s fs ≫ g := by
  simp

example {I X : C} (s : I ⟶ X) (fs : List (X ⟶ X)) (g : X ⟶ X) :
    rollout s (fs ++ [g]) = rollout s fs ≫ g := by
  fail_if_success simp [-rollout_concat]
  simp

example {I X : C} (s : I ⟶ X) (f g : X ⟶ X) : rollout s [f, g] = (s ≫ f) ≫ g := by
  simp

example {I X : C} (s : I ⟶ X) (fs gs : List (X ⟶ X)) :
    rollout s (fs ++ gs) = rollout (rollout s fs) gs :=
  rollout_append s fs gs

example {I X : C} (s : I ⟶ X) (fs : List (X ⟶ X)) (g : X ⟶ X) :
    rollout s (fs ++ [g]) = rollout s fs ≫ g :=
  rollout_concat s fs g

example {J I X : C} (t : J ⟶ I) (s : I ⟶ X) (fs : List (X ⟶ X)) :
    rollout (t ≫ s) fs = t ≫ rollout s fs :=
  comp_rollout t s fs

example {I X : C} (s : I ⟶ X) : trajectory s [] = [s] :=
  trajectory_nil s

example {I X : C} (s : I ⟶ X) (f : X ⟶ X) (fs : List (X ⟶ X)) :
    trajectory s (f :: fs) = s :: trajectory (s ≫ f) fs :=
  trajectory_cons s f fs

example {I X : C} (s : I ⟶ X) (fs : List (X ⟶ X)) : (trajectory s fs).length = fs.length + 1 :=
  length_trajectory s fs

example {I X : C} (s : I ⟶ X) (fs : List (X ⟶ X)) (i : ℕ) (hi : i ≤ fs.length) :
    (trajectory s fs)[i]? = some (rollout s (fs.take i)) :=
  getElem?_trajectory s fs i hi

example {I X : C} (s : I ⟶ X) (f g : X ⟶ X) : (trajectory s [f, g])[0]? = some s :=
  getElem?_trajectory s [f, g] 0 (Nat.zero_le _)

example {I X : C} (s : I ⟶ X) (f g : X ⟶ X) : (trajectory s [f, g])[1]? = some (s ≫ f) :=
  getElem?_trajectory s [f, g] 1 (Nat.le_succ 1)

example {I X : C} (s : I ⟶ X) (f g : X ⟶ X) :
    (trajectory s [f, g])[2]? = some ((s ≫ f) ≫ g) :=
  getElem?_trajectory s [f, g] 2 (Nat.le_refl 2)

example {I X : C} (s : I ⟶ X) (f g : X ⟶ X) : (trajectory s [f, g])[3]? = none := by
  rw [List.getElem?_eq_none]
  rw [length_trajectory]
  exact Nat.le_refl 3

example {I X : C} (s : I ⟶ X) (fs : List (X ⟶ X)) (i : ℕ) (hi : fs.length < i) :
    (trajectory s fs)[i]? = none := by
  rw [List.getElem?_eq_none]
  rw [length_trajectory]
  exact hi

end Category

section MonoidalCategory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

example {I I' X X' : C} (s : I ⟶ X) (s' : I' ⟶ X') (ps : List ((X ⟶ X) × (X' ⟶ X'))) :
    rollout (s ⊗ₘ s') (ps.map fun p => p.1 ⊗ₘ p.2) =
      rollout s (ps.map _root_.Prod.fst) ⊗ₘ rollout s' (ps.map _root_.Prod.snd) :=
  rollout_tensorHom_map s s' ps

example {I I' X X' : C} (s : I ⟶ X) (s' : I' ⟶ X') (f : X ⟶ X) (f' : X' ⟶ X') :
    rollout (s ⊗ₘ s') [f ⊗ₘ f'] = rollout s [f] ⊗ₘ rollout s' [f'] :=
  rollout_tensorHom_map s s' [(f, f')]

example {X X' : C} (s : 𝟙_ C ⟶ X) (s' : 𝟙_ C ⟶ X') (ps : List ((X ⟶ X) × (X' ⟶ X'))) :
    rollout ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ s')) (ps.map fun p => p.1 ⊗ₘ p.2) =
      (λ_ (𝟙_ C)).inv ≫
        (rollout s (ps.map _root_.Prod.fst) ⊗ₘ rollout s' (ps.map _root_.Prod.snd)) :=
  rollout_leftUnitor_inv_comp_tensorHom s s' ps

end MonoidalCategory

end CategoryTheory
