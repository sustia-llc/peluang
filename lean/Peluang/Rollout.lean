/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The rollout of a list of endomorphisms

## Main definitions

* `CategoryTheory.rollout` - the composite of a morphism `s : I ⟶ X` with the endomorphisms of a
  list, in the order of the list.
* `CategoryTheory.trajectory` - the list of the rollouts of the prefixes of a list.

## Main results

* `CategoryTheory.rollout_append`, `CategoryTheory.rollout_concat` - the rollout of `fs ++ gs`
  and of `fs ++ [g]`.
* `CategoryTheory.comp_rollout` - the rollout from `t ≫ s`.
* `CategoryTheory.getElem?_trajectory` - entry `i` of a trajectory, for `i ≤ fs.length`.
* `CategoryTheory.rollout_tensorHom_map` - in a monoidal category, the rollout of a list of
  tensors from `s ⊗ₘ s'`.
* `CategoryTheory.rollout_leftUnitor_inv_comp_tensorHom` - the same from
  `(λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ s')`, for two morphisms `s` and `s'` out of the unit.

## References

* [Fritz, Klingler, McNeely, Shah-Mohammed, Wang, *Hidden Markov models and the Bayes filter in
  categorical probability*][fritz_et_al_hmm], arXiv:2401.14669, Def. 3.2, Remark 3.5, Def. 3.8.
  In a Markov chain (Def. 3.2) whose state spaces are one object `X`, the initial distribution
  `f₀ : I ⟶ X` and the transition kernels `f₁, …, fₙ` are a start and a list of endomorphisms for
  `rollout`. Remark 3.5 and Def. 3.8 add a parameter object and observation kernels to such a
  chain. The rows of the theorems of this file in `THEOREM_MAP.md` have the anchor
  `no paper anchor`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

section Category

variable {C : Type u} [Category.{v} C]

/-- The composite `s ≫ f₁ ≫ ⋯ ≫ fₙ` of a morphism `s : I ⟶ X` with the endomorphisms of the list
`fs = [f₁, …, fₙ]` of `X`. -/
def rollout {I X : C} (s : I ⟶ X) (fs : List (X ⟶ X)) : I ⟶ X :=
  fs.foldl (· ≫ ·) s

-- WITNESS: none (unfolds rollout; witnessed through rollout_append)
/-- The rollout of the empty list from `s` is `s`. -/
@[simp]
theorem rollout_nil {I X : C} (s : I ⟶ X) : rollout s [] = s :=
  rfl

-- WITNESS: none (unfolds rollout; witnessed through rollout_append)
/-- The rollout of `f :: fs` from `s` is the rollout of `fs` from `s ≫ f`. -/
@[simp]
theorem rollout_cons {I X : C} (s : I ⟶ X) (f : X ⟶ X) (fs : List (X ⟶ X)) :
    rollout s (f :: fs) = rollout (s ≫ f) fs :=
  rfl

/-- The rollout of `fs ++ gs` from `s` is the rollout of `gs` from the rollout of `fs` from
`s`. -/
theorem rollout_append {I X : C} (s : I ⟶ X) (fs gs : List (X ⟶ X)) :
    rollout s (fs ++ gs) = rollout (rollout s fs) gs := by
  induction fs generalizing s with
  | nil => simp
  | cons f fs ih => simp [ih]

/-- The rollout of `fs ++ [g]` from `s` is the rollout of `fs` from `s`, followed by `g`. -/
@[simp]
theorem rollout_concat {I X : C} (s : I ⟶ X) (fs : List (X ⟶ X)) (g : X ⟶ X) :
    rollout s (fs ++ [g]) = rollout s fs ≫ g := by
  rw [rollout_append]
  rfl

/-- The rollout of `fs` from `t ≫ s` is `t` followed by the rollout of `fs` from `s`. -/
theorem comp_rollout {J I X : C} (t : J ⟶ I) (s : I ⟶ X) (fs : List (X ⟶ X)) :
    rollout (t ≫ s) fs = t ≫ rollout s fs := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih => simp [ih]

/-- The rollouts from `s : I ⟶ X` of the prefixes of the list `fs` of endomorphisms of `X`, by
increasing length, from the empty prefix to `fs`. -/
def trajectory {I X : C} (s : I ⟶ X) (fs : List (X ⟶ X)) : List (I ⟶ X) :=
  fs.scanl (· ≫ ·) s

-- WITNESS: none (unfolds trajectory; witnessed through getElem?_trajectory)
/-- The trajectory of the empty list from `s` is `[s]`. -/
theorem trajectory_nil {I X : C} (s : I ⟶ X) : trajectory s [] = [s] := by
  simp [trajectory]

-- WITNESS: none (unfolds trajectory; witnessed through getElem?_trajectory)
/-- The trajectory of `f :: fs` from `s` is `s` followed by the trajectory of `fs` from
`s ≫ f`. -/
theorem trajectory_cons {I X : C} (s : I ⟶ X) (f : X ⟶ X) (fs : List (X ⟶ X)) :
    trajectory s (f :: fs) = s :: trajectory (s ≫ f) fs := by
  simp [trajectory]

-- WITNESS: none (length step; witnessed through getElem?_trajectory)
/-- The length of the trajectory of `fs` is `fs.length + 1`. -/
theorem length_trajectory {I X : C} (s : I ⟶ X) (fs : List (X ⟶ X)) :
    (trajectory s fs).length = fs.length + 1 := by
  simp [trajectory]

/-- For `i ≤ fs.length`, entry `i` of the trajectory of `fs` from `s` is the rollout from `s` of
the first `i` endomorphisms of `fs`. -/
theorem getElem?_trajectory {I X : C} (s : I ⟶ X) (fs : List (X ⟶ X)) (i : ℕ)
    (hi : i ≤ fs.length) :
    (trajectory s fs)[i]? = some (rollout s (fs.take i)) := by
  induction fs generalizing s i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    simp [trajectory_nil]
  | cons f fs ih =>
    cases i with
    | zero => simp [trajectory_cons]
    | succ i => simpa [trajectory_cons] using ih (s ≫ f) i (by simpa using hi)

end Category

section MonoidalCategory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- For a list `ps` of pairs of endomorphisms of `X` and `X'`, the rollout from `s ⊗ₘ s'` of the
tensors of the pairs is the tensor of the rollout from `s` of the first components and the
rollout from `s'` of the second components. -/
theorem rollout_tensorHom_map {I I' X X' : C} (s : I ⟶ X) (s' : I' ⟶ X')
    (ps : List ((X ⟶ X) × (X' ⟶ X'))) :
    rollout (s ⊗ₘ s') (ps.map fun p => p.1 ⊗ₘ p.2) =
      rollout s (ps.map _root_.Prod.fst) ⊗ₘ rollout s' (ps.map _root_.Prod.snd) := by
  induction ps generalizing s s' with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, rollout_cons, tensorHom_comp_tensorHom, ih]

-- WITNESS: none (state form of rollout_tensorHom_map; witnessed through it)
/-- For `s : 𝟙_ C ⟶ X`, `s' : 𝟙_ C ⟶ X'` and a list `ps` of pairs of endomorphisms of `X` and
`X'`, the rollout from `(λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ s')` of the tensors of the pairs is
`(λ_ (𝟙_ C)).inv` followed by the tensor of the two rollouts of the components. -/
theorem rollout_leftUnitor_inv_comp_tensorHom {X X' : C} (s : 𝟙_ C ⟶ X) (s' : 𝟙_ C ⟶ X')
    (ps : List ((X ⟶ X) × (X' ⟶ X'))) :
    rollout ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ s')) (ps.map fun p => p.1 ⊗ₘ p.2) =
      (λ_ (𝟙_ C)).inv ≫
        (rollout s (ps.map _root_.Prod.fst) ⊗ₘ rollout s' (ps.map _root_.Prod.snd)) := by
  rw [comp_rollout, rollout_tensorHom_map]

end MonoidalCategory

end CategoryTheory
