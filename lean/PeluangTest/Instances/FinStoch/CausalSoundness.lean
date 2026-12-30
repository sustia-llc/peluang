/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.FinStoch.CausalSoundness
import PeluangLint

/-!
# Tests for `Peluang.Instances.FinStoch.CausalSoundness`

`forkPair` and `forkPairMor` unfold to their definitions, and each theorem of the file is applied at
variables or at its statement. In `forkPair`, `∅` does not d-separate `X` and `Y`. With `Z` in the
global outputs, the interpretation of `fork` at the same morphisms displays `X ⊥ Y | Z`.
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory ComonObj CopyDiscardCategory GsDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

example [CopyDiscardCategory C] (ob : Fin 3 → C)
    (f₀ : wireTensor ob [] ⟶ wireTensor ob [1]) (f₁ : wireTensor ob [1] ⟶ wireTensor ob [0])
    (f₂ : wireTensor ob [1] ⟶ wireTensor ob [2]) [Deterministic f₁] [Deterministic f₂] :
    (boxStep ob (ws := []) (us := [1]) (posSel ob (fun _ => id) ≫ f₀) ≫
      boxStep ob (ws := [1]) (us := [0]) (posSel ob (fun _ => id) ≫ f₁) ≫
        boxStep ob (ws := [1] ++ [0]) (us := [2])
          (posSel ob (fun _ hv => List.mem_append_left _ hv) ≫ f₂) ≫
          posSel ob (ws := ([1] ++ [0]) ++ [2]) (vs := [0, 2]) (by decide)) ≫
      copyPair (posSel ob (vs := [0]) (by decide))
        (copyPair (posSel ob (vs := []) (by decide)) (posSel ob (vs := [2]) (by decide))) =
      f₀ ≫ copyPair f₁ (copyPair ε[_] f₂) :=
  forkPair_steps ob f₀ f₁ f₂

example [MarkovCategory C] [HasConditionals C] {V T : C} (r : T ≅ V) [Deterministic r.hom]
    (p : 𝟙_ C ⟶ V)
    (h : DisplaysCondIndepAsym ((p ≫ r.inv) ≫ copyPair (𝟙 T) (copyPair ε[T] (𝟙 T)))) :
    DisplaysIndep (p ≫ Δ[V]) :=
  MarkovCategory.displaysIndep_copy_of_displaysCondIndepAsym r p h

/-! ### `forkPair` -/

example : forkPair = { fork with outs := [0, 2] } := rfl

example : forkPair.IsCausalModel ∧ forkPair.ins = [] ∧ forkPair.DSeparates {0} {2} {1} ∧
    forkPair.outs.filter (· ∈ ({1} : Finset (Fin 3))) = [] :=
  forkPair_dSeparates

example : ¬ forkPair.DSeparates {0} {2} ∅ := by
  decide

example {V : C} (p : 𝟙_ C ⟶ V) (h : 0 ∈ forkPair.boxes) :
    forkPairMor p 0 h = p ≫ (ρ_ V).inv :=
  rfl

example {V : C} (p : 𝟙_ C ⟶ V) (h : 1 ∈ forkPair.boxes) (h' : 2 ∈ forkPair.boxes) :
    forkPairMor p 1 h = 𝟙 (V ⊗ 𝟙_ C) ∧ forkPairMor p 2 h' = 𝟙 (V ⊗ 𝟙_ C) :=
  ⟨rfl, rfl⟩

example [MarkovCategory C] [HasConditionals C] {V : C} (p : 𝟙_ C ⟶ V)
    (h : DisplaysCondIndepAsym
      (forkPair.interp (fun _ => V) (forkPairMor p) forkPair_dSeparates.1.1 ≫
        sel3W (fun _ => V) forkPair.outs {0} {1} {2})) :
    DisplaysIndep (p ≫ Δ[V]) :=
  displaysIndep_copy_of_forkPair p h

end CategoryTheory

namespace FinStoch

open CategoryTheory MonoidalCategory CopyDiscardCategory GsDiagram

example : ¬ DisplaysCondIndepAsym
    (forkPair.interp (fun _ => boolObj) (forkPairMor bernoulli) forkPair_dSeparates.1.1 ≫
      sel3W (fun _ => boolObj) forkPair.outs {0} {1} {2}) :=
  not_displaysCondIndepAsym_forkPair

example : ∃ (φ : GsDiagram (Fin 3) (Fin 3)) (ob : Fin 3 → FinStoch)
    (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))
    (hφ : φ.IsCausalModel) (X Z Y : Finset (Fin 3)), X ∪ Y ⊆ φ.outs.toFinset ∧ Disjoint X Y ∧
      Disjoint X Z ∧ Disjoint Y Z ∧ (∀ w ∈ φ.ins, w ∈ Y ∪ Z) ∧ φ.DSeparates X Y Z ∧
        ¬ DisplaysCondIndepAsym (φ.interp ob mor hφ.1 ≫ sel3W ob φ.outs X Z Y) :=
  exists_dSeparates_not_displaysCondIndepAsym_interp

example : DisplaysCondIndepAsym
    (fork.interp (fun _ => boolObj) (forkPairMor bernoulli) fork_isCausalModel.1 ≫
      sel3W (fun _ => boolObj) fork.outs {0} {1} {2}) :=
  fork_isCausalModel.displaysCondIndepAsym_interp _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide) fork_dSeparates

end FinStoch
