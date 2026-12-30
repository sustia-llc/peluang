/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.CausalSoundness
import PeluangLint

/-!
# Tests for `Peluang.Diagram.CausalSoundness`

Each theorem of the file applied at variables. `IsCausalModel.displaysCondIndepAsym_interp`,
`Compatible.displaysCondIndepAt_of_isCausalModel` and
`ClassicalDSeparates.displaysCondIndepState_interp` at `collider` with `X = {X}`, `Y = {Y}` and
`Z = ∅`, where the marginal at `{X, Y}` has neither the box `2` nor the box `3`, with their
hypotheses by `decide`. The signature of the second has the wires and the boxes of `collider` as its
types, and it has an assignment in each Markov category.
-/

public section

universe v u

namespace CategoryTheory.GsDiagram

open MonoidalCategory CopyDiscardCategory ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

section Interp

variable {W B : Type*} [DecidableEq W] {φ : GsDiagram W B} {X Z Y : Finset W}

example [CopyDiscardCategory C] [HasConditionals C] (ob : W → C)
    (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))
    (hd : φ.DSeparates X Y Z) (hφ : φ.IsGsDiagram) (hZ : ∀ w ∈ Z, w ∈ φ.outs)
    (hi : ∀ w ∈ φ.ins, w ∈ Y ∪ Z)
    (hm : ∀ (b) (hb : b ∈ φ.boxes), b ∉ (φ.marginal (X ∪ Y ∪ Z)).boxes →
      mor b hb ≫ ε[_] = ε[_]) :
    DisplaysCondIndepAsym (φ.interp ob mor hφ ≫ sel3W ob φ.outs X Z Y) :=
  hd.displaysCondIndepAsym_interp_of_discard ob mor hφ hZ hi hm

variable [MarkovCategory C] [HasConditionals C] (ob : W → C)
  (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))

example (hφ : φ.IsCausalModel) (hV : X ∪ Y ∪ Z ⊆ φ.outs.toFinset) (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hi : ∀ w ∈ φ.ins, w ∈ Y ∪ Z)
    (hd : φ.DSeparates X Y Z) :
    DisplaysCondIndepAsym (φ.interp ob mor hφ.1 ≫ sel3W ob φ.outs X Z Y) :=
  hφ.displaysCondIndepAsym_interp ob mor hV hXY hXZ hYZ hi hd

example [Fintype W] (hc : φ.ClassicalDSeparates X Y Z) (hφ : φ.IsDagModel)
    (hV : X ∪ Y ∪ Z ⊆ φ.outs.toFinset) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (k : 𝟙_ C ⟶ wireTensor ob φ.ins) :
    DisplaysCondIndepState (k ≫ φ.interp ob mor hφ.1.1.1 ≫ sel3W ob φ.outs X Z Y) :=
  hc.displaysCondIndepState_comp_interp ob mor hφ hV hXZ hYZ k

example [Fintype W] (hc : φ.ClassicalDSeparates X Y Z) (hφ : φ.IsDagModel)
    (hV : X ∪ Y ∪ Z ⊆ φ.outs.toFinset) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    DisplaysCondIndepState (X := wireTensor ob (φ.outs.filter (· ∈ X)))
      (eqToHom (congrArg (wireTensor ob) hφ.2.1.symm) ≫ φ.interp ob mor hφ.1.1.1 ≫
        sel3W ob φ.outs X Z Y) :=
  hc.displaysCondIndepState_interp ob mor hφ hV hXZ hYZ

end Interp

section Compatible

variable {W B : Type*} [DecidableEq W] {φ : GsDiagram W B} {S T : Type*} {Sg : Signature S T}

example [MarkovCategory C] [HasConditionals C] {L : φ.Labeling Sg} (hφ : φ.IsCausalModel)
    {Ws Vs : List C} {f : tensorList Ws ⟶ tensorList Vs} (hf : Compatible L hφ.1 f)
    {X Z Y : Finset W} (hV : X ∪ Y ∪ Z ⊆ φ.outs.toFinset) (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hi : ∀ w ∈ φ.ins, w ∈ Y ∪ Z)
    (hd : φ.DSeparates X Y Z) :
    DisplaysCondIndepAt f (filterPos φ.outs X hf.length_eq) (filterPos φ.outs Z hf.length_eq)
      (filterPos φ.outs Y hf.length_eq) :=
  hf.displaysCondIndepAt_of_isCausalModel hφ hV hXY hXZ hYZ hi hd

end Compatible

/-! ### `collider` -/

example : (collider.marginal ({0} ∪ {1} ∪ ∅)).boxes = {0, 1} := by
  decide

variable [MarkovCategory C]

example : Nonempty (Assignment (⟨collider.inp, collider.out⟩ : Signature (Fin 4) (Fin 4)) C) :=
  ⟨{ obj := fun _ => 𝟙_ C
     hom := fun
      | 0 => (ρ_ (𝟙_ C)).inv
      | 1 => (ρ_ (𝟙_ C)).inv
      | 2 => (ε[𝟙_ C ⊗ 𝟙_ C ⊗ 𝟙_ C] ≫ (ρ_ (𝟙_ C)).inv : 𝟙_ C ⊗ 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C)
      | 3 => 𝟙 (𝟙_ C ⊗ 𝟙_ C) }⟩

variable [HasConditionals C]

example (ob : Fin 4 → C) (mor : ∀ b ∈ collider.boxes,
      (wireTensor ob (collider.inp b) ⟶ wireTensor ob (collider.out b))) :
    DisplaysCondIndepAsym (collider.interp ob mor collider_isCausalModel.1 ≫
      sel3W ob collider.outs {0} ∅ {1}) :=
  collider_isCausalModel.displaysCondIndepAsym_interp ob mor (by decide) (by decide) (by decide)
    (by decide) (by decide) collider_dSeparates_empty

example (F : Assignment (⟨collider.inp, collider.out⟩ : Signature (Fin 4) (Fin 4)) C)
    (L : collider.Labeling (⟨collider.inp, collider.out⟩ : Signature (Fin 4) (Fin 4)))
    (hL : L = ⟨id, id, fun _ _ => List.map_id _, fun _ _ => List.map_id _⟩) :
    DisplaysCondIndepAt (collider.interp _ (F.boxHom L) collider_isCausalModel.1)
      (filterPos collider.outs {0} (List.length_map _))
      (filterPos collider.outs ∅ (List.length_map _))
      (filterPos collider.outs {1} (List.length_map _)) := by
  subst hL
  exact Compatible.displaysCondIndepAt_of_isCausalModel collider_isCausalModel
    ⟨F, rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩ (by decide) (by decide)
    (by decide) (by decide) (by decide) collider_dSeparates_empty

example (ob : Fin 4 → C) (mor : ∀ b ∈ collider.boxes,
      (wireTensor ob (collider.inp b) ⟶ wireTensor ob (collider.out b)))
    (hφ : collider.IsDagModel) :
    DisplaysCondIndepState (X := wireTensor ob (collider.outs.filter (· ∈ ({0} : Finset (Fin 4)))))
      (eqToHom (congrArg (wireTensor ob) hφ.2.1.symm) ≫ collider.interp ob mor hφ.1.1.1 ≫
        sel3W ob collider.outs {0} ∅ {1}) :=
  collider_classicalDSeparates_empty.displaysCondIndepState_interp ob mor hφ (by decide)
    (by decide) (by decide)

example : collider.IsDagModel := by
  decide

end CategoryTheory.GsDiagram
