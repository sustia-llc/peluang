/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.OneBox
import PeluangLint

/-!
# Tests for `Peluang.Diagram.OneBox`

`oneBox`, `oneBoxOb`, `oneBoxMor`, `oneBoxHom` and `oneBoxZIso` unfold to their definitions.
`Deterministic` of `(oneBoxZIso A Zc).hom` by instance search, at variables and at nested tensor
objects, and the failure of instance search at the composite that `(oneBoxZIso A Zc).hom` is. Each
theorem of the file applied at variables.
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory ComonObj CopyDiscardCategory GsDiagram

/-! ### The diagram -/

example : oneBox.inp = ![[0]] ∧ oneBox.out = ![[1, 2]] ∧ oneBox.ins = [0] ∧
    oneBox.outs = [0, 1, 2] :=
  ⟨rfl, rfl, rfl, rfl⟩

example : oneBox.IsPureBloom := isPureBloom_oneBox

example : oneBox.DSeparates {2} ∅ {0, 1} := oneBox_dSeparates

example : ∀ w ∈ oneBox.inp 0 ++ oneBox.out 0, w ∈ ({2} ∪ {0, 1} : Finset (Fin 3)) :=
  oneBox_ports_subset

example : ∀ w ∈ oneBox.ins, w ∈ (∅ ∪ {0, 1} : Finset (Fin 3)) := oneBox_ins_subset

example : oneBox.IsBoxOrder [0] := isBoxOrder_oneBox

example : oneBox.wires ⊆ ({2} ∪ ∅ ∪ {0, 1} : Finset (Fin 3)) := by
  decide

section CopyDiscard

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]
  {A Zc Xc : C}

example : oneBoxOb A Zc Xc = ![A, Zc, Xc] := rfl

example (m : A ⟶ Zc ⊗ Xc) (h : 0 ∈ oneBox.boxes) :
    oneBoxMor m 0 h = (ρ_ A).hom ≫ m ≫ Zc ◁ (ρ_ Xc).inv :=
  rfl

example (m : A ⟶ Zc ⊗ Xc) : oneBoxHom m = (ρ_ A).hom ≫ m ≫ Zc ◁ (ρ_ Xc).inv := rfl

example (m : A ⟶ Zc ⊗ Xc) (h : 0 ∈ oneBox.boxes) : oneBoxMor m 0 h = oneBoxHom m := rfl

example : oneBoxZIso A Zc =
    tensorIso (ρ_ Zc).symm (ρ_ A).symm ≪≫ β_ (Zc ⊗ 𝟙_ C) (A ⊗ 𝟙_ C) ≪≫
      α_ A (𝟙_ C) (Zc ⊗ 𝟙_ C) ≪≫ whiskerLeftIso A (λ_ (Zc ⊗ 𝟙_ C)) :=
  rfl

example : (oneBoxZIso A Zc).hom =
    ((ρ_ Zc).inv ⊗ₘ (ρ_ A).inv) ≫ (β_ (Zc ⊗ 𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫
      (α_ A (𝟙_ C) (Zc ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (Zc ⊗ 𝟙_ C)).hom :=
  oneBoxZIso_hom A Zc

example : Deterministic (oneBoxZIso A Zc).hom := inferInstance

example (X Y Z T : C) : Deterministic (oneBoxZIso ((X ⊗ Y) ⊗ Z) T).hom := inferInstance

example (X Y Z T : C) : Deterministic (oneBoxZIso T ((X ⊗ Y) ⊗ Z)).hom := inferInstance

example : True := by
  fail_if_success
    have : Deterministic (((ρ_ Zc).inv ⊗ₘ (ρ_ A).inv) ≫ (β_ (Zc ⊗ 𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫
        (α_ A (𝟙_ C) (Zc ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (Zc ⊗ 𝟙_ C)).hom) :=
      inferInstance
  trivial

example {P Q : C} {m : A ⟶ P ⊗ Q} {g : P ⊗ A ⟶ Q} (h : IsConditional m g) :
    DisplaysCondIndepAsym
      (Δ[A] ≫ m ▷ A ≫ (β_ P Q).hom ▷ A ≫ (α_ Q P A).hom ≫ Q ◁ (ρ_ (P ⊗ A)).inv) :=
  h.displaysCondIndepAsym_joint

example (m : A ⟶ Zc ⊗ Xc) :
    copyPair (𝟙 (A ⊗ 𝟙_ C))
        (((ρ_ A).hom ≫ m ≫ Zc ◁ (ρ_ Xc).inv) ≫
          (Zc ◁ (λ_ (Xc ⊗ 𝟙_ C)).inv ≫ (α_ Zc (𝟙_ C) (Xc ⊗ 𝟙_ C)).inv) ≫
            (β_ (Zc ⊗ 𝟙_ C) (Xc ⊗ 𝟙_ C)).hom) ≫
      (tensorLeftComm (A ⊗ 𝟙_ C) (Xc ⊗ 𝟙_ C) (Zc ⊗ 𝟙_ C)).hom ≫
        (Xc ⊗ 𝟙_ C) ◁ (((α_ A (𝟙_ C) (Zc ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (Zc ⊗ 𝟙_ C)).hom) ≫
          (ρ_ (A ⊗ (Zc ⊗ 𝟙_ C))).inv) =
      (ρ_ A).hom ≫
        (Δ[A] ≫ m ▷ A ≫ (β_ Zc Xc).hom ▷ A ≫ (α_ Xc Zc A).hom ≫ Xc ◁ (ρ_ (Zc ⊗ A)).inv) ≫
          ((ρ_ Xc).inv ⊗ₘ ((oneBoxZIso A Zc).hom ⊗ₘ 𝟙 (𝟙_ C))) :=
  oneBox_joint_eq m

example (m : A ⟶ Zc ⊗ Xc) :
    oneBox.interp (oneBoxOb A Zc Xc) (oneBoxMor m) isPureBloom_oneBox.1.1 ≫
        sel3W (oneBoxOb A Zc Xc) oneBox.outs {2} {0, 1} ∅ =
      (ρ_ A).hom ≫
        (Δ[A] ≫ m ▷ A ≫ (β_ Zc Xc).hom ▷ A ≫ (α_ Xc Zc A).hom ≫ Xc ◁ (ρ_ (Zc ⊗ A)).inv) ≫
          ((ρ_ Xc).inv ⊗ₘ ((oneBoxZIso A Zc).hom ⊗ₘ 𝟙 (𝟙_ C))) :=
  interp_oneBox_comp_sel3W m

example {m : A ⟶ Zc ⊗ Xc} {g : Zc ⊗ A ⟶ Xc} (h : IsConditional m g) :
    DisplaysCondIndepAsym (oneBox.interp (oneBoxOb A Zc Xc) (oneBoxMor m) isPureBloom_oneBox.1.1 ≫
      sel3W (oneBoxOb A Zc Xc) oneBox.outs {2} {0, 1} ∅) :=
  displaysCondIndepAsym_interp_oneBox_of_isConditional h

end CopyDiscard

section Markov

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory C] {A Zc Xc : C}

example {P Q : C} {m : A ⟶ P ⊗ Q}
    (h : DisplaysCondIndepAsym
      (Δ[A] ≫ m ▷ A ≫ (β_ P Q).hom ▷ A ≫ (α_ Q P A).hom ≫ Q ◁ (ρ_ (P ⊗ A)).inv)) :
    ∃ g : P ⊗ A ⟶ Q, IsConditional m g :=
  MarkovCategory.exists_isConditional_of_displaysCondIndepAsym_joint h

example {m : A ⟶ Zc ⊗ Xc}
    (h : DisplaysCondIndepAsym
      (oneBox.interp (oneBoxOb A Zc Xc) (oneBoxMor m) isPureBloom_oneBox.1.1 ≫
        sel3W (oneBoxOb A Zc Xc) oneBox.outs {2} {0, 1} ∅)) :
    ∃ g : Zc ⊗ A ⟶ Xc, IsConditional m g :=
  MarkovCategory.exists_isConditional_of_displaysCondIndepAsym_interp_oneBox h

example (m : A ⟶ Zc ⊗ Xc) :
    DisplaysCondIndepAsym (oneBox.interp (oneBoxOb A Zc Xc) (oneBoxMor m) isPureBloom_oneBox.1.1 ≫
      sel3W (oneBoxOb A Zc Xc) oneBox.outs {2} {0, 1} ∅) ↔
    ∃ g : Zc ⊗ A ⟶ Xc, IsConditional m g :=
  MarkovCategory.displaysCondIndepAsym_interp_oneBox_iff m

end Markov

end CategoryTheory
