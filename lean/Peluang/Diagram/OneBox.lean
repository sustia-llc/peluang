/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Peluang.Diagram.Interp
public import Peluang.Independence.WireSets

/-!
# A diagram with one box whose independence is a conditional

`oneBox` is the diagram with the wires `A`, `Z`, `X`, one box from `[A]` to `[Z, X]`, the global
input `[A]` and the global outputs `[A, Z, X]`. In it `{A, Z}` d-separates `{X}` and `∅`. In a
Markov category, the interpretation of `oneBox` at `m : A ⟶ Zc ⊗ Xc` displays `X ⊥ ∅ | A, Z` if
and only if `m` has a conditional on `Zc`.

## Main definitions

* `CategoryTheory.GsDiagram.oneBox` - the diagram.
* `CategoryTheory.GsDiagram.oneBoxOb`, `CategoryTheory.GsDiagram.oneBoxMor` - the objects of its
  wires and the morphism of its box, for `m : A ⟶ Zc ⊗ Xc`.

## Main results

* `CategoryTheory.GsDiagram.displaysCondIndepAsym_interp_oneBox_of_isConditional` - in a
  copy-discard category, a conditional of `m` gives the independence.
* `CategoryTheory.MarkovCategory.exists_isConditional_of_displaysCondIndepAsym_interp_oneBox` - in
  a Markov category, the independence gives a conditional of `m`.
* `CategoryTheory.MarkovCategory.displaysCondIndepAsym_interp_oneBox_iff` - the two directions.
-/

@[expose] public section

universe v u

namespace CategoryTheory

namespace CopyDiscardCategory

open MonoidalCategory ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

-- WITNESS: none (step of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- In a copy-discard category, for `m : A ⟶ P ⊗ Q` with a conditional `g : P ⊗ A ⟶ Q` on `P`,
the morphism `A ⟶ Q ⊗ ((P ⊗ A) ⊗ 𝟙_ C)` that copies `A`, applies `m` to the first copy and moves
`Q` to the front displays `Q ⊥ 𝟙_ C | P ⊗ A`. -/
theorem IsConditional.displaysCondIndepAsym_joint {A P Q : C} {m : A ⟶ P ⊗ Q} {g : P ⊗ A ⟶ Q}
    (h : IsConditional m g) :
    DisplaysCondIndepAsym
      (Δ[A] ≫ m ▷ A ≫ (β_ P Q).hom ▷ A ≫ (α_ Q P A).hom ≫ Q ◁ (ρ_ (P ⊗ A)).inv) := by
  refine ⟨(Δ[A] ≫ marginalFst m ▷ A) ≫ (ρ_ (P ⊗ A)).inv, g, ?_⟩
  have e := copy_whiskerRight_copy_eq (marginalFst m) g
  unfold IsConditional at h
  rw [← h] at e
  have e' := congrArg (· ≫ Q ◁ (ρ_ (P ⊗ A)).inv) e
  simp only [Category.assoc] at e'
  rw [← e']
  monoidal

end CopyDiscardCategory

namespace MarkovCategory

open MonoidalCategory ComonObj CopyDiscardCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory C]

-- WITNESS: none (step of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- In a Markov category, for `m : A ⟶ P ⊗ Q`: if the morphism `A ⟶ Q ⊗ ((P ⊗ A) ⊗ 𝟙_ C)` that
copies `A`, applies `m` to the first copy and moves `Q` to the front displays
`Q ⊥ 𝟙_ C | P ⊗ A`, then `m` has a conditional on `P`. -/
theorem exists_isConditional_of_displaysCondIndepAsym_joint {A P Q : C} {m : A ⟶ P ⊗ Q}
    (h : DisplaysCondIndepAsym
      (Δ[A] ≫ m ▷ A ≫ (β_ P Q).hom ▷ A ≫ (α_ Q P A).hom ≫ Q ◁ (ρ_ (P ⊗ A)).inv)) :
    ∃ g : P ⊗ A ⟶ Q, IsConditional m g := by
  obtain ⟨b, g, hb⟩ := h
  refine ⟨g, ?_⟩
  have h₁ := congrArg (· ≫ Q ◁ (ρ_ (P ⊗ A)).hom) hb
  simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id] at h₁
  have h₂ : b ≫ (@ComonObj.comul C _ _ (P ⊗ A) (CopyDiscardCategory.comonObj (P ⊗ A))) ▷ 𝟙_ C ≫
      (α_ (P ⊗ A) (P ⊗ A) (𝟙_ C)).hom ≫ g ▷ ((P ⊗ A) ⊗ 𝟙_ C) ≫ Q ◁ (ρ_ (P ⊗ A)).hom =
      (b ≫ (ρ_ (P ⊗ A)).hom) ≫
        @ComonObj.comul C _ _ (P ⊗ A) (CopyDiscardCategory.comonObj (P ⊗ A)) ≫ g ▷ (P ⊗ A) := by
    monoidal
  rw [h₂] at h₁
  generalize b ≫ (ρ_ (P ⊗ A)).hom = b' at h₁
  have h₃ : (β_ P Q).hom ▷ A ≫ (α_ Q P A).hom ≫ ε[Q] ▷ (P ⊗ A) ≫ (λ_ (P ⊗ A)).hom =
      (P ◁ ε[Q] ≫ (ρ_ P).hom) ▷ A := by
    calc _ = ((β_ P Q).hom ≫ ε[Q] ▷ P ≫ (λ_ P).hom) ▷ A := by monoidal
      _ = _ := by rw [← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor]
  have h₄ := congrArg (· ≫ ε[Q] ▷ (P ⊗ A) ≫ (λ_ (P ⊗ A)).hom) h₁
  simp only [Category.assoc] at h₄
  rw [h₃, ← comp_whiskerRight_assoc g, MarkovCategory.discard_natural, counit_comul_assoc,
    Iso.inv_hom_id, Category.comp_id, ← comp_whiskerRight] at h₄
  have h₄' : b' = Δ[A] ≫ marginalFst m ▷ A := h₄.symm
  rw [h₄'] at h₁
  have h₅ := copy_whiskerRight_copy_eq (marginalFst m) g
  simp only [Category.assoc] at h₁
  rw [h₅] at h₁
  have h₆ := congrArg
    (· ≫ (α_ Q P A).inv ≫ (β_ P Q).inv ▷ A ≫ (P ⊗ Q) ◁ ε[A] ≫ (ρ_ (P ⊗ Q)).hom) h₁
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    copy_whiskerRight_comp_fst] at h₆
  exact h₆

end MarkovCategory

namespace GsDiagram

open MonoidalCategory CopyDiscardCategory ComonObj

/-- The diagram with the wires `A = 0`, `Z = 1`, `X = 2`, the box `0` from `[A]` to `[Z, X]`, the
global input `[A]` and the global outputs `[A, Z, X]`. -/
def oneBox : GsDiagram (Fin 3) (Fin 1) where
  wires := Finset.univ
  boxes := Finset.univ
  inp := ![[0]]
  out := ![[1, 2]]
  ins := [0]
  outs := [0, 1, 2]

-- WITNESS: none (step of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- `oneBox` is a pure bloom. -/
theorem isPureBloom_oneBox : oneBox.IsPureBloom := by
  decide

-- WITNESS: none (a property of the model `oneBox`, by `decide`)
/-- In `oneBox`, `{A, Z}` d-separates `{X}` and `∅`. -/
theorem oneBox_dSeparates : oneBox.DSeparates {2} ∅ {0, 1} := by
  decide

-- WITNESS: none (a property of the model `oneBox`, by `decide`)
/-- In `oneBox`, every input and output wire of the box `0` is in `{X} ∪ {A, Z}`. -/
theorem oneBox_ports_subset :
    ∀ w ∈ oneBox.inp 0 ++ oneBox.out 0, w ∈ ({2} ∪ {0, 1} : Finset (Fin 3)) := by
  decide

-- WITNESS: none (a property of the model `oneBox`, by `decide`)
/-- In `oneBox`, every global input is in `∅ ∪ {A, Z}`. -/
theorem oneBox_ins_subset : ∀ w ∈ oneBox.ins, w ∈ (∅ ∪ {0, 1} : Finset (Fin 3)) := by
  decide

-- WITNESS: none (step of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- `[0]` is a box order of `oneBox`. -/
theorem isBoxOrder_oneBox : oneBox.IsBoxOrder [0] := by
  unfold IsBoxOrder
  decide

section OneBox

variable {C : Type u}

/-- For three objects `A`, `Zc`, `Xc`, the object of each wire of `oneBox`. -/
def oneBoxOb (A Zc Xc : C) : Fin 3 → C := ![A, Zc, Xc]

variable [Category.{v} C] [MonoidalCategory.{v} C] {A Zc Xc : C}

/-- For `m : A ⟶ Zc ⊗ Xc` in a monoidal category, the morphism of the box of `oneBox`: `m` with
the right unitors of `tensorList`. -/
def oneBoxMor (m : A ⟶ Zc ⊗ Xc) : ∀ b ∈ oneBox.boxes,
    (wireTensor (oneBoxOb A Zc Xc) (oneBox.inp b) ⟶ wireTensor (oneBoxOb A Zc Xc) (oneBox.out b))
  | 0, _ => ((ρ_ A).hom ≫ m ≫ Zc ◁ (ρ_ Xc).inv : A ⊗ 𝟙_ C ⟶ Zc ⊗ (Xc ⊗ 𝟙_ C))

/-- For `m : A ⟶ Zc ⊗ Xc` in a monoidal category, the morphism `oneBoxMor m 0 _` of the box of
`oneBox`, as a morphism from the wires `[0]` to the wires `[1] ++ [2]`. -/
def oneBoxHom (m : A ⟶ Zc ⊗ Xc) :
    wireTensor (oneBoxOb A Zc Xc) [0] ⟶ wireTensor (oneBoxOb A Zc Xc) ([1] ++ [2]) :=
  (ρ_ A).hom ≫ m ≫ Zc ◁ (ρ_ Xc).inv

variable [CopyDiscardCategory C]

/-- For objects `A`, `Zc` of a copy-discard category, the isomorphism
`Zc ⊗ A ≅ A ⊗ (Zc ⊗ 𝟙_ C)` built from the right unitors, the braiding of `Zc ⊗ 𝟙_ C` and
`A ⊗ 𝟙_ C`, the associator and the left unitor. -/
def oneBoxZIso (A Zc : C) : Zc ⊗ A ≅ A ⊗ (Zc ⊗ 𝟙_ C) :=
  tensorIso (ρ_ Zc).symm (ρ_ A).symm ≪≫ β_ (Zc ⊗ 𝟙_ C) (A ⊗ 𝟙_ C) ≪≫
    α_ A (𝟙_ C) (Zc ⊗ 𝟙_ C) ≪≫ whiskerLeftIso A (λ_ (Zc ⊗ 𝟙_ C))

-- WITNESS: none (the definition of `oneBoxZIso` in the forward direction)
/-- For objects `A`, `Zc` of a copy-discard category, `(oneBoxZIso A Zc).hom` as a composite. -/
theorem oneBoxZIso_hom (A Zc : C) : (oneBoxZIso A Zc).hom =
    ((ρ_ Zc).inv ⊗ₘ (ρ_ A).inv) ≫ (β_ (Zc ⊗ 𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫
      (α_ A (𝟙_ C) (Zc ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (Zc ⊗ 𝟙_ C)).hom :=
  rfl

/-- For objects `A`, `Zc` of a copy-discard category, `(oneBoxZIso A Zc).hom` is deterministic. -/
instance deterministic_oneBoxZIso_hom (A Zc : C) : Deterministic (oneBoxZIso A Zc).hom := by
  have key {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (_ : Deterministic f) (_ : Deterministic g) :
      Deterministic (f ≫ g) := inferInstance
  rw [oneBoxZIso_hom]
  exact key _ _ inferInstance (key _ _ inferInstance (key _ _ inferInstance inferInstance))

-- WITNESS: none (step of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- For `m : A ⟶ Zc ⊗ Xc` in a copy-discard category, the pairing of `𝟙 (A ⊗ 𝟙_ C)` with `m`
between unitors, with its two outputs exchanged, followed by `tensorLeftComm`, is the morphism
that copies `A`, applies `m` to the first copy and moves `Xc` to the front, between unitors and
`oneBoxZIso A Zc`. -/
theorem oneBox_joint_eq (m : A ⟶ Zc ⊗ Xc) :
    copyPair (𝟙 (A ⊗ 𝟙_ C))
        (((ρ_ A).hom ≫ m ≫ Zc ◁ (ρ_ Xc).inv) ≫
          (Zc ◁ (λ_ (Xc ⊗ 𝟙_ C)).inv ≫ (α_ Zc (𝟙_ C) (Xc ⊗ 𝟙_ C)).inv) ≫
            (β_ (Zc ⊗ 𝟙_ C) (Xc ⊗ 𝟙_ C)).hom) ≫
      (tensorLeftComm (A ⊗ 𝟙_ C) (Xc ⊗ 𝟙_ C) (Zc ⊗ 𝟙_ C)).hom ≫
        (Xc ⊗ 𝟙_ C) ◁ (((α_ A (𝟙_ C) (Zc ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (Zc ⊗ 𝟙_ C)).hom) ≫
          (ρ_ (A ⊗ (Zc ⊗ 𝟙_ C))).inv) =
      (ρ_ A).hom ≫
        (Δ[A] ≫ m ▷ A ≫ (β_ Zc Xc).hom ▷ A ≫ (α_ Xc Zc A).hom ≫ Xc ◁ (ρ_ (Zc ⊗ A)).inv) ≫
          ((ρ_ Xc).inv ⊗ₘ ((oneBoxZIso A Zc).hom ⊗ₘ 𝟙 (𝟙_ C))) := by
  have h₁ : ((ρ_ A).hom ≫ m ≫ Zc ◁ (ρ_ Xc).inv) ≫
      (Zc ◁ (λ_ (Xc ⊗ 𝟙_ C)).inv ≫ (α_ Zc (𝟙_ C) (Xc ⊗ 𝟙_ C)).inv) ≫
        (β_ (Zc ⊗ 𝟙_ C) (Xc ⊗ 𝟙_ C)).hom =
      ((ρ_ A).hom ≫ m ≫ (β_ Zc Xc).hom) ≫ ((ρ_ Xc).inv ⊗ₘ (ρ_ Zc).inv) := by
    calc _ = (ρ_ A).hom ≫ m ≫ ((ρ_ Zc).inv ⊗ₘ (ρ_ Xc).inv) ≫
          (β_ (Zc ⊗ 𝟙_ C) (Xc ⊗ 𝟙_ C)).hom := by monoidal
      _ = _ := by rw [BraidedCategory.braiding_naturality]; simp only [Category.assoc]
  rw [h₁, copyPair_id_comp_tensorLeftComm_assoc, copyPair_iso_hom_comp_id (ρ_ A), oneBoxZIso_hom]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

-- WITNESS: none (step of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- For `m : A ⟶ Zc ⊗ Xc` in a copy-discard category, the interpretation of `oneBox` at `m`
followed by the selection of `{X}`, `{A, Z}` and `∅` is the morphism that copies `A`, applies `m`
to the first copy and moves `Xc` to the front, between unitors and `oneBoxZIso A Zc`. -/
theorem interp_oneBox_comp_sel3W (m : A ⟶ Zc ⊗ Xc) :
    oneBox.interp (oneBoxOb A Zc Xc) (oneBoxMor m) isPureBloom_oneBox.1.1 ≫
        sel3W (oneBoxOb A Zc Xc) oneBox.outs {2} {0, 1} ∅ =
      (ρ_ A).hom ≫
        (Δ[A] ≫ m ▷ A ≫ (β_ Zc Xc).hom ▷ A ≫ (α_ Xc Zc A).hom ≫ Xc ◁ (ρ_ (Zc ⊗ A)).inv) ≫
          ((ρ_ Xc).inv ⊗ₘ ((oneBoxZIso A Zc).hom ⊗ₘ 𝟙 (𝟙_ C))) := by
  have hn : ([0] ++ ([1] ++ [2]) : List (Fin 3)).Nodup := by decide
  rw [interp_eq_interpOrder _ _ _ _ [0] isBoxOrder_oneBox]
  change (boxStep (oneBoxOb A Zc Xc) (ws := [0]) (us := [1] ++ [2])
        (posSel (oneBoxOb A Zc Xc) (ws := [0]) (vs := [0]) (fun _ => id) ≫ oneBoxHom m) ≫
      posSel (oneBoxOb A Zc Xc) (ws := [0] ++ ([1] ++ [2])) (vs := [0] ++ ([1] ++ [2]))
        (fun _ => id)) ≫
    copyPair (posSel (oneBoxOb A Zc Xc) (ws := [0] ++ ([1] ++ [2])) (vs := [2]) (by decide))
      (copyPair
        (posSel (oneBoxOb A Zc Xc) (ws := [0] ++ ([1] ++ [2])) (vs := [0] ++ [1]) (by decide))
        (posSel (oneBoxOb A Zc Xc) (ws := [0] ++ ([1] ++ [2])) (vs := []) (by decide))) = _
  rw [posSel_self (oneBoxOb A Zc Xc) [0] (by decide),
    posSel_self (oneBoxOb A Zc Xc) ([0] ++ ([1] ++ [2])) hn, Category.id_comp, Category.comp_id,
    boxStep_comp_copyPair_posSel_nil (oneBoxOb A Zc Xc) hn]
  exact oneBox_joint_eq m

-- WITNESS: none (one direction of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- For `m : A ⟶ Zc ⊗ Xc` with a conditional `g : Zc ⊗ A ⟶ Xc` on `Zc` in a copy-discard
category, the interpretation of `oneBox` at `m` displays `X ⊥ ∅ | A, Z` on the global outputs of
`oneBox`. -/
theorem displaysCondIndepAsym_interp_oneBox_of_isConditional {m : A ⟶ Zc ⊗ Xc}
    {g : Zc ⊗ A ⟶ Xc} (h : IsConditional m g) :
    DisplaysCondIndepAsym (oneBox.interp (oneBoxOb A Zc Xc) (oneBoxMor m) isPureBloom_oneBox.1.1 ≫
      sel3W (oneBoxOb A Zc Xc) oneBox.outs {2} {0, 1} ∅) := by
  rw [interp_oneBox_comp_sel3W]
  exact (displaysCondIndepAsym_iso_comp_iff (ρ_ A) (ρ_ Xc).symm (oneBoxZIso A Zc) (Iso.refl _)
    _).2 h.displaysCondIndepAsym_joint

end OneBox

end GsDiagram

namespace MarkovCategory

open MonoidalCategory ComonObj CopyDiscardCategory GsDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory C] {A Zc Xc : C}

-- WITNESS: none (one direction of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- For `m : A ⟶ Zc ⊗ Xc` in a Markov category, if the interpretation of `oneBox` at `m` displays
`X ⊥ ∅ | A, Z` on the global outputs of `oneBox`, then `m` has a conditional on `Zc`. -/
theorem exists_isConditional_of_displaysCondIndepAsym_interp_oneBox {m : A ⟶ Zc ⊗ Xc}
    (h : DisplaysCondIndepAsym
      (oneBox.interp (oneBoxOb A Zc Xc) (oneBoxMor m) isPureBloom_oneBox.1.1 ≫
        sel3W (oneBoxOb A Zc Xc) oneBox.outs {2} {0, 1} ∅)) :
    ∃ g : Zc ⊗ A ⟶ Xc, IsConditional m g := by
  rw [interp_oneBox_comp_sel3W] at h
  exact exists_isConditional_of_displaysCondIndepAsym_joint
    ((displaysCondIndepAsym_iso_comp_iff (ρ_ A) (ρ_ Xc).symm (oneBoxZIso A Zc) (Iso.refl _) _).1 h)

/-- For `m : A ⟶ Zc ⊗ Xc` in a Markov category, the interpretation of `oneBox` at `m` displays
`X ⊥ ∅ | A, Z` on the global outputs of `oneBox` if and only if `m` has a conditional on `Zc`. The
statement fixes one order of the tensor factors: the wire `X`, then the wires `A`, `Z` in the
order of `oneBox.outs`, then no wire. -/
theorem displaysCondIndepAsym_interp_oneBox_iff (m : A ⟶ Zc ⊗ Xc) :
    DisplaysCondIndepAsym (oneBox.interp (oneBoxOb A Zc Xc) (oneBoxMor m) isPureBloom_oneBox.1.1 ≫
      sel3W (oneBoxOb A Zc Xc) oneBox.outs {2} {0, 1} ∅) ↔
    ∃ g : Zc ⊗ A ⟶ Xc, IsConditional m g :=
  ⟨exists_isConditional_of_displaysCondIndepAsym_interp_oneBox,
    fun ⟨_, h⟩ => displaysCondIndepAsym_interp_oneBox_of_isConditional h⟩

end MarkovCategory

end CategoryTheory
