/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.OneBox
public import Peluang.Diagram.Soundness
import PeluangLint

/-!
# Tests for `Peluang.Diagram.Soundness`

Each theorem of the file applied at variables. `IsPureBloom.displaysCondIndepAsym_interp` at
`twoBox` with `X = {W}`, `Z = {U}`, `Y = {A, V}` and at `oneBox` with `X = {X}`, `Z = {A, Z}`,
`Y = ∅`, with its hypotheses by `decide`.
-/

public section

universe v u

namespace CategoryTheory.GsDiagram

open MonoidalCategory CopyDiscardCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

section Interp

variable {W B : Type*} [DecidableEq W] (φ : GsDiagram W B) (ob : W → C)
  (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))

example (ws : List W) (bs : List B) (us vs : List W) (hn : (φ.stateAfter ws bs).Nodup)
    (hr : φ.Runnable ws bs) (hu : ∀ v ∈ us, v ∈ φ.stateAfter ws bs) (hv' : ∀ v ∈ vs, v ∈ us)
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs) :
    φ.interpFrom ob mor ws bs us hr hu ≫ posSel ob hv' = φ.interpFrom ob mor ws bs vs hr hv :=
  φ.interpFrom_comp_posSel ob mor ws bs us vs hn hr hu hv' hv

example [HasConditionals C] {X Z Y : Finset W} (ws : List W) (bs : List B)
    (hr : φ.Runnable ws bs) (hn : (φ.stateAfter ws bs).Nodup) (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hws : ∀ w ∈ ws, w ∈ Y ∪ Z)
    (hbs : ∀ b ∈ bs, (∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Z) ∨
      (∀ w ∈ φ.inp b ++ φ.out b, w ∈ Y ∪ Z)) :
    DisplaysCondIndepAsym (φ.interpFrom ob mor ws bs (φ.stateAfter ws bs) hr (fun _ h => h) ≫
      sel3W ob (φ.stateAfter ws bs) X Z Y) :=
  φ.displaysCondIndepAsym_interpFrom_sel3W ob mor ws bs hr hn hXY hXZ hYZ hws hbs

example [HasConditionals C] (hφ : φ.IsPureBloom) {X Z Y : Finset W} (hc : φ.wires ⊆ X ∪ Y ∪ Z)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hi : ∀ w ∈ φ.ins, w ∈ Y ∪ Z)
    (hd : φ.DSeparates X Y Z) :
    DisplaysCondIndepAsym (φ.interp ob mor hφ.1.1 ≫ sel3W ob φ.outs X Z Y) :=
  hφ.displaysCondIndepAsym_interp ob mor hc hXZ hYZ hi hd

end Interp

section Compatible

variable {W B : Type*} [DecidableEq W] {φ : GsDiagram W B} {S T : Type*} {Sg : Signature S T}

example {L : φ.Labeling Sg} {hφ : φ.IsGsDiagram} {Ws Vs : List C}
    {f : tensorList Ws ⟶ tensorList Vs} (hc : Compatible L hφ f) : Vs.length = φ.outs.length :=
  hc.length_eq

example [HasConditionals C] {L : φ.Labeling Sg} (hφ : φ.IsPureBloom) {Ws Vs : List C}
    {f : tensorList Ws ⟶ tensorList Vs} (hf : Compatible L hφ.1.1 f) {X Z Y : Finset W}
    (hc : φ.wires ⊆ X ∪ Y ∪ Z) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hi : ∀ w ∈ φ.ins, w ∈ Y ∪ Z) (hd : φ.DSeparates X Y Z) :
    DisplaysCondIndepAt f (filterPos φ.outs X hf.length_eq) (filterPos φ.outs Z hf.length_eq)
      (filterPos φ.outs Y hf.length_eq) :=
  hf.displaysCondIndepAt_of_dSeparates hφ hc hXZ hYZ hi hd

end Compatible

/-! ### `twoBox` and `oneBox` -/

variable [HasConditionals C]

example {A U V W : C} (f₁ : A ⟶ U ⊗ V) (f₂ : U ⟶ W) :
    DisplaysCondIndepAsym
      (twoBox.interp (twoBoxOb A U V W) (twoBoxMor f₁ f₂) isPureBloom_twoBox.1.1 ≫
        sel3W (twoBoxOb A U V W) twoBox.outs {3} {1} {0, 2}) :=
  isPureBloom_twoBox.displaysCondIndepAsym_interp _ _ (by decide) (by decide) (by decide)
    (by decide) (by decide)

example {A Zc Xc : C} (m : A ⟶ Zc ⊗ Xc) :
    DisplaysCondIndepAsym (oneBox.interp (oneBoxOb A Zc Xc) (oneBoxMor m) isPureBloom_oneBox.1.1 ≫
      sel3W (oneBoxOb A Zc Xc) oneBox.outs {2} {0, 1} ∅) :=
  isPureBloom_oneBox.displaysCondIndepAsym_interp _ _ (by decide) (by decide) (by decide)
    oneBox_ins_subset oneBox_dSeparates

end CategoryTheory.GsDiagram
