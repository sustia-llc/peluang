/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.Interp
import PeluangLint

/-!
# Tests for `Peluang.Diagram.Interp`

`interpFrom`, `interpOrder`, `Assignment.boxHom`, `Compatible`, `twoBox`, `twoBoxOb` and `twoBoxMor`
unfold to their definitions. `interpOrder_eq` at the two box orders `[0, 1, 2]` and `[0, 2, 1]` of
`fork`. `Compatible` holds of the interpretation of a diagram at an assignment. `decide` on
`Runnable` of `twoBox`, and the final box of `twoBox`. `twoBox.initial` is a pure bloom at each
prefix of `[0, 1]`, and not at `[1]`. The interpretation of `twoBox` at the prefix `[0]` of its box
order. Each theorem of the file applied at variables.
-/

public section

universe v u

namespace CategoryTheory.GsDiagram

open MonoidalCategory CopyDiscardCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

section Interp

variable {W B : Type*} [DecidableEq W] (φ : GsDiagram W B) (ob : W → C)
  (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))

example (ws vs : List W) (hr : φ.Runnable ws []) (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws [])
    (h : ∀ v ∈ vs, v ∈ ws) : φ.interpFrom ob mor ws [] vs hr hv = posSel ob h :=
  rfl

example (ws : List W) (b : B) (bs : List B) (vs : List W) (hr : φ.Runnable ws (b :: bs))
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws (b :: bs)) :
    φ.interpFrom ob mor ws (b :: bs) vs hr hv =
      boxStep ob (posSel ob hr.2.1 ≫ mor b hr.1) ≫
        φ.interpFrom ob mor (ws ++ φ.out b) bs vs hr.2.2 fun v h =>
          mem_stateAfter_cons.1 (hv v h) :=
  rfl

example (hφ : φ.IsGsDiagram) (bs : List B) (h : φ.IsBoxOrder bs) :
    φ.interpOrder ob mor hφ bs h = φ.interpFrom ob mor φ.ins bs φ.outs h.2.2
      fun v hv => h.mem_stateAfter hφ (hφ.1.2.2.2 v hv) :=
  rfl

example (hφ : φ.IsGsDiagram) :
    φ.interp ob mor hφ = φ.interpOrder ob mor hφ _ hφ.exists_isBoxOrder.choose_spec :=
  rfl

example (ws vs : List W) (hr : φ.Runnable ws []) (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws [])
    (h : ∀ v ∈ vs, v ∈ ws) : φ.interpFrom ob mor ws [] vs hr hv = posSel ob h :=
  φ.interpFrom_nil ob mor ws vs hr hv h

example (ws : List W) (b : B) (bs : List B) (vs : List W) (hr : φ.Runnable ws (b :: bs))
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws (b :: bs)) :
    φ.interpFrom ob mor ws (b :: bs) vs hr hv =
      boxStep ob (posSel ob hr.2.1 ≫ mor b hr.1) ≫
        φ.interpFrom ob mor (ws ++ φ.out b) bs vs hr.2.2 fun v h =>
          mem_stateAfter_cons.1 (hv v h) :=
  φ.interpFrom_cons ob mor ws b bs vs hr hv

example {ws ws' : List W} (h : ∀ v ∈ ws', v ∈ ws) (bs : List B) (vs : List W)
    (hn : (φ.stateAfter ws bs).Nodup) (hn' : (φ.stateAfter ws' bs).Nodup)
    (hr : φ.Runnable ws bs) (hr' : φ.Runnable ws' bs) (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs)
    (hv' : ∀ v ∈ vs, v ∈ φ.stateAfter ws' bs) :
    posSel ob h ≫ φ.interpFrom ob mor ws' bs vs hr' hv' = φ.interpFrom ob mor ws bs vs hr hv :=
  φ.posSel_comp_interpFrom ob mor h bs vs hn hn' hr hr' hv hv'

example (ws : List W) (l₁ l₂ : List B) (us vs : List W)
    (hn : (φ.stateAfter ws (l₁ ++ l₂)).Nodup) (hn₂ : (φ.stateAfter us l₂).Nodup)
    (hr : φ.Runnable ws (l₁ ++ l₂)) (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws (l₁ ++ l₂))
    (hr₁ : φ.Runnable ws l₁) (hu : ∀ v ∈ us, v ∈ φ.stateAfter ws l₁) (hr₂ : φ.Runnable us l₂)
    (hv₂ : ∀ v ∈ vs, v ∈ φ.stateAfter us l₂) :
    φ.interpFrom ob mor ws l₁ us hr₁ hu ≫ φ.interpFrom ob mor us l₂ vs hr₂ hv₂ =
      φ.interpFrom ob mor ws (l₁ ++ l₂) vs hr hv :=
  φ.interpFrom_comp_interpFrom ob mor ws l₁ l₂ us vs hn hn₂ hr hv hr₁ hu hr₂ hv₂

example (ws : List W) (l₁ l₂ : List B) (vs : List W)
    (hn : (φ.stateAfter ws (l₁ ++ l₂)).Nodup) (hr : φ.Runnable ws (l₁ ++ l₂))
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws (l₁ ++ l₂))
    (hv' : ∀ v ∈ vs, v ∈ φ.stateAfter (φ.stateAfter ws l₁) l₂) :
    φ.interpFrom ob mor ws (l₁ ++ l₂) vs hr hv =
      φ.interpFrom ob mor ws l₁ (φ.stateAfter ws l₁) (runnable_append.1 hr).1 (fun _ h => h) ≫
        φ.interpFrom ob mor (φ.stateAfter ws l₁) l₂ vs (runnable_append.1 hr).2 hv' :=
  φ.interpFrom_append ob mor ws l₁ l₂ vs hn hr hv

example (ws : List W) (bs : List B) (b : B) (hn : (φ.stateAfter ws (bs ++ [b])).Nodup)
    (hr : φ.Runnable ws (bs ++ [b]))
    (hv : ∀ v ∈ φ.stateAfter ws bs ++ φ.out b, v ∈ φ.stateAfter ws (bs ++ [b])) :
    φ.interpFrom ob mor ws (bs ++ [b]) (φ.stateAfter ws bs ++ φ.out b) hr hv =
      φ.interpFrom ob mor ws bs (φ.stateAfter ws bs) (runnable_append.1 hr).1 (fun _ h => h) ≫
        boxStep ob (posSel ob (runnable_append.1 hr).2.2.1 ≫ mor b (runnable_append.1 hr).2.1) :=
  φ.interpFrom_concat ob mor ws bs b hn hr hv

example (ws : List W) (b c : B) (bs : List B) (vs : List W)
    (hn : (φ.stateAfter ws (b :: c :: bs)).Nodup) (hr : φ.Runnable ws (b :: c :: bs))
    (hr' : φ.Runnable ws (c :: b :: bs)) (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws (b :: c :: bs))
    (hv' : ∀ v ∈ vs, v ∈ φ.stateAfter ws (c :: b :: bs)) :
    φ.interpFrom ob mor ws (b :: c :: bs) vs hr hv =
      φ.interpFrom ob mor ws (c :: b :: bs) vs hr' hv' :=
  φ.interpFrom_swap ob mor ws b c bs vs hn hr hr' hv hv'

example (ws : List W) (l₁ : List B) (b : B) (l₂ : List B) (vs : List W)
    (hn : (φ.stateAfter ws (l₁ ++ b :: l₂)).Nodup) (hr : φ.Runnable ws (l₁ ++ b :: l₂))
    (hr' : φ.Runnable ws (b :: (l₁ ++ l₂)))
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws (l₁ ++ b :: l₂))
    (hv' : ∀ v ∈ vs, v ∈ φ.stateAfter ws (b :: (l₁ ++ l₂))) :
    φ.interpFrom ob mor ws (l₁ ++ b :: l₂) vs hr hv =
      φ.interpFrom ob mor ws (b :: (l₁ ++ l₂)) vs hr' hv' :=
  φ.interpFrom_middle ob mor ws l₁ b l₂ vs hn hr hr' hv hv'

example (ws : List W) (bs bs' : List B) (hp : bs.Perm bs') (vs : List W)
    (hn : (φ.stateAfter ws bs).Nodup) (hr : φ.Runnable ws bs) (hr' : φ.Runnable ws bs')
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs) (hv' : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs') :
    φ.interpFrom ob mor ws bs vs hr hv = φ.interpFrom ob mor ws bs' vs hr' hv' :=
  φ.interpFrom_perm ob mor ws bs bs' hp vs hn hr hr' hv hv'

example (hφ : φ.IsGsDiagram) (bs bs' : List B) (h : φ.IsBoxOrder bs) (h' : φ.IsBoxOrder bs') :
    φ.interpOrder ob mor hφ bs h = φ.interpOrder ob mor hφ bs' h' :=
  φ.interpOrder_eq ob mor hφ bs bs' h h'

example (hφ : φ.IsGsDiagram) (bs : List B) (h : φ.IsBoxOrder bs) :
    φ.interp ob mor hφ = φ.interpOrder ob mor hφ bs h :=
  φ.interp_eq_interpOrder ob mor hφ bs h

variable [DecidableEq B]

example (l : List B) (hl : ∀ b ∈ (φ.initial l).boxes, b ∈ φ.boxes) (ws : List W) (bs : List B)
    (vs : List W) (hr' : (φ.initial l).Runnable ws bs)
    (hv' : ∀ v ∈ vs, v ∈ (φ.initial l).stateAfter ws bs) (hr : φ.Runnable ws bs)
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs) :
    (φ.initial l).interpFrom ob (fun b hb => mor b (hl b hb)) ws bs vs hr' hv' =
      φ.interpFrom ob mor ws bs vs hr hv :=
  φ.interpFrom_initial ob mor l hl ws bs vs hr' hv' hr hv

example (hφ : φ.IsPureBloom) {l₁ l₂ : List B} (h : φ.IsBoxOrder (l₁ ++ l₂))
    (hb' : ∀ b ∈ (φ.initial l₁).boxes, b ∈ φ.boxes) (hi : (φ.initial l₁).IsGsDiagram)
    (hr : φ.Runnable (φ.stateAfter φ.ins l₁) l₂)
    (hv : ∀ v ∈ φ.outs, v ∈ φ.stateAfter (φ.stateAfter φ.ins l₁) l₂) :
    φ.interp ob mor hφ.1.1 =
      (φ.initial l₁).interp ob (fun b hb => mor b (hb' b hb)) hi ≫
        φ.interpFrom ob mor (φ.stateAfter φ.ins l₁) l₂ φ.outs hr hv :=
  h.interp_eq_interp_initial_comp ob mor hφ

example (hφ : φ.IsGsDiagram) (hb' : ∀ b ∈ (φ.initial []).boxes, b ∈ φ.boxes)
    (hi : (φ.initial []).IsGsDiagram) (e : wireTensor ob φ.ins = wireTensor ob (φ.ins ++ [])) :
    (φ.initial []).interp ob (fun b hb => mor b (hb' b hb)) hi = eqToHom e :=
  φ.interp_initial_nil ob mor hφ

end Interp

example (ob : Fin 3 → C)
    (mor : ∀ b ∈ fork.boxes, (wireTensor ob (fork.inp b) ⟶ wireTensor ob (fork.out b))) :
    ∃ (hφ : fork.IsGsDiagram) (h : fork.IsBoxOrder [0, 1, 2]) (h' : fork.IsBoxOrder [0, 2, 1]),
      fork.interpOrder ob mor hφ [0, 1, 2] h = fork.interpOrder ob mor hφ [0, 2, 1] h' :=
  ⟨by decide, by unfold IsBoxOrder; decide, by unfold IsBoxOrder; decide,
    fork.interpOrder_eq ob mor _ _ _ _ _⟩

/-! ### Compatibility -/

section Compatible

variable {W B : Type*} {φ : GsDiagram W B} {S T : Type*} {Sg : Signature S T}

example (F : Assignment Sg C) (L : φ.Labeling Sg) (b : B) (hb : b ∈ φ.boxes) :
    F.boxHom L b hb =
      eqToHom (wireTensor_comp F.obj L.wire _ _ (L.map_inp b hb)) ≫ F.hom (L.box b) ≫
        eqToHom (wireTensor_comp F.obj L.wire _ _ (L.map_out b hb)).symm :=
  rfl

example (F : Assignment Sg C) (L : φ.Labeling Sg) (b : B) (hb : b ∈ φ.boxes) :
    HEq (F.boxHom L b hb) (F.hom (L.box b)) :=
  F.boxHom_heq_hom L b hb

example (F : Assignment Sg C) (L : φ.Labeling Sg) {b b' : B} (hb : b ∈ φ.boxes)
    (hb' : b' ∈ φ.boxes) (h : L.box b = L.box b') : HEq (F.boxHom L b hb) (F.boxHom L b' hb') :=
  F.boxHom_heq_boxHom L hb hb' h

variable [DecidableEq W]

example (L : φ.Labeling Sg) (hφ : φ.IsGsDiagram) {Ws Vs : List C}
    (f : tensorList Ws ⟶ tensorList Vs) :
    Compatible L hφ f ↔
      ∃ (F : Assignment Sg C) (hW : Ws = φ.ins.map (F.obj ∘ L.wire))
        (hV : Vs = φ.outs.map (F.obj ∘ L.wire)),
        f = eqToHom (congrArg tensorList hW) ≫ φ.interp _ (F.boxHom L) hφ ≫
          eqToHom (congrArg tensorList hV.symm) :=
  Iff.rfl

example (F : Assignment Sg C) (L : φ.Labeling Sg) (hφ : φ.IsGsDiagram) :
    Compatible L hφ (φ.interp _ (F.boxHom L) hφ) :=
  ⟨F, rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

end Compatible

/-! ### `twoBox` -/

example : twoBox.inp = ![[0], [1]] ∧ twoBox.out = ![[1, 2], [3]] ∧ twoBox.ins = [0] ∧
    twoBox.outs = [0, 1, 2, 3] :=
  ⟨rfl, rfl, rfl, rfl⟩

example : twoBox.Runnable [0] [0, 1] := by
  decide

example : ¬ twoBox.Runnable [0] [1, 0] := by
  decide

example : twoBox.IsPureBloom := isPureBloom_twoBox

example : twoBox.IsBoxOrder [0, 1] := isBoxOrder_twoBox

example : twoBox.IsFinalBox 1 ∧ ¬ twoBox.IsFinalBox 0 := by
  unfold IsFinalBox
  decide

example : (twoBox.initial [0]).wires = {0, 1, 2} ∧ (twoBox.initial [0]).boxes = {0} ∧
    (twoBox.initial [0]).ins = [0] ∧ (twoBox.initial [0]).outs = [0, 1, 2] := by
  decide

example : (twoBox.initial []).IsPureBloom ∧ (twoBox.initial [0]).IsPureBloom ∧
    (twoBox.initial [0, 1]).IsPureBloom := by
  decide

example : ¬ (twoBox.initial [1]).IsPureBloom := by
  decide

variable {A U V W : C}

example (f₁ : A ⟶ U ⊗ V) (f₂ : U ⟶ W) (hb' : ∀ b ∈ (twoBox.initial [0]).boxes, b ∈ twoBox.boxes)
    (hi : (twoBox.initial [0]).IsGsDiagram) (hr : twoBox.Runnable [0, 1, 2] [1])
    (hv : ∀ v ∈ twoBox.outs, v ∈ twoBox.stateAfter [0, 1, 2] [1]) :
    twoBox.interp (twoBoxOb A U V W) (twoBoxMor f₁ f₂) isPureBloom_twoBox.1.1 =
      (twoBox.initial [0]).interp (twoBoxOb A U V W) (fun b hb => twoBoxMor f₁ f₂ b (hb' b hb)) hi ≫
        twoBox.interpFrom (twoBoxOb A U V W) (twoBoxMor f₁ f₂) [0, 1, 2] [1] twoBox.outs hr hv :=
  IsBoxOrder.interp_eq_interp_initial_comp (l₁ := [0]) (l₂ := [1]) _ _ isPureBloom_twoBox
    isBoxOrder_twoBox

example : twoBoxOb A U V W = ![A, U, V, W] := rfl

example (f₁ : A ⟶ U ⊗ V) (f₂ : U ⟶ W) (h : 0 ∈ twoBox.boxes) :
    twoBoxMor f₁ f₂ 0 h = (ρ_ A).hom ≫ f₁ ≫ U ◁ (ρ_ V).inv :=
  rfl

example (f₁ : A ⟶ U ⊗ V) (f₂ : U ⟶ W) (h : 1 ∈ twoBox.boxes) :
    twoBoxMor f₁ f₂ 1 h = (ρ_ U).hom ≫ f₂ ≫ (ρ_ W).inv :=
  rfl

example (f₁ : A ⟶ U ⊗ V) (f₂ : U ⟶ W) :
    DisplaysCondIndepAt (L := [A, U, V, W])
      (twoBox.interp (twoBoxOb A U V W) (twoBoxMor f₁ f₂) isPureBloom_twoBox.1.1)
      [⟨3, by simp⟩] [⟨1, by simp⟩] [⟨0, by simp⟩, ⟨2, by simp⟩] :=
  displaysCondIndepAt_interp_twoBox f₁ f₂

end CategoryTheory.GsDiagram
