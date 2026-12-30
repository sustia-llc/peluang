/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.InterpMarginal
import PeluangLint

/-!
# Tests for `Peluang.Diagram.InterpMarginal`

Each theorem of the file applied at variables, and the types of `Labeling.marginal` by `rfl`.
`interp_restrict` at `collider` with the boxes `0` and `1` and the global outputs `[X, Y]`, and
`interp_outs_comp_posSel` at `forkInput` with every wire as a global output, with their hypotheses
by `decide`.
-/

public section

universe v u

namespace CategoryTheory.GsDiagram

open MonoidalCategory CopyDiscardCategory ComonObj

variable {W B : Type*} [DecidableEq W] (φ : GsDiagram W B)

section CopyDiscard

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]
  (ob : W → C) (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))

example (p : B → Bool) {ws ws' : List W} (h : ∀ v ∈ ws', v ∈ ws) (bs bs' : List B)
    (e : bs.filter p = bs') (vs : List W)
    (hd : ∀ b ∈ bs, ∀ hb : b ∈ φ.boxes, p b = false → mor b hb ≫ ε[_] = ε[_])
    (hn : (φ.stateAfter ws bs).Nodup) (hn' : (φ.stateAfter ws' bs').Nodup)
    (hr : φ.Runnable ws bs) (hr' : φ.Runnable ws' bs') (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs)
    (hv' : ∀ v ∈ vs, v ∈ φ.stateAfter ws' bs') :
    posSel ob h ≫ φ.interpFrom ob mor ws' bs' vs hr' hv' = φ.interpFrom ob mor ws bs vs hr hv :=
  φ.posSel_comp_interpFrom_of_filter_eq ob mor p h bs bs' e vs hd hn hn' hr hr' hv hv'

example {s : Finset B} {t : Finset W} {us : List W} (hs : s ⊆ φ.boxes) (ws : List W)
    (bs : List B) (vs : List W) (hr' : (φ.restrict s t us).Runnable ws bs)
    (hv' : ∀ v ∈ vs, v ∈ (φ.restrict s t us).stateAfter ws bs) (hr : φ.Runnable ws bs)
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs) :
    (φ.restrict s t us).interpFrom ob (fun b hb => mor b (hs hb)) ws bs vs hr' hv' =
      φ.interpFrom ob mor ws bs vs hr hv :=
  φ.interpFrom_restrict ob mor hs ws bs vs hr' hv' hr hv

example {s : Finset B} {t : Finset W} {vs : List W} (h : φ.IsGsDiagram) (hs : s ⊆ φ.boxes)
    (hvs : ∀ v ∈ vs, v ∈ φ.outs) (h' : (φ.restrict s t vs).IsGsDiagram)
    (hd : ∀ (b) (hb : b ∈ φ.boxes), b ∉ s → mor b hb ≫ ε[_] = ε[_]) :
    (φ.restrict s t vs).interp ob (fun b hb => mor b (hs hb)) h' =
      φ.interp ob mor h ≫ posSel ob hvs :=
  φ.interp_restrict_of_discard ob mor h hs hvs h' hd

example {l : List W} (h : φ.IsGsDiagram)
    (h' : ({ φ with outs := l } : GsDiagram W B).IsGsDiagram) (hl : ∀ v ∈ φ.outs, v ∈ l) :
    ({ φ with outs := l } : GsDiagram W B).interp ob mor h' ≫ posSel ob hl =
      φ.interp ob mor h :=
  φ.interp_outs_comp_posSel ob mor h h' hl

example (ob : Fin 5 → C) (mor : ∀ b ∈ forkInput.boxes,
      (wireTensor ob (forkInput.inp b) ⟶ wireTensor ob (forkInput.out b)))
    (h' : ({ forkInput with outs := [0, 1, 2, 3, 4] } : GsDiagram (Fin 5) (Fin 4)).IsGsDiagram)
    (hl : ∀ v ∈ forkInput.outs, v ∈ [0, 1, 2, 3, 4]) :
    ({ forkInput with outs := [0, 1, 2, 3, 4] } : GsDiagram (Fin 5) (Fin 4)).interp ob mor h' ≫
        posSel ob hl =
      forkInput.interp ob mor forkInput_isCausalModel.1 :=
  forkInput.interp_outs_comp_posSel ob mor _ h' hl

example : ({ forkInput with outs := [0, 1, 2, 3, 4] } : GsDiagram (Fin 5) (Fin 4)).IsGsDiagram ∧
    ∀ v ∈ forkInput.outs, v ∈ [0, 1, 2, 3, 4] := by
  decide

end CopyDiscard

section Markov

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory C]

example (ob : W → C)
    (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))
    {s : Finset B} {t : Finset W} {vs : List W} (h : φ.IsGsDiagram) (hs : s ⊆ φ.boxes)
    (hvs : ∀ v ∈ vs, v ∈ φ.outs) (h' : (φ.restrict s t vs).IsGsDiagram) :
    (φ.restrict s t vs).interp ob (fun b hb => mor b (hs hb)) h' =
      φ.interp ob mor h ≫ posSel ob hvs :=
  φ.interp_restrict ob mor h hs hvs h'

example (ob : Fin 4 → C) (mor : ∀ b ∈ collider.boxes,
      (wireTensor ob (collider.inp b) ⟶ wireTensor ob (collider.out b)))
    (hs : {0, 1} ⊆ collider.boxes) (hvs : ∀ v ∈ [0, 1], v ∈ collider.outs)
    (h' : (collider.restrict {0, 1} {0, 1} [0, 1]).IsGsDiagram) :
    (collider.restrict {0, 1} {0, 1} [0, 1]).interp ob (fun b hb => mor b (hs hb)) h' =
      collider.interp ob mor collider_isCausalModel.1 ≫ posSel ob hvs :=
  collider.interp_restrict ob mor _ hs hvs h'

example : {0, 1} ⊆ collider.boxes ∧ (∀ v ∈ [0, 1], v ∈ collider.outs) ∧
    (collider.restrict {0, 1} {0, 1} [0, 1]).IsGsDiagram := by
  decide

example : (collider.marginal {0, 1}).boxes = {0, 1} ∧ (collider.marginal {0, 1}).wires = {0, 1} ∧
    (collider.marginal {0, 1}).outs = [0, 1] := by
  decide

end Markov

section Compatible

variable {φ} {S T : Type*} {Sg : Signature S T}

example (L : φ.Labeling Sg) (Wk : Finset W) :
    (L.marginal Wk).wire = L.wire ∧ (L.marginal Wk).box = L.box :=
  ⟨rfl, rfl⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory C]

example {L : φ.Labeling Sg} {hφ : φ.IsGsDiagram} {Ws Vs : List C}
    {f : tensorList Ws ⟶ tensorList Vs} (hf : Compatible L hφ f) {Wk : Finset W} {s : Finset B}
    {t : Finset W} (hs : s ⊆ φ.boxes) {ψ : GsDiagram W B}
    (e : ψ = φ.restrict s t (φ.outs.filter (· ∈ Wk))) (L' : ψ.Labeling Sg)
    (hw : L'.wire = L.wire) (hb : L'.box = L.box) (hψ : ψ.IsGsDiagram)
    (hl : Vs.length = φ.outs.length) :
    Compatible L' hψ (f ≫ select Vs (filterPos φ.outs Wk hl)) :=
  hf.of_eq_restrict hs e L' hw hb hψ hl

example {L : φ.Labeling Sg} {hφ : φ.IsGsDiagram} {Ws Vs : List C}
    {f : tensorList Ws ⟶ tensorList Vs} (hf : Compatible L hφ f) (Wk : Finset W) :
    Compatible (L.marginal Wk) (φ.isGsDiagram_marginal hφ Wk)
      (f ≫ select Vs (filterPos φ.outs Wk hf.length_eq)) :=
  hf.marginal Wk

end Compatible

end CategoryTheory.GsDiagram
