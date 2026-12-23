/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.BoxOrder
import PeluangLint

/-!
# Tests for `Peluang.Diagram.BoxOrder`

`Runnable`, `stateAfter`, `IsBoxOrder`, `IsFinalBox` and `initial` unfold to their definitions. The
`Decidable` instance of `Runnable` by instance search, and `decide` with it on `fork`. `fork` is a
gs-monoidal string diagram with the two box orders `[0, 1, 2]` and `[0, 2, 1]`, and `[1, 0, 2]` is
not one. The boxes `1` and `2` of `fork` are final and the box `0` is not. `fork.initial` is a pure
bloom at each prefix of `[0, 1, 2]`, and not at `[1]`. The diagram with no wire and no box is a pure
bloom with no final box. The diagram with one wire, a global input and output, and a box that reads
it and has no output is a gs-monoidal string diagram whose `initial` at its box order is not a pure
bloom. Each theorem of the file applied at variables.
-/

public section

namespace CategoryTheory.GsDiagram

variable {W B : Type*} (φ : GsDiagram W B)

example (ws : List W) : φ.Runnable ws [] ↔ True := Iff.rfl

example (ws : List W) (b : B) (bs : List B) :
    φ.Runnable ws (b :: bs) ↔
      b ∈ φ.boxes ∧ (∀ w ∈ φ.inp b, w ∈ ws) ∧ φ.Runnable (ws ++ φ.out b) bs :=
  Iff.rfl

example (ws : List W) (bs : List B) : φ.stateAfter ws bs = ws ++ bs.flatMap φ.out := rfl

example (bs : List B) :
    φ.IsBoxOrder bs ↔ bs.Nodup ∧ (∀ b, b ∈ bs ↔ b ∈ φ.boxes) ∧ φ.Runnable φ.ins bs :=
  Iff.rfl

example [DecidableEq W] (b : B) :
    φ.IsFinalBox b ↔
      b ∈ φ.boxes ∧ ∀ w ∈ φ.out b, (∀ b' ∈ φ.boxes, w ∉ φ.inp b') ∧ φ.outs.count w = 1 :=
  Iff.rfl

example [DecidableEq W] [DecidableEq B] (ws : List W) (bs : List B) :
    Decidable (φ.Runnable ws bs) :=
  inferInstance

example [DecidableEq W] [DecidableEq B] (l₁ : List B) :
    φ.initial l₁ = ⟨(φ.stateAfter φ.ins l₁).toFinset, l₁.toFinset, φ.inp, φ.out, φ.ins,
      φ.stateAfter φ.ins l₁⟩ :=
  rfl

/-! ### `fork` -/

example : fork.Runnable [] [0, 1, 2] := by
  decide

example : ¬ fork.Runnable [] [1, 0, 2] := by
  decide

example : fork.IsGsDiagram := by
  decide

example : fork.IsBoxOrder [0, 1, 2] := by
  unfold IsBoxOrder
  decide

example : fork.IsBoxOrder [0, 2, 1] := by
  unfold IsBoxOrder
  decide

example : ¬ fork.IsBoxOrder [1, 0, 2] := by
  unfold IsBoxOrder
  decide

example : fork.IsFinalBox 1 ∧ fork.IsFinalBox 2 ∧ ¬ fork.IsFinalBox 0 := by
  unfold IsFinalBox
  refine ⟨?_, ?_, ?_⟩ <;> decide

example : ∃ φ : GsDiagram (Fin 0) (Fin 0), φ.IsPureBloom ∧ ¬ ∃ b, φ.IsFinalBox b :=
  ⟨⟨∅, ∅, fun _ => [], fun _ => [], [], []⟩, by decide, fun ⟨b, _⟩ => b.elim0⟩

example : fork.IsPureBloom := by
  decide

example : (fork.initial [0, 1]).boxes = {0, 1} ∧
    (fork.initial [0, 1]).outs = fork.out 0 ++ fork.out 1 := by
  decide

example : (fork.initial []).IsPureBloom ∧ (fork.initial [0]).IsPureBloom ∧
    (fork.initial [0, 1]).IsPureBloom ∧ (fork.initial [0, 1, 2]).IsPureBloom := by
  decide

example : ¬ (fork.initial [1]).IsPureBloom := by
  decide

/-! ### A box with no output -/

example : ∃ φ : GsDiagram (Fin 1) (Fin 1), φ.ins = [0] ∧ φ.outs = [0] ∧ φ.inp 0 = [0] ∧
    φ.out 0 = [] ∧ φ.IsGsDiagram ∧ φ.IsBoxOrder [0] ∧ ¬ (φ.initial [0]).IsPureBloom :=
  ⟨⟨{0}, {0}, fun _ => [0], fun _ => [], [0], [0]⟩, rfl, rfl, rfl, rfl, by decide,
    by unfold IsBoxOrder; decide, by decide⟩

/-! ### The theorems at variables -/

example (ws : List W) (bs : List B) : φ.Runnable ws bs ↔
    (∀ b ∈ bs, b ∈ φ.boxes) ∧ ∀ l₁ b l₂, bs = l₁ ++ b :: l₂ →
      ∀ w ∈ φ.inp b, w ∈ ws ∨ ∃ c ∈ l₁, w ∈ φ.out c :=
  φ.runnable_iff ws bs

variable {φ}

example (ws : List W) (b : B) (bs : List B) :
    φ.stateAfter ws (b :: bs) = φ.stateAfter (ws ++ φ.out b) bs :=
  stateAfter_cons ws b bs

example {ws : List W} {b : B} {bs : List B} {w : W} :
    w ∈ φ.stateAfter ws (b :: bs) ↔ w ∈ φ.stateAfter (ws ++ φ.out b) bs :=
  mem_stateAfter_cons

example {ws ws' : List W} {bs : List B} (h : ∀ v ∈ ws', v ∈ ws) (hr : φ.Runnable ws' bs) :
    φ.Runnable ws bs :=
  hr.mono h

example {ws : List W} {l₁ l₂ : List B} : φ.Runnable ws (l₁ ++ l₂) ↔
    φ.Runnable ws l₁ ∧ φ.Runnable (φ.stateAfter ws l₁) l₂ :=
  runnable_append

example {ws : List W} {bs : List B} (hr : φ.Runnable ws bs) {b : B} (hb : b ∈ bs) {w : W}
    (hw : w ∈ φ.inp b) : w ∈ φ.stateAfter ws bs :=
  hr.mem_stateAfter hb hw

variable [DecidableEq W]

example (hac : φ.IsAcyclic) (b : φ.boxes) :
    ¬ Relation.TransGen (fun b c : φ.boxes => ∃ w ∈ φ.out b, w ∈ φ.inp c) b b :=
  hac.not_transGen_feeds b

example (hac : φ.IsAcyclic) {s : Finset B} (hs : s ⊆ φ.boxes) (hne : s.Nonempty) :
    ∃ b ∈ s, ∀ c ∈ s, ∀ w ∈ φ.out c, w ∉ φ.inp b :=
  hac.exists_initial hs hne

example (hac : φ.IsAcyclic) (hne : φ.boxes.Nonempty) :
    ∃ b ∈ φ.boxes, ∀ w ∈ φ.out b, ∀ b' ∈ φ.boxes, w ∉ φ.inp b' :=
  hac.exists_unread hne

example (h : φ.IsPureBloom) (hne : φ.boxes.Nonempty) : ∃ b, φ.IsFinalBox b :=
  h.exists_isFinalBox hne

example (hac : φ.IsAcyclic) (s : Finset B) (hs : s ⊆ φ.boxes) (ws : List W)
    (H : ∀ c ∈ s, ∀ w ∈ φ.inp c, w ∈ ws ∨ ∃ c' ∈ s, w ∈ φ.out c') :
    ∃ bs : List B, bs.Nodup ∧ (∀ b, b ∈ bs ↔ b ∈ s) ∧ φ.Runnable ws bs :=
  hac.exists_runnable s hs ws H

example (h : φ.IsGsDiagram) : ∃ bs, φ.IsBoxOrder bs :=
  h.exists_isBoxOrder

example {bs : List B} (h : φ.IsBoxOrder bs) (w : W) :
    (φ.stateAfter φ.ins bs).count w = φ.ins.count w + ∑ b ∈ φ.boxes, φ.outCount b w :=
  h.count_stateAfter w

example (hφ : φ.IsGsDiagram) {bs : List B} (h : φ.IsBoxOrder bs) {w : W} (hw : w ∈ φ.wires) :
    w ∈ φ.stateAfter φ.ins bs :=
  h.mem_stateAfter hφ hw

example (hφ : φ.IsGsDiagram) {bs : List B} (h : φ.IsBoxOrder bs) :
    (φ.stateAfter φ.ins bs).Nodup :=
  h.nodup_stateAfter hφ

example (hφ : φ.IsGsDiagram) {l₁ l₂ : List B} (h : φ.IsBoxOrder (l₁ ++ l₂)) {A D : W}
    (hA : φ.Ancestor A D) (hD : D ∈ φ.stateAfter φ.ins l₁) : A ∈ φ.stateAfter φ.ins l₁ :=
  h.mem_stateAfter_of_ancestor hφ hA hD

example (hwf : φ.WellFormed) {bs : List B} (hb : ∀ b ∈ bs, b ∈ φ.boxes) {w : W}
    (hw : w ∈ φ.stateAfter φ.ins bs) : w ∈ φ.wires :=
  hwf.mem_wires_of_mem_stateAfter hb hw

example [Fintype W] (hφ : φ.IsGsDiagram) {l₁ l₂ : List B} (h : φ.IsBoxOrder (l₁ ++ l₂)) :
    φ.ancestors (φ.stateAfter φ.ins l₁).toFinset = (φ.stateAfter φ.ins l₁).toFinset :=
  h.ancestors_stateAfter hφ

example (hφ : φ.IsPureBloom) {bs : List B} (h : φ.IsBoxOrder bs) :
    (φ.stateAfter φ.ins bs).Perm φ.outs :=
  h.perm_stateAfter_outs hφ

example (hφ : φ.IsGsDiagram) {l₁ l₂ : List B} (h : φ.IsBoxOrder (l₁ ++ l₂)) :
    (φ.stateAfter φ.ins l₁).Nodup :=
  h.nodup_stateAfter_left hφ

variable [DecidableEq B]

example {l₁ l₂ : List B} (h : φ.IsBoxOrder (l₁ ++ l₂)) : (φ.initial l₁).IsBoxOrder l₁ :=
  h.isBoxOrder_initial

example (hφ : φ.IsGsDiagram) {l₁ l₂ : List B} (h : φ.IsBoxOrder (l₁ ++ l₂)) :
    (φ.initial l₁).IsGsDiagram :=
  h.isGsDiagram_initial hφ

example (hφ : φ.IsGsDiagram) : (φ.initial []).IsGsDiagram :=
  hφ.isGsDiagram_initial_nil

example (hφ : φ.IsPureBloom) {l₁ l₂ : List B} (h : φ.IsBoxOrder (l₁ ++ l₂)) :
    (φ.initial l₁).IsPureBloom :=
  h.isPureBloom_initial hφ

end CategoryTheory.GsDiagram
