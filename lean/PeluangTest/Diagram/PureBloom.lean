/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.PureBloom
import PeluangLint

/-!
# Tests for `Peluang.Diagram.PureBloom`

`restrict` unfolds to its definition, and each theorem of the file is applied at variables.
`IsCausalModel.exists_tripartition` at `forkInput` with `X = {X}`, `Y = {Y, W}`, `Z = {Z}`, where
the wire `A` is not a global output, with its hypotheses by `decide`. `collider` with the global
outputs `[X, Y]`, which is not normalized: `∅` d-separates `X` and `Y`, and no `X' ⊇ {X}` and
`Y' ⊇ {Y}` that hold every wire are d-separated by `∅` with every wire as a global output.
-/

public section

namespace CategoryTheory.GsDiagram

variable {W B : Type*}

example (φ : GsDiagram W B) (s : Finset B) (t : Finset W) (vs : List W) :
    φ.restrict s t vs = { φ with wires := t, boxes := s, outs := vs } :=
  rfl

variable [DecidableEq W] {φ : GsDiagram W B} {X Y Z : Finset W}

example {s : Finset B} {t : Finset W} {vs : List W} (hs : s ⊆ φ.boxes) {ws : List W} {bs : List B}
    (h : (φ.restrict s t vs).Runnable ws bs) : φ.Runnable ws bs :=
  h.of_restrict hs

example {s : Finset B} {t : Finset W} {vs : List W} (h : φ.IsGsDiagram) (hs : s ⊆ φ.boxes)
    {l₁ : List B} (h₁ : (φ.restrict s t vs).IsBoxOrder l₁) :
    ∃ l₂, φ.IsBoxOrder (l₁ ++ l₂) ∧ ∀ b ∈ l₂, b ∉ s :=
  h₁.exists_append_of_restrict h hs

example (h : φ.IsGsDiagram) {l : List W} (hl : ∀ v ∈ l, v ∈ φ.wires) :
    ({ φ with outs := l } : GsDiagram W B).IsGsDiagram :=
  h.outs hl

example (h : φ.IsGsDiagram) (hn : φ.IsNormalized) {l : List W} (hl : l.Nodup)
    (hw : l.toFinset = φ.wires) : ({ φ with outs := l } : GsDiagram W B).IsPureBloom :=
  h.isPureBloom_outs hn hl hw

example (n : ℕ) (ψ : GsDiagram W B) : (normalizeAux n ψ).ins = ψ.ins := ins_normalizeAux n ψ

example (Wk : Finset W) : (φ.marginal Wk).ins = φ.ins := φ.ins_marginal Wk

example (Wk : Finset W) : φ.marginal Wk =
    φ.restrict (φ.marginal Wk).boxes (φ.marginal Wk).wires (φ.outs.filter (· ∈ Wk)) :=
  φ.marginal_eq_restrict Wk

example : (φ.marginal (X ∪ Y ∪ Z)).DSeparates X Y Z ↔ φ.DSeparates X Y Z :=
  dSeparates_marginal_iff

example (h : φ.DSeparates X Y Z) {X' Y' : Finset W} (hX : X' ⊆ X) (hY : Y' ⊆ Y)
    (ho : ∀ w ∈ φ.outs, w ∈ X ∪ Y ∪ Z → w ∈ X' ∪ Y' ∪ Z) : φ.DSeparates X' Y' Z :=
  h.mono hX hY ho

example (hd : φ.DSeparates X Y Z) (hn : φ.IsNormalized) (ho : ∀ w ∈ φ.outs, w ∈ X ∪ Y ∪ Z)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (l : List W) :
    ∃ X' Y' : Finset W, X ⊆ X' ∧ Y ⊆ Y' ∧ φ.wires ⊆ X' ∪ Y' ∪ Z ∧ Disjoint X' Y' ∧
      Disjoint X' Z ∧ Disjoint Y' Z ∧ ({ φ with outs := l }).DSeparates X' Y' Z :=
  hd.exists_superset hn ho hXZ hYZ l

example (hφ : φ.IsCausalModel) (hp : X ∪ Y ∪ Z = φ.outs.toFinset) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (hd : φ.DSeparates X Y Z) {l : List W} (hl : l.toFinset = φ.wires) :
    ∃ X' Y' : Finset W, X ⊆ X' ∧ Y ⊆ Y' ∧
      X' ∪ Y' ∪ Z = ({ φ with outs := l } : GsDiagram W B).outs.toFinset ∧ Disjoint X' Y' ∧
      Disjoint X' Z ∧ Disjoint Y' Z ∧ ({ φ with outs := l }).DSeparates X' Y' Z :=
  hφ.exists_tripartition hp hXZ hYZ hd hl

/-! ### `forkInput` -/

example : (3 : Fin 5) ∈ forkInput.wires ∧ 3 ∉ forkInput.outs := by
  decide

example : ({ forkInput with outs := [0, 1, 2, 3, 4] } : GsDiagram (Fin 5) (Fin 4)).IsPureBloom :=
  forkInput_isCausalModel.1.isPureBloom_outs forkInput_isCausalModel.2.1 (by decide) (by decide)

example : ∃ X' Y' : Finset (Fin 5), {0} ⊆ X' ∧ {2, 4} ⊆ Y' ∧
    X' ∪ Y' ∪ {1} = ({ forkInput with outs := [0, 1, 2, 3, 4] } :
      GsDiagram (Fin 5) (Fin 4)).outs.toFinset ∧ Disjoint X' Y' ∧ Disjoint X' {1} ∧
    Disjoint Y' {1} ∧ ({ forkInput with outs := [0, 1, 2, 3, 4] }).DSeparates X' Y' {1} :=
  forkInput_isCausalModel.exists_tripartition (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-! ### `collider` with two global outputs -/

example : ({ collider with outs := [0, 1] } : GsDiagram (Fin 4) (Fin 4)).IsGsDiagram ∧
    ¬ ({ collider with outs := [0, 1] } : GsDiagram (Fin 4) (Fin 4)).IsNormalized := by
  decide

example : ({ collider with outs := [0, 1] } : GsDiagram (Fin 4) (Fin 4)).DSeparates {0} {1} ∅ := by
  decide

example : (({ collider with outs := [0, 1, 2, 3] } : GsDiagram (Fin 4) (Fin 4)).cut ∅).UPath
    0 1 := by
  decide

example : ¬ ∃ X' Y' : Finset (Fin 4), {0} ⊆ X' ∧ {1} ⊆ Y' ∧
    ({ collider with outs := [0, 1] } : GsDiagram (Fin 4) (Fin 4)).wires ⊆ X' ∪ Y' ∪ ∅ ∧
      ({ collider with outs := [0, 1, 2, 3] } : GsDiagram (Fin 4) (Fin 4)).DSeparates X' Y' ∅ := by
  rintro ⟨X', Y', hX, hY, hc, h⟩
  refine h 0 (by simpa using hX) 1 (by simpa using hY) ?_
  rw [marginal_eq_self (by decide) fun w _ => hc (Finset.mem_univ w)]
  decide

end CategoryTheory.GsDiagram
