/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Peluang.Diagram.Reach

/-!
# Gs-monoidal string diagrams, their normalization and generalized causal models

A `GsDiagram W B` has a `Finset` of wires in `W`, a `Finset` of boxes in `B`, the ordered input
and output wires of each box, and the ordered global inputs and outputs (Fritz–Klingler,
arXiv:2207.05740 v3, Def. 4 (p. 15)). Every definition is on this concrete data, with no quotient
by isomorphism of diagrams, and no labeling `σ` of the wires and boxes.

## Main definitions

* `CategoryTheory.GsDiagram` - a diagram with list ports.
* `CategoryTheory.GsDiagram.IsGsDiagram` - well formed, acyclic and left monogamous (Def. 4).
* `CategoryTheory.GsDiagram.Eliminable`, `CategoryTheory.GsDiagram.IsNormalized` - Def. 7.
* `CategoryTheory.GsDiagram.normalize` - the normalized version (Def. 7).
* `CategoryTheory.GsDiagram.IsCausalModel`, `CategoryTheory.GsDiagram.IsPureBloom` - Defs. 9
  and 10.
* `CategoryTheory.GsDiagram.marginal` - the marginal `φ_W` of p. 25.

## Main results

* `CategoryTheory.GsDiagram.isNormalized_normalize` - `normalize φ` is normalized.
* `CategoryTheory.GsDiagram.normalize_of_isNormalized` - `normalize` fixes a normalized diagram.
* `CategoryTheory.GsDiagram.isGsDiagram_marginal` - a marginal of a gs-monoidal string diagram
  is one.
* `CategoryTheory.GsDiagram.isCausalModel_marginal` - a marginal of a generalized causal model
  is one.
-/

@[expose] public section

namespace CategoryTheory

open Relation

/-- A gs-monoidal string diagram with ordered port lists (Fritz–Klingler, arXiv:2207.05740 v3,
Def. 4 (p. 15)), for types `W` of wires and `B` of boxes: a `Finset` of wires, a `Finset` of
boxes, the ordered input and output wires of each box, the global inputs `ins` (the leg `p`) and
the global outputs `outs` (the leg `q`). The data carries no labeling `σ` of wires and boxes, and
two diagrams that differ by a renaming of wires or boxes are different terms. -/
structure GsDiagram (W B : Type*) where
  /-- The wires. -/
  wires : Finset W
  /-- The boxes. -/
  boxes : Finset B
  /-- The ordered input wires of a box. -/
  inp : B → List W
  /-- The ordered output wires of a box. -/
  out : B → List W
  /-- The global inputs, the leg `p`. -/
  ins : List W
  /-- The global outputs, the leg `q`. -/
  outs : List W

namespace GsDiagram

variable {W B : Type*} [DecidableEq W] (φ : GsDiagram W B)

omit [DecidableEq W] in
/-- For a diagram `φ`, every port of a box of `φ.boxes` and every global input and output of `φ`
lies in `φ.wires`. -/
def WellFormed : Prop :=
  (∀ b ∈ φ.boxes, ∀ w ∈ φ.inp b, w ∈ φ.wires) ∧ (∀ b ∈ φ.boxes, ∀ w ∈ φ.out b, w ∈ φ.wires) ∧
    (∀ w ∈ φ.ins, w ∈ φ.wires) ∧ ∀ w ∈ φ.outs, w ∈ φ.wires

instance instDecidableWellFormed : Decidable φ.WellFormed := by
  unfold WellFormed; infer_instance

/-- `in(b, A)` of Fritz–Klingler, arXiv:2207.05740 v3, p. 14, for a diagram `φ`, a box `b` and a
wire `A`: the number of entries of the input list of `b` equal to `A`, counted over the input
ports of `b`. -/
def inCount (b : B) (A : W) : ℕ := (φ.inp b).count A

/-- `out(b, A)` of Fritz–Klingler, arXiv:2207.05740 v3, p. 14, for a diagram `φ`, a box `b` and a
wire `A`: the number of entries of the output list of `b` equal to `A`, counted over the output
ports of `b`. -/
def outCount (b : B) (A : W) : ℕ := (φ.out b).count A

/-- `A → C` of Fritz–Klingler, arXiv:2207.05740 v3, Def. 23 (ii) (p. 25), for a diagram `φ` and
wires `A`, `C`: some box of `φ.boxes` has `A` among its inputs and `C` among its outputs, with
`inCount b A ≥ 1` and `outCount b C ≥ 1` (the page prints `= 1`). -/
def Arrow (A C : W) : Prop := ∃ b ∈ φ.boxes, 1 ≤ φ.inCount b A ∧ 1 ≤ φ.outCount b C

instance instDecidableRelArrow : DecidableRel φ.Arrow :=
  fun _ _ => by unfold Arrow; infer_instance

/-- Condition (i) of Fritz–Klingler, arXiv:2207.05740 v3, Def. 4 (p. 15), for a diagram `φ`: no
wire reaches itself by one or more `Arrow` steps. -/
def IsAcyclic : Prop := ∀ A, ¬ TransGen φ.Arrow A A

instance instDecidableIsAcyclic [Fintype W] : Decidable φ.IsAcyclic :=
  decidable_of_iff (∀ A C, φ.Arrow A C → A ∉ reachSet φ.Arrow C) <| by
    simp only [IsAcyclic, TransGen.head'_iff, mem_reachSet_iff, not_exists, not_and]

/-- Condition (ii) of Fritz–Klingler, arXiv:2207.05740 v3, Def. 4 (p. 15), for a diagram `φ`:
each wire of `φ.wires` is a global input or a box output exactly once in total, counted over the
global input list and the output lists of the boxes of `φ.boxes`. -/
def IsLeftMonogamous : Prop :=
  ∀ w ∈ φ.wires, φ.ins.count w + ∑ b ∈ φ.boxes, φ.outCount b w = 1

instance instDecidableIsLeftMonogamous : Decidable φ.IsLeftMonogamous := by
  unfold IsLeftMonogamous; infer_instance

/-- A gs-monoidal string diagram of Fritz–Klingler, arXiv:2207.05740 v3, Def. 4 (p. 15), for a
diagram `φ`: well formed, acyclic and left monogamous. -/
def IsGsDiagram : Prop := φ.WellFormed ∧ φ.IsAcyclic ∧ φ.IsLeftMonogamous

instance instDecidableIsGsDiagram [Fintype W] : Decidable φ.IsGsDiagram := by
  unfold IsGsDiagram; infer_instance

omit [DecidableEq W] in
/-- An eliminable box of Fritz–Klingler, arXiv:2207.05740 v3, Def. 7 (p. 18), for a diagram `φ`
and a box `b`: no output wire of `b` is a global output of `φ` or an input of a box of
`φ.boxes`. -/
def Eliminable (b : B) : Prop :=
  ∀ w ∈ φ.out b, w ∉ φ.outs ∧ ∀ b' ∈ φ.boxes, w ∉ φ.inp b'

instance instDecidablePredEliminable : DecidablePred φ.Eliminable :=
  fun _ => by unfold Eliminable; infer_instance

-- WITNESS: none (the count form of Def. 7 on p. 18; a restatement of `Eliminable`)
/-- For a diagram `φ` and a box `b`, `b` is eliminable if and only if every wire `w` with
`0 < outCount b w` has `outs.count w = 0` and `inCount b' w = 0` for every box `b'` of
`φ.boxes`. -/
theorem eliminable_iff_count (b : B) : φ.Eliminable b ↔
    ∀ w, 0 < φ.outCount b w → φ.outs.count w = 0 ∧ ∀ b' ∈ φ.boxes, φ.inCount b' w = 0 := by
  simp [Eliminable, outCount, inCount, List.count_eq_zero]

omit [DecidableEq W] in
/-- A normalized diagram of Fritz–Klingler, arXiv:2207.05740 v3, Def. 7 (p. 18), for a diagram
`φ`: no box of `φ.boxes` is eliminable. -/
def IsNormalized : Prop := ∀ b ∈ φ.boxes, ¬ φ.Eliminable b

instance instDecidableIsNormalized : Decidable φ.IsNormalized := by
  unfold IsNormalized; infer_instance

/-- For a diagram `φ`, the boxes of `φ.boxes` that are eliminable. -/
def eliminableBoxes : Finset B := φ.boxes.filter φ.Eliminable

/-- For a diagram `φ`, the diagram with every eliminable box of `φ.boxes` and its output wires
removed, and the ports and global inputs and outputs unchanged. -/
def step : GsDiagram W B :=
  { φ with
    boxes := φ.boxes.filter (¬ φ.Eliminable ·)
    wires := φ.wires \ φ.eliminableBoxes.biUnion fun b => (φ.out b).toFinset }

/-- For `n : ℕ` and a diagram `ψ`, `step` iterated on `ψ` until the diagram is normalized, at
most `n` times. -/
def normalizeAux : ℕ → GsDiagram W B → GsDiagram W B
  | 0, ψ => ψ
  | n + 1, ψ => if ψ.IsNormalized then ψ else normalizeAux n ψ.step

/-- The normalized version of Fritz–Klingler, arXiv:2207.05740 v3, Def. 7 (p. 18), for a diagram
`φ`: `step` iterated until no box is eliminable, where each `step` removes every eliminable box
at once. Its uniqueness over the orders of elimination is not stated. -/
def normalize : GsDiagram W B := normalizeAux φ.boxes.card φ

-- WITNESS: none (step of isNormalized_normalize; witnessed through it)
/-- For a diagram `φ` that is not normalized, `φ.step` has fewer boxes than `φ`. -/
theorem card_boxes_step_lt (h : ¬ φ.IsNormalized) : φ.step.boxes.card < φ.boxes.card := by
  refine Finset.card_lt_card (Finset.filter_ssubset.2 ?_)
  simpa [IsNormalized] using h

-- WITNESS: none (step of isNormalized_normalize; witnessed through it)
/-- For `n : ℕ` and a diagram `ψ` with at most `n` boxes, `normalizeAux n ψ` is normalized. -/
theorem isNormalized_normalizeAux (n : ℕ) (ψ : GsDiagram W B) (h : ψ.boxes.card ≤ n) :
    (normalizeAux n ψ).IsNormalized := by
  induction n generalizing ψ with
  | zero =>
    rw [Nat.le_zero, Finset.card_eq_zero] at h
    simp [normalizeAux, IsNormalized, h]
  | succ n ih =>
    by_cases hψ : ψ.IsNormalized
    · simp [normalizeAux, hψ]
    · simp only [normalizeAux, hψ, ↓reduceIte]
      exact ih _ (by have := ψ.card_boxes_step_lt hψ; omega)

/-- For a diagram `φ`, `φ.normalize` is normalized. -/
theorem isNormalized_normalize : φ.normalize.IsNormalized :=
  isNormalized_normalizeAux _ _ le_rfl

/-- For a normalized diagram `φ`, `φ.normalize = φ`. -/
theorem normalize_of_isNormalized (h : φ.IsNormalized) : φ.normalize = φ := by
  unfold normalize
  cases φ.boxes.card with
  | zero => rfl
  | succ n => simp [normalizeAux, h]

-- WITNESS: none (step of isCausalModel_marginal; witnessed through it)
/-- For `n : ℕ` and a diagram `ψ`, `normalizeAux n ψ` has the global outputs of `ψ`. -/
theorem outs_normalizeAux (n : ℕ) (ψ : GsDiagram W B) : (normalizeAux n ψ).outs = ψ.outs := by
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih =>
    by_cases hψ : ψ.IsNormalized
    · simp [normalizeAux, hψ]
    · simp only [normalizeAux, hψ, ↓reduceIte, ih]
      rfl

-- WITNESS: none (step of isCausalModel_marginal; witnessed through it)
/-- For a diagram `φ`, `φ.normalize` has the global outputs of `φ`. -/
theorem outs_normalize : φ.normalize.outs = φ.outs := outs_normalizeAux _ _

-- WITNESS: none (step of isGsDiagram_marginal; witnessed through it)
/-- For a well-formed, left-monogamous diagram `φ`, two boxes of `φ.boxes` that share an output
wire are equal. -/
theorem eq_of_mem_out_of_mem_out (hwf : φ.WellFormed) (hlm : φ.IsLeftMonogamous) {b b' : B}
    (hb : b ∈ φ.boxes) (hb' : b' ∈ φ.boxes) {w : W} (h : w ∈ φ.out b) (h' : w ∈ φ.out b') :
    b = b' := by
  classical
  by_contra hne
  have hw := hlm w (hwf.2.1 b hb w h)
  have h1 : 0 < φ.outCount b w := List.count_pos_iff.2 h
  have h2 : 0 < φ.outCount b' w := List.count_pos_iff.2 h'
  have e1 := Finset.add_sum_erase φ.boxes (fun x => φ.outCount x w) hb
  have e2 := Finset.add_sum_erase (φ.boxes.erase b) (fun x => φ.outCount x w)
    (Finset.mem_erase.2 ⟨Ne.symm hne, hb'⟩)
  omega

-- WITNESS: none (step of isGsDiagram_marginal; witnessed through it)
/-- For a well-formed, left-monogamous diagram `φ`, an output wire of a box of `φ.boxes` is not a
global input of `φ`. -/
theorem not_mem_ins_of_mem_out (hwf : φ.WellFormed) (hlm : φ.IsLeftMonogamous) {b : B}
    (hb : b ∈ φ.boxes) {w : W} (h : w ∈ φ.out b) : w ∉ φ.ins := by
  classical
  intro hi
  have hw := hlm w (hwf.2.1 b hb w h)
  have h1 : 0 < φ.ins.count w := List.count_pos_iff.2 hi
  have h2 : 0 < φ.outCount b w := List.count_pos_iff.2 h
  have e1 := Finset.add_sum_erase φ.boxes (fun x => φ.outCount x w) hb
  omega

-- WITNESS: none (step of isGsDiagram_marginal; witnessed through it)
/-- For a diagram `φ` and a wire `w`, `w` is a wire of `φ.step` if and only if it is a wire of
`φ` and no eliminable box of `φ.boxes` has it as an output. -/
theorem mem_wires_step {w : W} : w ∈ φ.step.wires ↔
    w ∈ φ.wires ∧ ∀ b ∈ φ.boxes, φ.Eliminable b → w ∉ φ.out b := by
  simp [step, eliminableBoxes]

-- WITNESS: none (step of isGsDiagram_marginal; witnessed through it)
/-- For a gs-monoidal string diagram `φ`, `φ.step` is a gs-monoidal string diagram. -/
theorem isGsDiagram_step (h : φ.IsGsDiagram) : φ.step.IsGsDiagram := by
  obtain ⟨hwf, hac, hlm⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b hb w hw
    rw [step, Finset.mem_filter] at hb
    exact φ.mem_wires_step.2 ⟨hwf.1 b hb.1 w hw, fun b' _ he hw' => (he w hw').2 b hb.1 hw⟩
  · intro b hb w hw
    rw [step, Finset.mem_filter] at hb
    refine φ.mem_wires_step.2 ⟨hwf.2.1 b hb.1 w hw, fun b' hb' he hw' => hb.2 ?_⟩
    rwa [φ.eq_of_mem_out_of_mem_out hwf hlm hb.1 hb' hw hw']
  · intro w hw
    exact φ.mem_wires_step.2
      ⟨hwf.2.2.1 w hw, fun b' hb' _ hw' => φ.not_mem_ins_of_mem_out hwf hlm hb' hw' hw⟩
  · intro w hw
    exact φ.mem_wires_step.2 ⟨hwf.2.2.2 w hw, fun b' _ he hw' => (he w hw').1 hw⟩
  · intro A hA
    exact hac A (TransGen.mono (fun a c ⟨b, hb, h1, h2⟩ => ⟨b, (Finset.mem_filter.1 hb).1, h1, h2⟩)
      A A hA)
  · intro w hw
    obtain ⟨hw, hne⟩ := φ.mem_wires_step.1 hw
    have h0 : ∑ b ∈ φ.boxes.filter (fun b => ¬¬ φ.Eliminable b), φ.outCount b w = 0 :=
      Finset.sum_eq_zero fun b hb => by
        rw [Finset.mem_filter, not_not] at hb
        exact List.count_eq_zero.2 (hne b hb.1 hb.2)
    have := Finset.sum_filter_add_sum_filter_not φ.boxes (fun b => ¬ φ.Eliminable b)
      (fun b => φ.outCount b w)
    rw [← hlm w hw, ← this, h0, add_zero]
    rfl

-- WITNESS: none (step of isGsDiagram_marginal; witnessed through it)
/-- For `n : ℕ` and a gs-monoidal string diagram `ψ`, `normalizeAux n ψ` is a gs-monoidal string
diagram. -/
theorem isGsDiagram_normalizeAux (n : ℕ) (ψ : GsDiagram W B) (h : ψ.IsGsDiagram) :
    (normalizeAux n ψ).IsGsDiagram := by
  induction n generalizing ψ with
  | zero => exact h
  | succ n ih =>
    by_cases hψ : ψ.IsNormalized
    · simp only [normalizeAux, hψ, ↓reduceIte]
      exact h
    · simp only [normalizeAux, hψ, ↓reduceIte]
      exact ih _ (ψ.isGsDiagram_step h)

-- WITNESS: none (step of isGsDiagram_marginal; witnessed through it)
/-- For a gs-monoidal string diagram `φ`, `φ.normalize` is a gs-monoidal string diagram. -/
theorem isGsDiagram_normalize (h : φ.IsGsDiagram) : φ.normalize.IsGsDiagram :=
  isGsDiagram_normalizeAux _ _ h

/-- A generalized causal model of Fritz–Klingler, arXiv:2207.05740 v3, Def. 9 (p. 19), for a
diagram `φ`: a normalized gs-monoidal string diagram whose global output list has no
repeats. -/
def IsCausalModel : Prop := φ.IsGsDiagram ∧ φ.IsNormalized ∧ φ.outs.Nodup

instance instDecidableIsCausalModel [Fintype W] : Decidable φ.IsCausalModel := by
  unfold IsCausalModel; infer_instance

/-- A pure bloom of Fritz–Klingler, arXiv:2207.05740 v3, Def. 10 (p. 19), for a diagram `φ`: a
generalized causal model whose global outputs are exactly the wires of `φ`. -/
def IsPureBloom : Prop := φ.IsCausalModel ∧ φ.outs.toFinset = φ.wires

instance instDecidableIsPureBloom [Fintype W] : Decidable φ.IsPureBloom := by
  unfold IsPureBloom; infer_instance

/-- The marginal `φ_W` of Fritz–Klingler, arXiv:2207.05740 v3, p. 25, for a diagram `φ` and a
`Finset` `Wk` of wires: the diagram `φ` with the global outputs outside `Wk` dropped from `outs`,
normalized. -/
def marginal (Wk : Finset W) : GsDiagram W B :=
  normalize { φ with outs := φ.outs.filter (· ∈ Wk) }

/-- For a gs-monoidal string diagram `φ` and a `Finset` `Wk` of wires, `φ.marginal Wk` is a
gs-monoidal string diagram. -/
theorem isGsDiagram_marginal (h : φ.IsGsDiagram) (Wk : Finset W) :
    (φ.marginal Wk).IsGsDiagram :=
  isGsDiagram_normalize _ ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1,
    fun w hw => h.1.2.2.2 w (List.mem_of_mem_filter hw)⟩, h.2.1, h.2.2⟩

/-- For a generalized causal model `φ` and a `Finset` `Wk` of wires, `φ.marginal Wk` is a
generalized causal model. -/
theorem isCausalModel_marginal (h : φ.IsCausalModel) (Wk : Finset W) :
    (φ.marginal Wk).IsCausalModel :=
  ⟨φ.isGsDiagram_marginal h.1 Wk, isNormalized_normalize _,
    by rw [marginal, outs_normalize]; exact h.2.2.filter _⟩

end GsDiagram

end CategoryTheory
