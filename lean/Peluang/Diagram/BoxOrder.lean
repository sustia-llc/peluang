/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Card
public import Peluang.Diagram.Classical

/-!
# Box orders of gs-monoidal string diagrams

A box order of a diagram `φ` lists the boxes of `φ`, each once, each after the boxes that make its
input wires. The wires that a list of boxes has made from a list `ws` of wires are
`φ.stateAfter ws bs`. The diagram of the boxes `l₁`, with every wire that they make from the global
inputs as a global output, is `φ.initial l₁`.

## Main definitions

* `CategoryTheory.GsDiagram.Runnable` - each box of a list has its input wires made before it.
* `CategoryTheory.GsDiagram.stateAfter` - the wires made by a list of boxes.
* `CategoryTheory.GsDiagram.IsBoxOrder` - a box order.
* `CategoryTheory.GsDiagram.IsFinalBox` - a final box (Fritz–Liang, arXiv:2204.02284 v3,
  Def. 4.5 (c)).
* `CategoryTheory.GsDiagram.initial` - the diagram of a list of boxes, with every wire made as
  output.

## Main results

* `CategoryTheory.GsDiagram.IsPureBloom.exists_isFinalBox` - a pure bloom with a box has a final
  box (Fritz–Klingler, arXiv:2207.05740 v3, Lemma 27, footnote 8 (p. 29)).
* `CategoryTheory.GsDiagram.IsGsDiagram.exists_isBoxOrder` - a gs-monoidal string diagram has a
  box order (arXiv:2207.05740 v3, Lemma 30, proof (p. 31)).
* `CategoryTheory.GsDiagram.IsBoxOrder.ancestors_stateAfter` - the wires made by a prefix of a box
  order are their own `An` (arXiv:2207.05740 v3, Lemma 30, proof (p. 31)).
* `CategoryTheory.GsDiagram.IsBoxOrder.perm_stateAfter_outs` - the wires made by a box order of a
  pure bloom are its global outputs (arXiv:2207.05740 v3, Lemma 30, proof (p. 31)).
* `CategoryTheory.GsDiagram.IsBoxOrder.isPureBloom_initial` - the diagram of a prefix of a box order
  of a pure bloom is a pure bloom (arXiv:2207.05740 v3, Lemma 30, proof (p. 31)).
-/

@[expose] public section

namespace CategoryTheory

namespace GsDiagram

open Relation

variable {W B : Type*} (φ : GsDiagram W B)

/-- For a diagram `φ`, a list `ws` of wires and a list `bs` of boxes: every box of `bs` is a box of
`φ`, and each of its input wires is in `ws` or an output of an earlier box of `bs`. -/
def Runnable : List W → List B → Prop
  | _, [] => True
  | ws, b :: bs => b ∈ φ.boxes ∧ (∀ w ∈ φ.inp b, w ∈ ws) ∧ Runnable (ws ++ φ.out b) bs

instance instDecidableRunnable [DecidableEq W] [DecidableEq B] :
    (ws : List W) → (bs : List B) → Decidable (φ.Runnable ws bs)
  | _, [] => inferInstanceAs (Decidable True)
  | ws, b :: bs => by
    have := instDecidableRunnable (ws ++ φ.out b) bs
    unfold Runnable
    infer_instance

/-- For a diagram `φ`, a list `ws` of wires and a list `bs` of boxes, the wires of `ws` and then
the output wires of the boxes of `bs`, in order. -/
def stateAfter (ws : List W) (bs : List B) : List W := ws ++ bs.flatMap φ.out

/-- A box order of a diagram `φ`: a list `bs` of boxes with no repeats, whose members are the boxes
of `φ`, such that each input wire of a box is a global input or an output of an earlier box. -/
def IsBoxOrder (bs : List B) : Prop :=
  bs.Nodup ∧ (∀ b, b ∈ bs ↔ b ∈ φ.boxes) ∧ φ.Runnable φ.ins bs

-- WITNESS: none (a restatement of `Runnable` by the positions of the list)
/-- For a diagram `φ`, a list `ws` of wires and a list `bs` of boxes, `φ.Runnable ws bs` if and only
if every box of `bs` is a box of `φ` and, for each split `bs = l₁ ++ b :: l₂`, each input wire of
`b` is in `ws` or an output of a box of `l₁`. -/
theorem runnable_iff (ws : List W) (bs : List B) : φ.Runnable ws bs ↔
    (∀ b ∈ bs, b ∈ φ.boxes) ∧ ∀ l₁ b l₂, bs = l₁ ++ b :: l₂ →
      ∀ w ∈ φ.inp b, w ∈ ws ∨ ∃ c ∈ l₁, w ∈ φ.out c := by
  induction bs generalizing ws with
  | nil => simp [Runnable]
  | cons c bs ih =>
    rw [Runnable, ih]
    constructor
    · rintro ⟨hc, hi, hb, h⟩
      refine ⟨List.forall_mem_cons.2 ⟨hc, hb⟩, ?_⟩
      rintro (_ | ⟨d, l₁⟩) b l₂ e w hw
      · obtain ⟨rfl, -⟩ := List.cons.inj e
        exact Or.inl (hi w hw)
      · obtain ⟨rfl, e'⟩ := List.cons.inj e
        rcases h l₁ b l₂ e' w hw with h | ⟨a, ha, h⟩
        · exact (List.mem_append.1 h).imp id fun h => ⟨c, List.mem_cons_self, h⟩
        · exact Or.inr ⟨a, List.mem_cons_of_mem c ha, h⟩
    · rintro ⟨hb, h⟩
      refine ⟨hb c List.mem_cons_self, fun w hw => ?_, fun b hm => hb b (List.mem_cons_of_mem c hm),
        fun l₁ b l₂ e w hw => ?_⟩
      · simpa using h [] c bs rfl w hw
      · rcases h (c :: l₁) b l₂ (by rw [e]; rfl) w hw with h' | ⟨a, ha, h'⟩
        · exact Or.inl (List.mem_append_left _ h')
        · rcases List.mem_cons.1 ha with rfl | ha
          · exact Or.inl (List.mem_append_right _ h')
          · exact Or.inr ⟨a, ha, h'⟩

variable {φ}

-- WITNESS: none (step of interpFrom_append; a list identity)
/-- For a list `ws` of wires, a box `b` and a list `bs` of boxes of a diagram `φ`, the wires made by
`b :: bs` from `ws` are those made by `bs` from `ws ++ φ.out b`. -/
theorem stateAfter_cons (ws : List W) (b : B) (bs : List B) :
    φ.stateAfter ws (b :: bs) = φ.stateAfter (ws ++ φ.out b) bs := by
  simp [stateAfter]

-- WITNESS: none (step of the definition of `interpFrom`; a list identity)
/-- For a list `ws` of wires, a box `b`, a list `bs` of boxes and a wire `w` of a diagram `φ`, `w`
is made by `b :: bs` from `ws` if and only if it is made by `bs` from `ws ++ φ.out b`. -/
theorem mem_stateAfter_cons {ws : List W} {b : B} {bs : List B} {w : W} :
    w ∈ φ.stateAfter ws (b :: bs) ↔ w ∈ φ.stateAfter (ws ++ φ.out b) bs := by
  rw [stateAfter_cons]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a diagram `φ` and lists `ws'`, `ws` of wires with every wire of `ws'` in `ws`, a list of
boxes that is runnable from `ws'` is runnable from `ws`. -/
theorem Runnable.mono {ws ws' : List W} {bs : List B} (h : ∀ v ∈ ws', v ∈ ws)
    (hr : φ.Runnable ws' bs) : φ.Runnable ws bs := by
  induction bs generalizing ws ws' with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨hr.1, fun w hw => h w (hr.2.1 w hw), ih (fun v hv => ?_) hr.2.2⟩
    exact List.mem_append.2 ((List.mem_append.1 hv).imp_left (h v))

-- WITNESS: none (step of interpFrom_append; witnessed through it)
/-- For a diagram `φ`, a list `ws` of wires and lists `l₁`, `l₂` of boxes, `l₁ ++ l₂` is runnable
from `ws` if and only if `l₁` is runnable from `ws` and `l₂` from the wires made by `l₁`. -/
theorem runnable_append {ws : List W} {l₁ l₂ : List B} : φ.Runnable ws (l₁ ++ l₂) ↔
    φ.Runnable ws l₁ ∧ φ.Runnable (φ.stateAfter ws l₁) l₂ := by
  induction l₁ generalizing ws with
  | nil => simp [Runnable, stateAfter]
  | cons b l₁ ih => simp [Runnable, ih, stateAfter, and_assoc]

-- WITNESS: none (step of IsBoxOrder.ancestors_stateAfter; witnessed through it)
/-- For a diagram `φ` and a list `bs` of boxes that is runnable from `ws`, each input wire of a box
of `bs` is made by `bs` from `ws`. -/
theorem Runnable.mem_stateAfter {ws : List W} {bs : List B} (hr : φ.Runnable ws bs) {b : B}
    (hb : b ∈ bs) {w : W} (hw : w ∈ φ.inp b) : w ∈ φ.stateAfter ws bs := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hb
  have := (runnable_append.1 hr).2.2.1 w hw
  simp only [stateAfter, List.flatMap_append, List.mem_append] at this ⊢
  tauto

variable [DecidableEq W]

/-! ### The final box -/

-- WITNESS: none (step of IsGsDiagram.exists_isBoxOrder; witnessed through it)
/-- For an acyclic diagram `φ`, no box of `φ.boxes` reaches itself by one or more steps from a box
to a box of `φ.boxes` that reads one of its outputs. -/
theorem IsAcyclic.not_transGen_feeds (hac : φ.IsAcyclic) (b : φ.boxes) :
    ¬ TransGen (fun b c : φ.boxes => ∃ w ∈ φ.out b, w ∈ φ.inp c) b b := by
  have key : ∀ c, TransGen (fun b c : φ.boxes => ∃ w ∈ φ.out b, w ∈ φ.inp c) b c →
      ∃ w ∈ φ.out b, ∃ w' ∈ φ.inp c, ReflTransGen φ.Arrow w w' := by
    intro c h
    induction h with
    | single h => obtain ⟨w, h₁, h₂⟩ := h; exact ⟨w, h₁, w, h₂, .refl⟩
    | @tail c d _ h ih =>
      obtain ⟨w, h₁, w', h₂, h₃⟩ := ih
      obtain ⟨u, h₄, h₅⟩ := h
      exact ⟨w, h₁, u, h₅,
        h₃.tail ⟨c, c.property, List.count_pos_iff.2 h₂, List.count_pos_iff.2 h₄⟩⟩
  intro h
  obtain ⟨w, h₁, w', h₂, h₃⟩ := key b h
  exact hac w'
    (TransGen.head' ⟨b, b.property, List.count_pos_iff.2 h₂, List.count_pos_iff.2 h₁⟩ h₃)

-- WITNESS: none (step of IsGsDiagram.exists_isBoxOrder; witnessed through it)
/-- For an acyclic diagram `φ` and a nonempty `Finset` `s` of its boxes, some box of `s` reads no
output of a box of `s`. -/
theorem IsAcyclic.exists_initial (hac : φ.IsAcyclic) {s : Finset B} (hs : s ⊆ φ.boxes)
    (hne : s.Nonempty) : ∃ b ∈ s, ∀ c ∈ s, ∀ w ∈ φ.out c, w ∉ φ.inp b := by
  have : Std.Irrefl (TransGen fun b c : φ.boxes => ∃ w ∈ φ.out b, w ∈ φ.inp c) :=
    ⟨hac.not_transGen_feeds⟩
  obtain ⟨b, hb⟩ := hne
  obtain ⟨m, hm, h⟩ := (Finite.wellFounded_of_trans_of_irrefl
    (TransGen fun b c : φ.boxes => ∃ w ∈ φ.out b, w ∈ φ.inp c)).has_min
    {b | b.val ∈ s} ⟨⟨b, hs hb⟩, hb⟩
  exact ⟨m, hm, fun c hc w h₁ h₂ => h ⟨c, hs hc⟩ hc (.single ⟨w, h₁, h₂⟩)⟩

-- WITNESS: none (step of IsPureBloom.exists_isFinalBox; witnessed through it)
/-- For an acyclic diagram `φ` with a box, the outputs of some box of `φ.boxes` are inputs of no box
of `φ.boxes`. -/
theorem IsAcyclic.exists_unread (hac : φ.IsAcyclic) (hne : φ.boxes.Nonempty) :
    ∃ b ∈ φ.boxes, ∀ w ∈ φ.out b, ∀ b' ∈ φ.boxes, w ∉ φ.inp b' := by
  let r : φ.boxes → φ.boxes → Prop :=
    Function.swap (TransGen fun b c : φ.boxes => ∃ w ∈ φ.out b, w ∈ φ.inp c)
  have : Std.Irrefl r := ⟨hac.not_transGen_feeds⟩
  have : IsTrans _ r := ⟨fun _ _ _ h₁ h₂ => TransGen.trans h₂ h₁⟩
  obtain ⟨b, hb⟩ := hne
  obtain ⟨m, -, h⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨⟨b, hb⟩, trivial⟩
  exact ⟨m, m.property, fun w h₁ c hc h₂ => h ⟨c, hc⟩ trivial (.single ⟨w, h₁, h₂⟩)⟩

variable (φ) in
/-- A final box of Fritz–Liang, arXiv:2204.02284 v3, Def. 4.5 (c), for a diagram `φ`: a box of
`φ.boxes` each of whose output wires is an input of no box of `φ.boxes` and occurs exactly once
among the global outputs. -/
def IsFinalBox (b : B) : Prop :=
  b ∈ φ.boxes ∧ ∀ w ∈ φ.out b, (∀ b' ∈ φ.boxes, w ∉ φ.inp b') ∧ φ.outs.count w = 1

/-- A pure bloom `φ` with at least one box has a final box (Fritz–Klingler, arXiv:2207.05740 v3,
Lemma 27, footnote 8 (p. 29)). The statement has the hypothesis `φ.boxes.Nonempty`; the page has
every pure bloom. -/
theorem IsPureBloom.exists_isFinalBox (h : φ.IsPureBloom) (hne : φ.boxes.Nonempty) :
    ∃ b, φ.IsFinalBox b := by
  obtain ⟨b, hb, hr⟩ := h.1.1.2.1.exists_unread hne
  refine ⟨b, hb, fun w hw => ⟨hr w hw, List.count_eq_one_of_mem h.1.2.2 ?_⟩⟩
  rw [← List.mem_toFinset, h.2]
  exact h.1.1.1.2.1 b hb w hw

/-! ### The box order and the wires it makes -/

-- WITNESS: none (step of IsGsDiagram.exists_isBoxOrder; witnessed through it)
/-- For an acyclic diagram `φ`, a `Finset` `s` of its boxes and a list `ws` of wires such that each
input wire of a box of `s` is in `ws` or an output of a box of `s`, some list of the boxes of `s`,
each once, is runnable from `ws`. -/
theorem IsAcyclic.exists_runnable (hac : φ.IsAcyclic) (s : Finset B) (hs : s ⊆ φ.boxes)
    (ws : List W) (H : ∀ c ∈ s, ∀ w ∈ φ.inp c, w ∈ ws ∨ ∃ c' ∈ s, w ∈ φ.out c') :
    ∃ bs : List B, bs.Nodup ∧ (∀ b, b ∈ bs ↔ b ∈ s) ∧ φ.Runnable ws bs := by
  classical
  induction s using Finset.strongInduction generalizing ws with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], List.nodup_nil, by simp, trivial⟩
    obtain ⟨b, hb, hi⟩ := hac.exists_initial hs hne
    obtain ⟨bs, hn, hm, hr⟩ := ih (s.erase b) (Finset.erase_ssubset hb)
      ((Finset.erase_subset b s).trans hs) (ws ++ φ.out b) fun c hc w hw => by
        rcases H c (Finset.mem_of_mem_erase hc) w hw with h | ⟨c', hc', h⟩
        · exact Or.inl (List.mem_append_left _ h)
        · by_cases e : c' = b
          · exact Or.inl (List.mem_append_right _ (e ▸ h))
          · exact Or.inr ⟨c', Finset.mem_erase.2 ⟨e, hc'⟩, h⟩
    refine ⟨b :: bs, List.nodup_cons.2 ⟨by simp [hm], hn⟩, fun c => ?_, hs hb, fun w hw => ?_, hr⟩
    · rw [List.mem_cons, hm, Finset.mem_erase]
      by_cases e : c = b
      · simp [e, hb]
      · simp [e]
    · exact (H b hb w hw).resolve_right fun ⟨c, hc, h⟩ => hi c hc w h hw

/-- A gs-monoidal string diagram `φ` has a box order (Fritz–Klingler, arXiv:2207.05740 v3,
Lemma 30, proof (p. 31)). The statement is for every gs-monoidal string diagram; the page has a
pure bloom. The wires made along a box order are a list, in the order in which the boxes make
them; the page has a chain of sets. The statement has a box order alone; the page also has the end
`W_k = out(φ)` of the chain, which is `IsBoxOrder.perm_stateAfter_outs`, and the closure
`An(W_i) = W_i`, which is `IsBoxOrder.ancestors_stateAfter`. The statement has no other hypothesis;
the page has those of Lemma 30: conditionals, a partition of the wires, d-separation and a
compatible morphism. -/
theorem IsGsDiagram.exists_isBoxOrder (h : φ.IsGsDiagram) : ∃ bs, φ.IsBoxOrder bs := by
  obtain ⟨hwf, hac, hlm⟩ := h
  refine hac.exists_runnable φ.boxes subset_rfl φ.ins fun c hc w hw => ?_
  by_contra! hcon
  have h0 : ∑ b ∈ φ.boxes, φ.outCount b w = 0 :=
    Finset.sum_eq_zero fun b hb => List.count_eq_zero.2 (hcon.2 b hb)
  have := hlm w (hwf.1 c hc w hw)
  rw [h0, List.count_eq_zero.2 hcon.1] at this
  exact zero_ne_one this

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a box order `bs` of a diagram `φ` and a wire `w`, the count of `w` in the wires made by `bs`
from `φ.ins` is its count over the global inputs and the outputs of the boxes of `φ`. -/
theorem IsBoxOrder.count_stateAfter {bs : List B} (h : φ.IsBoxOrder bs) (w : W) :
    (φ.stateAfter φ.ins bs).count w = φ.ins.count w + ∑ b ∈ φ.boxes, φ.outCount b w := by
  classical
  have e : bs.toFinset = φ.boxes := by ext b; simp [h.2.1]
  rw [← e, List.sum_toFinset _ h.1, stateAfter, List.count_append, List.count_flatMap]
  rfl

-- WITNESS: none (step of the definition of `interpOrder`)
/-- For a box order `bs` of a gs-monoidal string diagram `φ`, every wire of `φ` is made by `bs` from
`φ.ins`. -/
theorem IsBoxOrder.mem_stateAfter (hφ : φ.IsGsDiagram) {bs : List B} (h : φ.IsBoxOrder bs) {w : W}
    (hw : w ∈ φ.wires) : w ∈ φ.stateAfter φ.ins bs := by
  rw [← List.count_pos_iff, h.count_stateAfter, hφ.2.2 w hw]
  exact one_pos

omit [DecidableEq W] in
-- WITNESS: none (step of IsBoxOrder.ancestors_stateAfter; witnessed through it)
/-- For a well-formed diagram `φ` and a list `bs` of boxes of `φ`, every wire made by `bs` from
`φ.ins` is a wire of `φ`. -/
theorem WellFormed.mem_wires_of_mem_stateAfter (hwf : φ.WellFormed) {bs : List B}
    (hb : ∀ b ∈ bs, b ∈ φ.boxes) {w : W} (hw : w ∈ φ.stateAfter φ.ins bs) : w ∈ φ.wires := by
  rcases List.mem_append.1 hw with hw | hw
  · exact hwf.2.2.1 w hw
  · obtain ⟨b, hm, hw⟩ := List.mem_flatMap.1 hw
    exact hwf.2.1 b (hb b hm) w hw

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a box order `bs` of a gs-monoidal string diagram `φ`, the list of wires made by `bs` from
`φ.ins` has no repeats. -/
theorem IsBoxOrder.nodup_stateAfter (hφ : φ.IsGsDiagram) {bs : List B} (h : φ.IsBoxOrder bs) :
    (φ.stateAfter φ.ins bs).Nodup := by
  refine List.nodup_iff_count_le_one.2 fun w => ?_
  by_cases hw : w ∈ φ.wires
  · rw [h.count_stateAfter, hφ.2.2 w hw]
  · rw [List.count_eq_zero.2 fun hm =>
      hw (hφ.1.mem_wires_of_mem_stateAfter (fun b => (h.2.1 b).1) hm)]
    exact zero_le_one

/-- For a box order `bs` of a pure bloom `φ`, the list of wires made by `bs` from `φ.ins` is a
permutation of the global outputs of `φ` (Fritz–Klingler, arXiv:2207.05740 v3, Lemma 30, proof
(p. 31), `W_k = out(φ)`). The statement has a permutation of two lists; the page has an equality of
sets. The statement is for each box order; the page chooses one. The statement has no other
hypothesis; the page has those of Lemma 30: conditionals, a partition of the wires, d-separation
and a compatible morphism. -/
theorem IsBoxOrder.perm_stateAfter_outs (hφ : φ.IsPureBloom) {bs : List B}
    (h : φ.IsBoxOrder bs) : (φ.stateAfter φ.ins bs).Perm φ.outs := by
  refine (List.perm_ext_iff_of_nodup (h.nodup_stateAfter hφ.1.1) hφ.1.2.2).2 fun w => ?_
  rw [← List.mem_toFinset (l := φ.outs), hφ.2]
  exact ⟨hφ.1.1.1.mem_wires_of_mem_stateAfter fun b => (h.2.1 b).1, h.mem_stateAfter hφ.1.1⟩

-- WITNESS: none (step of IsBoxOrder.ancestors_stateAfter; witnessed through it)
/-- For a box order `l₁ ++ l₂` of a gs-monoidal string diagram `φ`, an ancestor of a wire made by
`l₁` from `φ.ins` is made by `l₁` from `φ.ins` (Fritz–Klingler, arXiv:2207.05740 v3, Lemma 30,
proof (p. 31), the inclusion `An(W_i) ⊆ W_i`). The statement is for every gs-monoidal string
diagram; the page has a pure bloom. The wires made are a list, in the order in which the boxes make
them; the page has a set. The statement is for each box order; the page chooses one. The statement
has no other hypothesis; the page has those of Lemma 30: conditionals, a partition of the wires,
d-separation and a compatible morphism. -/
theorem IsBoxOrder.mem_stateAfter_of_ancestor (hφ : φ.IsGsDiagram) {l₁ l₂ : List B}
    (h : φ.IsBoxOrder (l₁ ++ l₂)) {A D : W} (hA : φ.Ancestor A D)
    (hD : D ∈ φ.stateAfter φ.ins l₁) : A ∈ φ.stateAfter φ.ins l₁ := by
  have hr := (runnable_append.1 h.2.2).1
  induction hA using ReflTransGen.head_induction_on with
  | refl => exact hD
  | @head A E hAE _ ih =>
    obtain ⟨b, hb, h₁, h₂⟩ := hAE
    have h₂ := List.count_pos_iff.1 h₂
    rcases List.mem_append.1 ih with hi | hi
    · exact absurd hi (φ.not_mem_ins_of_mem_out hφ.1 hφ.2.2 hb h₂)
    · obtain ⟨c, hc, hE⟩ := List.mem_flatMap.1 hi
      obtain rfl := φ.eq_of_mem_out_of_mem_out hφ.1 hφ.2.2 hb
        ((h.2.1 c).1 (List.mem_append_left _ hc)) h₂ hE
      exact hr.mem_stateAfter hc (List.count_pos_iff.1 h₁)

/-- For a box order `l₁ ++ l₂` of a gs-monoidal string diagram `φ`, the set `W_i` of the wires made
by `l₁` from `φ.ins` has `An(W_i) = W_i` (Fritz–Klingler, arXiv:2207.05740 v3, Lemma 30, proof
(p. 31)). The statement is for every gs-monoidal string diagram; the page has a pure bloom. The
statement is for each box order; the page chooses one. The statement has no other hypothesis; the
page has those of Lemma 30: conditionals, a partition of the wires, d-separation and a compatible
morphism. -/
theorem IsBoxOrder.ancestors_stateAfter [Fintype W] (hφ : φ.IsGsDiagram) {l₁ l₂ : List B}
    (h : φ.IsBoxOrder (l₁ ++ l₂)) :
    φ.ancestors (φ.stateAfter φ.ins l₁).toFinset = (φ.stateAfter φ.ins l₁).toFinset := by
  ext A
  rw [mem_ancestors]
  constructor
  · rintro ⟨-, D, hD, hA⟩
    exact List.mem_toFinset.2 (h.mem_stateAfter_of_ancestor hφ hA (List.mem_toFinset.1 hD))
  · intro hA
    exact ⟨hφ.1.mem_wires_of_mem_stateAfter
      (fun b hb => (h.2.1 b).1 (List.mem_append_left _ hb)) (List.mem_toFinset.1 hA), A, hA, .refl⟩

/-! ### The diagram of a prefix of a box order -/

/-- For a diagram `φ` and a list `l₁` of boxes, the diagram with the boxes of `l₁`, the ports and
global inputs of `φ`, and the wires made by `l₁` from `φ.ins` as its wires and, in the order in
which the boxes make them, as its global outputs. For a prefix `l₁` of a box order it is `η_i` of
Fritz–Klingler, arXiv:2207.05740 v3, Lemma 30, proof (p. 31). -/
def initial [DecidableEq B] (φ : GsDiagram W B) (l₁ : List B) : GsDiagram W B :=
  { φ with
    wires := (φ.stateAfter φ.ins l₁).toFinset
    boxes := l₁.toFinset
    outs := φ.stateAfter φ.ins l₁ }

-- WITNESS: none (step of IsBoxOrder.interp_eq_interp_initial_comp; witnessed through it)
/-- For a box order `l₁ ++ l₂` of a diagram `φ`, `l₁` is a box order of `φ.initial l₁`. -/
theorem IsBoxOrder.isBoxOrder_initial [DecidableEq B] {l₁ l₂ : List B}
    (h : φ.IsBoxOrder (l₁ ++ l₂)) : (φ.initial l₁).IsBoxOrder l₁ :=
  ⟨h.1.of_append_left, fun _ => List.mem_toFinset.symm, (runnable_iff _ _ _).2
    ⟨fun _ => List.mem_toFinset.2, ((φ.runnable_iff _ _).1 (runnable_append.1 h.2.2).1).2⟩⟩

-- WITNESS: none (step of IsBoxOrder.isPureBloom_initial; witnessed through it)
/-- For a box order `l₁ ++ l₂` of a gs-monoidal string diagram `φ`, the list of wires made by `l₁`
from `φ.ins` has no repeats. -/
theorem IsBoxOrder.nodup_stateAfter_left (hφ : φ.IsGsDiagram) {l₁ l₂ : List B}
    (h : φ.IsBoxOrder (l₁ ++ l₂)) : (φ.stateAfter φ.ins l₁).Nodup := by
  have hn := h.nodup_stateAfter hφ
  rw [stateAfter, List.flatMap_append, ← List.append_assoc] at hn
  exact hn.of_append_left

-- WITNESS: none (step of IsBoxOrder.isPureBloom_initial; witnessed through it)
/-- For a box order `l₁ ++ l₂` of a gs-monoidal string diagram `φ`, `φ.initial l₁` is a gs-monoidal
string diagram. -/
theorem IsBoxOrder.isGsDiagram_initial [DecidableEq B] (hφ : φ.IsGsDiagram) {l₁ l₂ : List B}
    (h : φ.IsBoxOrder (l₁ ++ l₂)) : (φ.initial l₁).IsGsDiagram := by
  have hb : ∀ b ∈ (φ.initial l₁).boxes, b ∈ φ.boxes := fun b hb =>
    (h.2.1 b).1 (List.mem_append_left _ (List.mem_toFinset.1 hb))
  refine ⟨⟨fun b hb w hw => ?_, fun b hb w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩,
    fun A hA => ?_, fun w hw => ?_⟩
  · exact List.mem_toFinset.2
      ((runnable_append.1 h.2.2).1.mem_stateAfter (List.mem_toFinset.1 hb) hw)
  · exact List.mem_toFinset.2
      (List.mem_append_right _ (List.mem_flatMap.2 ⟨b, List.mem_toFinset.1 hb, hw⟩))
  · exact List.mem_toFinset.2 (List.mem_append_left _ hw)
  · exact List.mem_toFinset.2 hw
  · exact hφ.2.1 A (TransGen.mono (fun a c ⟨b, hm, h₁, h₂⟩ => ⟨b, hb b hm, h₁, h₂⟩) A A hA)
  · rw [← h.isBoxOrder_initial.count_stateAfter]
    exact List.count_eq_one_of_mem (h.nodup_stateAfter_left hφ) (List.mem_toFinset.1 hw)

-- WITNESS: none (step of interp_initial_nil; witnessed through it)
/-- For a gs-monoidal string diagram `φ`, `φ.initial []` is a gs-monoidal string diagram. -/
theorem IsGsDiagram.isGsDiagram_initial_nil [DecidableEq B] (hφ : φ.IsGsDiagram) :
    (φ.initial []).IsGsDiagram :=
  let ⟨_, h⟩ := hφ.exists_isBoxOrder
  IsBoxOrder.isGsDiagram_initial (l₁ := []) hφ h

/-- For a box order `l₁ ++ l₂` of a pure bloom `φ`, `φ.initial l₁` is a pure bloom (Fritz–Klingler,
arXiv:2207.05740 v3, Lemma 30, proof (p. 31), `η_i` is again a pure bloom). The statement has a
diagram whose global outputs are a list, in the order in which the boxes make them; the page has a
morphism of `FreeMarkov_Σ` with a set `W_i` of outputs. The statement is for each box order; the
page chooses one. The statement has no other hypothesis; the page has those of Lemma 30:
conditionals, a partition of the wires, d-separation and a compatible morphism. -/
theorem IsBoxOrder.isPureBloom_initial [DecidableEq B] (hφ : φ.IsPureBloom) {l₁ l₂ : List B}
    (h : φ.IsBoxOrder (l₁ ++ l₂)) : (φ.initial l₁).IsPureBloom := by
  refine ⟨⟨h.isGsDiagram_initial hφ.1.1, fun b hb he => ?_, h.nodup_stateAfter_left hφ.1.1⟩, rfl⟩
  have hb := List.mem_toFinset.1 hb
  refine hφ.1.2.1 b ((h.2.1 b).1 (List.mem_append_left _ hb)) fun w hw => ?_
  exact absurd (List.mem_append_right _ (List.mem_flatMap.2 ⟨b, hb, hw⟩)) (he w hw).1

end GsDiagram

end CategoryTheory
