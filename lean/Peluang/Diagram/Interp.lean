/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.BoxOrder
public import Peluang.Independence.Transitional
public import Peluang.Monoidal.WireList

/-!
# The interpretation of a gs-monoidal string diagram

For a gs-monoidal string diagram `φ`, an object `ob w` of a copy-discard category for each wire
`w` and a morphism `mor b hb` for each box `b` of `φ`, `φ.interp ob mor hφ` is a morphism from the
tensor of the objects of the global inputs to that of the global outputs. A morphism is compatible
with a labeled diagram when it is the interpretation of the diagram at some assignment of the
signature (Fritz–Klingler, arXiv:2207.05740 v3, Def. 14 (p. 21)).

## Main definitions

* `CategoryTheory.GsDiagram.interpFrom` - the interpretation of a list of boxes from a list of
  wires, with given wires as outputs.
* `CategoryTheory.GsDiagram.interpOrder` - the interpretation of a diagram along a box order.
* `CategoryTheory.GsDiagram.interp` - the interpretation of a diagram.
* `CategoryTheory.GsDiagram.Signature`, `CategoryTheory.GsDiagram.Labeling`,
  `CategoryTheory.GsDiagram.Assignment` - wire types and box types, a typing of a diagram, and
  objects and morphisms for the types.
* `CategoryTheory.GsDiagram.Compatible` - compatibility with a labeled diagram (Def. 14).
* `CategoryTheory.GsDiagram.twoBox` - the diagram with the boxes `[A] → [U, V]` and `[U] → [W]`.

## Main results

* `CategoryTheory.GsDiagram.interpOrder_eq` - the interpretations along two box orders are equal.
* `CategoryTheory.GsDiagram.interpFrom_concat` - the interpretation unfolds at the last box.
* `CategoryTheory.GsDiagram.interpFrom_append` - the interpretation of `l₁ ++ l₂` is that of `l₁`
  followed by that of `l₂` (Lemma 30, proof (p. 31)).
* `CategoryTheory.GsDiagram.IsBoxOrder.interp_eq_interp_initial_comp` - the interpretation of a pure
  bloom is that of the diagram of a prefix of a box order followed by that of the other boxes
  (Lemma 30, proof (p. 31)).
* `CategoryTheory.GsDiagram.interp_initial_nil` - the interpretation of the diagram of the empty
  prefix is an identity (Lemma 30, proof (p. 31)).
* `CategoryTheory.GsDiagram.displaysCondIndepAt_interp_twoBox` - the interpretation of `twoBox`
  displays `W ⊥ A, V | U`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

namespace GsDiagram

open MonoidalCategory CopyDiscardCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

section Interp

variable {W B : Type*} [DecidableEq W] (φ : GsDiagram W B) (ob : W → C)
  (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))

/-- For a diagram `φ` with an object of a copy-discard category for each wire and a morphism for
each box of `φ`, the interpretation of a list `bs` of boxes from the wires `ws`, for `bs` runnable
from `ws`, with the wires `vs` as outputs, each of them made by `bs` from `ws`. -/
def interpFrom : (ws : List W) → (bs : List B) → (vs : List W) → φ.Runnable ws bs →
    (∀ v ∈ vs, v ∈ φ.stateAfter ws bs) → (wireTensor ob ws ⟶ wireTensor ob vs)
  | ws, [], vs, _, hv =>
      posSel ob (ws := ws) (vs := vs) fun v h => by simpa [stateAfter] using hv v h
  | ws, b :: bs, vs, hr, hv =>
      boxStep ob (posSel ob hr.2.1 ≫ mor b hr.1) ≫
        interpFrom (ws ++ φ.out b) bs vs hr.2.2 fun v h => mem_stateAfter_cons.1 (hv v h)

/-- For a gs-monoidal string diagram `φ` with an object of a copy-discard category for each wire
and a morphism for each box of `φ`, and a box order `bs` of `φ`, the interpretation of `φ` along
`bs`. -/
def interpOrder (hφ : φ.IsGsDiagram) (bs : List B) (h : φ.IsBoxOrder bs) :
    wireTensor ob φ.ins ⟶ wireTensor ob φ.outs :=
  φ.interpFrom ob mor φ.ins bs φ.outs h.2.2 fun v hv => h.mem_stateAfter hφ (hφ.1.2.2.2 v hv)

-- WITNESS: none (the definition of `interpFrom` at no box)
/-- For a diagram `φ` with objects and morphisms in a copy-discard category, the interpretation of
no box from `ws` with the outputs `vs` is the selection of `vs` from `ws`. -/
theorem interpFrom_nil (ws vs : List W) (hr : φ.Runnable ws [])
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws []) (h : ∀ v ∈ vs, v ∈ ws) :
    φ.interpFrom ob mor ws [] vs hr hv = posSel ob h :=
  rfl

-- WITNESS: none (the definition of `interpFrom` at a first box)
/-- For a diagram `φ` with objects and morphisms in a copy-discard category, the interpretation of
`b :: bs` from `ws` is the step of `b` followed by the interpretation of `bs` from
`ws ++ φ.out b`. -/
theorem interpFrom_cons (ws : List W) (b : B) (bs : List B) (vs : List W)
    (hr : φ.Runnable ws (b :: bs)) (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws (b :: bs)) :
    φ.interpFrom ob mor ws (b :: bs) vs hr hv =
      boxStep ob (posSel ob hr.2.1 ≫ mor b hr.1) ≫
        φ.interpFrom ob mor (ws ++ φ.out b) bs vs hr.2.2 fun v h =>
          mem_stateAfter_cons.1 (hv v h) :=
  rfl

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a diagram `φ` with objects and morphisms in a copy-discard category, and lists `ws'`, `ws`
of wires with `ws'` in `ws`, from each of which `bs` is runnable and makes no wire twice, the
selection of `ws'` followed by the interpretation of `bs` from `ws'` is the interpretation of `bs`
from `ws`. -/
theorem posSel_comp_interpFrom {ws ws' : List W} (h : ∀ v ∈ ws', v ∈ ws) (bs : List B)
    (vs : List W) (hn : (φ.stateAfter ws bs).Nodup) (hn' : (φ.stateAfter ws' bs).Nodup)
    (hr : φ.Runnable ws bs) (hr' : φ.Runnable ws' bs) (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs)
    (hv' : ∀ v ∈ vs, v ∈ φ.stateAfter ws' bs) :
    posSel ob h ≫ φ.interpFrom ob mor ws' bs vs hr' hv' = φ.interpFrom ob mor ws bs vs hr hv := by
  induction bs generalizing ws ws' with
  | nil => exact posSel_comp_posSel ob hn.of_append_left h _ _
  | cons b bs ih =>
    rw [stateAfter_cons] at hn hn'
    have h' : ∀ v ∈ ws' ++ φ.out b, v ∈ ws ++ φ.out b := fun v hv =>
      List.mem_append.2 ((List.mem_append.1 hv).imp_left (h v))
    rw [interpFrom_cons, interpFrom_cons, ← ih h' hn hn' hr.2.2 hr'.2.2,
      reassoc_of% posSel_comp_boxStep ob hn.of_append_left hn'.of_append_left h h',
      reassoc_of% posSel_comp_posSel ob hn.of_append_left.of_append_left h hr'.2.1 hr.2.1]

-- WITNESS: none (step of interpFrom_append; witnessed through it)
/-- For a diagram `φ` with objects and morphisms in a copy-discard category, lists `l₁`, `l₂` of
boxes with `l₁ ++ l₂` runnable from `ws`, and wires `us` made by `l₁` from `ws`, from which `l₂` is
runnable and makes the wires `vs`, with no wire made twice, the interpretation of `l₁` with the
outputs `us` followed by that of `l₂` from `us` is the interpretation of `l₁ ++ l₂`. -/
theorem interpFrom_comp_interpFrom (ws : List W) (l₁ l₂ : List B) (us vs : List W)
    (hn : (φ.stateAfter ws (l₁ ++ l₂)).Nodup) (hn₂ : (φ.stateAfter us l₂).Nodup)
    (hr : φ.Runnable ws (l₁ ++ l₂)) (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws (l₁ ++ l₂))
    (hr₁ : φ.Runnable ws l₁) (hu : ∀ v ∈ us, v ∈ φ.stateAfter ws l₁) (hr₂ : φ.Runnable us l₂)
    (hv₂ : ∀ v ∈ vs, v ∈ φ.stateAfter us l₂) :
    φ.interpFrom ob mor ws l₁ us hr₁ hu ≫ φ.interpFrom ob mor us l₂ vs hr₂ hv₂ =
      φ.interpFrom ob mor ws (l₁ ++ l₂) vs hr hv := by
  induction l₁ generalizing ws with
  | nil => exact φ.posSel_comp_interpFrom ob mor _ l₂ vs hn hn₂ hr hr₂ hv hv₂
  | cons b l₁ ih =>
    change _ = φ.interpFrom ob mor ws (b :: (l₁ ++ l₂)) vs hr hv
    rw [interpFrom_cons, interpFrom_cons, Category.assoc,
      ih _ (stateAfter_cons ws b (l₁ ++ l₂) ▸ hn) hr.2.2]

/-- For a diagram `φ` with objects and morphisms in a copy-discard category, and lists `l₁`, `l₂`
of boxes with `l₁ ++ l₂` runnable from `ws` and no repeats in the wires that it makes, the
interpretation of `l₁ ++ l₂` is the interpretation of `l₁` with every wire made as output,
followed by the interpretation of `l₂` from those wires (Fritz–Klingler, arXiv:2207.05740 v3,
Lemma 30, proof (p. 31)). The statement is on a recursion over the boxes at given objects and
morphisms; the page has a strict Markov functor. The category is any copy-discard category; the
page has a strict Markov category. The wires made by `l₁` are a list, in the order in which the
boxes make them; the page has a set `W_i`. The two factors are interpretations, and the second
gives any list `vs` of wires that are made, those of `l₁` included; the page factors the diagram,
and its second factor gives the wires outside `W_i`. The statement has any diagram, any list `ws`
of wires and any list of boxes that is runnable from `ws` and makes no wire twice; the page has a
pure bloom and all its boxes from `in(φ)`. The statement has no other hypothesis; the page has
those of Lemma 30: conditionals, a partition of the wires, d-separation and a compatible
morphism. -/
theorem interpFrom_append (ws : List W) (l₁ l₂ : List B) (vs : List W)
    (hn : (φ.stateAfter ws (l₁ ++ l₂)).Nodup) (hr : φ.Runnable ws (l₁ ++ l₂))
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws (l₁ ++ l₂)) :
    φ.interpFrom ob mor ws (l₁ ++ l₂) vs hr hv =
      φ.interpFrom ob mor ws l₁ (φ.stateAfter ws l₁) (runnable_append.1 hr).1 (fun _ h => h) ≫
        φ.interpFrom ob mor (φ.stateAfter ws l₁) l₂ vs (runnable_append.1 hr).2
          (fun v h => by simpa [stateAfter] using hv v h) :=
  (φ.interpFrom_comp_interpFrom ob mor ws l₁ l₂ _ vs hn (by simpa [stateAfter] using hn) hr hv _ _
    _ _).symm

/-- For a diagram `φ` with objects and morphisms in a copy-discard category, and a list
`bs ++ [b]` of boxes that is runnable from `ws` and makes no wire twice, the interpretation of
`bs ++ [b]` with every wire made as output is the interpretation of `bs` with every wire made as
output, followed by the step of `b`. -/
theorem interpFrom_concat (ws : List W) (bs : List B) (b : B)
    (hn : (φ.stateAfter ws (bs ++ [b])).Nodup) (hr : φ.Runnable ws (bs ++ [b]))
    (hv : ∀ v ∈ φ.stateAfter ws bs ++ φ.out b, v ∈ φ.stateAfter ws (bs ++ [b])) :
    φ.interpFrom ob mor ws (bs ++ [b]) (φ.stateAfter ws bs ++ φ.out b) hr hv =
      φ.interpFrom ob mor ws bs (φ.stateAfter ws bs) (runnable_append.1 hr).1 (fun _ h => h) ≫
        boxStep ob (posSel ob (runnable_append.1 hr).2.2.1 ≫
          mor b (runnable_append.1 hr).2.1) := by
  have hs : φ.stateAfter ws (bs ++ [b]) = φ.stateAfter ws bs ++ φ.out b := by simp [stateAfter]
  rw [φ.interpFrom_append ob mor ws bs [b] _ hn, interpFrom_cons,
    interpFrom_nil _ _ _ _ _ _ _ fun _ h => h, posSel_self ob _ (hs ▸ hn), Category.comp_id]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a diagram `φ` with objects and morphisms in a copy-discard category, and boxes `b`, `c`
such that `b :: c :: bs` and `c :: b :: bs` are runnable from `ws` and make no wire twice, the
interpretations of the two lists are equal. -/
theorem interpFrom_swap (ws : List W) (b c : B) (bs : List B) (vs : List W)
    (hn : (φ.stateAfter ws (b :: c :: bs)).Nodup) (hr : φ.Runnable ws (b :: c :: bs))
    (hr' : φ.Runnable ws (c :: b :: bs)) (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws (b :: c :: bs))
    (hv' : ∀ v ∈ vs, v ∈ φ.stateAfter ws (c :: b :: bs)) :
    φ.interpFrom ob mor ws (b :: c :: bs) vs hr hv =
      φ.interpFrom ob mor ws (c :: b :: bs) vs hr' hv' := by
  have hp : (φ.stateAfter ws (b :: c :: bs)).Perm (φ.stateAfter ws (c :: b :: bs)) :=
    ((List.Perm.swap c b bs).flatMap_right φ.out).append_left ws
  have hn' := hp.nodup_iff.1 hn
  rw [stateAfter_cons, stateAfter_cons] at hn hn'
  have h₃ : ∀ v ∈ ws ++ φ.out b ++ φ.out c, v ∈ ws ++ φ.out c ++ φ.out b := by
    simp only [List.mem_append]
    tauto
  rw [interpFrom_cons, interpFrom_cons, interpFrom_cons, interpFrom_cons,
    ← φ.posSel_comp_interpFrom ob mor h₃ bs vs hn' hn hr'.2.2.2.2 hr.2.2.2.2,
    reassoc_of% boxStep_comp_boxStep ob hn.of_append_left hn'.of_append_left hr.2.1 hr'.2.1
      hr'.2.2.2.1 hr.2.2.2.1 h₃]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a diagram `φ` with objects and morphisms in a copy-discard category, and a box `b` such that
`l₁ ++ b :: l₂` and `b :: (l₁ ++ l₂)` are runnable from `ws` and make no wire twice, the
interpretations of the two lists are equal. -/
theorem interpFrom_middle (ws : List W) (l₁ : List B) (b : B) (l₂ : List B) (vs : List W)
    (hn : (φ.stateAfter ws (l₁ ++ b :: l₂)).Nodup)
    (hr : φ.Runnable ws (l₁ ++ b :: l₂)) (hr' : φ.Runnable ws (b :: (l₁ ++ l₂)))
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws (l₁ ++ b :: l₂))
    (hv' : ∀ v ∈ vs, v ∈ φ.stateAfter ws (b :: (l₁ ++ l₂))) :
    φ.interpFrom ob mor ws (l₁ ++ b :: l₂) vs hr hv =
      φ.interpFrom ob mor ws (b :: (l₁ ++ l₂)) vs hr' hv' := by
  induction l₁ generalizing ws with
  | nil => rfl
  | cons c l₁ ih =>
    have hs : φ.stateAfter ws (c :: l₁ ++ b :: l₂) =
        φ.stateAfter (ws ++ φ.out c) (l₁ ++ b :: l₂) := stateAfter_cons _ _ _
    have hrb : φ.Runnable (ws ++ φ.out c) (b :: (l₁ ++ l₂)) :=
      ⟨hr'.1, fun w hw => List.mem_append_left _ (hr'.2.1 w hw),
        hr'.2.2.2.2.mono fun v => by simp only [List.mem_append]; tauto⟩
    have hp : (φ.stateAfter ws (c :: b :: (l₁ ++ l₂))).Perm
        (φ.stateAfter ws (c :: l₁ ++ b :: l₂)) :=
      ((List.perm_middle.symm.cons c).flatMap_right φ.out).append_left ws
    change φ.interpFrom ob mor ws (c :: (l₁ ++ b :: l₂)) vs hr hv = _
    rw [interpFrom_cons, ih (ws ++ φ.out c) (hs ▸ hn) hr.2.2 hrb _
      fun v h => mem_stateAfter_cons.1 (hp.mem_iff.2 (hv v h))]
    exact φ.interpFrom_swap ob mor ws c b (l₁ ++ l₂) vs (hp.nodup_iff.2 hn)
      ⟨hr.1, hr.2.1, hrb⟩ hr' (fun v h => hp.mem_iff.2 (hv v h)) hv'

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a diagram `φ` with objects and morphisms in a copy-discard category, and two lists of boxes
that are permutations of each other, are runnable from `ws` and make no wire twice, the
interpretations of the two lists are equal. -/
theorem interpFrom_perm (ws : List W) (bs bs' : List B) (hp : bs.Perm bs') (vs : List W)
    (hn : (φ.stateAfter ws bs).Nodup) (hr : φ.Runnable ws bs) (hr' : φ.Runnable ws bs')
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs) (hv' : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs') :
    φ.interpFrom ob mor ws bs vs hr hv = φ.interpFrom ob mor ws bs' vs hr' hv' := by
  induction bs' generalizing ws bs with
  | nil => obtain rfl := hp.eq_nil; rfl
  | cons b bs' ih =>
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hp.mem_iff.2 List.mem_cons_self)
    have hm : (l₁ ++ b :: l₂).Perm (b :: (l₁ ++ l₂)) := List.perm_middle
    have hp' : (l₁ ++ l₂).Perm bs' := (hm.symm.trans hp).cons_inv
    have hsm : (φ.stateAfter ws (l₁ ++ b :: l₂)).Perm (φ.stateAfter ws (b :: (l₁ ++ l₂))) :=
      (hm.flatMap_right φ.out).append_left ws
    have hrm : φ.Runnable ws (b :: (l₁ ++ l₂)) := by
      obtain ⟨h₁, h₂⟩ := runnable_append.1 hr
      refine ⟨hr'.1, hr'.2.1, runnable_append.2 ⟨h₁.mono fun v => List.mem_append_left _, ?_⟩⟩
      exact h₂.2.2.mono fun v => by simp only [stateAfter, List.mem_append]; tauto
    rw [φ.interpFrom_middle ob mor ws l₁ b l₂ vs hn hr hrm hv
      fun v h => hsm.mem_iff.1 (hv v h), interpFrom_cons, interpFrom_cons,
      ih (ws ++ φ.out b) (l₁ ++ l₂) hp' (stateAfter_cons ws b _ ▸ hsm.nodup_iff.1 hn)]

/-- For a gs-monoidal string diagram `φ` with an object of a copy-discard category for each wire
and a morphism for each box of `φ`, the interpretations of `φ` along two box orders are equal. -/
theorem interpOrder_eq (hφ : φ.IsGsDiagram) (bs bs' : List B) (h : φ.IsBoxOrder bs)
    (h' : φ.IsBoxOrder bs') :
    φ.interpOrder ob mor hφ bs h = φ.interpOrder ob mor hφ bs' h' :=
  φ.interpFrom_perm ob mor φ.ins bs bs'
    ((List.perm_ext_iff_of_nodup h.1 h'.1).2 fun b => (h.2.1 b).trans (h'.2.1 b).symm) φ.outs
    (h.nodup_stateAfter hφ) h.2.2 h'.2.2 _ _

/-- For a gs-monoidal string diagram `φ` with an object of a copy-discard category for each wire
and a morphism for each box of `φ`, the interpretation of `φ`: its interpretation along some box
order. -/
noncomputable def interp (hφ : φ.IsGsDiagram) : wireTensor ob φ.ins ⟶ wireTensor ob φ.outs :=
  φ.interpOrder ob mor hφ _ hφ.exists_isBoxOrder.choose_spec

-- WITNESS: none (interpOrder_eq at the box order of `interp`; witnessed through it)
/-- For a gs-monoidal string diagram `φ` with an object of a copy-discard category for each wire
and a morphism for each box of `φ`, the interpretation of `φ` is its interpretation along each box
order. -/
theorem interp_eq_interpOrder (hφ : φ.IsGsDiagram) (bs : List B) (h : φ.IsBoxOrder bs) :
    φ.interp ob mor hφ = φ.interpOrder ob mor hφ bs h :=
  φ.interpOrder_eq ob mor hφ _ _ _ _

section Initial

variable [DecidableEq B]

-- WITNESS: none (step of IsBoxOrder.interp_eq_interp_initial_comp; witnessed through it)
/-- For a diagram `φ` with objects and morphisms in a copy-discard category, a list `l` of boxes of
`φ` and a list `bs` of boxes that is runnable from `ws` in `φ.initial l` and in `φ`, the
interpretations of `bs` from `ws` in the two diagrams are equal. -/
theorem interpFrom_initial (l : List B) (hl : ∀ b ∈ (φ.initial l).boxes, b ∈ φ.boxes)
    (ws : List W) (bs : List B) (vs : List W) (hr' : (φ.initial l).Runnable ws bs)
    (hv' : ∀ v ∈ vs, v ∈ (φ.initial l).stateAfter ws bs) (hr : φ.Runnable ws bs)
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs) :
    (φ.initial l).interpFrom ob (fun b hb => mor b (hl b hb)) ws bs vs hr' hv' =
      φ.interpFrom ob mor ws bs vs hr hv := by
  induction bs generalizing ws with
  | nil => rfl
  | cons b bs ih =>
    exact congrArg (boxStep ob (posSel ob hr.2.1 ≫ mor b hr.1) ≫ ·) (ih _ _ _ _ _)

variable {φ} in
/-- For a box order `l₁ ++ l₂` of a pure bloom `φ` with objects and morphisms in a copy-discard
category, the interpretation of `φ` is that of `φ.initial l₁` followed by the interpretation of `l₂`
from the wires made by `l₁`, with the global outputs of `φ` as outputs (Fritz–Klingler,
arXiv:2207.05740 v3, Lemma 30, proof (p. 31), the factorization of `φ`). The statement is an
equality of interpretations at given objects and morphisms; the page has an equality in
`FreeMarkov_Σ`. The category is any copy-discard category; the page has a strict Markov category.
The wires made by `l₁` are a list, in the order in which the boxes make them; the page has a set
`W_i`. The second factor gives all the global outputs from the wires made by `l₁`; the page copies
`W_i`, and its `ψ_i` gives the wires outside `W_i`. The statement is for each box order; the page
chooses one. The statement has no other hypothesis; the page has those of Lemma 30: conditionals, a
partition of the wires, d-separation and a compatible morphism. -/
theorem IsBoxOrder.interp_eq_interp_initial_comp (hφ : φ.IsPureBloom) {l₁ l₂ : List B}
    (h : φ.IsBoxOrder (l₁ ++ l₂)) :
    φ.interp ob mor hφ.1.1 =
      (φ.initial l₁).interp ob
          (fun b hb => mor b ((h.2.1 b).1 (List.mem_append_left _ (List.mem_toFinset.1 hb))))
          (h.isPureBloom_initial hφ).1.1 ≫
        φ.interpFrom ob mor (φ.stateAfter φ.ins l₁) l₂ φ.outs (runnable_append.1 h.2.2).2
          (fun v hv => by
            simpa [stateAfter] using h.mem_stateAfter hφ.1.1 (hφ.1.1.1.2.2.2 v hv)) := by
  have hl : ∀ b ∈ (φ.initial l₁).boxes, b ∈ φ.boxes := fun b hb =>
    (h.2.1 b).1 (List.mem_append_left _ (List.mem_toFinset.1 hb))
  have e : (φ.initial l₁).interp ob (fun b hb => mor b (hl b hb)) (h.isPureBloom_initial hφ).1.1 =
      φ.interpFrom ob mor φ.ins l₁ (φ.stateAfter φ.ins l₁) (runnable_append.1 h.2.2).1
        (fun _ h => h) :=
    ((φ.initial l₁).interp_eq_interpOrder ob _ _ l₁ h.isBoxOrder_initial).trans
      (φ.interpFrom_initial ob mor l₁ hl _ _ _ _ _ _ _)
  exact (φ.interp_eq_interpOrder ob mor _ _ h).trans <|
    (φ.interpFrom_append ob mor _ _ _ _ (h.nodup_stateAfter hφ.1.1) _ _).trans
      (congrArg (· ≫ _) e.symm)

/-- For a gs-monoidal string diagram `φ` with objects and morphisms in a copy-discard category, the
interpretation of `φ.initial []` is the identity, as the `eqToHom` of `φ.ins ++ [] = φ.ins`
(Fritz–Klingler, arXiv:2207.05740 v3, Lemma 30, proof (p. 31), `η_1` is an identity morphism). The
statement is on the interpretation at given objects and morphisms; the page has an identity of
`FreeMarkov_Σ`. The category is any copy-discard category; the page has a strict Markov category.
The statement is for every gs-monoidal string diagram; the page has a pure bloom. The statement has
no other hypothesis; the page has those of Lemma 30: conditionals, a partition of the wires,
d-separation and a compatible morphism. -/
theorem interp_initial_nil (hφ : φ.IsGsDiagram) :
    (φ.initial []).interp ob
        (fun b hb => mor b (absurd (List.mem_toFinset.1 hb) List.not_mem_nil))
        hφ.isGsDiagram_initial_nil =
      eqToHom (congrArg (wireTensor ob) (List.append_nil φ.ins).symm) := by
  obtain ⟨bs, h⟩ := hφ.exists_isBoxOrder
  have key : ∀ (vs : List W) (e : φ.ins = vs) (hv : ∀ v ∈ vs, v ∈ φ.ins),
      posSel ob hv = eqToHom (congrArg (wireTensor ob) e) := by
    rintro _ rfl hv
    exact posSel_self ob _ (h.nodup_stateAfter hφ).of_append_left hv
  exact ((φ.initial []).interp_eq_interpOrder ob _ _ []
    (IsBoxOrder.isBoxOrder_initial (l₁ := []) h)).trans (key _ (List.append_nil φ.ins).symm _)

end Initial

end Interp

/-! ### Signatures, labelings and compatibility -/

/-- A signature with wire types `S` and box types `T`: the list of the wire types of the inputs and
that of the outputs of each box type. -/
structure Signature (S T : Type*) where
  /-- The wire types of the inputs of a box type. -/
  dom : T → List S
  /-- The wire types of the outputs of a box type. -/
  cod : T → List S

/-- A labeling of a diagram `φ` in a signature `Sg`: a type of each wire and of each box, such that
the types of the inputs and outputs of each box of `φ.boxes` are those that `Sg` gives to its
type. -/
structure Labeling {W B : Type*} (φ : GsDiagram W B) {S T : Type*} (Sg : Signature S T) where
  /-- The type of a wire. -/
  wire : W → S
  /-- The type of a box. -/
  box : B → T
  /-- The types of the inputs of a box of `φ.boxes`. -/
  map_inp : ∀ b ∈ φ.boxes, (φ.inp b).map wire = Sg.dom (box b)
  /-- The types of the outputs of a box of `φ.boxes`. -/
  map_out : ∀ b ∈ φ.boxes, (φ.out b).map wire = Sg.cod (box b)

/-- An assignment of a signature `Sg` in a monoidal category `C`: an object for each wire type and
a morphism for each box type, between the tensors of the objects of its input and output types. -/
structure Assignment {S T : Type*} (Sg : Signature S T) (C : Type u) [Category.{v} C]
    [MonoidalCategory.{v} C] where
  /-- The object of a wire type. -/
  obj : S → C
  /-- The morphism of a box type. -/
  hom : ∀ t, wireTensor obj (Sg.dom t) ⟶ wireTensor obj (Sg.cod t)

section Compatible

variable {W B : Type*} {φ : GsDiagram W B} {S T : Type*} {Sg : Signature S T}

omit [CopyDiscardCategory C] in
/-- For an assignment `F` of a signature in a monoidal category and a labeling `L` of a diagram `φ`
in it, the morphism of a box of `φ.boxes`: the morphism of its type, between `eqToHom` of the
equalities of the objects of its inputs and of its outputs. -/
def Assignment.boxHom (F : Assignment Sg C) (L : φ.Labeling Sg) (b : B) (hb : b ∈ φ.boxes) :
    wireTensor (F.obj ∘ L.wire) (φ.inp b) ⟶ wireTensor (F.obj ∘ L.wire) (φ.out b) :=
  eqToHom (wireTensor_comp F.obj L.wire _ _ (L.map_inp b hb)) ≫ F.hom (L.box b) ≫
    eqToHom (wireTensor_comp F.obj L.wire _ _ (L.map_out b hb)).symm

omit [CopyDiscardCategory C] in
-- WITNESS: none (a fact on the types of `Assignment.boxHom`, an equality up to `HEq`)
/-- For an assignment `F` of a signature in a monoidal category and a labeling `L` of a diagram `φ`
in it, the morphism of a box of `φ.boxes` is the morphism of its type, up to `HEq`. -/
theorem Assignment.boxHom_heq_hom (F : Assignment Sg C) (L : φ.Labeling Sg) (b : B)
    (hb : b ∈ φ.boxes) : HEq (F.boxHom L b hb) (F.hom (L.box b)) :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

omit [CopyDiscardCategory C] in
-- WITNESS: none (a fact on the types of `Assignment.boxHom`, an equality up to `HEq`)
/-- For an assignment `F` of a signature in a monoidal category and a labeling `L` of a diagram `φ`
in it, two boxes of `φ.boxes` of one type have one morphism, up to `HEq` (Fritz–Klingler,
arXiv:2207.05740 v3, the text after Def. 14 (p. 21)). -/
theorem Assignment.boxHom_heq_boxHom (F : Assignment Sg C) (L : φ.Labeling Sg) {b b' : B}
    (hb : b ∈ φ.boxes) (hb' : b' ∈ φ.boxes) (h : L.box b = L.box b') :
    HEq (F.boxHom L b hb) (F.boxHom L b' hb') :=
  (F.boxHom_heq_hom L b hb).trans <| (by rw [h] : HEq (F.hom (L.box b)) (F.hom (L.box b'))).trans
    (F.boxHom_heq_hom L b' hb').symm

/-- Compatibility of Fritz–Klingler, arXiv:2207.05740 v3, Def. 14 (p. 21), for a gs-monoidal string
diagram `φ`, a labeling `L` of `φ` in a signature `Sg` and a morphism
`f : tensorList Ws ⟶ tensorList Vs` of a copy-discard category: for some assignment `F` of `Sg`,
`Ws` and `Vs` are the objects of the types of the global inputs and outputs of `φ`, and `f` is the
interpretation of `φ` at `F`. The value `F(φ)` is `interp` at an assignment of the signature; the
page has a strict Markov functor out of `FreeMarkov_Σ`. The category is any copy-discard category;
the page has a strict Markov category. The diagram is any gs-monoidal string diagram; the page has
a generalized causal model. The diagram is taken as data; the page has it up to isomorphism. The
conditions on the factors are one equality of lists for the inputs and one for the outputs, with
`f` compared between two `eqToHom`; the page has an equality for each factor. The equality for the
outputs ranges over all the factors of the codomain of `f`; (16) on the page prints the bound `k`
for the `m` factors. -/
def Compatible [DecidableEq W] (L : φ.Labeling Sg) (hφ : φ.IsGsDiagram) {Ws Vs : List C}
    (f : tensorList Ws ⟶ tensorList Vs) : Prop :=
  ∃ (F : Assignment Sg C) (hW : Ws = φ.ins.map (F.obj ∘ L.wire))
    (hV : Vs = φ.outs.map (F.obj ∘ L.wire)),
    f = eqToHom (congrArg tensorList hW) ≫ φ.interp _ (F.boxHom L) hφ ≫
      eqToHom (congrArg tensorList hV.symm)

end Compatible

/-! ### A diagram with two boxes -/

/-- The diagram with the wires `A = 0`, `U = 1`, `V = 2`, `W = 3`, the box `0` from `[A]` to
`[U, V]` and the box `1` from `[U]` to `[W]`, the global input `[A]` and the global outputs
`[A, U, V, W]`. -/
def twoBox : GsDiagram (Fin 4) (Fin 2) where
  wires := Finset.univ
  boxes := Finset.univ
  inp := ![[0], [1]]
  out := ![[1, 2], [3]]
  ins := [0]
  outs := [0, 1, 2, 3]

-- WITNESS: none (step of displaysCondIndepAt_interp_twoBox; witnessed through it)
/-- `twoBox` is a pure bloom. -/
theorem isPureBloom_twoBox : twoBox.IsPureBloom := by
  decide

-- WITNESS: none (step of displaysCondIndepAt_interp_twoBox; witnessed through it)
/-- `[0, 1]` is a box order of `twoBox`. -/
theorem isBoxOrder_twoBox : twoBox.IsBoxOrder [0, 1] := by
  unfold IsBoxOrder
  decide

section TwoBox

variable {A U V W : C}

omit [Category.{v} C] [MonoidalCategory C] [CopyDiscardCategory C] in
/-- For four objects `A`, `U`, `V`, `W`, the object of each wire of `twoBox`. -/
def twoBoxOb (A U V W : C) : Fin 4 → C := ![A, U, V, W]

omit [CopyDiscardCategory C] in
/-- For `f₁ : A ⟶ U ⊗ V` and `f₂ : U ⟶ W` in a monoidal category, the morphism of each box of
`twoBox`: `f₁` for the box `0` and `f₂` for the box `1`, with the right unitors of
`tensorList`. -/
def twoBoxMor (f₁ : A ⟶ U ⊗ V) (f₂ : U ⟶ W) : ∀ b ∈ twoBox.boxes,
    (wireTensor (twoBoxOb A U V W) (twoBox.inp b) ⟶ wireTensor (twoBoxOb A U V W) (twoBox.out b))
  | 0, _ => ((ρ_ A).hom ≫ f₁ ≫ U ◁ (ρ_ V).inv : A ⊗ 𝟙_ C ⟶ U ⊗ (V ⊗ 𝟙_ C))
  | 1, _ => ((ρ_ U).hom ≫ f₂ ≫ (ρ_ W).inv : U ⊗ 𝟙_ C ⟶ W ⊗ 𝟙_ C)

/-- For `f₁ : A ⟶ U ⊗ V` and `f₂ : U ⟶ W` in a copy-discard category, the interpretation of
`twoBox` at `f₁` and `f₂` displays `W ⊥ A, V | U` at the positions `[3]`, `[1]` and `[0, 2]` of
`[A, U, V, W]`. -/
theorem displaysCondIndepAt_interp_twoBox (f₁ : A ⟶ U ⊗ V) (f₂ : U ⟶ W) :
    DisplaysCondIndepAt (L := [A, U, V, W])
      (twoBox.interp (twoBoxOb A U V W) (twoBoxMor f₁ f₂) isPureBloom_twoBox.1.1)
      [⟨3, by simp⟩] [⟨1, by simp⟩] [⟨0, by simp⟩, ⟨2, by simp⟩] := by
  rw [interp_eq_interpOrder _ _ _ _ [0, 1] isBoxOrder_twoBox]
  have hn : ([0, 1, 2] ++ [3] : List (Fin 4)).Nodup := by decide
  have e₁ : twoBox.interpOrder (twoBoxOb A U V W) (twoBoxMor f₁ f₂) isPureBloom_twoBox.1.1 [0, 1]
      isBoxOrder_twoBox =
      (boxStep (twoBoxOb A U V W) (ws := [0]) (us := [1, 2])
          (posSel (twoBoxOb A U V W) (ws := [0]) (vs := [0]) (by decide) ≫
            twoBoxMor f₁ f₂ 0 (Finset.mem_univ 0)) ≫
        boxStep (twoBoxOb A U V W) (ws := [0, 1, 2]) (us := [3])
          (posSel (twoBoxOb A U V W) (ws := [0, 1, 2]) (vs := [1]) (by decide) ≫
            twoBoxMor f₁ f₂ 1 (Finset.mem_univ 1))) ≫
        posSel (twoBoxOb A U V W) (ws := [0, 1, 2] ++ [3]) (vs := [0, 1, 2] ++ [3])
          (fun _ => id) :=
    (Category.assoc _ _ _).symm
  have e₂ : sel3 [A, U, V, W] [⟨3, by simp⟩] [⟨1, by simp⟩] [⟨0, by simp⟩, ⟨2, by simp⟩] =
      copyPair (selectAt (twoBoxOb A U V W) (ws := [0, 1, 2] ++ [3]) (vs := [3])
          [⟨3, by decide⟩] rfl)
        (copyPair (selectAt (twoBoxOb A U V W) (ws := [0, 1, 2] ++ [3]) (vs := [1])
            [⟨1, by decide⟩] rfl)
          (selectAt (twoBoxOb A U V W) (ws := [0, 1, 2] ++ [3]) (vs := [0, 2])
            [⟨0, by decide⟩, ⟨2, by decide⟩] rfl)) := by
    unfold selectAt
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  unfold DisplaysCondIndepAt
  rw [e₁, e₂, posSel_self _ _ hn, Category.comp_id, copyPair_selectAt_congr _ hn (by decide)
    (by decide) (by decide)]
  exact displaysCondIndepAsym_boxStep _ hn _ (twoBoxMor f₁ f₂ 1 (Finset.mem_univ 1)) _ (by decide)
    _ _ _

end TwoBox

end GsDiagram

end CategoryTheory
