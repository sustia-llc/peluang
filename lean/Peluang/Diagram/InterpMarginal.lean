/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Peluang.Diagram.PureBloom
public import Peluang.Diagram.Soundness

/-!
# The interpretation of a restriction and of a diagram with more global outputs

For a gs-monoidal string diagram `φ` with objects and morphisms in a Markov category, and a
gs-monoidal string diagram `φ.restrict s t vs` with some of the boxes and of the global outputs of
`φ`, the interpretation of `φ.restrict s t vs` is that of `φ` followed by the selection of `vs`. In
a copy-discard category, the interpretation of `φ` with a list `l` of its wires as global outputs,
where `l` holds the global outputs of `φ`, followed by the selection of the global outputs of `φ`,
is the interpretation of `φ`.
Both are steps of the proof of Fritz–Klingler, arXiv:2207.05740 v3, Corollary 32 (p. 34).

## Main definitions

* `CategoryTheory.GsDiagram.Labeling.marginal` - the labeling of a marginal of a labeled diagram.

## Main results

* `CategoryTheory.GsDiagram.interp_restrict_of_discard` - the interpretation of a restriction in a
  copy-discard category, where the morphism of each box left out commutes with discard.
* `CategoryTheory.GsDiagram.interp_restrict` - the interpretation of a restriction in a Markov
  category.
* `CategoryTheory.GsDiagram.interp_outs_comp_posSel` - the interpretation with more global outputs.
* `CategoryTheory.GsDiagram.Compatible.marginal` - a morphism that is compatible with `φ`, followed
  by the selection of outputs, is compatible with the marginal of `φ`.

## References

* [Fritz, Klingler, *The d-separation criterion in categorical probability*][fritzklingler2022]
  (arXiv:2207.05740 v3), Def. 14, Corollary 32.
-/

@[expose] public section

universe v u

namespace CategoryTheory

namespace GsDiagram

open MonoidalCategory CopyDiscardCategory ComonObj

variable {W B : Type*} [DecidableEq W] (φ : GsDiagram W B)

section CopyDiscard

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]
  (ob : W → C) (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))

/-! ### The interpretation of some of the boxes -/

-- WITNESS: none (step of interp_restrict; witnessed through it)
/-- For a diagram `φ` with objects and morphisms in a copy-discard category, wires `ws'` of `ws`, a
list `bs` of boxes runnable from `ws` and the list `bs'` of the boxes of `bs` with `p`, runnable
from `ws'`, both making no wire twice, and wires `vs` made by `bs'` from `ws'`: if the morphism of
each box of `bs` without `p` commutes with discard, then the selection of `ws'` followed by the
interpretation of `bs'` from `ws'` is the interpretation of `bs` from `ws`. -/
theorem posSel_comp_interpFrom_of_filter_eq (p : B → Bool) {ws ws' : List W}
    (h : ∀ v ∈ ws', v ∈ ws) (bs bs' : List B) (e : bs.filter p = bs') (vs : List W)
    (hd : ∀ b ∈ bs, ∀ hb : b ∈ φ.boxes, p b = false → mor b hb ≫ ε[_] = ε[_])
    (hn : (φ.stateAfter ws bs).Nodup) (hn' : (φ.stateAfter ws' bs').Nodup)
    (hr : φ.Runnable ws bs) (hr' : φ.Runnable ws' bs') (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs)
    (hv' : ∀ v ∈ vs, v ∈ φ.stateAfter ws' bs') :
    posSel ob h ≫ φ.interpFrom ob mor ws' bs' vs hr' hv' = φ.interpFrom ob mor ws bs vs hr hv := by
  induction bs generalizing ws ws' bs' with
  | nil =>
    subst e
    exact posSel_comp_posSel ob hn.of_append_left h _ _
  | cons b bs ih =>
    have hd' := fun c hc => hd c (List.mem_cons_of_mem b hc)
    rw [stateAfter_cons] at hn
    cases hp : p b with
    | true =>
      rw [List.filter_cons_of_pos hp] at e
      subst e
      rw [stateAfter_cons] at hn'
      have h' : ∀ v ∈ ws' ++ φ.out b, v ∈ ws ++ φ.out b := fun v hv =>
        List.mem_append.2 ((List.mem_append.1 hv).imp_left (h v))
      rw [interpFrom_cons, interpFrom_cons, ← ih h' _ rfl hd' hn hn' hr.2.2 hr'.2.2,
        reassoc_of% posSel_comp_boxStep ob hn.of_append_left hn'.of_append_left h h',
        reassoc_of% posSel_comp_posSel ob hn.of_append_left.of_append_left h hr'.2.1 hr.2.1]
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp])] at e
      have h' : ∀ v ∈ ws', v ∈ ws ++ φ.out b := fun v hv => List.mem_append_left _ (h v hv)
      rw [interpFrom_cons, ← ih h' _ e hd' hn hn' hr.2.2 hr', ← Category.assoc,
        boxStep_comp_posSel_of_discard ob hn.of_append_left _ _ h h']
      rw [Category.assoc, hd b List.mem_cons_self hr.1 hp, Deterministic.discard_natural]

/-! ### The interpretation of a restriction -/

-- WITNESS: none (step of interp_restrict and interp_outs_comp_posSel; witnessed through them)
/-- For a diagram `φ` with objects and morphisms in a copy-discard category, `s ⊆ φ.boxes` and a
list `bs` of boxes that is runnable from `ws` in `φ.restrict s t us` and in `φ`, the interpretations
of `bs` from `ws` in the two diagrams are equal. -/
theorem interpFrom_restrict {s : Finset B} {t : Finset W} {us : List W} (hs : s ⊆ φ.boxes)
    (ws : List W) (bs : List B) (vs : List W) (hr' : (φ.restrict s t us).Runnable ws bs)
    (hv' : ∀ v ∈ vs, v ∈ (φ.restrict s t us).stateAfter ws bs) (hr : φ.Runnable ws bs)
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs) :
    (φ.restrict s t us).interpFrom ob (fun b hb => mor b (hs hb)) ws bs vs hr' hv' =
      φ.interpFrom ob mor ws bs vs hr hv := by
  induction bs generalizing ws with
  | nil => rfl
  | cons b bs ih =>
    exact congrArg (boxStep ob (posSel ob hr.2.1 ≫ mor b hr.1) ≫ ·) (ih _ _ _ _ _)

-- WITNESS: none (the form of interp_restrict in a copy-discard category; witnessed through it)
/-- For gs-monoidal string diagrams `φ` and `φ.restrict s t vs` with `s ⊆ φ.boxes` and `vs` global
outputs of `φ`, with objects and morphisms in a copy-discard category where the morphism of each box
of `φ` outside `s` commutes with discard, the interpretation of `φ.restrict s t vs` is that of `φ`
followed by the selection of `vs`. -/
theorem interp_restrict_of_discard {s : Finset B} {t : Finset W} {vs : List W} (h : φ.IsGsDiagram)
    (hs : s ⊆ φ.boxes) (hvs : ∀ v ∈ vs, v ∈ φ.outs) (h' : (φ.restrict s t vs).IsGsDiagram)
    (hd : ∀ (b) (hb : b ∈ φ.boxes), b ∉ s → mor b hb ≫ ε[_] = ε[_]) :
    (φ.restrict s t vs).interp ob (fun b hb => mor b (hs hb)) h' =
      φ.interp ob mor h ≫ posSel ob hvs := by
  classical
  obtain ⟨l₁, h₁⟩ := h'.exists_isBoxOrder
  obtain ⟨l₂, h₂, hl⟩ := h₁.exists_append_of_restrict h hs
  have hn := h₂.nodup_stateAfter h
  have hn₁ := h₁.nodup_stateAfter h'
  have hv₁ : ∀ v ∈ vs, v ∈ φ.stateAfter φ.ins l₁ := fun v hv =>
    h₁.mem_stateAfter h' (h'.1.2.2.2 v hv)
  have hv : ∀ v ∈ vs, v ∈ φ.stateAfter φ.ins (l₁ ++ l₂) := fun v hv =>
    h₂.mem_stateAfter h (h.1.2.2.2 v (hvs v hv))
  have e : (l₁ ++ l₂).filter (· ∈ s) = l₁ := by
    have hf : l₁.filter (· ∈ s) = l₁ :=
      List.filter_eq_self.2 fun b hb => decide_eq_true ((h₁.2.1 b).1 hb)
    rw [List.filter_append, hf, List.filter_eq_nil_iff.2 fun b hb => by simpa using hl b hb,
      List.append_nil]
  have hr₁ : φ.Runnable φ.ins l₁ := h₁.2.2.of_restrict hs
  refine ((interp_eq_interpOrder _ ob _ h' l₁ h₁).trans
    (φ.interpFrom_restrict ob mor hs _ l₁ vs _ _ hr₁ hv₁)).trans ?_
  rw [interp_eq_interpOrder _ _ _ h _ h₂, interpOrder,
    φ.interpFrom_comp_posSel ob mor _ _ _ vs hn _ _ hvs hv,
    ← φ.posSel_comp_interpFrom_of_filter_eq ob mor (· ∈ s) (fun _ => id) _ l₁ e vs
      (fun b _ hb hp => hd b hb (of_decide_eq_false hp)) hn hn₁ h₂.2.2 hr₁ hv hv₁,
    posSel_self ob _ hn.of_append_left, Category.id_comp]

/-! ### The interpretation with more global outputs -/

/-- The sentence of Fritz–Klingler, arXiv:2207.05740 v3, Corollary 32, proof (p. 34), that
`f_{X',Y',Z'}` is a marginal of `g = F(ψ_pure-bloom)`, for a gs-monoidal string diagram `φ` with
objects and morphisms in a copy-discard category and a list `l` that holds every global output of
`φ`, with `{ φ with outs := l }` a gs-monoidal string diagram: the interpretation of
`{ φ with outs := l }` followed by the selection of the global outputs of `φ` is the interpretation
of `φ`. The statement is for every such list `l`, and `IsGsDiagram.isPureBloom_outs` gives the lists
for which `{ φ with outs := l }` is a pure bloom; the page has the pure-bloom version, which copies
each wire that is not an output (footnote 11), and names no order of the wires. The diagram is any
gs-monoidal string diagram; the page has a generalized causal model `ψ`. The category is any
copy-discard category; the page has a strict Markov category with conditionals. The statement is on
`φ.interp ob mor`, at any object for each wire and any morphism for each box; the page has a
morphism that is compatible with `ψ`. -/
theorem interp_outs_comp_posSel {l : List W} (h : φ.IsGsDiagram)
    (h' : ({ φ with outs := l } : GsDiagram W B).IsGsDiagram) (hl : ∀ v ∈ φ.outs, v ∈ l) :
    ({ φ with outs := l } : GsDiagram W B).interp ob mor h' ≫ posSel ob hl =
      φ.interp ob mor h := by
  obtain ⟨bs, hb⟩ := h.exists_isBoxOrder
  have hr' : (φ.restrict φ.boxes φ.wires l).Runnable φ.ins bs :=
    (runnable_iff _ _ _).2 ((φ.runnable_iff _ _).1 hb.2.2)
  have hv : ∀ v ∈ l, v ∈ φ.stateAfter φ.ins bs := fun v hv =>
    hb.mem_stateAfter h (h'.1.2.2.2 v hv)
  rw [interp_eq_interpOrder _ _ _ h' bs ⟨hb.1, hb.2.1, hr'⟩, interp_eq_interpOrder _ _ _ h bs hb]
  exact (congrArg (· ≫ posSel ob hl)
      (φ.interpFrom_restrict ob mor (t := φ.wires) (us := l) subset_rfl _ bs l hr' hv _ hv)).trans
    (φ.interpFrom_comp_posSel ob mor _ _ _ _ (hb.nodup_stateAfter h) _ _ _ _)

end CopyDiscard

section Markov

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory C]
  (ob : W → C) (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))

/-- The equation `f_{X',Y',Z'} = F(ψ)` of Fritz–Klingler, arXiv:2207.05740 v3, Corollary 32, proof
(p. 34), for gs-monoidal string diagrams `φ` and `φ.restrict s t vs` with `s ⊆ φ.boxes` and `vs`
global outputs of `φ`, with objects and morphisms in a Markov category: the interpretation of
`φ.restrict s t vs` is that of `φ` followed by the selection of `vs`. The statement is for every
restriction of `φ` that is a gs-monoidal string diagram; `φ.marginal Wk` is a restriction of `φ`
(`marginal_eq_restrict`) and a gs-monoidal string diagram (`isGsDiagram_marginal`). The page has the
marginal `ψ = φ_{X,Y,Z}` of a generalized causal model, for three disjoint sets of its outputs with
`in(φ) ⊆ Y ∪ Z` and `Z` d-separating `X` and `Y`; the statement has none of these hypotheses. `vs`
can have the outputs in any order and can repeat one. The category is any Markov category, with no
conditionals; the page has a strict Markov category with conditionals. The statement is on
`φ.interp ob mor`, at any object for each wire and any morphism for each box, and no functoriality
is stated; the page has a morphism `f` that is compatible with `φ`, and a Markov functor `F`. -/
theorem interp_restrict {s : Finset B} {t : Finset W} {vs : List W} (h : φ.IsGsDiagram)
    (hs : s ⊆ φ.boxes) (hvs : ∀ v ∈ vs, v ∈ φ.outs) (h' : (φ.restrict s t vs).IsGsDiagram) :
    (φ.restrict s t vs).interp ob (fun b hb => mor b (hs hb)) h' =
      φ.interp ob mor h ≫ posSel ob hvs :=
  φ.interp_restrict_of_discard ob mor h hs hvs h' fun _ _ _ => MarkovCategory.discard_natural _

end Markov

/-! ### Compatibility with a marginal -/

section Compatible

variable {φ} {S T : Type*} {Sg : Signature S T}

/-- For a labeling `L` of a diagram `φ` and a `Finset` `Wk` of wires, the labeling of
`φ.marginal Wk` with the types of `L`. -/
def Labeling.marginal (L : φ.Labeling Sg) (Wk : Finset W) : (φ.marginal Wk).Labeling Sg where
  wire := L.wire
  box := L.box
  map_inp b hb := by
    rw [(φ.marginal_data Wk).1]
    exact L.map_inp b ((φ.marginal_data Wk).2.2.2 hb)
  map_out b hb := by
    rw [(φ.marginal_data Wk).2.1]
    exact L.map_out b ((φ.marginal_data Wk).2.2.2 hb)

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory C]

-- WITNESS: none (interp_restrict for a compatible morphism; witnessed through it)
/-- For a morphism `f` of a Markov category that is compatible with a labeled gs-monoidal string
diagram `φ`, and a gs-monoidal string diagram `ψ` that is a restriction of `φ` to some of its boxes
with the global outputs of `φ` in `Wk`, with the types of `φ`, `f` followed by the selection of the
outputs in `Wk` is compatible with `ψ`. -/
theorem Compatible.of_eq_restrict {L : φ.Labeling Sg} {hφ : φ.IsGsDiagram} {Ws Vs : List C}
    {f : tensorList Ws ⟶ tensorList Vs} (hf : Compatible L hφ f) {Wk : Finset W} {s : Finset B}
    {t : Finset W} (hs : s ⊆ φ.boxes) {ψ : GsDiagram W B}
    (e : ψ = φ.restrict s t (φ.outs.filter (· ∈ Wk))) (L' : ψ.Labeling Sg)
    (hw : L'.wire = L.wire) (hb : L'.box = L.box) (hψ : ψ.IsGsDiagram)
    (hl : Vs.length = φ.outs.length) :
    Compatible L' hψ (f ≫ select Vs (filterPos φ.outs Wk hl)) := by
  subst e
  obtain ⟨_, _, _, _⟩ := L'
  subst hw hb
  obtain ⟨F, rfl, rfl, rfl⟩ := hf
  refine ⟨F, rfl, map_get_filterPos _ _ _, ?_⟩
  have key := φ.interp_restrict (F.obj ∘ L.wire) (F.boxHom L) hφ hs
    (fun _ hv => List.mem_of_mem_filter hv) hψ
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Eq.trans ?_ ((congrArg (· ≫ eqToHom (congrArg tensorList
    (map_get_filterPos (F.obj ∘ L.wire) φ.outs Wk).symm)) key.symm).trans (Category.id_comp _).symm)
  simp only [posSel, selectAt, Category.assoc, eqToHom_trans]
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

-- WITNESS: none (interp_restrict for a compatible morphism and a marginal; witnessed through it)
/-- For a morphism `f` of a Markov category that is compatible with a labeled gs-monoidal string
diagram `φ` and a `Finset` `Wk` of wires, `f` followed by the selection of the outputs in `Wk` is
compatible with `φ.marginal Wk`. -/
theorem Compatible.marginal {L : φ.Labeling Sg} {hφ : φ.IsGsDiagram} {Ws Vs : List C}
    {f : tensorList Ws ⟶ tensorList Vs} (hf : Compatible L hφ f) (Wk : Finset W) :
    Compatible (L.marginal Wk) (φ.isGsDiagram_marginal hφ Wk)
      (f ≫ select Vs (filterPos φ.outs Wk hf.length_eq)) :=
  hf.of_eq_restrict (φ.marginal_data Wk).2.2.2 (φ.marginal_eq_restrict Wk) _ rfl rfl _ _

end Compatible

end GsDiagram

end CategoryTheory
