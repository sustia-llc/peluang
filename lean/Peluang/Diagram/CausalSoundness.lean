/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.InterpMarginal

/-!
# d-separation gives conditional independence on a generalized causal model

For a generalized causal model `φ` with objects and morphisms in a Markov category with
conditionals, and pairwise disjoint `Finset`s `X`, `Y`, `Z` of global outputs of `φ` with the global
inputs in `Y ∪ Z`: if `Z` d-separates `X` and `Y`, then the interpretation of `φ`, followed by the
selection of the global outputs in the three sets, displays `X ⊥ Y | Z` (Fritz–Klingler,
arXiv:2207.05740 v3, Corollary 32 (p. 34)). For a DAG model in such a category and `Finset`s `X`,
`Y`, `Z` of its global outputs with `Z` disjoint from `X` and from `Y`, classical d-separation gives
the conditional independence of Fritz 2020, Def. 12.1. The statements fix one order of the tensor
factors: the global outputs in `X`, then those in `Z`, then those in `Y`, each in the order of the
list of global outputs.

## Main results

* `CategoryTheory.GsDiagram.DSeparates.displaysCondIndepAsym_interp_of_discard` - the form of
  Corollary 32 for a gs-monoidal string diagram in a copy-discard category with conditionals, where
  the morphism of each box outside the marginal commutes with discard.
* `CategoryTheory.GsDiagram.IsCausalModel.displaysCondIndepAsym_interp` - Corollary 32 for `interp`.
* `CategoryTheory.GsDiagram.Compatible.displaysCondIndepAt_of_isCausalModel` - Corollary 32 for a
  morphism that is compatible with a labeled generalized causal model.
* `CategoryTheory.GsDiagram.ClassicalDSeparates.displaysCondIndepState_interp` - the classical
  criterion for a DAG model.

## References

* [Fritz, Klingler, *The d-separation criterion in categorical probability*][fritzklingler2022]
  (arXiv:2207.05740 v3), Def. 20, Lemma 30, Lemma 31, Corollary 32.
* [Fritz, *A synthetic approach to Markov kernels, conditional independence
  and theorems on sufficient statistics*][fritz2020], Def. 12.1.
-/

public section

universe v u

namespace CategoryTheory

namespace GsDiagram

open MonoidalCategory CopyDiscardCategory ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

section Interp

variable {W B : Type*} [DecidableEq W] {φ : GsDiagram W B} {X Z Y : Finset W}

-- WITNESS: none (the form of IsCausalModel.displaysCondIndepAsym_interp in a copy-discard category)
/-- For a gs-monoidal string diagram `φ` with objects and morphisms in a copy-discard category with
conditionals, and `Finset`s `X`, `Z`, `Y` of wires with `Z` in the global outputs of `φ` and the
global inputs in `Y ∪ Z`, where the morphism of each box of `φ` that is not a box of
`φ.marginal (X ∪ Y ∪ Z)` commutes with discard: if `Z` d-separates `X` and `Y`, then the
interpretation of `φ` followed by the selection of the global outputs in `X`, in `Z` and in `Y`
displays `X ⊥ Y | Z`. The global outputs can repeat, and `Z` can meet `X` and `Y`. -/
theorem DSeparates.displaysCondIndepAsym_interp_of_discard [CopyDiscardCategory C]
    [HasConditionals C] (ob : W → C)
    (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))
    (hd : φ.DSeparates X Y Z) (hφ : φ.IsGsDiagram) (hZ : ∀ w ∈ Z, w ∈ φ.outs)
    (hi : ∀ w ∈ φ.ins, w ∈ Y ∪ Z)
    (hm : ∀ (b) (hb : b ∈ φ.boxes), b ∉ (φ.marginal (X ∪ Y ∪ Z)).boxes →
      mor b hb ≫ ε[_] = ε[_]) :
    DisplaysCondIndepAsym (φ.interp ob mor hφ ≫ sel3W ob φ.outs X Z Y) := by
  obtain ⟨s, t, hs, hms, hg, hn, hd'⟩ : ∃ s t, s ⊆ φ.boxes ∧
      (∀ (b) (hb : b ∈ φ.boxes), b ∉ s → mor b hb ≫ ε[_] = ε[_]) ∧
      (φ.restrict s t (φ.outs.filter (· ∈ X ∪ Y ∪ Z))).IsGsDiagram ∧
      (φ.restrict s t (φ.outs.filter (· ∈ X ∪ Y ∪ Z))).IsNormalized ∧
      (φ.restrict s t (φ.outs.filter (· ∈ X ∪ Y ∪ Z))).DSeparates X Y Z := by
    refine ⟨_, (φ.marginal (X ∪ Y ∪ Z)).wires, (φ.marginal_data (X ∪ Y ∪ Z)).2.2.2, hm, ?_⟩
    rw [← φ.marginal_eq_restrict]
    exact ⟨φ.isGsDiagram_marginal hφ _, isNormalized_normalize _, dSeparates_marginal_iff.2 hd⟩
  have hvs : ∀ v ∈ φ.outs.filter (· ∈ X ∪ Y ∪ Z), v ∈ φ.outs := fun v => List.mem_of_mem_filter
  have hsub : ∀ S : Finset W, S ⊆ X ∪ Y ∪ Z → ∀ v ∈ φ.outs.filter (· ∈ S),
      v ∈ φ.outs.filter (· ∈ X ∪ Y ∪ Z) := fun S hS v hv => by
    simp only [List.mem_filter, decide_eq_true_eq] at hv ⊢
    exact ⟨hv.1, hS hv.2⟩
  have hXS := hsub X (Finset.subset_union_left.trans Finset.subset_union_left)
  have hYS := hsub Y (Finset.subset_union_right.trans Finset.subset_union_left)
  have hZS := hsub Z Finset.subset_union_right
  have ho : ∀ w ∈ φ.outs.filter (· ∈ X ∪ Y ∪ Z), w ∈ X \ Z ∪ Y \ Z ∪ Z := fun w hw => by
    have := (List.mem_filter.1 hw).2
    simp only [decide_eq_true_eq, Finset.mem_union, Finset.mem_sdiff] at this ⊢
    tauto
  have hln := t.nodup_toList
  have hvl : ∀ v ∈ φ.outs.filter (· ∈ X ∪ Y ∪ Z), v ∈ t.toList := fun v hv =>
    Finset.mem_toList.2 (hg.1.2.2.2 v hv)
  obtain ⟨X', Y', hX, hY, hc, -, hXZ, hYZ, h⟩ :=
    (hd'.mono Finset.sdiff_subset Finset.sdiff_subset fun w hw _ => ho w hw).exists_superset hn ho
      Finset.sdiff_disjoint Finset.sdiff_disjoint t.toList
  have hU : ∀ {S S' : Finset W}, S \ Z ⊆ S' → S ⊆ S' ∪ Z := fun hS w hw => by
    by_cases hwZ : w ∈ Z
    · exact Finset.mem_union_right _ hwZ
    · exact Finset.mem_union_left _ (hS (Finset.mem_sdiff.2 ⟨hw, hwZ⟩))
  replace hX := hU hX
  replace hY := hU hY
  have hb := hg.isPureBloom_outs hn hln t.toList_toFinset
  let mor' : ∀ b ∈ s, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)) :=
    fun b hb => mor b (hs hb)
  have h30 := hb.displaysCondIndepAsym_interp ob mor' hc hXZ hYZ
    (fun w hw => (Finset.mem_union.1 (hi w hw)).elim (fun h => hY h) (Finset.mem_union_right _)) h
  have hf := h30.comp_copyPair_posSel ob (l := t.toList) (xs := φ.outs.filter (· ∈ X))
    (zs := φ.outs.filter (· ∈ Z)) (ys := φ.outs.filter (· ∈ Y)) hln
    (by simpa using nodup_filter_append_filter_append (us := []) (by simpa using hln) hXZ)
    (by simpa using nodup_filter_append_filter_append (us := []) (by simpa using hln) hYZ.symm)
    (fun _ => List.mem_of_mem_filter) (fun _ => List.mem_of_mem_filter)
    (fun _ => List.mem_of_mem_filter)
    (fun v hv => mem_filter_append_filter (hvl v (hXS v hv))
      (hX (of_decide_eq_true (List.mem_filter.1 hv).2)))
    (fun v hv => List.mem_filter.2 ⟨hvl v (hZS v hv), (List.mem_filter.1 hv).2⟩)
    (fun v hv => List.mem_filter.2
      ⟨hZ v (of_decide_eq_true (List.mem_filter.1 hv).2), (List.mem_filter.1 hv).2⟩)
    (fun v hv => mem_filter_append_filter (hvl v (hYS v hv))
      (Finset.union_comm Y' Z ▸ hY (of_decide_eq_true (List.mem_filter.1 hv).2)))
    (fun v hv => hvl v (hXS v hv)) (fun v hv => hvl v (hZS v hv)) (fun v hv => hvl v (hYS v hv))
  have h2 : (φ.restrict s t _).interp ob mor' hg = _ :=
    φ.interp_restrict_of_discard ob mor hφ hs hvs hg hms
  have h5 := (φ.restrict s t _).interp_outs_comp_posSel ob mor' hg hb.1.1 hvl
  have e : ∀ {ws : List W} (hw : ∀ v ∈ φ.outs.filter (· ∈ X ∪ Y ∪ Z), v ∈ ws)
      (hx : ∀ v ∈ φ.outs.filter (· ∈ X), v ∈ ws) (hz : ∀ v ∈ φ.outs.filter (· ∈ Z), v ∈ ws)
      (hy : ∀ v ∈ φ.outs.filter (· ∈ Y), v ∈ ws),
      copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy)) =
        posSel ob hw ≫ copyPair (posSel ob hXS) (copyPair (posSel ob hZS) (posSel ob hYS)) := by
    intro ws hw hx hz hy
    rw [comp_copyPair, comp_copyPair, posSel_comp_posSel_of_mem, posSel_comp_posSel_of_mem,
      posSel_comp_posSel_of_mem]
  have key : ∀ (g : wireTensor ob φ.ins ⟶ wireTensor ob t.toList)
      (g' : wireTensor ob φ.ins ⟶ wireTensor ob φ.outs), g ≫ posSel ob hvl = g' ≫ posSel ob hvs →
      g ≫ copyPair (posSel ob fun v hv => hvl v (hXS v hv)) (copyPair
        (posSel ob fun v hv => hvl v (hZS v hv)) (posSel ob fun v hv => hvl v (hYS v hv))) =
      g' ≫ sel3W ob φ.outs X Z Y := fun g g' hgg => by
    rw [sel3W, e hvs, e hvl, reassoc_of% hgg]
  exact (congrArg DisplaysCondIndepAsym (key _ _ (h5.trans h2))).mp hf

/-- Fritz–Klingler, arXiv:2207.05740 v3, Corollary 32 (p. 34), for a generalized causal model `φ`
with objects and morphisms in a Markov category with conditionals, and pairwise disjoint `Finset`s
`X`, `Z`, `Y` of global outputs of `φ` with the global inputs of `φ` in `Y ∪ Z`: if `Z` d-separates
`X` and `Y`, then the interpretation of `φ` followed by the selection of the global outputs in `X`,
in `Z` and in `Y` displays `X ⊥ Y | Z` (Def. 20 (p. 24)). The category is any Markov category with
`HasConditionals`; the page has a strict one. The statement is on `φ.interp ob mor`, at any object
for each wire and any morphism for each box; the page has a morphism `f` that is compatible with
`φ`, where two boxes of one type have one morphism. The statement fixes one order of the tensor
factors: the global outputs in `X`, then those in `Z`, then those in `Y`, each in the order of
`φ.outs`, as `X ⊗ (Z ⊗ Y)`; the page leaves the order of the factors open (p. 21). The marginal
`f_{X',Y',Z'}` of the page is not named: `sel3W` selects the three groups from the global outputs at
once. The d-separation is `DSeparates`, which is defined for every diagram and every three `Finset`s
of wires; the page has Def. 24 (p. 25), for three disjoint sets of outputs of a generalized causal
model. -/
@[nolint unusedArguments]
theorem IsCausalModel.displaysCondIndepAsym_interp [MarkovCategory C] [HasConditionals C]
    (ob : W → C) (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))
    (hφ : φ.IsCausalModel) (hV : X ∪ Y ∪ Z ⊆ φ.outs.toFinset) (_hXY : Disjoint X Y)
    (_hXZ : Disjoint X Z) (_hYZ : Disjoint Y Z) (hi : ∀ w ∈ φ.ins, w ∈ Y ∪ Z)
    (hd : φ.DSeparates X Y Z) :
    DisplaysCondIndepAsym (φ.interp ob mor hφ.1 ≫ sel3W ob φ.outs X Z Y) :=
  hd.displaysCondIndepAsym_interp_of_discard ob mor hφ.1
    (fun _ hw => List.mem_toFinset.1 (hV (Finset.mem_union_right _ hw))) hi
    fun _ _ _ => MarkovCategory.discard_natural _

-- WITNESS: none (step of ClassicalDSeparates.displaysCondIndepState_interp; witnessed through it)
/-- For a DAG model `φ` with objects and morphisms in a Markov category with conditionals,
`Finset`s `X`, `Z`, `Y` of global outputs with `Z` disjoint from `X` and from `Y`, and a morphism
`k` from the unit to the tensor of the global inputs: if `Z` classically d-separates `X` and `Y`,
then `k` followed by the interpretation of `φ` displays `X ⊥ Y | Z` in the sense of Fritz 2020,
Def. 12.1, on the global outputs in `X`, in `Z` and in `Y`. -/
theorem ClassicalDSeparates.displaysCondIndepState_comp_interp [Fintype W] [MarkovCategory C]
    [HasConditionals C] (ob : W → C)
    (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))
    (hc : φ.ClassicalDSeparates X Y Z) (hφ : φ.IsDagModel) (hV : X ∪ Y ∪ Z ⊆ φ.outs.toFinset)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (k : 𝟙_ C ⟶ wireTensor ob φ.ins) :
    DisplaysCondIndepState (k ≫ φ.interp ob mor hφ.1.1.1 ≫ sel3W ob φ.outs X Z Y) :=
  have hd := (φ.dSeparates_iff_classicalDSeparates hφ hV hXZ hYZ).2 hc
  (displaysCondIndepAsym_iff_state _).1 <|
    (hφ.1.1.displaysCondIndepAsym_interp ob mor hV hd.disjoint hXZ hYZ
      (by simp [hφ.2.1]) hd).precomp k

/-- Fritz–Klingler, arXiv:2207.05740 v3, Corollary 32, the text after it (p. 35), for a DAG model
`φ` with objects and morphisms in a Markov category with conditionals, and `Finset`s `X`, `Z`, `Y`
of global outputs of `φ` with `Z` disjoint from `X` and from `Y`: if `Z` classically d-separates
`X` and `Y`, then the interpretation of `φ` displays `X ⊥ Y | Z` in the sense of Fritz 2020,
Def. 12.1 (p. 58), on the global outputs in `X`, in `Z` and in `Y`. The category is any Markov
category with `HasConditionals`; the page has FinStoch. The conclusion is `DisplaysCondIndepState`,
for a morphism from the unit, and the interpretation has the `eqToHom` of `φ.ins = []` on its
domain; the page has Def. 17 (p. 23), for a joint distribution of discrete random variables. The
three `Finset`s need not hold every global output. The statement has no hypothesis that `X` and `Y`
are disjoint, which follows from the other hypotheses; Corollary 32 has three disjoint sets. The
type `W`, which can hold wires that are not wires of `φ`, is finite; the paper has a finite set of
wires (p. 15). The statement is on `φ.interp ob mor`, at any object for each wire and any morphism
for each box; the page has the joint distribution of the random variables of a Bayesian network. The
statement fixes one order of the tensor factors: the global outputs in `X`, then those in `Z`, then
those in `Y`, each in the order of `φ.outs`. -/
theorem ClassicalDSeparates.displaysCondIndepState_interp [Fintype W] [MarkovCategory C]
    [HasConditionals C] (ob : W → C)
    (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))
    (hc : φ.ClassicalDSeparates X Y Z) (hφ : φ.IsDagModel) (hV : X ∪ Y ∪ Z ⊆ φ.outs.toFinset)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    DisplaysCondIndepState (X := wireTensor ob (φ.outs.filter (· ∈ X)))
      (eqToHom (congrArg (wireTensor ob) hφ.2.1.symm) ≫ φ.interp ob mor hφ.1.1.1 ≫
        sel3W ob φ.outs X Z Y) :=
  hc.displaysCondIndepState_comp_interp ob mor hφ hV hXZ hYZ _

end Interp

section Compatible

variable {W B : Type*} [DecidableEq W] {φ : GsDiagram W B} {S T : Type*} {Sg : Signature S T}

/-- Fritz–Klingler, arXiv:2207.05740 v3, Corollary 32 (p. 34), for a generalized causal model `φ`
with a labeling `L` in a signature, a morphism `f : tensorList Ws ⟶ tensorList Vs` of a Markov
category with conditionals that is compatible with `φ`, and pairwise disjoint `Finset`s `X`, `Z`,
`Y` of global outputs of `φ` with the global inputs of `φ` in `Y ∪ Z`: if `Z` d-separates `X` and
`Y`, then `f` displays `X ⊥ Y | Z` at the positions in `Vs` of the global outputs of `φ` in `X`, in
`Z` and in `Y` (Def. 20 (p. 24)). The category is any Markov category with `HasConditionals`; the
page has a strict one. The conclusion is `DisplaysCondIndepAt` at the positions `filterPos` of the
wires of `X`, of `Z` and of `Y` in `φ.outs`; the page has Def. 20 for the marginal `f_{X',Y',Z'}`,
which the statement does not name. The statement fixes one order of the tensor factors: the global
outputs in `X`, then those in `Z`, then those in `Y`, each in the order of `φ.outs`, as
`X ⊗ (Z ⊗ Y)`; the page leaves the order of the factors open (p. 21). The d-separation is
`DSeparates`, which is defined for every diagram and every three `Finset`s of wires; the page has
Def. 24 (p. 25), for three disjoint sets of outputs of a generalized causal model. Compatibility is
`Compatible`, with the differences from Def. 14 (p. 21) that its docstring lists. -/
theorem Compatible.displaysCondIndepAt_of_isCausalModel [MarkovCategory C]
    [HasConditionals C] {L : φ.Labeling Sg} (hφ : φ.IsCausalModel) {Ws Vs : List C}
    {f : tensorList Ws ⟶ tensorList Vs} (hf : Compatible L hφ.1 f) {X Z Y : Finset W}
    (hV : X ∪ Y ∪ Z ⊆ φ.outs.toFinset) (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (hi : ∀ w ∈ φ.ins, w ∈ Y ∪ Z) (hd : φ.DSeparates X Y Z) :
    DisplaysCondIndepAt f (filterPos φ.outs X hf.length_eq) (filterPos φ.outs Z hf.length_eq)
      (filterPos φ.outs Y hf.length_eq) := by
  suffices h : ∀ hl : Vs.length = φ.outs.length, DisplaysCondIndepAt f (filterPos φ.outs X hl)
      (filterPos φ.outs Z hl) (filterPos φ.outs Y hl) from h _
  intro hl
  obtain ⟨F, rfl, rfl, rfl⟩ := hf
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (hφ.displaysCondIndepAsym_interp _ _ hV hXY hXZ hYZ hi hd).displaysCondIndepAt _

end Compatible

end GsDiagram

end CategoryTheory
