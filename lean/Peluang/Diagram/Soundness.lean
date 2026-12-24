/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.Induction
public import Peluang.Diagram.BoxSides
public import Peluang.Diagram.Interp
public import Peluang.Independence.WireSets

/-!
# d-separation gives conditional independence on a pure bloom

For a pure bloom `φ` with objects and morphisms in a copy-discard category with conditionals, and
`Finset`s `X`, `Y`, `Z` of wires that cover the wires of `φ`, with `Z` disjoint from `X` and from
`Y` and the global inputs in `Y ∪ Z`: if `Z` d-separates `X` and `Y`, then the interpretation of
`φ` displays `X ⊥ Y | Z` (Fritz–Klingler, arXiv:2207.05740 v3, Lemma 30 (p. 31)). The statements
fix one order of the tensor factors: the wires in `X`, then those in `Z`, then those in `Y`, each
in the order of the list of wires.

## Main results

* `CategoryTheory.GsDiagram.displaysCondIndepAsym_interpFrom_sel3W` - from wires of `Y ∪ Z`, the
  wires made by a list of boxes that are each on one side display `X ⊥ Y | Z` (Lemma 30, proof,
  (20) (p. 32)).
* `CategoryTheory.GsDiagram.IsPureBloom.displaysCondIndepAsym_interp` - Lemma 30 for `interp`.
* `CategoryTheory.GsDiagram.Compatible.displaysCondIndepAt_of_dSeparates` - Lemma 30 for a
  morphism that is compatible with a labeled pure bloom.

## References

* [Fritz, Klingler, *The d-separation criterion in categorical probability*][fritzklingler2022]
  (arXiv:2207.05740 v3), Def. 15, Def. 20, Lemma 29, Lemma 30.
-/

public section

universe v u

namespace CategoryTheory

namespace GsDiagram

open MonoidalCategory CopyDiscardCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

section Interp

variable {W B : Type*} [DecidableEq W] (φ : GsDiagram W B) (ob : W → C)
  (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))

-- WITNESS: none (step of IsPureBloom.displaysCondIndepAsym_interp; witnessed through it)
/-- For a diagram `φ` with objects and morphisms in a copy-discard category, a list `bs` of boxes
that is runnable from `ws` and makes no wire twice, wires `us` made by `bs` from `ws` and wires
`vs` of `us`, the interpretation of `bs` with the outputs `us` followed by the selection of `vs`
is the interpretation of `bs` with the outputs `vs`. -/
theorem interpFrom_comp_posSel (ws : List W) (bs : List B) (us vs : List W)
    (hn : (φ.stateAfter ws bs).Nodup) (hr : φ.Runnable ws bs)
    (hu : ∀ v ∈ us, v ∈ φ.stateAfter ws bs) (hv' : ∀ v ∈ vs, v ∈ us)
    (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws bs) :
    φ.interpFrom ob mor ws bs us hr hu ≫ posSel ob hv' = φ.interpFrom ob mor ws bs vs hr hv := by
  induction bs generalizing ws with
  | nil => exact posSel_comp_posSel ob hn.of_append_left _ hv' _
  | cons b bs ih =>
    rw [interpFrom_cons, interpFrom_cons, Category.assoc,
      ih (ws ++ φ.out b) (stateAfter_cons ws b bs ▸ hn)]

/-- The decomposition of Fritz–Klingler, arXiv:2207.05740 v3, Lemma 30, proof, (20) (p. 32), for a
diagram `φ` with objects and morphisms in a copy-discard category with conditionals, pairwise
disjoint `Finset`s `X`, `Y`, `Z` of wires, a list `ws` of wires in `Y ∪ Z` and a list `bs` of
boxes that is runnable from `ws` and makes no wire twice, each box with all its input and output
wires in `X ∪ Z` or all of them in `Y ∪ Z`: the interpretation of `bs` from `ws` with every wire
made as output displays `X ⊥ Y | Z` on those wires (Def. 20 (p. 24)). The statement fixes one
order of the tensor factors: the wires in `X`, then those in `Z`, then those in `Y`, each in the
order of `φ.stateAfter ws bs`. The category is any copy-discard category with `HasConditionals`;
the page has a strict Markov category with conditionals, and Def. 15 (p. 22) defines conditionals
for a Markov category. The statement is on the interpretation of the list of boxes alone, the
`F(η_i)` of the page; the page proves (20) for `f`, with `F(ψ_i)` on top, and the two agree at
`i = k`, where `W_k^c = ∅`. The statement has, for each box of the list, the conclusion of
Lemma 29 as a hypothesis, and none of the hypotheses of Lemma 30: no d-separation, no pure bloom,
no cover of the wires and no compatible morphism. `X`, `Y`, `Z` are `Finset`s of `W` and can hold
wires that are not wires of `φ`; the page has subsets of `out(φ)`. It is for every diagram, every
list `ws` of wires in `Y ∪ Z` and every list of boxes that is runnable from `ws` and makes no wire
twice; the page has a pure bloom, the start `in(φ)` and one chosen order of all its boxes. The
wires made are
the list `φ.stateAfter ws bs`, in the order in which the boxes make them, and those in a set are a
filter of it; the page has the set `W_i` and `X ∩ W_i`. The morphisms `h_i`, `k_i`, `ℓ_i` and
`r_i` of the page are not named: they are the morphisms that `DisplaysCondIndepAsym` asks to
exist. The sentence of the page on carrying `(Z ∩ W_i)'` forward on a separate wire (p. 33) and
its footnote 10 (p. 32) have no statement. -/
theorem displaysCondIndepAsym_interpFrom_sel3W [HasConditionals C] {X Z Y : Finset W}
    (ws : List W) (bs : List B) (hr : φ.Runnable ws bs) (hn : (φ.stateAfter ws bs).Nodup)
    (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hws : ∀ w ∈ ws, w ∈ Y ∪ Z)
    (hbs : ∀ b ∈ bs, (∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Z) ∨
      (∀ w ∈ φ.inp b ++ φ.out b, w ∈ Y ∪ Z)) :
    DisplaysCondIndepAsym (φ.interpFrom ob mor ws bs (φ.stateAfter ws bs) hr (fun _ h => h) ≫
      sel3W ob (φ.stateAfter ws bs) X Z Y) := by
  induction bs using List.reverseRecOn with
  | nil =>
    have key : ∀ (vs : List W) (_ : ws = vs) (hv : ∀ v ∈ vs, v ∈ ws),
        DisplaysCondIndepAsym (posSel ob hv ≫ sel3W ob vs X Z Y) := by
      rintro _ rfl hv
      rw [posSel_self ob ws (by simpa [stateAfter] using hn), Category.id_comp]
      exact displaysCondIndepAsym_sel3W ob hws hXY hXZ
    exact key _ (by simp [stateAfter]) fun v hv => by simpa [stateAfter] using hv
  | append_singleton bs b ih =>
    have hs : φ.stateAfter ws (bs ++ [b]) = φ.stateAfter ws bs ++ φ.out b := by
      simp [stateAfter]
    have hn₁ : (φ.stateAfter ws bs ++ φ.out b).Nodup := hs ▸ hn
    have ih' := ih (runnable_append.1 hr).1 hn₁.of_append_left fun c hc =>
      hbs c (List.mem_append_left _ hc)
    have key : ∀ (vs : List W) (_ : vs = φ.stateAfter ws bs ++ φ.out b)
        (hv : ∀ v ∈ vs, v ∈ φ.stateAfter ws (bs ++ [b])),
        DisplaysCondIndepAsym (φ.interpFrom ob mor ws (bs ++ [b]) vs hr hv ≫
          sel3W ob vs X Z Y) := by
      rintro _ rfl hv
      rw [φ.interpFrom_concat ob mor ws bs b hn hr hv]
      rcases hbs b (List.mem_append_right _ List.mem_cons_self) with h | h
      · exact displaysCondIndepAsym_boxStep_sel3W_left ob hn₁ _ _ _ hXY hXZ hYZ
          (fun v hv => h v (List.mem_append_left _ hv))
          (fun v hv => h v (List.mem_append_right _ hv)) ih'
      · exact displaysCondIndepAsym_boxStep_sel3W_right ob hn₁ _ _ _ hXY hXZ hYZ
          (fun v hv => h v (List.mem_append_left _ hv))
          (fun v hv => h v (List.mem_append_right _ hv)) ih'
    exact key _ hs _

variable {φ} in
/-- Fritz–Klingler, arXiv:2207.05740 v3, Lemma 30 (p. 31), for a pure bloom `φ` with objects and
morphisms in a copy-discard category with conditionals, and `Finset`s `X`, `Z`, `Y` of wires such
that `X ∪ Y ∪ Z` holds every wire of `φ`, `Z` is disjoint from `X` and from `Y`, and the global
inputs of `φ` are in `Y ∪ Z`: if `Z` d-separates `X` and `Y`, then the interpretation of `φ`
displays `X ⊥ Y | Z` on the global outputs of `φ` (Def. 20 (p. 24)). The statement fixes one order
of the tensor factors: the wires in `X`, then those in `Z`, then those in `Y`, each in the order
of `φ.outs`, as `X ⊗ (Z ⊗ Y)`; the text of Def. 20 prints `X ⊗ Y ⊗ Z`, its diagram draws `X`,
`Z`, `Y`, and the page leaves the order of the factors open (p. 21). `X`, `Y`, `Z` are three
`Finset`s of `W` whose union holds `φ.wires`, with `Z` disjoint from `X` and from `Y` and no
hypothesis that `X` and `Y` are disjoint, and they can hold wires that are not wires of `φ`; the
page has a partition of the wires of `φ`. The d-separation is `DSeparates`, which is defined for
every diagram and every three `Finset`s of wires; the page has Def. 24 (p. 25), for three disjoint
sets of outputs of a generalized causal model. The category is any copy-discard category with
`HasConditionals`; the page has a strict Markov category with conditionals, and Def. 15 (p. 22)
defines conditionals for a Markov category. The statement is on `φ.interp ob mor`, at any object
for each wire and any morphism for each box; the page has a morphism `f` that is compatible with
`φ`, where two boxes of one type have one morphism. -/
theorem IsPureBloom.displaysCondIndepAsym_interp [HasConditionals C] (hφ : φ.IsPureBloom)
    {X Z Y : Finset W} (hc : φ.wires ⊆ X ∪ Y ∪ Z) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hi : ∀ w ∈ φ.ins, w ∈ Y ∪ Z) (hd : φ.DSeparates X Y Z) :
    DisplaysCondIndepAsym (φ.interp ob mor hφ.1.1 ≫ sel3W ob φ.outs X Z Y) := by
  obtain ⟨bs, h⟩ := hφ.1.1.exists_isBoxOrder
  have hp := h.perm_stateAfter_outs hφ
  have hn := h.nodup_stateAfter hφ.1.1
  rw [φ.interp_eq_interpOrder ob mor hφ.1.1 bs h, interpOrder,
    ← φ.interpFrom_comp_posSel ob mor φ.ins bs (φ.stateAfter φ.ins bs) φ.outs hn h.2.2
      (fun _ h => h) (fun v hv => hp.mem_iff.2 hv)]
  exact (φ.displaysCondIndepAsym_interpFrom_sel3W ob mor φ.ins bs h.2.2 hn hd.disjoint hXZ hYZ hi
    fun b hb => hφ.ports_subset_of_dSeparates hc hd ((h.2.1 b).1 hb)).comp_posSel ob hn hφ.1.2.2 _
      fun v hv => hp.mem_iff.1 hv

end Interp

section Compatible

variable {W B : Type*} [DecidableEq W] {φ : GsDiagram W B} {S T : Type*} {Sg : Signature S T}

-- WITNESS: none (step of Compatible.displaysCondIndepAt_of_dSeparates; an equality of lengths)
/-- For a morphism `f : tensorList Ws ⟶ tensorList Vs` that is compatible with a labeled
gs-monoidal string diagram `φ`, `Vs` has as many entries as `φ` has global outputs. -/
theorem Compatible.length_eq {L : φ.Labeling Sg} {hφ : φ.IsGsDiagram} {Ws Vs : List C}
    {f : tensorList Ws ⟶ tensorList Vs} (hc : Compatible L hφ f) :
    Vs.length = φ.outs.length := by
  obtain ⟨F, -, hV, -⟩ := hc
  rw [hV, List.length_map]

/-- Fritz–Klingler, arXiv:2207.05740 v3, Lemma 30 (p. 31), for a pure bloom `φ` with a labeling
`L` in a signature, a morphism `f : tensorList Ws ⟶ tensorList Vs` of a copy-discard category with
conditionals that is compatible with `φ`, and `Finset`s `X`, `Z`, `Y` of wires such that
`X ∪ Y ∪ Z` holds every wire of `φ`, `Z` is disjoint from `X` and from `Y`, and the global inputs
of `φ` are in `Y ∪ Z`: if `Z` d-separates `X` and `Y`, then `f` displays `X ⊥ Y | Z` at the
positions in `Vs` of the global outputs of `φ` in `X`, in `Z` and in `Y` (Def. 20 (p. 24)). The
conclusion is `DisplaysCondIndepAt` at the positions `filterPos` of the wires of `X`, of `Z` and
of `Y` in `φ.outs`, each wire at its first occurrence; the page refers to the wires of `φ` for the
factors of `f`. The statement fixes one order of the tensor factors: the wires in `X`, then those
in `Z`, then those in `Y`, each in the order of `φ.outs`, as `X ⊗ (Z ⊗ Y)`; the text of Def. 20
prints `X ⊗ Y ⊗ Z`, its diagram draws `X`, `Z`, `Y`, and the page leaves the order of the factors
open (p. 21). `X`, `Y`, `Z` are three `Finset`s of `W` whose union holds `φ.wires`, with `Z`
disjoint from `X` and from `Y` and no hypothesis that `X` and `Y` are disjoint, and they can hold
wires that are not wires of `φ`; the page has a partition of the wires of `φ`. The d-separation is
`DSeparates`, which is defined for every diagram and every three `Finset`s of wires; the page has
Def. 24 (p. 25), for three disjoint sets of outputs of a generalized causal model. The category is
any copy-discard category with `HasConditionals`; the page has a strict Markov category with
conditionals, and Def. 15 (p. 22) defines conditionals for a Markov category. Compatibility is
`Compatible`, with the differences from Def. 14 (p. 21) that its docstring lists. -/
theorem Compatible.displaysCondIndepAt_of_dSeparates [HasConditionals C] {L : φ.Labeling Sg}
    (hφ : φ.IsPureBloom) {Ws Vs : List C} {f : tensorList Ws ⟶ tensorList Vs}
    (hf : Compatible L hφ.1.1 f) {X Z Y : Finset W} (hc : φ.wires ⊆ X ∪ Y ∪ Z)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hi : ∀ w ∈ φ.ins, w ∈ Y ∪ Z)
    (hd : φ.DSeparates X Y Z) :
    DisplaysCondIndepAt f (filterPos φ.outs X hf.length_eq) (filterPos φ.outs Z hf.length_eq)
      (filterPos φ.outs Y hf.length_eq) := by
  suffices h : ∀ hl : Vs.length = φ.outs.length, DisplaysCondIndepAt f (filterPos φ.outs X hl)
      (filterPos φ.outs Z hl) (filterPos φ.outs Y hl) from h _
  intro hl
  obtain ⟨F, rfl, rfl, rfl⟩ := hf
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (hφ.displaysCondIndepAsym_interp _ _ hc hXZ hYZ hi hd).displaysCondIndepAt _

end Compatible

end GsDiagram

end CategoryTheory
