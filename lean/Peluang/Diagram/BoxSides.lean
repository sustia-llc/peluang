/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.Tauto
public import Peluang.Diagram.Classical

/-!
# The sides of the boxes of a d-separated cover

For a diagram `φ` and `Finset`s `X`, `Y`, `Z` of wires, a box is on the side of `X` when each of
its input and output wires is in `X ∪ Z`, and on the side of `Y` when each is in `Y ∪ Z`. In a
pure bloom whose wires are in `X ∪ Y ∪ Z`, with `Z` d-separating `X` and `Y`, each box is on one
side (Fritz–Klingler, arXiv:2207.05740 v3, Lemma 29 (p. 30)). In any diagram with `X` and `Y`
disjoint, if each box is on one side, then `Z` d-separates `X` and `Y`.

## Main results

* `CategoryTheory.GsDiagram.IsPureBloom.ports_subset_of_dSeparates` - Lemma 29.
* `CategoryTheory.GsDiagram.DSeparates.ports_subset_of_isNormalized` - the form of Lemma 29 for a
  normalized diagram and one box.
* `CategoryTheory.GsDiagram.dSeparates_of_ports_subset` - the converse, for every diagram.
* `CategoryTheory.GsDiagram.DSeparates.disjoint` - d-separated `Finset`s are disjoint.
-/

public section

namespace CategoryTheory

namespace GsDiagram

variable {W B : Type*} [DecidableEq W] {φ : GsDiagram W B} {X Y Z : Finset W}

-- WITNESS: none (step of IsPureBloom.ports_subset_of_dSeparates; witnessed through it)
/-- For a diagram `φ`, a `Finset` `Z` of wires, a box `b` and a wire `w`, `w` is an input or
output wire of `b` in `φ.cut Z` if and only if it is one in `φ` and is not in `Z`. -/
theorem mem_ports_cut {b : B} {w : W} :
    w ∈ (φ.cut Z).inp b ++ (φ.cut Z).out b ↔ w ∈ φ.inp b ++ φ.out b ∧ w ∉ Z := by
  simp only [cut, List.mem_append, List.mem_filter, decide_eq_true_eq]
  tauto

-- WITNESS: none (step of IsPureBloom.ports_subset_of_dSeparates; witnessed through it)
/-- For a normalized diagram `φ` and a `Finset` `S` of wires that holds every global output of
`φ`, `φ.marginal S = φ`. -/
theorem marginal_eq_self (hn : φ.IsNormalized) {S : Finset W} (ho : ∀ w ∈ φ.outs, w ∈ S) :
    φ.marginal S = φ := by
  have e : φ.outs.filter (· ∈ S) = φ.outs :=
    List.filter_eq_self.2 fun w hw => by simpa using ho w hw
  rw [marginal, e]
  exact φ.normalize_of_isNormalized hn

-- WITNESS: none (the form of IsPureBloom.ports_subset_of_dSeparates for a normalized diagram)
/-- For a normalized diagram `φ`, `Finset`s `X`, `Y`, `Z` of wires such that `X ∪ Y ∪ Z` holds
every global output of `φ`, and a box `b` of `φ` whose input and output wires are in
`X ∪ Y ∪ Z`: if `Z` d-separates `X` and `Y`, then every input and output wire of `b` is in
`X ∪ Z`, or every one is in `Y ∪ Z`. -/
theorem DSeparates.ports_subset_of_isNormalized (h : φ.DSeparates X Y Z) (hn : φ.IsNormalized)
    (ho : ∀ w ∈ φ.outs, w ∈ X ∪ Y ∪ Z) {b : B} (hb : b ∈ φ.boxes)
    (hp : ∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Y ∪ Z) :
    (∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Z) ∨ (∀ w ∈ φ.inp b ++ φ.out b, w ∈ Y ∪ Z) := by
  by_contra hcon
  obtain ⟨⟨w₁, hw₁, h₁⟩, ⟨w₂, hw₂, h₂⟩⟩ :
      (∃ w ∈ φ.inp b ++ φ.out b, w ∉ X ∪ Z) ∧ ∃ w ∈ φ.inp b ++ φ.out b, w ∉ Y ∪ Z := by
    simpa only [not_or, not_forall, exists_prop] using hcon
  have m₁ := hp w₁ hw₁
  have m₂ := hp w₂ hw₂
  simp only [Finset.mem_union, not_or] at h₁ h₂ m₁ m₂
  refine h w₂ (by tauto) w₁ (by tauto) ?_
  rw [marginal_eq_self hn ho, uPath_iff_reflTransGen]
  exact .single ⟨b, hb, mem_ports_cut.2 ⟨hw₂, h₂.2⟩, mem_ports_cut.2 ⟨hw₁, h₁.2⟩⟩

/-- Fritz–Klingler, arXiv:2207.05740 v3, Lemma 29 (p. 30), for a pure bloom `φ`, `Finset`s `X`,
`Y`, `Z` of wires such that `X ∪ Y ∪ Z` holds every wire of `φ`, and a box `b` of `φ`: if `Z`
d-separates `X` and `Y`, then every input and output wire of `b` is in `X ∪ Z`, or every one is in
`Y ∪ Z`. `X`, `Y`, `Z` are three `Finset`s of `W` whose union holds `φ.wires`, with no
disjointness hypothesis, and they can hold wires that are not wires of `φ`; the page has a
partition of the output wires of `φ`. The d-separation is `DSeparates`, which is defined for every
diagram and every three `Finset`s of wires; the page has Def. 24 (p. 25), for three disjoint sets
of outputs of a generalized causal model. Each case is one statement on the members of
`φ.inp b ++ φ.out b`; the page has the two inclusions `in(b), out(b) ⊆ X ∪ Z`. -/
theorem IsPureBloom.ports_subset_of_dSeparates (hφ : φ.IsPureBloom)
    (hc : φ.wires ⊆ X ∪ Y ∪ Z) (h : φ.DSeparates X Y Z) {b : B} (hb : b ∈ φ.boxes) :
    (∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Z) ∨ (∀ w ∈ φ.inp b ++ φ.out b, w ∈ Y ∪ Z) :=
  h.ports_subset_of_isNormalized hφ.1.2.1 (fun w hw => hc (hφ.1.1.1.2.2.2 w hw)) hb fun w hw =>
    hc ((List.mem_append.1 hw).elim (hφ.1.1.1.1 b hb w) (hφ.1.1.1.2.1 b hb w))

-- WITNESS: none (step of IsPureBloom.displaysCondIndepAsym_interp; witnessed through it)
/-- For a diagram `φ` and `Finset`s `X`, `Y`, `Z` of wires, if `Z` d-separates `X` and `Y`, then
`X` and `Y` are disjoint. -/
theorem DSeparates.disjoint (h : φ.DSeparates X Y Z) : Disjoint X Y :=
  Finset.disjoint_left.2 fun w hx hy => h w hx w hy (SimpleGraph.Reachable.refl w)

/-- For a diagram `φ`, disjoint `Finset`s `X`, `Y` of wires and a `Finset` `Z` of wires: if every
box of `φ` has all its input and output wires in `X ∪ Z` or all of them in `Y ∪ Z`, then `Z`
d-separates `X` and `Y`. The statement is the converse of Fritz–Klingler, arXiv:2207.05740 v3,
Lemma 29 (p. 30), for every diagram; it is not on the page. -/
theorem dSeparates_of_ports_subset (hXY : Disjoint X Y)
    (h : ∀ b ∈ φ.boxes, (∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Z) ∨
      ∀ w ∈ φ.inp b ++ φ.out b, w ∈ Y ∪ Z) : φ.DSeparates X Y Z := by
  intro x hx y hy hp
  obtain ⟨hi, ho, -, hbs⟩ := φ.marginal_data (X ∪ Y ∪ Z)
  rw [uPath_iff_reflTransGen] at hp
  have hyX : y ∈ X := by
    clear hy
    induction hp with
    | refl => exact hx
    | @tail c d _ hcd ih =>
      obtain ⟨b, hb, hc, hd⟩ := hcd
      rw [mem_ports_cut, hi, ho] at hc hd
      rcases h b (hbs hb) with hs | hs
      · exact (Finset.mem_union.1 (hs d hd.1)).resolve_right hd.2
      · exact absurd ((Finset.mem_union.1 (hs c hc.1)).resolve_right hc.2)
          (Finset.disjoint_left.1 hXY ih)
  exact Finset.disjoint_left.1 hXY hyX hy

-- WITNESS: none (IsPureBloom.ports_subset_of_dSeparates with its converse; witnessed through them)
/-- For a pure bloom `φ` and `Finset`s `X`, `Y`, `Z` of wires such that `X ∪ Y ∪ Z` holds every
wire of `φ` and `X`, `Y` are disjoint, `Z` d-separates `X` and `Y` if and only if every box of `φ`
has all its input and output wires in `X ∪ Z` or all of them in `Y ∪ Z`. -/
theorem IsPureBloom.dSeparates_iff_ports_subset (hφ : φ.IsPureBloom) (hc : φ.wires ⊆ X ∪ Y ∪ Z)
    (hXY : Disjoint X Y) :
    φ.DSeparates X Y Z ↔ ∀ b ∈ φ.boxes, (∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Z) ∨
      ∀ w ∈ φ.inp b ++ φ.out b, w ∈ Y ∪ Z :=
  ⟨fun h _ hb => hφ.ports_subset_of_dSeparates hc h hb, dSeparates_of_ports_subset hXY⟩

-- WITNESS: none (IsPureBloom.ports_subset_of_dSeparates with its converse; witnessed through them)
/-- For a pure bloom `φ` and `Finset`s `X`, `Y`, `Z` of wires such that `X ∪ Y ∪ Z` holds every
wire of `φ`, `Z` d-separates `X` and `Y` if and only if `X`, `Y` are disjoint and every box of `φ`
has all its input and output wires in `X ∪ Z` or all of them in `Y ∪ Z`. -/
theorem IsPureBloom.dSeparates_iff_disjoint_and_ports_subset (hφ : φ.IsPureBloom)
    (hc : φ.wires ⊆ X ∪ Y ∪ Z) :
    φ.DSeparates X Y Z ↔ Disjoint X Y ∧ ∀ b ∈ φ.boxes,
      (∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Z) ∨ ∀ w ∈ φ.inp b ++ φ.out b, w ∈ Y ∪ Z :=
  ⟨fun h => ⟨h.disjoint, fun _ hb => hφ.ports_subset_of_dSeparates hc h hb⟩,
    fun h => dSeparates_of_ports_subset h.1 h.2⟩

end GsDiagram

end CategoryTheory
