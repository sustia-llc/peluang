/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.BoxSides
import PeluangLint

/-!
# Tests for `Peluang.Diagram.BoxSides`

Each theorem of the file applied at variables. `decide` on the sides of the boxes of `chain` and
of `fork`: a box of `chain` on neither side at sets that are not d-separated, and a box of `fork`
on both sides. `IsPureBloom.ports_subset_of_dSeparates` and `dSeparates_of_ports_subset` at
`fork`.
-/

public section

namespace CategoryTheory.GsDiagram

variable {W B : Type*} [DecidableEq W] {φ : GsDiagram W B} {X Y Z : Finset W}

example {b : B} {w : W} :
    w ∈ (φ.cut Z).inp b ++ (φ.cut Z).out b ↔ w ∈ φ.inp b ++ φ.out b ∧ w ∉ Z :=
  mem_ports_cut

example (hn : φ.IsNormalized) {S : Finset W} (ho : ∀ w ∈ φ.outs, w ∈ S) : φ.marginal S = φ :=
  marginal_eq_self hn ho

example (h : φ.DSeparates X Y Z) (hn : φ.IsNormalized) (ho : ∀ w ∈ φ.outs, w ∈ X ∪ Y ∪ Z) {b : B}
    (hb : b ∈ φ.boxes) (hp : ∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Y ∪ Z) :
    (∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Z) ∨ (∀ w ∈ φ.inp b ++ φ.out b, w ∈ Y ∪ Z) :=
  h.ports_subset_of_isNormalized hn ho hb hp

example (hφ : φ.IsPureBloom) (hc : φ.wires ⊆ X ∪ Y ∪ Z) (h : φ.DSeparates X Y Z) {b : B}
    (hb : b ∈ φ.boxes) :
    (∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Z) ∨ (∀ w ∈ φ.inp b ++ φ.out b, w ∈ Y ∪ Z) :=
  hφ.ports_subset_of_dSeparates hc h hb

example (h : φ.DSeparates X Y Z) : Disjoint X Y := h.disjoint

example (hXY : Disjoint X Y)
    (h : ∀ b ∈ φ.boxes, (∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Z) ∨
      ∀ w ∈ φ.inp b ++ φ.out b, w ∈ Y ∪ Z) : φ.DSeparates X Y Z :=
  dSeparates_of_ports_subset hXY h

example (hφ : φ.IsPureBloom) (hc : φ.wires ⊆ X ∪ Y ∪ Z) (hXY : Disjoint X Y) :
    φ.DSeparates X Y Z ↔ ∀ b ∈ φ.boxes, (∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Z) ∨
      ∀ w ∈ φ.inp b ++ φ.out b, w ∈ Y ∪ Z :=
  hφ.dSeparates_iff_ports_subset hc hXY

example (hφ : φ.IsPureBloom) (hc : φ.wires ⊆ X ∪ Y ∪ Z) :
    φ.DSeparates X Y Z ↔ Disjoint X Y ∧ ∀ b ∈ φ.boxes,
      (∀ w ∈ φ.inp b ++ φ.out b, w ∈ X ∪ Z) ∨ ∀ w ∈ φ.inp b ++ φ.out b, w ∈ Y ∪ Z :=
  hφ.dSeparates_iff_disjoint_and_ports_subset hc

/-! ### `chain` and `fork` -/

example : ¬ ((∀ w ∈ chain.inp 1 ++ chain.out 1, w ∈ ({0} ∪ ∅ : Finset (Fin 3))) ∨
    ∀ w ∈ chain.inp 1 ++ chain.out 1, w ∈ ({1, 2} ∪ ∅ : Finset (Fin 3))) := by
  decide

example : ¬ chain.DSeparates {0} {1, 2} ∅ := by
  decide

example : (∀ w ∈ fork.inp 0 ++ fork.out 0, w ∈ ({0} ∪ {1} : Finset (Fin 3))) ∧
    ∀ w ∈ fork.inp 0 ++ fork.out 0, w ∈ ({2} ∪ {1} : Finset (Fin 3)) := by
  decide

example (b : Fin 3) :
    (∀ w ∈ fork.inp b ++ fork.out b, w ∈ ({0} ∪ {1} : Finset (Fin 3))) ∨
      ∀ w ∈ fork.inp b ++ fork.out b, w ∈ ({2} ∪ {1} : Finset (Fin 3)) :=
  IsPureBloom.ports_subset_of_dSeparates (φ := fork) (by decide) (by decide) fork_dSeparates
    (Finset.mem_univ b)

example : fork.DSeparates {0} {2} {1} :=
  dSeparates_of_ports_subset (by decide) (by decide)

end CategoryTheory.GsDiagram
