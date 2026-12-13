/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Fin.VecNotation
public import Peluang.Diagram.Basic

/-!
# d-separation in gs-monoidal string diagrams

For a diagram `φ` and `Finset`s `X`, `Y`, `Z` of wires, `φ.DSeparates X Y Z` says that `Z`
d-separates `X` and `Y` (Fritz–Klingler, arXiv:2207.05740 v3, Def. 24 (p. 25)): in the cut at `Z`
of the marginal of `φ` at `X ∪ Y ∪ Z`, no wire of `X` has an undirected path to a wire of `Y`.
The four diagrams of Example 25 (pp. 26 to 28) decide it.

## Main definitions

* `CategoryTheory.GsDiagram.cut` - `Cut_Z` of p. 25.
* `CategoryTheory.GsDiagram.UPath` - an undirected path, Def. 23 (i).
* `CategoryTheory.GsDiagram.Ancestor` - `A ↠ C`, Def. 23 (iii).
* `CategoryTheory.GsDiagram.DSeparates` - Def. 24.
* `CategoryTheory.GsDiagram.fork`, `CategoryTheory.GsDiagram.chain`,
  `CategoryTheory.GsDiagram.collider`, `CategoryTheory.GsDiagram.forkInput` - the models of
  Example 25.

## Main results

* `CategoryTheory.GsDiagram.DSeparates.symm` - d-separation is symmetric in `X` and `Y`.
* The seven d-separation results of Example 25, `fork_dSeparates` to `forkInput_dSeparates`.
-/

@[expose] public section

namespace CategoryTheory

namespace GsDiagram

open Relation

variable {W B : Type*} [DecidableEq W] (φ : GsDiagram W B)

/-- `Cut_Z` of Fritz–Klingler, arXiv:2207.05740 v3, p. 25, for a diagram `φ` and a `Finset` `Z`
of wires: the wires of `Z` removed from `φ.wires`, from the port list of every box, and from the
global inputs and outputs; the boxes unchanged. It is defined for every `Finset` `Z` of `W`, and
it carries no labeling `σ`. -/
def cut (Z : Finset W) : GsDiagram W B where
  wires := φ.wires \ Z
  boxes := φ.boxes
  inp b := (φ.inp b).filter (· ∉ Z)
  out b := (φ.out b).filter (· ∉ Z)
  ins := φ.ins.filter (· ∉ Z)
  outs := φ.outs.filter (· ∉ Z)

omit [DecidableEq W] in
/-- For a diagram `φ` and wires `A`, `C`: some box of `φ.boxes` has both `A` and `C` among its
input and output ports. -/
def Adj (A C : W) : Prop := ∃ b ∈ φ.boxes, A ∈ φ.inp b ++ φ.out b ∧ C ∈ φ.inp b ++ φ.out b

instance instDecidableRelAdj : DecidableRel φ.Adj :=
  fun _ _ => by unfold Adj; infer_instance

omit [DecidableEq W] in
/-- For a diagram `φ`, the simple graph on `W` whose edges join two distinct wires that are
ports of one box of `φ.boxes`. -/
def wireGraph : SimpleGraph W := SimpleGraph.fromRel φ.Adj

omit [DecidableEq W] in
/-- An undirected path `A − C` of Fritz–Klingler, arXiv:2207.05740 v3, Def. 23 (i) (p. 25), for a
diagram `φ` and wires `A`, `C`: `C` is reachable from `A` in `φ.wireGraph`; every wire reaches
itself. -/
def UPath (A C : W) : Prop := φ.wireGraph.Reachable A C

instance instDecidableRelWireGraphAdj : DecidableRel φ.wireGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel φ.Adj).Adj)

instance instDecidableRelUPath [Fintype W] : DecidableRel φ.UPath :=
  fun _ _ => by unfold UPath; infer_instance

omit [DecidableEq W] in
-- WITNESS: none (a restatement of `UPath` as a closure of `Adj`)
/-- For a diagram `φ` and wires `A`, `C`, `φ.UPath A C` if and only if `ReflTransGen φ.Adj A C`.
-/
theorem uPath_iff_reflTransGen (A C : W) : φ.UPath A C ↔ ReflTransGen φ.Adj A C := by
  rw [UPath, SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · refine ReflTransGen.mono (fun a c h => ?_) A C
    obtain ⟨-, h | ⟨b, hb, h1, h2⟩⟩ := h
    · exact h
    · exact ⟨b, hb, h2, h1⟩
  · intro h
    induction h with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      by_cases he : c = d
      · exact he ▸ ih
      · exact ih.tail ⟨he, Or.inl hcd⟩

/-- `A ↠ C` of Fritz–Klingler, arXiv:2207.05740 v3, Def. 23 (iii) (p. 25), for a diagram `φ` and
wires `A`, `C`: the reflexive transitive closure of `Arrow`, so every wire is its own ancestor
(the page asks for at least one `Arrow` step). -/
def Ancestor (A C : W) : Prop := ReflTransGen φ.Arrow A C

/-- `Z` d-separates `X` and `Y` (Fritz–Klingler, arXiv:2207.05740 v3, Def. 24 (p. 25)), for a
diagram `φ` and `Finset`s `X`, `Y`, `Z` of wires: in `(φ.marginal (X ∪ Y ∪ Z)).cut Z` no wire of
`X` has an undirected path to a wire of `Y`. It is defined for every diagram and every three
`Finset`s of wires; the page has a generalized causal model and three disjoint sets of its
outputs. -/
def DSeparates (X Y Z : Finset W) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ¬ ((φ.marginal (X ∪ Y ∪ Z)).cut Z).UPath x y

instance instDecidableDSeparates [Fintype W] (X Y Z : Finset W) :
    Decidable (φ.DSeparates X Y Z) := by
  unfold DSeparates; infer_instance

/-- For a diagram `φ` and `Finset`s `X`, `Y`, `Z` of wires, if `Z` d-separates `X` and `Y`, then
`Z` d-separates `Y` and `X`. -/
theorem DSeparates.symm {φ : GsDiagram W B} {X Y Z : Finset W} (h : φ.DSeparates X Y Z) :
    φ.DSeparates Y X Z := by
  intro y hy x hx hp
  rw [Finset.union_comm Y X] at hp
  exact h x hx y hy (SimpleGraph.Reachable.symm hp)

/-! ### The models of Example 25 -/

/-- The fork of Fritz–Klingler, arXiv:2207.05740 v3, Example 25 (i) (p. 26): wires `X = 0`,
`Z = 1`, `Y = 2`; box `0` outputs `Z`, boxes `1` and `2` take `Z` to `X` and to `Y`; global
outputs `[X, Z, Y]`. -/
def fork : GsDiagram (Fin 3) (Fin 3) where
  wires := Finset.univ
  boxes := Finset.univ
  inp := ![[], [1], [1]]
  out := ![[1], [0], [2]]
  ins := []
  outs := [0, 1, 2]

/-- The chain of Fritz–Klingler, arXiv:2207.05740 v3, Example 25 (ii) (p. 26): wires `X = 0`,
`Z = 1`, `Y = 2`; box `0` outputs `X`, box `1` takes `X` to `Z`, box `2` takes `Z` to `Y`; global
outputs `[X, Z, Y]`. -/
def chain : GsDiagram (Fin 3) (Fin 3) where
  wires := Finset.univ
  boxes := Finset.univ
  inp := ![[], [0], [1]]
  out := ![[0], [1], [2]]
  ins := []
  outs := [0, 1, 2]

/-- The collider of Fritz–Klingler, arXiv:2207.05740 v3, Example 25 (iii) (p. 27): wires `X = 0`,
`Y = 1`, `W = 2`, `Z = 3`; boxes `0` and `1` output `X` and `Y`, box `2` takes `[X, Y]` to `W`,
box `3` takes `W` to `Z`; global outputs `[X, W, Z, Y]`. -/
def collider : GsDiagram (Fin 4) (Fin 4) where
  wires := Finset.univ
  boxes := Finset.univ
  inp := ![[], [], [0, 1], [2]]
  out := ![[0], [1], [2], [3]]
  ins := []
  outs := [0, 2, 3, 1]

/-- The fork with an independent process `A → W` of Fritz–Klingler, arXiv:2207.05740 v3,
Example 25 (iv) (pp. 27, 28): wires `X = 0`, `Z = 1`, `Y = 2`, `A = 3`, `W = 4`; the boxes `0` to
`2` of `fork`, box `3` takes `A` to `W`; global input `[A]`, global outputs `[X, Z, Y, W]`. -/
def forkInput : GsDiagram (Fin 5) (Fin 4) where
  wires := Finset.univ
  boxes := Finset.univ
  inp := ![[], [1], [1], [3]]
  out := ![[1], [0], [2], [4]]
  ins := [3]
  outs := [0, 1, 2, 4]

-- WITNESS: none (step of fork_dSeparates; witnessed through it)
/-- `fork` is a generalized causal model. -/
theorem fork_isCausalModel : fork.IsCausalModel := by
  decide

/-- In `fork`, `Z` d-separates `X` and `Y`. -/
theorem fork_dSeparates : fork.DSeparates {0} {2} {1} := by
  decide

-- WITNESS: none (step of chain_dSeparates; witnessed through it)
/-- `chain` is a generalized causal model. -/
theorem chain_isCausalModel : chain.IsCausalModel := by
  decide

/-- In `chain`, `Z` d-separates `X` and `Y`. -/
theorem chain_dSeparates : chain.DSeparates {0} {2} {1} := by
  decide

-- WITNESS: none (step of the collider rows; witnessed through them)
/-- `collider` is a generalized causal model. -/
theorem collider_isCausalModel : collider.IsCausalModel := by
  decide

/-- In `collider`, `{Z}` does not d-separate `X` and `Y`. -/
theorem collider_not_dSeparates_Z : ¬ collider.DSeparates {0} {1} {3} := by
  decide

/-- In `collider`, `{W}` does not d-separate `X` and `Y`. -/
theorem collider_not_dSeparates_W : ¬ collider.DSeparates {0} {1} {2} := by
  decide

/-- In `collider`, `{W, Z}` does not d-separate `X` and `Y`. -/
theorem collider_not_dSeparates_WZ : ¬ collider.DSeparates {0} {1} {2, 3} := by
  decide

/-- In `collider`, `∅` d-separates `X` and `Y`. -/
theorem collider_dSeparates_empty : collider.DSeparates {0} {1} ∅ := by
  decide

-- WITNESS: none (step of forkInput_dSeparates; witnessed through it)
/-- `forkInput` is a generalized causal model. -/
theorem forkInput_isCausalModel : forkInput.IsCausalModel := by
  decide

/-- In `forkInput`, `Z` d-separates `X` and `Y`. -/
theorem forkInput_dSeparates : forkInput.DSeparates {0} {2} {1} := by
  decide

end GsDiagram

end CategoryTheory
