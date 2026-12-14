/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Multiset.Bind
public import Peluang.Diagram.DSeparation

/-!
# Classical d-separation in gs-monoidal string diagrams

DAG models (Fritz–Klingler, arXiv:2207.05740 v3, Remark 11 (pp. 19, 20)), the sets `An` and `Dec`
and classical d-separation over DAG paths (Def. 26 (p. 28)), Lemma 27 and Prop. 28 (p. 29) on
`CategoryTheory.GsDiagram`, and the classical d-separation results on the models `fork`, `chain`
and `collider` of Example 25 (pp. 26, 27).

## Main definitions

* `CategoryTheory.GsDiagram.IsDagModel` - a model of Remark 11.
* `CategoryTheory.GsDiagram.ancestors`, `CategoryTheory.GsDiagram.descendants` - `An` and `Dec` of
  p. 28.
* `CategoryTheory.GsDiagram.DagAdj` - the edge of a DAG path.
* `CategoryTheory.GsDiagram.Blocked` - a list of wires blocked by `Z`, Def. 26 (a).
* `CategoryTheory.GsDiagram.ClassicalDSeparates` - Def. 26 (b) over paths.
* `CategoryTheory.GsDiagram.ClassicalDSeparatesWalk` - Def. 26 (b) over walks.

## Main results

* `CategoryTheory.GsDiagram.mem_marginal_boxes_iff` - Lemma 27, general form.
* `CategoryTheory.GsDiagram.not_mem_marginal_boxes_iff` - Lemma 27, printed form.
* `CategoryTheory.GsDiagram.classicalDSeparatesWalk_iff_classicalDSeparates` - walks and paths
  agree.
* `CategoryTheory.GsDiagram.dSeparates_iff_classicalDSeparates` - Prop. 28.
* The six classical d-separation results of Example 25, `fork_classicalDSeparates` to
  `collider_classicalDSeparates_empty`.
-/

@[expose] public section

namespace CategoryTheory

namespace GsDiagram

open Relation

variable {W B : Type*} [DecidableEq W] (φ : GsDiagram W B)

/-! ### DAG models -/

/-- A DAG model of Fritz–Klingler, arXiv:2207.05740 v3, Remark 11 (pp. 19, 20), for a diagram `φ`:
a pure bloom with no global input whose every box has exactly one output. -/
def IsDagModel : Prop :=
  φ.IsPureBloom ∧ φ.ins = [] ∧ ∀ b ∈ φ.boxes, (φ.out b).length = 1

instance instDecidableIsDagModel [Fintype W] : Decidable φ.IsDagModel := by
  unfold IsDagModel; infer_instance

/-! ### `An` and `Dec` -/

instance instDecidableRelAncestor [Fintype W] : DecidableRel φ.Ancestor :=
  fun A C => decidable_of_iff (C ∈ reachSet φ.Arrow A) mem_reachSet_iff

/-- `An(S)` of Fritz–Klingler, arXiv:2207.05740 v3, p. 28, for a diagram `φ` and a `Finset` `S` of
wires: the wires of `φ` that are an `Ancestor` of a wire of `S`. `Ancestor` is reflexive, so every
wire of `S` in `φ.wires` is in `An(S)`. -/
def ancestors [Fintype W] (S : Finset W) : Finset W :=
  φ.wires.filter fun U => ∃ x ∈ S, φ.Ancestor U x

/-- `Dec(S)` of Fritz–Klingler, arXiv:2207.05740 v3, p. 28, for a diagram `φ` and a `Finset` `S`
of wires: the wires of `φ` that have an `Ancestor` in `S`. `Ancestor` is reflexive, so every wire
of `S` in `φ.wires` is in `Dec(S)`. -/
def descendants [Fintype W] (S : Finset W) : Finset W :=
  φ.wires.filter fun U => ∃ x ∈ S, φ.Ancestor x U

-- WITNESS: none (a restatement of `ancestors` as a filter)
/-- For a diagram `φ`, a `Finset` `S` of wires and a wire `U`, `U ∈ An(S)` if and only if `U` is a
wire of `φ` and an `Ancestor` of a wire of `S`. -/
theorem mem_ancestors [Fintype W] {S : Finset W} {U : W} :
    U ∈ φ.ancestors S ↔ U ∈ φ.wires ∧ ∃ x ∈ S, φ.Ancestor U x :=
  Finset.mem_filter

-- WITNESS: none (a restatement of `descendants` as a filter)
/-- For a diagram `φ`, a `Finset` `S` of wires and a wire `U`, `U ∈ Dec(S)` if and only if `U` is
a wire of `φ` with an `Ancestor` in `S`. -/
theorem mem_descendants [Fintype W] {S : Finset W} {U : W} :
    U ∈ φ.descendants S ↔ U ∈ φ.wires ∧ ∃ x ∈ S, φ.Ancestor x U :=
  Finset.mem_filter

-- WITNESS: none (the note `X ⊆ An(X)` of p. 28; a property of `ancestors`)
/-- For a diagram `φ` and a `Finset` `S` of wires, every wire of `S` in `φ.wires` is in `An(S)`. -/
theorem inter_wires_subset_ancestors [Fintype W] (S : Finset W) :
    S ∩ φ.wires ⊆ φ.ancestors S := fun U hU => by
  rw [Finset.mem_inter] at hU
  exact (φ.mem_ancestors).2 ⟨hU.2, U, hU.1, .refl⟩

-- WITNESS: none (the dual of `X ⊆ An(X)` of p. 28; a property of `descendants`)
/-- For a diagram `φ` and a `Finset` `S` of wires, every wire of `S` in `φ.wires` is in
`Dec(S)`. -/
theorem inter_wires_subset_descendants [Fintype W] (S : Finset W) :
    S ∩ φ.wires ⊆ φ.descendants S := fun U hU => by
  rw [Finset.mem_inter] at hU
  exact (φ.mem_descendants).2 ⟨hU.2, U, hU.1, .refl⟩

/-! ### DAG paths and classical d-separation -/

omit [DecidableEq W] in
/-- The edge of a DAG path of Fritz–Klingler, arXiv:2207.05740 v3, Def. 26 (p. 28), for a diagram
`φ` and wires `A`, `C`: an `Arrow` from `A` to `C` or from `C` to `A`, with the `Arrow` of at
least one input and one output port. -/
def DagAdj (A C : W) : Prop := φ.Arrow A C ∨ φ.Arrow C A

instance instDecidableRelDagAdj : DecidableRel φ.DagAdj :=
  fun _ _ => by unfold DagAdj; infer_instance

omit [DecidableEq W] in
/-- A collider `a → m ← c` of Fritz–Klingler, arXiv:2207.05740 v3, Def. 26 (p. 28), for a
diagram `φ` and wires `a`, `m`, `c`: an `Arrow` from `a` to `m` and an `Arrow` from `c` to `m`.
A triple `a, m, c` that is no collider is a chain `a → m → c`, a chain `c → m → a` or a fork
`a ← m → c` on a DAG path. -/
def IsCollider (a m c : W) : Prop := φ.Arrow a m ∧ φ.Arrow c m

instance instDecidableIsCollider (a m c : W) : Decidable (φ.IsCollider a m c) := by
  unfold IsCollider; infer_instance

/-- The blocking condition of Fritz–Klingler, arXiv:2207.05740 v3, Def. 26 (a) (p. 28), for a
diagram `φ`, a `Finset` `Z` of wires and wires `a`, `m`, `c`: `m` is not a collider between `a`
and `c` and lies in `Z`, or it is one and lies outside `An(Z)`. A collider in `Z ∩ φ.wires` does
not block. -/
def BlocksAt [Fintype W] (Z : Finset W) (a m c : W) : Prop :=
  (¬ φ.IsCollider a m c ∧ m ∈ Z) ∨ (φ.IsCollider a m c ∧ m ∉ φ.ancestors Z)

instance instDecidableBlocksAt [Fintype W] (Z : Finset W) (a m c : W) :
    Decidable (φ.BlocksAt Z a m c) := by
  unfold BlocksAt; infer_instance

/-- A list `p` of wires is blocked by `Z` (Fritz–Klingler, arXiv:2207.05740 v3, Def. 26 (a)
(p. 28)), for a diagram `φ` and a `Finset` `Z` of wires: some infix `[a, m, c]` of `p` has
`BlocksAt Z a m c`. -/
def Blocked [Fintype W] (Z : Finset W) (p : List W) : Prop :=
  ∃ a m c, [a, m, c] <:+: p ∧ φ.BlocksAt Z a m c

instance instDecidableBlocked [Fintype W] (Z : Finset W) (p : List W) :
    Decidable (φ.Blocked Z p) := by
  unfold Blocked; infer_instance

/-- Classical d-separation of Fritz–Klingler, arXiv:2207.05740 v3, Def. 26 (b) (p. 28), over
paths, for a diagram `φ` and `Finset`s `X`, `Y`, `Z` of wires: every list of wires without repeats
from a wire of `X` to a wire of `Y` whose consecutive entries are `DagAdj` is `Blocked` by `Z`; the
page's DAG path is an undirected path, which may repeat a wire. It is defined for every diagram and
every three `Finset`s of wires; the page has a model of Remark 11 and `Z ⊆ out(φ)`. -/
def ClassicalDSeparates [Fintype W] (X Y Z : Finset W) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ p : List W, p.Nodup → p.head? = some x →
    p.getLast? = some y → p.IsChain φ.DagAdj → φ.Blocked Z p

/-- Classical d-separation of Fritz–Klingler, arXiv:2207.05740 v3, Def. 26 (b) (p. 28), over
walks, for a diagram `φ` and `Finset`s `X`, `Y`, `Z` of wires: every list of wires, repeats
allowed, from a wire of `X` to a wire of `Y` whose consecutive entries are `DagAdj` is `Blocked`
by `Z`. It is defined for every diagram and every three `Finset`s of wires. -/
def ClassicalDSeparatesWalk [Fintype W] (X Y Z : Finset W) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ p : List W, p.head? = some x →
    p.getLast? = some y → p.IsChain φ.DagAdj → φ.Blocked Z p

omit [DecidableEq W] in
/-- For a `Multiset` `s` and `n : ℕ`, the lists of length at most `n` with entries in `s`. -/
def listsUpTo (s : Multiset W) : ℕ → Multiset (List W)
  | 0 => {[]}
  | n + 1 => [] ::ₘ s.bind fun a => (listsUpTo s n).map (a :: ·)

omit [DecidableEq W] in
-- WITNESS: none (a property of the enumeration of the decision procedure of ClassicalDSeparates)
/-- A list is in `listsUpTo s n` if and only if it has length at most `n` and entries in `s`. -/
theorem mem_listsUpTo {s : Multiset W} {n : ℕ} {l : List W} :
    l ∈ listsUpTo s n ↔ l.length ≤ n ∧ ∀ a ∈ l, a ∈ s := by
  induction n generalizing l with
  | zero => cases l <;> simp [listsUpTo]
  | succ n ih =>
    cases l with
    | nil => simp [listsUpTo]
    | cons a l => simp [listsUpTo, Multiset.mem_bind, ih, and_comm, and_left_comm]

instance instDecidableClassicalDSeparates [Fintype W] (X Y Z : Finset W) :
    Decidable (φ.ClassicalDSeparates X Y Z) :=
  decidable_of_iff (∀ x ∈ X, ∀ y ∈ Y, ∀ p ∈ listsUpTo (Finset.univ : Finset W).val
      (Fintype.card W), p.head? = some x → p.getLast? = some y → p.Nodup →
        p.IsChain φ.DagAdj → φ.Blocked Z p) <| by
    refine forall₂_congr fun x _ => forall₂_congr fun y _ => ⟨fun h p hn hx hy hc => ?_,
      fun h p _ hx hy hn hc => h p hn hx hy hc⟩
    exact h p (mem_listsUpTo.2 ⟨hn.length_le_card, fun a _ => Finset.mem_univ a⟩) hx hy hn hc

/-! ### Lemma 27 -/

-- WITNESS: none (step of mem_marginal_boxes_iff; witnessed through it)
/-- For `n : ℕ` and a diagram `ψ`, `normalizeAux n ψ` has the ports and global outputs of `ψ`
and a subset of its boxes. -/
theorem normalizeAux_data (n : ℕ) (ψ : GsDiagram W B) :
    (normalizeAux n ψ).inp = ψ.inp ∧ (normalizeAux n ψ).out = ψ.out ∧
      (normalizeAux n ψ).outs = ψ.outs ∧ (normalizeAux n ψ).boxes ⊆ ψ.boxes := by
  induction n generalizing ψ with
  | zero => exact ⟨rfl, rfl, rfl, subset_rfl⟩
  | succ n ih =>
    by_cases hψ : ψ.IsNormalized
    · simp [normalizeAux, hψ]
    · simp only [normalizeAux, hψ, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ih ψ.step
      exact ⟨h1, h2, h3, h4.trans (Finset.filter_subset _ _)⟩

-- WITNESS: none (step of mem_marginal_boxes_iff; witnessed through it)
/-- For a diagram `φ` and a `Finset` `Wk` of wires, `φ.marginal Wk` has the ports of `φ`, the
global outputs of `φ` in `Wk`, and a subset of the boxes of `φ`. -/
theorem marginal_data (Wk : Finset W) :
    (φ.marginal Wk).inp = φ.inp ∧ (φ.marginal Wk).out = φ.out ∧
      (φ.marginal Wk).outs = φ.outs.filter (· ∈ Wk) ∧ (φ.marginal Wk).boxes ⊆ φ.boxes :=
  normalizeAux_data _ _

-- WITNESS: none (step of mem_marginal_boxes_iff; witnessed through it)
/-- For a diagram `φ`, a `Finset` `Wk` of wires, `n : ℕ` and a diagram `ψ` with the ports of `φ`
and the global outputs of `φ` in `Wk` that holds every box of `φ` with an output that is an
`Ancestor` of a global output in `Wk`, `normalizeAux n ψ` holds each such box. -/
theorem mem_boxes_normalizeAux {Wk : Finset W} (n : ℕ) (ψ : GsDiagram W B)
    (hi : ψ.inp = φ.inp) (ho : ψ.out = φ.out) (hs : ψ.outs = φ.outs.filter (· ∈ Wk))
    (hb : ∀ b ∈ φ.boxes, (∃ A ∈ φ.out b, ∃ x ∈ Wk, x ∈ φ.outs ∧ φ.Ancestor A x) → b ∈ ψ.boxes)
    {b : B} (hbφ : b ∈ φ.boxes) (hg : ∃ A ∈ φ.out b, ∃ x ∈ Wk, x ∈ φ.outs ∧ φ.Ancestor A x) :
    b ∈ (normalizeAux n ψ).boxes := by
  induction n generalizing ψ with
  | zero => exact hb b hbφ hg
  | succ n ih =>
    by_cases hψ : ψ.IsNormalized
    · simp only [normalizeAux, hψ, ↓reduceIte]
      exact hb b hbφ hg
    · simp only [normalizeAux, hψ, ↓reduceIte]
      refine ih ψ.step hi ho hs fun b' hb' hg' => ?_
      refine Finset.mem_filter.2 ⟨hb b' hb' hg', fun he => ?_⟩
      obtain ⟨A, hA, x, hx, hxo, hAx⟩ := hg'
      have he' := he A (by rw [ho]; exact hA)
      rcases hAx.cases_head with rfl | ⟨A', ⟨c, hc, h1, h2⟩, hA'x⟩
      · exact he'.1 (by rw [hs]; exact List.mem_filter.2 ⟨hxo, by simpa using hx⟩)
      · exact he'.2 c (hb c hc ⟨A', List.count_pos_iff.1 h2, x, hx, hxo, hA'x⟩)
          (by rw [hi]; exact List.count_pos_iff.1 h1)

-- WITNESS: none (step of mem_marginal_boxes_iff; witnessed through it)
/-- For an acyclic diagram `φ`, a `Finset` `Wk` of wires and a box `b` of `φ.marginal Wk`, some
output of `b` is an `Ancestor` of a global output of `φ` in `Wk`. -/
theorem exists_ancestor_of_mem_marginal (hac : φ.IsAcyclic) {Wk : Finset W} {b : B}
    (hb : b ∈ (φ.marginal Wk).boxes) :
    ∃ A ∈ φ.out b, ∃ x ∈ Wk, x ∈ φ.outs ∧ φ.Ancestor A x := by
  classical
  obtain ⟨hi, ho, hs, hsub⟩ := φ.marginal_data Wk
  have hn := isNormalized_normalize { φ with outs := φ.outs.filter (· ∈ Wk) }
  change (φ.marginal Wk).IsNormalized at hn
  let T := φ.boxes.biUnion fun b => (φ.out b).toFinset
  let D : W → Finset W := fun A => T.filter (TransGen φ.Arrow A ·)
  have alive : ∀ b' ∈ (φ.marginal Wk).boxes, ∃ w ∈ φ.out b',
      w ∈ (φ.marginal Wk).outs ∨ ∃ b'' ∈ (φ.marginal Wk).boxes, w ∈ φ.inp b'' := by
    intro b' hb'
    have hne := hn b' hb'
    simp only [Eliminable, ho, hi, not_forall, not_and, not_not] at hne
    obtain ⟨w, hw, hne⟩ := hne
    refine ⟨w, hw, ?_⟩
    by_cases hwo : w ∈ (φ.marginal Wk).outs
    · exact Or.inl hwo
    · obtain ⟨b'', hb'', h⟩ := hne hwo
      exact Or.inr ⟨b'', hb'', h⟩
  have key : ∀ n, ∀ A, (D A).card = n → (A ∈ (φ.marginal Wk).outs ∨
      ∃ b' ∈ (φ.marginal Wk).boxes, A ∈ φ.inp b') → ∃ x ∈ Wk, x ∈ φ.outs ∧ φ.Ancestor A x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro A hnA hA
    rcases hA with hA | ⟨b', hb', hAb'⟩
    · rw [hs] at hA
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hA
      exact ⟨A, by simpa using h2, h1, .refl⟩
    · obtain ⟨w, hw, hw'⟩ := alive b' hb'
      have harr : φ.Arrow A w :=
        ⟨b', hsub hb', List.count_pos_iff.2 hAb', List.count_pos_iff.2 hw⟩
      have hlt : (D w).card < (D A).card := by
        refine Finset.card_lt_card ⟨fun u hu => ?_, fun h => ?_⟩
        · simp only [D, Finset.mem_filter] at hu ⊢
          exact ⟨hu.1, TransGen.head harr hu.2⟩
        · have hwD : w ∈ D A := Finset.mem_filter.2
            ⟨Finset.mem_biUnion.2 ⟨b', hsub hb', List.mem_toFinset.2 hw⟩, .single harr⟩
          exact hac w (Finset.mem_filter.1 (h hwD)).2
      obtain ⟨x, hx, hxo, hwx⟩ := ih _ (hnA ▸ hlt) w rfl hw'
      exact ⟨x, hx, hxo, .head harr hwx⟩
  obtain ⟨w, hw, hw'⟩ := alive b hb
  obtain ⟨x, hx, hxo, hwx⟩ := key _ w rfl hw'
  exact ⟨w, hw, x, hx, hxo, hwx⟩

/-- Lemma 27 of Fritz–Klingler, arXiv:2207.05740 v3 (p. 29), general form: for an acyclic diagram
`φ`, a box `b` of `φ` and a `Finset` `Wk` of wires, `b` is a box of `φ.marginal Wk` if and only if
some output of `b` is an `Ancestor` of a global output of `φ` in `Wk`. It holds for every acyclic
diagram and every `Finset` `Wk`; the page has a pure bloom causal model and `Wk ⊆ out(φ)`. -/
theorem mem_marginal_boxes_iff (hac : φ.IsAcyclic) {b : B} (hb : b ∈ φ.boxes)
    (Wk : Finset W) : b ∈ (φ.marginal Wk).boxes ↔
      ∃ A ∈ φ.out b, ∃ x ∈ Wk, x ∈ φ.outs ∧ φ.Ancestor A x :=
  ⟨φ.exists_ancestor_of_mem_marginal hac,
    fun hg => φ.mem_boxes_normalizeAux φ.boxes.card { φ with outs := φ.outs.filter (· ∈ Wk) }
      rfl rfl rfl (fun _ hb _ => hb) hb hg⟩

/-- Lemma 27 of Fritz–Klingler, arXiv:2207.05740 v3 (p. 29), printed form: for a pure bloom `φ`,
a box `b` of `φ` and a `Finset` `Wk` of global outputs of `φ`, no output of `b` is in `An(Wk)` if
and only if `b` is not a box of `φ.marginal Wk`. -/
theorem not_mem_marginal_boxes_iff [Fintype W] (h : φ.IsPureBloom) {b : B}
    (hb : b ∈ φ.boxes) {Wk : Finset W} (hW : Wk ⊆ φ.outs.toFinset) :
    (∀ A ∈ φ.out b, A ∉ φ.ancestors Wk) ↔ b ∉ (φ.marginal Wk).boxes := by
  rw [φ.mem_marginal_boxes_iff h.1.1.2.1 hb]
  constructor
  · rintro h1 ⟨A, hA, x, hx, -, hAx⟩
    exact h1 A hA (φ.mem_ancestors.2 ⟨h.1.1.1.2.1 b hb A hA, x, hx, hAx⟩)
  · intro h1 A hA hAn
    obtain ⟨-, x, hx, hAx⟩ := φ.mem_ancestors.1 hAn
    exact h1 ⟨A, hA, x, hx, List.mem_toFinset.1 (hW hx), hAx⟩

/-! ### Prop. 28 -/

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- A list `a :: m :: c :: l` with `BlocksAt Z a m c` is `Blocked` by `Z`. -/
theorem blocked_of_blocksAt [Fintype W] {Z : Finset W} {a m c : W} (l : List W)
    (h : φ.BlocksAt Z a m c) : φ.Blocked Z (a :: m :: c :: l) :=
  ⟨a, m, c, (List.prefix_append [a, m, c] l).isInfix, h⟩

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- A list `l` `Blocked` by `Z` stays `Blocked` with a wire prepended. -/
theorem blocked_cons [Fintype W] {Z : Finset W} {l : List W} (a : W) (h : φ.Blocked Z l) :
    φ.Blocked Z (a :: l) := by
  obtain ⟨a', m, c, hi, h⟩ := h
  exact ⟨a', m, c, hi.trans (List.suffix_cons a l).isInfix, h⟩

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- On a DAG path that is not `Blocked` by `Z ⊆ V` and ends in an `Ancestor` of `V`, the head of
each forward `Arrow` is an `Ancestor` of `V`. -/
theorem ancestor_of_arrow_of_not_blocked [Fintype W] {V Z : Finset W} (hZV : Z ⊆ V) {y : W}
    (hy : ∃ v ∈ V, φ.Ancestor y v) : ∀ (l : List W) (p a : W),
    (p :: a :: l).IsChain φ.DagAdj → ¬ φ.Blocked Z (p :: a :: l) →
    (p :: a :: l).getLast? = some y → φ.Arrow p a → ∃ v ∈ V, φ.Ancestor a v
  | [], p, a, _, _, hl, _ => by
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
    exact hl ▸ hy
  | c :: l, p, a, hc, hb, hl, hpa => by
    have hc' := (List.isChain_cons_cons.1 hc).2
    by_cases hca : φ.Arrow c a
    · have hm : a ∈ φ.ancestors Z := by
        by_contra hm
        exact hb (φ.blocked_of_blocksAt l (Or.inr ⟨⟨hpa, hca⟩, hm⟩))
      obtain ⟨-, z, hz, haz⟩ := φ.mem_ancestors.1 hm
      exact ⟨z, hZV hz, haz⟩
    · have hac : φ.Arrow a c := (List.isChain_cons_cons.1 hc').1.resolve_right hca
      obtain ⟨v, hv, hcv⟩ := ancestor_of_arrow_of_not_blocked hZV hy l a c hc'
        (fun h => hb (φ.blocked_cons p h)) (by rwa [List.getLast?_cons_cons] at hl) hac
      exact ⟨v, hv, .head hac hcv⟩

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- On a DAG path that is not `Blocked` by `Z ⊆ V`, from an `Ancestor` of `V` to an `Ancestor`
of `V`, every wire is an `Ancestor` of `V`. -/
theorem forall_ancestor_of_not_blocked [Fintype W] {V Z : Finset W} (hZV : Z ⊆ V) {y : W}
    (hy : ∃ v ∈ V, φ.Ancestor y v) : ∀ (l : List W) (p : W),
    (p :: l).IsChain φ.DagAdj → ¬ φ.Blocked Z (p :: l) → (p :: l).getLast? = some y →
    (∃ v ∈ V, φ.Ancestor p v) → ∀ u ∈ p :: l, ∃ v ∈ V, φ.Ancestor u v
  | [], p, _, _, _, hp, u, hu => by
    rw [List.mem_singleton] at hu
    exact hu ▸ hp
  | a :: l, p, hc, hb, hl, hp, u, hu => by
    have hc' := List.isChain_cons_cons.1 hc
    have ha : ∃ v ∈ V, φ.Ancestor a v := by
      rcases hc'.1 with hpa | hap
      · exact φ.ancestor_of_arrow_of_not_blocked hZV hy l p a hc hb hl hpa
      · obtain ⟨v, hv, hpv⟩ := hp
        exact ⟨v, hv, .head hap hpv⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hp
    · exact forall_ancestor_of_not_blocked hZV hy l a hc'.2 (fun h => hb (φ.blocked_cons p h))
        (by rwa [List.getLast?_cons_cons] at hl) ha u hu

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- For a diagram `M`, a `Finset` `Z` of wires and a box `b` of `M`, two ports of `b` outside `Z`
are `Adj` in `M.cut Z`. -/
theorem cut_adj {M : GsDiagram W B} {Z : Finset W} {b : B} (hb : b ∈ M.boxes) {u v : W}
    (hu : u ∈ M.inp b ++ M.out b) (hv : v ∈ M.inp b ++ M.out b) (huZ : u ∉ Z) (hvZ : v ∉ Z) :
    (M.cut Z).Adj u v := by
  refine ⟨b, hb, ?_, ?_⟩
  · rcases List.mem_append.1 hu with h | h
    · exact List.mem_append_left _ (List.mem_filter.2 ⟨h, by simpa using huZ⟩)
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨h, by simpa using huZ⟩)
  · rcases List.mem_append.1 hv with h | h
    · exact List.mem_append_left _ (List.mem_filter.2 ⟨h, by simpa using hvZ⟩)
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨h, by simpa using hvZ⟩)

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- For a diagram `φ` and a `Finset` `V` of global outputs, a box of `φ` with an output that is an
`Ancestor` of `V` is a box of `φ.marginal V`. -/
theorem mem_marginal_of_ancestor {V : Finset W} (hV : V ⊆ φ.outs.toFinset) {b : B}
    (hb : b ∈ φ.boxes) {w : W} (hw : w ∈ φ.out b) (hA : ∃ v ∈ V, φ.Ancestor w v) :
    b ∈ (φ.marginal V).boxes := by
  obtain ⟨v, hv, hwv⟩ := hA
  exact φ.mem_boxes_normalizeAux φ.boxes.card { φ with outs := φ.outs.filter (· ∈ V) }
    rfl rfl rfl (fun _ hb _ => hb) hb ⟨w, hw, v, hv, List.mem_toFinset.1 (hV hv), hwv⟩

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- On a gs-monoidal string diagram `φ`, a DAG path from `h ∉ Z` to `y ∉ Z` that is not `Blocked`
by `Z ⊆ V ⊆ outs` and whose wires are `Ancestor`s of `V` gives an undirected path from `h` to `y`
in `(φ.marginal V).cut Z`. -/
theorem reflTransGen_cut_adj [Fintype W] (hgs : φ.IsGsDiagram) {V Z : Finset W}
    (hV : V ⊆ φ.outs.toFinset) {y : W} (hyZ : y ∉ Z) : ∀ n (l : List W) (h : W),
    l.length = n → (h :: l).IsChain φ.DagAdj → ¬ φ.Blocked Z (h :: l) →
    (h :: l).getLast? = some y → h ∉ Z → (∀ u ∈ h :: l, ∃ v ∈ V, φ.Ancestor u v) →
    ReflTransGen ((φ.marginal V).cut Z).Adj h y := by
  obtain ⟨hi, ho, -, -⟩ := φ.marginal_data V
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l h hn hc hb hl hh hA
  rcases l with _ | ⟨a, l⟩
  · simp only [List.getLast?_singleton, Option.some.injEq] at hl
    exact hl ▸ .refl
  have hc' := List.isChain_cons_cons.1 hc
  by_cases haZ : a ∈ Z
  · rcases l with _ | ⟨c, l⟩
    · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
      exact absurd (hl ▸ haZ) hyZ
    have hcol : φ.IsCollider h a c := by
      by_contra hn
      exact hb (φ.blocked_of_blocksAt l (Or.inl ⟨hn, haZ⟩))
    obtain ⟨⟨b1, hb1, h1i, h1o⟩, ⟨b2, hb2, h2i, h2o⟩⟩ := hcol
    obtain rfl := φ.eq_of_mem_out_of_mem_out hgs.1 hgs.2.2 hb1 hb2
      (List.count_pos_iff.1 h1o) (List.count_pos_iff.1 h2o)
    have hcZ : c ∉ Z := by
      intro hcZ
      rcases l with _ | ⟨d, l⟩
      · simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
        exact hyZ (hl ▸ hcZ)
      · have hcol' : φ.IsCollider a c d := by
          by_contra hn
          exact hb (φ.blocked_cons h (φ.blocked_of_blocksAt l (Or.inl ⟨hn, hcZ⟩)))
        exact hgs.2.1 a (.head hcol'.1 (.single ⟨b1, hb2, h2i, h1o⟩))
    have hbM := φ.mem_marginal_of_ancestor hV hb1 (List.count_pos_iff.1 h1o)
      (hA a (by simp))
    have hadj : ((φ.marginal V).cut Z).Adj h c :=
      cut_adj hbM (by rw [hi]; exact List.mem_append_left _ (List.count_pos_iff.1 h1i))
        (by rw [hi]; exact List.mem_append_left _ (List.count_pos_iff.1 h2i)) hh hcZ
    refine .head hadj (ih l.length (by simp at hn; omega) l c rfl
      (List.isChain_cons_cons.1 hc'.2).2 (fun h' => hb (φ.blocked_cons h (φ.blocked_cons a h')))
      (by rwa [List.getLast?_cons_cons, List.getLast?_cons_cons] at hl) hcZ
      (fun u hu => hA u (by simp [hu])))
  · have hadj : ((φ.marginal V).cut Z).Adj h a := by
      rcases hc'.1 with ⟨b, hb', h1, h2⟩ | ⟨b, hb', h1, h2⟩
      · have hbM := φ.mem_marginal_of_ancestor hV hb' (List.count_pos_iff.1 h2) (hA a (by simp))
        exact cut_adj hbM (by rw [hi]; exact List.mem_append_left _ (List.count_pos_iff.1 h1))
          (by rw [ho]; exact List.mem_append_right _ (List.count_pos_iff.1 h2)) hh haZ
      · have hbM := φ.mem_marginal_of_ancestor hV hb' (List.count_pos_iff.1 h2) (hA h (by simp))
        exact cut_adj hbM (by rw [ho]; exact List.mem_append_right _ (List.count_pos_iff.1 h2))
          (by rw [hi]; exact List.mem_append_left _ (List.count_pos_iff.1 h1)) hh haZ
    exact .head hadj (ih l.length (by simp at hn; omega) l a rfl hc'.2
      (fun h' => hb (φ.blocked_cons h h')) (by rwa [List.getLast?_cons_cons] at hl) haZ
      (fun u hu => hA u (List.mem_cons_of_mem _ hu)))

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- Prop. 28 of Fritz–Klingler, arXiv:2207.05740 v3 (p. 29), the direction from Def. 24 to
Def. 26 over walks: for a gs-monoidal string diagram `φ` and `Finset`s `X`, `Y`, `Z` of global
outputs of `φ` with `Z` disjoint from `X` and from `Y`, if `Z` d-separates `X` and `Y`, then every
DAG walk from `X` to `Y` is `Blocked` by `Z`. -/
theorem classicalDSeparatesWalk_of_dSeparates [Fintype W] (hgs : φ.IsGsDiagram)
    {X Y Z : Finset W} (hV : X ∪ Y ∪ Z ⊆ φ.outs.toFinset) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (h : φ.DSeparates X Y Z) : φ.ClassicalDSeparatesWalk X Y Z := by
  intro x hx y hy p hpx hpy hc
  by_contra hb
  obtain ⟨l, rfl⟩ : ∃ l, p = x :: l := by
    cases p with
    | nil => simp at hpx
    | cons a l =>
      simp only [List.head?_cons, Option.some.injEq] at hpx
      exact ⟨l, by rw [hpx]⟩
  have hZV : Z ⊆ X ∪ Y ∪ Z := Finset.subset_union_right
  refine h x hx y hy (((φ.marginal _).cut Z).uPath_iff_reflTransGen x y |>.2 ?_)
  have hA := φ.forall_ancestor_of_not_blocked hZV ⟨y, by simp [hy], .refl⟩ l x hc hb hpy
    ⟨x, by simp [hx], .refl⟩
  exact φ.reflTransGen_cut_adj hgs hV (Finset.disjoint_left.1 hYZ hy) _ l x rfl hc hb hpy
    (Finset.disjoint_left.1 hXZ hx) hA

-- WITNESS: none (step of classicalDSeparatesWalk_iff_classicalDSeparates; witnessed through it)
/-- For a diagram `φ` and `Finset`s `X`, `Y`, `Z` of wires, classical d-separation over walks
implies classical d-separation over paths. -/
theorem ClassicalDSeparatesWalk.classicalDSeparates [Fintype W] {X Y Z : Finset W}
    (h : φ.ClassicalDSeparatesWalk X Y Z) : φ.ClassicalDSeparates X Y Z :=
  fun x hx y hy p _ hpx hpy hc => h x hx y hy p hpx hpy hc

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- Prop. 28 of Fritz–Klingler, arXiv:2207.05740 v3 (p. 29), the direction from Def. 24 to
Def. 26 over paths: for a gs-monoidal string diagram `φ` and `Finset`s `X`, `Y`, `Z` of global
outputs of `φ` with `Z` disjoint from `X` and from `Y`, if `Z` d-separates `X` and `Y`, then every
DAG path from `X` to `Y` is `Blocked` by `Z`. -/
theorem classicalDSeparates_of_dSeparates [Fintype W] (hgs : φ.IsGsDiagram)
    {X Y Z : Finset W} (hV : X ∪ Y ∪ Z ⊆ φ.outs.toFinset) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) (h : φ.DSeparates X Y Z) : φ.ClassicalDSeparates X Y Z :=
  (φ.classicalDSeparatesWalk_of_dSeparates hgs hV hXZ hYZ h).classicalDSeparates

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- A list of fewer than three wires is not `Blocked`. -/
theorem not_blocked_of_length_lt [Fintype W] {Z : Finset W} {l : List W} (hl : l.length < 3) :
    ¬ φ.Blocked Z l := by
  rintro ⟨a, m, c, hi, -⟩
  have := hi.length_le
  simp only [List.length_cons, List.length_nil] at this
  omega

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- `a :: m :: c :: l` is `Blocked` by `Z` if and only if `BlocksAt Z a m c` or `m :: c :: l` is
`Blocked` by `Z`. -/
theorem blocked_cons_cons_cons_iff [Fintype W] {Z : Finset W} {a m c : W} {l : List W} :
    φ.Blocked Z (a :: m :: c :: l) ↔ φ.BlocksAt Z a m c ∨ φ.Blocked Z (m :: c :: l) := by
  refine ⟨fun ⟨a', m', c', hi, h⟩ => ?_,
    fun h => h.elim (φ.blocked_of_blocksAt l) (φ.blocked_cons a)⟩
  rcases List.infix_cons_iff.1 hi with hp | hi
  · simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    exact Or.inl h
  · exact Or.inr ⟨a', m', c', hi, h⟩

/-- For a diagram `φ` and `Finset`s `Y`, `Z` of wires: a list of wires whose consecutive entries
are `DagAdj`, not `Blocked` by `Z`, ending in a wire of `Y`. -/
def IsDConnWalk [Fintype W] (Y Z : Finset W) (l : List W) : Prop :=
  l.IsChain φ.DagAdj ∧ ¬ φ.Blocked Z l ∧ ∃ y ∈ Y, l.getLast? = some y

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- A one-wire list `[y]` with `y ∈ Y` is an `IsDConnWalk`. -/
theorem isDConnWalk_singleton [Fintype W] {Y Z : Finset W} {y : W} (hy : y ∈ Y) :
    φ.IsDConnWalk Y Z [y] :=
  ⟨.singleton y, φ.not_blocked_of_length_lt (by simp), y, hy, rfl⟩

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- Prepending `p` with `DagAdj p m` to an `IsDConnWalk` from `m` gives one from `p` when the new
triple at `m` does not block. -/
theorem isDConnWalk_cons [Fintype W] {Y Z : Finset W} {p m : W} {t : List W}
    (hpm : φ.DagAdj p m) (h : φ.IsDConnWalk Y Z (m :: t))
    (hj : ∀ d t', t = d :: t' → ¬ φ.BlocksAt Z p m d) : φ.IsDConnWalk Y Z (p :: m :: t) := by
  obtain ⟨hc, hb, y, hy, hl⟩ := h
  refine ⟨List.isChain_cons_cons.2 ⟨hpm, hc⟩, ?_, y, hy, by rwa [List.getLast?_cons_cons]⟩
  rcases t with _ | ⟨d, t⟩
  · exact φ.not_blocked_of_length_lt (by simp)
  · rw [blocked_cons_cons_cons_iff]
    rintro (hbl | hbl)
    · exact hj d t rfl hbl
    · exact hb hbl

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- On an acyclic diagram, prepending `p` with `Arrow m p` to an `IsDConnWalk` from `m ∉ Z` gives
one from `p`. -/
theorem isDConnWalk_cons_of_arrow [Fintype W] (hac : φ.IsAcyclic) {Y Z : Finset W} {p m : W}
    {t : List W} (hmp : φ.Arrow m p) (hmZ : m ∉ Z) (h : φ.IsDConnWalk Y Z (m :: t)) :
    φ.IsDConnWalk Y Z (p :: m :: t) :=
  φ.isDConnWalk_cons (Or.inr hmp) h fun _ _ _ => by
    rintro (⟨-, hm⟩ | ⟨⟨hpm, -⟩, -⟩)
    · exact hmZ hm
    · exact hac m (.head hmp (.single hpm))

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- A directed path from `m` down to `v ∈ Y` through no `Ancestor` of `Z` is a d-connecting walk
whose first step leaves `m`. -/
theorem exists_descent_walk [Fintype W] (hac : φ.IsAcyclic) {Y Z : Finset W} {m v : W}
    (hmv : φ.Ancestor m v) (hv : v ∈ Y) (hmZ : ∀ z ∈ Z, ¬ φ.Ancestor m z) :
    ∃ s, φ.IsDConnWalk Y Z (m :: s) ∧ ∀ d s', s = d :: s' → φ.Arrow m d := by
  induction hmv using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], φ.isDConnWalk_singleton hv, by simp⟩
  | @head m m' hmm' _ ih =>
    obtain ⟨s, hs, hd⟩ := ih fun z hz h => hmZ z hz (.head hmm' h)
    refine ⟨m' :: s, φ.isDConnWalk_cons (Or.inl hmm') hs fun d s' hs' => ?_, ?_⟩
    · rintro (⟨-, hz⟩ | ⟨⟨-, hdm'⟩, -⟩)
      · exact hmZ _ hz (.single hmm')
      · exact hac _ (.head (hd d s' hs') (.single hdm'))
    · rintro d s' h
      cases h
      exact hmm'

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- A d-connecting walk from `m`, with `m` no `Ancestor` of `Z`, extends backwards along a
directed path from `m` to a d-connecting walk from its end. -/
theorem exists_walk_of_descent [Fintype W] (hac : φ.IsAcyclic) {Y Z : Finset W} {m v : W}
    (hmv : φ.Ancestor m v) (hmZ : ∀ z ∈ Z, ¬ φ.Ancestor m z) {s : List W}
    (hs : φ.IsDConnWalk Y Z (m :: s)) : ∃ s', φ.IsDConnWalk Y Z (v :: s') := by
  induction hmv using ReflTransGen.head_induction_on generalizing s with
  | refl => exact ⟨s, hs⟩
  | @head m m' hmm' _ ih =>
    exact ih (fun z hz h => hmZ z hz (.head hmm' h))
      (φ.isDConnWalk_cons_of_arrow hac hmm' (fun hz => hmZ m hz .refl) hs)

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- On a DAG model, prepending `p` with `Arrow p m` to a d-connecting walk from `m`, where `m` is
an `Ancestor` of `X ∪ Y ∪ Z`, gives a d-connecting walk from `p`, or a d-connecting walk from `X`
to `Y`. -/
theorem not_classicalDSeparatesWalk_or_isDConnWalk_cons_of_arrow [Fintype W]
    (hd : φ.IsDagModel) {X Y Z : Finset W} {p m : W} {t : List W}
    (hpm : φ.Arrow p m) (hmV : ∃ v ∈ X ∪ Y ∪ Z, φ.Ancestor m v)
    (hs : φ.IsDConnWalk Y Z (m :: t)) (hmZ : m ∈ Z → ∀ d t', t = d :: t' → φ.Arrow d m) :
    ¬ φ.ClassicalDSeparatesWalk X Y Z ∨ ∃ t', φ.IsDConnWalk Y Z (p :: t') := by
  have hac : φ.IsAcyclic := hd.1.1.1.2.1
  by_cases hcol : (∃ d t', t = d :: t' ∧ φ.Arrow d m) ∧ m ∉ φ.ancestors Z
  · obtain ⟨⟨d, t', rfl, hdm⟩, hmA⟩ := hcol
    have hmw : m ∈ φ.wires := by
      obtain ⟨b, hb, -, ho⟩ := hpm
      exact hd.1.1.1.1.2.1 b hb m (List.count_pos_iff.1 ho)
    have hmZ' : ∀ z ∈ Z, ¬ φ.Ancestor m z := fun z hz h =>
      hmA (φ.mem_ancestors.2 ⟨hmw, z, hz, h⟩)
    obtain ⟨v, hv, hmv⟩ := hmV
    rcases Finset.mem_union.1 hv with hv | hv
    · rcases Finset.mem_union.1 hv with hv | hv
      · left
        obtain ⟨s', hc, hb, y, hy, hl⟩ := φ.exists_walk_of_descent hac hmv hmZ' hs
        exact fun hsep => hb (hsep v hv y hy _ rfl hl hc)
      · right
        obtain ⟨s, hs', hfirst⟩ := φ.exists_descent_walk hac hmv hv hmZ'
        refine ⟨m :: s, φ.isDConnWalk_cons (Or.inl hpm) hs' fun d s' hs => ?_⟩
        rintro (⟨-, hz⟩ | ⟨⟨-, hdm⟩, -⟩)
        · exact hmZ' m hz .refl
        · exact hac m (.head (hfirst d s' hs) (.single hdm))
    · exact absurd hmv (hmZ' v hv)
  · right
    refine ⟨m :: t, φ.isDConnWalk_cons (Or.inl hpm) hs fun d t' ht => ?_⟩
    rintro (⟨hnc, hz⟩ | ⟨⟨-, hdm⟩, hmA⟩)
    · exact hnc ⟨hpm, hmZ hz d t' ht⟩
    · exact hcol ⟨⟨d, t', ht, hdm⟩, hmA⟩

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- Prop. 28 of Fritz–Klingler, arXiv:2207.05740 v3 (p. 29), the direction from Def. 26 over
walks to Def. 24: for a DAG model `φ` and `Finset`s `X`, `Y`, `Z` of wires, if every DAG walk from
`X` to `Y` is `Blocked` by `Z`, then `Z` d-separates `X` and `Y`. -/
theorem dSeparates_of_classicalDSeparatesWalk [Fintype W] (hd : φ.IsDagModel)
    {X Y Z : Finset W} (h : φ.ClassicalDSeparatesWalk X Y Z) : φ.DSeparates X Y Z := by
  intro x hx y hy hp
  rw [uPath_iff_reflTransGen] at hp
  obtain ⟨hi, ho, -, hsub⟩ := φ.marginal_data (X ∪ Y ∪ Z)
  have hac : φ.IsAcyclic := hd.1.1.1.2.1
  suffices key : ∀ u, ReflTransGen ((φ.marginal (X ∪ Y ∪ Z)).cut Z).Adj u y →
      ¬ φ.ClassicalDSeparatesWalk X Y Z ∨ ∃ t, φ.IsDConnWalk Y Z (u :: t) by
    rcases key x hp with h' | ⟨t, hc, hb, y', hy', hl⟩
    · exact h' h
    · exact hb (h x hx y' hy' _ rfl hl hc)
  intro u hu
  induction hu using ReflTransGen.head_induction_on with
  | refl => exact Or.inr ⟨[], φ.isDConnWalk_singleton hy⟩
  | @head u' u hadj _ ih =>
    rcases ih with ih | ⟨t, ht⟩
    · exact Or.inl ih
    obtain ⟨b, hb, hu', hu⟩ := hadj
    change b ∈ (φ.marginal (X ∪ Y ∪ Z)).boxes at hb
    simp only [cut, List.mem_append, List.mem_filter, decide_eq_true_eq, hi, ho] at hu' hu
    have hbφ := hsub hb
    obtain ⟨o, hout⟩ := List.length_eq_one_iff.1 (hd.2.2 b hbφ)
    obtain ⟨A, hA, v, hv, -, hAv⟩ := φ.exists_ancestor_of_mem_marginal hac hb
    rw [hout, List.mem_singleton] at hA
    subst hA
    have hoV : ∃ v ∈ X ∪ Y ∪ Z, φ.Ancestor A v := ⟨v, hv, hAv⟩
    have hAo : A ∈ φ.out b := by simp [hout]
    rcases hu' with ⟨hu'i, hu'Z⟩ | ⟨hu'o, hu'Z⟩ <;> rcases hu with ⟨hui, huZ⟩ | ⟨huo, huZ⟩
    · have huA : φ.Arrow u A := ⟨b, hbφ, List.count_pos_iff.2 hui, List.count_pos_iff.2 hAo⟩
      have hu'A : φ.Arrow u' A := ⟨b, hbφ, List.count_pos_iff.2 hu'i, List.count_pos_iff.2 hAo⟩
      exact φ.not_classicalDSeparatesWalk_or_isDConnWalk_cons_of_arrow hd hu'A hoV
        (φ.isDConnWalk_cons_of_arrow hac huA huZ ht) fun _ d t' h => by cases h; exact huA
    · rw [hout, List.mem_singleton] at huo
      subst huo
      exact φ.not_classicalDSeparatesWalk_or_isDConnWalk_cons_of_arrow hd
        ⟨b, hbφ, List.count_pos_iff.2 hu'i, List.count_pos_iff.2 hAo⟩ hoV ht
        fun h => absurd h huZ
    · rw [hout, List.mem_singleton] at hu'o
      subst hu'o
      exact Or.inr ⟨u :: t, φ.isDConnWalk_cons_of_arrow hac
        ⟨b, hbφ, List.count_pos_iff.2 hui, List.count_pos_iff.2 hAo⟩ huZ ht⟩
    · rw [hout, List.mem_singleton] at hu'o huo
      subst hu'o huo
      exact Or.inr ⟨t, ht⟩

-- WITNESS: none (step of dSeparates_iff_classicalDSeparates; witnessed through it)
/-- Prop. 28 of Fritz–Klingler, arXiv:2207.05740 v3 (p. 29), over walks: for a DAG model `φ` and
`Finset`s `X`, `Y`, `Z` of global outputs of `φ` with `Z` disjoint from `X` and from `Y`, `Z`
d-separates `X` and `Y` if and only if every DAG walk from `X` to `Y` is `Blocked` by `Z`. -/
theorem dSeparates_iff_classicalDSeparatesWalk [Fintype W] (hd : φ.IsDagModel)
    {X Y Z : Finset W} (hV : X ∪ Y ∪ Z ⊆ φ.outs.toFinset) (hXZ : Disjoint X Z)
    (hYZ : Disjoint Y Z) : φ.DSeparates X Y Z ↔ φ.ClassicalDSeparatesWalk X Y Z :=
  ⟨φ.classicalDSeparatesWalk_of_dSeparates hd.1.1.1 hV hXZ hYZ,
    φ.dSeparates_of_classicalDSeparatesWalk hd⟩

/-! ### Walks and paths -/

-- WITNESS: none (step of classicalDSeparatesWalk_iff_classicalDSeparates; witnessed through it)
/-- A list with a `Blocked` infix is `Blocked`. -/
theorem blocked_of_infix [Fintype W] {Z : Finset W} {l l' : List W} (h : l <:+: l')
    (hb : φ.Blocked Z l) : φ.Blocked Z l' := by
  obtain ⟨a, m, c, hi, h'⟩ := hb
  exact ⟨a, m, c, hi.trans h, h'⟩

-- WITNESS: none (step of classicalDSeparatesWalk_iff_classicalDSeparates; witnessed through it)
/-- `a :: l` is `Blocked` by `Z` if and only if `l = b :: c :: l'` with `BlocksAt Z a b c`, or `l`
is `Blocked` by `Z`. -/
theorem blocked_cons_iff [Fintype W] {Z : Finset W} {a : W} {l : List W} :
    φ.Blocked Z (a :: l) ↔
      (∃ b c l', l = b :: c :: l' ∧ φ.BlocksAt Z a b c) ∨ φ.Blocked Z l := by
  rcases l with _ | ⟨b, _ | ⟨c, l⟩⟩
  · refine ⟨fun h => absurd h (φ.not_blocked_of_length_lt (by simp)), ?_⟩
    rintro (⟨b, c, l', h, -⟩ | h)
    · exact absurd h (by simp)
    · exact absurd h (φ.not_blocked_of_length_lt (by simp))
  · refine ⟨fun h => absurd h (φ.not_blocked_of_length_lt (by simp)), ?_⟩
    rintro (⟨b', c, l', h, -⟩ | h)
    · exact absurd h (by simp)
    · exact absurd h (φ.not_blocked_of_length_lt (by simp))
  · rw [blocked_cons_cons_cons_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨b, c, l, rfl, h⟩
      · exact Or.inr h
    · rintro (⟨b', c', l', heq, h⟩ | h)
      · obtain ⟨rfl, rfl, -⟩ : b = b' ∧ c = c' ∧ l = l' := by simpa using heq
        exact Or.inl h
      · exact Or.inr h

-- WITNESS: none (step of classicalDSeparatesWalk_iff_classicalDSeparates; witnessed through it)
/-- For lists `α`, `s`, `s'` and wires `x`, `y`, if `α ++ x :: y :: s'` is `Blocked` by `Z`, then
`α ++ x :: y :: s` or `x :: y :: s'` is `Blocked` by `Z`. -/
theorem blocked_append_of_blocked [Fintype W] {Z : Finset W} {x y : W} {s s' : List W} :
    ∀ α : List W, φ.Blocked Z (α ++ x :: y :: s') →
      φ.Blocked Z (α ++ x :: y :: s) ∨ φ.Blocked Z (x :: y :: s')
  | [], h => Or.inr h
  | a0 :: α, h => by
    rw [List.cons_append, blocked_cons_iff] at h
    rcases h with ⟨b, c, l', heq, hb⟩ | h
    · left
      rw [List.cons_append, blocked_cons_iff]
      left
      rcases α with _ | ⟨b0, _ | ⟨c0, α⟩⟩
      · obtain ⟨rfl, rfl, -⟩ : x = b ∧ y = c ∧ s' = l' := by simpa using heq
        exact ⟨_, _, _, rfl, hb⟩
      · obtain ⟨rfl, rfl, -⟩ : b0 = b ∧ x = c ∧ y :: s' = l' := by simpa using heq
        exact ⟨_, _, _, rfl, hb⟩
      · obtain ⟨rfl, rfl, -⟩ : b0 = b ∧ c0 = c ∧ α ++ x :: y :: s' = l' := by simpa using heq
        exact ⟨_, _, _, rfl, hb⟩
    · rcases blocked_append_of_blocked α h with h | h
      · exact Or.inl (by rw [List.cons_append]; exact φ.blocked_cons a0 h)
      · exact Or.inr h

-- WITNESS: none (step of classicalDSeparatesWalk_iff_classicalDSeparates; witnessed through it)
/-- A walk that is not `Blocked` and leaves `u0` along `Arrow u0 u1` reaches an `Ancestor` of
`Z` from `u0`, or is a directed path from `u0` to its end. -/
theorem ancestor_or_transGen [Fintype W] {Z : Finset W} {e : W} : ∀ (rest : List W) (u0 u1 : W),
    (u0 :: u1 :: rest).IsChain φ.DagAdj → ¬ φ.Blocked Z (u0 :: u1 :: rest) →
    (u0 :: u1 :: rest).getLast? = some e → φ.Arrow u0 u1 →
    (∃ z ∈ Z, φ.Ancestor u0 z) ∨ TransGen φ.Arrow u0 e
  | [], u0, u1, _, _, hl, h => by
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact Or.inr (.single h)
  | c :: rest, u0, u1, hc, hb, hl, h => by
    have hc' := (List.isChain_cons_cons.1 hc).2
    by_cases hcu : φ.Arrow c u1
    · have hm : u1 ∈ φ.ancestors Z := by
        by_contra hm
        exact hb (φ.blocked_of_blocksAt rest (Or.inr ⟨⟨h, hcu⟩, hm⟩))
      obtain ⟨-, z, hz, hz'⟩ := φ.mem_ancestors.1 hm
      exact Or.inl ⟨z, hz, .head h hz'⟩
    · have h' : φ.Arrow u1 c := (List.isChain_cons_cons.1 hc').1.resolve_right hcu
      rcases ancestor_or_transGen rest u1 c hc' (fun hb' => hb (φ.blocked_cons u0 hb'))
        (by rwa [List.getLast?_cons_cons] at hl) h' with ⟨z, hz, hz'⟩ | ht
      · exact Or.inl ⟨z, hz, .head h hz'⟩
      · exact Or.inr (.head h ht)

-- WITNESS: none (step of classicalDSeparatesWalk_iff_classicalDSeparates; witnessed through it)
/-- On an acyclic well-formed diagram, cutting the loop `w … w` out of a walk `a, w, …, w, …`
that is not `Blocked` gives a walk that is not `Blocked`. -/
theorem not_blocked_shortcut [Fintype W] (hac : φ.IsAcyclic) (hwf : φ.WellFormed)
    {Z : Finset W} {a w : W} {β γ : List W}
    (hc : (a :: w :: (β ++ w :: γ)).IsChain φ.DagAdj)
    (hb : ¬ φ.Blocked Z (a :: w :: (β ++ w :: γ))) : ¬ φ.Blocked Z (a :: w :: γ) := by
  intro hb'
  rw [blocked_cons_iff] at hb'
  rcases hb' with ⟨w', c, γ', heq, hbl⟩ | hb'
  · obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    rcases β with _ | ⟨b, β⟩
    · rcases (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hc).2).1 with h | h
      · exact hac w (.single h)
      · exact hac w (.single h)
    have hb1 : ¬ φ.BlocksAt Z a w b := fun h => hb (φ.blocked_of_blocksAt _ h)
    have hne : w :: b :: β ≠ [] := List.cons_ne_nil _ _
    have hδ := List.dropLast_append_getLast hne
    have hL : a :: w :: (b :: β ++ w :: c :: γ') =
        (a :: (w :: b :: β).dropLast) ++ [(w :: b :: β).getLast hne, w, c] ++ γ' := by
      calc a :: w :: (b :: β ++ w :: c :: γ') = a :: ((w :: b :: β) ++ w :: c :: γ') := rfl
        _ = a :: (((w :: b :: β).dropLast ++ [(w :: b :: β).getLast hne]) ++ w :: c :: γ') := by
          rw [hδ]
        _ = _ := by simp
    have hb2 : ¬ φ.BlocksAt Z ((w :: b :: β).getLast hne) w c := fun h =>
      hb (φ.blocked_of_infix (by rw [hL]; exact List.infix_append _ _ _)
        ⟨_, w, c, List.infix_refl _, h⟩)
    rcases hbl with ⟨hnc, hwZ⟩ | ⟨⟨haw, -⟩, hwA⟩
    · refine hnc ⟨?_, ?_⟩
      · by_contra haw
        exact hb1 (Or.inl ⟨fun h => haw h.1, hwZ⟩)
      · by_contra hcw
        exact hb2 (Or.inl ⟨fun h => hcw h.2, hwZ⟩)
    · have hwb : φ.Arrow w b := by
        rcases (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hc).2).1 with h | h
        · exact h
        · exact absurd (Or.inr ⟨⟨haw, h⟩, hwA⟩) hb1
      have hinf : w :: b :: (β ++ [w]) <:+: a :: w :: (b :: β ++ w :: c :: γ') :=
        ⟨[a], c :: γ', by simp⟩
      rcases φ.ancestor_or_transGen (e := w) (β ++ [w]) w b (hc.infix hinf)
          (fun h => hb (φ.blocked_of_infix hinf h))
          (by rw [List.getLast?_cons_cons, ← List.cons_append, List.getLast?_append]; simp) hwb
          with ⟨z, hz, hwz⟩ | ht
      · obtain ⟨b', hb', -, ho⟩ := haw
        exact hwA (φ.mem_ancestors.2 ⟨hwf.2.1 b' hb' w (List.count_pos_iff.1 ho), z, hz, hwz⟩)
      · exact hac w ht
  · exact hb (φ.blocked_of_infix (List.suffix_append (a :: w :: β) (w :: γ)).isInfix hb')

omit [DecidableEq W] in
-- WITNESS: none (step of classicalDSeparatesWalk_iff_classicalDSeparates; witnessed through it)
/-- A list with a repeat is `α ++ w :: (β ++ w :: γ)`. -/
theorem exists_dup_of_not_nodup : ∀ {l : List W}, ¬ l.Nodup →
    ∃ α w β γ, l = α ++ w :: (β ++ w :: γ)
  | [], h => absurd List.nodup_nil h
  | a :: l, h => by
    rw [List.nodup_cons, not_and_or, not_not] at h
    rcases h with h | h
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem h
      exact ⟨[], a, s, t, rfl⟩
    · obtain ⟨α, w, β, γ, rfl⟩ := exists_dup_of_not_nodup h
      exact ⟨a :: α, w, β, γ, rfl⟩

-- WITNESS: none (step of classicalDSeparatesWalk_iff_classicalDSeparates; witnessed through it)
/-- On an acyclic well-formed diagram, a DAG walk that is not `Blocked` by `Z` has a DAG path
without repeats, with the same first and last wire, that is not `Blocked` by `Z`. -/
theorem exists_nodup_of_walk [Fintype W] (hac : φ.IsAcyclic) (hwf : φ.WellFormed)
    {Z : Finset W} : ∀ n (l : List W), l.length = n → l.IsChain φ.DagAdj →
    ¬ φ.Blocked Z l → ∃ l', l'.Nodup ∧ l'.head? = l.head? ∧ l'.getLast? = l.getLast? ∧
      l'.IsChain φ.DagAdj ∧ ¬ φ.Blocked Z l' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l hn hc hb
  by_cases hnd : l.Nodup
  · exact ⟨l, hnd, rfl, rfl, hc, hb⟩
  obtain ⟨α, w, β, γ, rfl⟩ := exists_dup_of_not_nodup hnd
  have hlen : (α ++ w :: γ).length < n := by
    subst hn
    simp only [List.length_append, List.length_cons]
    omega
  have hc' : (α ++ w :: γ).IsChain φ.DagAdj := by
    rw [List.isChain_split] at hc ⊢
    exact ⟨hc.1, (List.isChain_split (l₁ := w :: β)).1 hc.2 |>.2⟩
  have hb' : ¬ φ.Blocked Z (α ++ w :: γ) := by
    rcases List.eq_nil_or_concat α with h | ⟨α', a, h⟩
    · subst h
      exact fun h => hb (φ.blocked_of_infix (List.suffix_append (w :: β) (w :: γ)).isInfix h)
    · rw [List.concat_eq_append] at h
      subst h
      intro h
      rw [List.append_assoc, List.singleton_append] at h hb hc
      have hinf : a :: w :: (β ++ w :: γ) <:+: α' ++ a :: w :: (β ++ w :: γ) :=
        (List.suffix_append _ _).isInfix
      rcases φ.blocked_append_of_blocked (s := β ++ w :: γ) α' h with h | h
      · exact hb h
      · exact φ.not_blocked_shortcut hac hwf (hc.infix hinf)
          (fun h' => hb (φ.blocked_of_infix hinf h')) h
  obtain ⟨l', h1, h2, h3, h4, h5⟩ := ih _ hlen _ rfl hc' hb'
  refine ⟨l', h1, ?_, ?_, h4, h5⟩
  · rw [h2]
    simp
  · rw [h3, List.getLast?_append, List.getLast?_append, List.getLast?_cons, List.getLast?_cons,
      List.getLast?_append, List.getLast?_cons]
    rfl

/-- On an acyclic well-formed diagram `φ`, for `Finset`s `X`, `Y`, `Z` of wires, classical
d-separation of Fritz–Klingler, arXiv:2207.05740 v3, Def. 26 (b) (p. 28), over walks holds if and
only if it holds over paths. -/
theorem classicalDSeparatesWalk_iff_classicalDSeparates [Fintype W]
    (hac : φ.IsAcyclic) (hwf : φ.WellFormed) {X Y Z : Finset W} :
    φ.ClassicalDSeparatesWalk X Y Z ↔ φ.ClassicalDSeparates X Y Z := by
  refine ⟨ClassicalDSeparatesWalk.classicalDSeparates φ, fun h x hx y hy p hpx hpy hc => ?_⟩
  by_contra hb
  obtain ⟨l', hn, hh, hl, hc', hb'⟩ := φ.exists_nodup_of_walk hac hwf _ p rfl hc hb
  exact hb' (h x hx y hy l' hn (hh.trans hpx) (hl.trans hpy) hc')

/-- Prop. 28 of Fritz–Klingler, arXiv:2207.05740 v3 (p. 29): for a DAG model `φ` and `Finset`s
`X`, `Y`, `Z` of global outputs of `φ` with `Z` disjoint from `X` and from `Y`, `Z` d-separates `X`
and `Y` if and only if every DAG path from `X` to `Y` is `Blocked` by `Z`. `X` and `Y` may meet;
the page has three pairwise disjoint sets. -/
theorem dSeparates_iff_classicalDSeparates [Fintype W] (hd : φ.IsDagModel)
    {X Y Z : Finset W} (hV : X ∪ Y ∪ Z ⊆ φ.outs.toFinset)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) :
    φ.DSeparates X Y Z ↔ φ.ClassicalDSeparates X Y Z := by
  rw [φ.dSeparates_iff_classicalDSeparatesWalk hd hV hXZ hYZ,
    φ.classicalDSeparatesWalk_iff_classicalDSeparates hd.1.1.1.2.1 hd.1.1.1.1]

/-! ### Example 25, classically -/

/-- In `fork`, `Z` d-separates `X` and `Y` classically (Fritz–Klingler, arXiv:2207.05740 v3,
Def. 26 (p. 28), Example 25 (i) (p. 26)). -/
theorem fork_classicalDSeparates : fork.ClassicalDSeparates {0} {2} {1} := by
  decide

/-- In `chain`, `Z` d-separates `X` and `Y` classically (Fritz–Klingler, arXiv:2207.05740 v3,
Def. 26 (p. 28), Example 25 (ii) (p. 26)). -/
theorem chain_classicalDSeparates : chain.ClassicalDSeparates {0} {2} {1} := by
  decide

/-- In `collider`, `{Z}` does not d-separate `X` and `Y` classically (Fritz–Klingler,
arXiv:2207.05740 v3, Def. 26 (p. 28), Example 25 (iii) (p. 27)). -/
theorem collider_not_classicalDSeparates_Z :
    ¬ collider.ClassicalDSeparates {0} {1} {3} := by
  decide

/-- In `collider`, `{W}` does not d-separate `X` and `Y` classically (Fritz–Klingler,
arXiv:2207.05740 v3, Def. 26 (p. 28), Example 25 (iii) (p. 27)). -/
theorem collider_not_classicalDSeparates_W :
    ¬ collider.ClassicalDSeparates {0} {1} {2} := by
  decide

/-- In `collider`, `{W, Z}` does not d-separate `X` and `Y` classically (Fritz–Klingler,
arXiv:2207.05740 v3, Def. 26 (p. 28), Example 25 (iii) (p. 27)). -/
theorem collider_not_classicalDSeparates_WZ :
    ¬ collider.ClassicalDSeparates {0} {1} {2, 3} := by
  decide

set_option maxRecDepth 4000 in
/-- In `collider`, `∅` d-separates `X` and `Y` classically (Fritz–Klingler, arXiv:2207.05740 v3,
Def. 26 (p. 28), Example 25 (iii) (p. 27)). -/
theorem collider_classicalDSeparates_empty :
    collider.ClassicalDSeparates {0} {1} ∅ := by
  decide

end GsDiagram

end CategoryTheory
