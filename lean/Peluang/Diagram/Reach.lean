/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

/-!
# The set of elements reachable along a decidable relation on a finite type

For a decidable relation `r` on a finite type `α` with decidable equality, `reachSet r a` is the
`Finset` of the elements `b` with `ReflTransGen r a b`.

## Main definitions

* `Relation.closureStep` - a set together with every element that `r` relates to one of its
  elements.
* `Relation.closureIter` - the iterates of `closureStep r` from a set.
* `Relation.reachSet` - the elements reachable from `a` in at most `Fintype.card α` steps of `r`.

## Main results

* `Relation.mem_reachSet_iff` - `b ∈ reachSet r a ↔ ReflTransGen r a b`.
-/

@[expose] public section

namespace Relation

variable {α : Type*} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r]

/-- For a decidable relation `r` on a finite type and a `Finset` `S`, the set `S` together with
every element that `r` relates to an element of `S`. -/
def closureStep (S : Finset α) : Finset α :=
  S ∪ Finset.univ.filter fun b => ∃ a ∈ S, r a b

/-- For a decidable relation `r` on a finite type, a `Finset` `S` and `n : ℕ`, the `n`-fold
iterate of `closureStep r` from `S`. -/
def closureIter (S : Finset α) : ℕ → Finset α
  | 0 => S
  | n + 1 => closureStep r (closureIter S n)

/-- For a decidable relation `r` on a finite type and an element `a`, the elements reached from
`a` by at most `Fintype.card α` steps of `r`. -/
def reachSet (a : α) : Finset α :=
  closureIter r {a} (Fintype.card α)

variable {r}

-- WITNESS: none (step of mem_reachSet_iff; a property of the decision procedure)
/-- For a decidable relation `r` on a finite type, every `Finset` `S` is contained in
`closureStep r S`. -/
theorem subset_closureStep (S : Finset α) : S ⊆ closureStep r S :=
  Finset.subset_union_left

-- WITNESS: none (step of mem_reachSet_iff; a property of the decision procedure)
/-- For a decidable relation `r` on a finite type, every element of the `n`-th iterate of
`closureStep r` from `{a}` is reached from `a` by `ReflTransGen r`. -/
theorem reflTransGen_of_mem_closureIter {a b : α} {n : ℕ} (h : b ∈ closureIter r {a} n) :
    ReflTransGen r a b := by
  induction n generalizing b with
  | zero =>
    rw [closureIter, Finset.mem_singleton] at h
    exact h ▸ .refl
  | succ n ih =>
    simp only [closureIter, closureStep, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at h
    rcases h with h | ⟨c, hc, hcb⟩
    · exact ih h
    · exact (ih hc).tail hcb

-- WITNESS: none (step of mem_reachSet_iff; a property of the decision procedure)
/-- For a decidable relation `r` on a finite type and a `Finset` `S`, the iterates of
`closureStep r` from `S` grow with the number of steps. -/
theorem closureIter_mono (S : Finset α) {m n : ℕ} (h : m ≤ n) :
    closureIter r S m ⊆ closureIter r S n := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (subset_closureStep _)

-- WITNESS: none (step of mem_reachSet_iff; a property of the decision procedure)
/-- For a decidable relation `r` on a finite type and a `Finset` `S`, once the `m`-th iterate of
`closureStep r` from `S` is a fixed point of `closureStep r`, every later iterate equals it. -/
theorem closureIter_eq_of_fixed (S : Finset α) {m : ℕ}
    (hm : closureStep r (closureIter r S m) = closureIter r S m) {n : ℕ} (hn : m ≤ n) :
    closureIter r S n = closureIter r S m := by
  induction hn with
  | refl => rfl
  | step _ ih => rw [closureIter, ih, hm]

-- WITNESS: none (step of mem_reachSet_iff; a property of the decision procedure)
/-- For a decidable relation `r` on a finite type and a `Finset` `S`, if none of the first `n`
iterates of `closureStep r` from `S` is a fixed point, the `n`-th iterate has at least
`S.card + n` elements. -/
theorem card_add_le_card_closureIter (S : Finset α) (n : ℕ)
    (h : ∀ m < n, closureStep r (closureIter r S m) ≠ closureIter r S m) :
    S.card + n ≤ (closureIter r S n).card := by
  induction n with
  | zero => simp [closureIter]
  | succ n ih =>
    have h1 := ih fun m hm => h m (by omega)
    have h2 : closureIter r S n ⊂ closureIter r S (n + 1) :=
      Finset.ssubset_iff_subset_ne.2 ⟨subset_closureStep _, (h n (by omega)).symm⟩
    have := Finset.card_lt_card h2
    omega

-- WITNESS: none (step of mem_reachSet_iff; a property of the decision procedure)
/-- For a decidable relation `r` on a finite type and an element `a`, `reachSet r a` is a fixed
point of `closureStep r`. -/
theorem closureStep_reachSet (a : α) : closureStep r (reachSet r a) = reachSet r a := by
  obtain ⟨m, hm, hfix⟩ : ∃ m < Fintype.card α,
      closureStep r (closureIter r {a} m) = closureIter r {a} m := by
    by_contra hall
    push Not at hall
    have h1 := card_add_le_card_closureIter {a} (Fintype.card α) hall
    have h2 := Finset.card_le_univ (closureIter r {a} (Fintype.card α))
    rw [Finset.card_singleton] at h1
    omega
  unfold reachSet
  rw [closureIter_eq_of_fixed _ hfix hm.le, hfix]

-- WITNESS: none (the decision procedure of IsAcyclic; witnessed through the rows that decide it)
/-- For a decidable relation `r` on a finite type with decidable equality and elements `a`, `b`,
`b ∈ reachSet r a` if and only if `ReflTransGen r a b`. -/
theorem mem_reachSet_iff {a b : α} : b ∈ reachSet r a ↔ ReflTransGen r a b := by
  refine ⟨reflTransGen_of_mem_closureIter, fun h => ?_⟩
  induction h with
  | refl => exact closureIter_mono {a} (Nat.zero_le _) (Finset.mem_singleton_self a)
  | tail _ hcd ih =>
    rw [← closureStep_reachSet]
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, _, ih, hcd⟩)

end Relation
