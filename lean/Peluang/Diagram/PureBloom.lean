/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.Tauto
public import Peluang.Diagram.BoxOrder
public import Peluang.Diagram.BoxSides

/-!
# Restrictions of a diagram, its pure-bloom version and d-separation

For a diagram `φ`, `φ.restrict s t vs` has the boxes `s`, the wires `t` and the global outputs `vs`,
with the ports and global inputs of `φ`. A marginal of `φ` is a restriction of `φ`. For a normalized
gs-monoidal string diagram `φ` and a list `l` with no repeats whose members are the wires of `φ`,
`{ φ with outs := l }` is a pure bloom, the pure-bloom version of `φ`. For a generalized causal
model `φ` whose global outputs are the union of `X`, `Y` and `Z`, with `Z` disjoint from `X` and
from `Y`: if `Z` d-separates `X` and `Y`, then `Z` d-separates some `X' ⊇ X` and `Y' ⊇ Y` in the
pure-bloom version, where `X'`, `Y'` and `Z` are pairwise disjoint and hold every wire
(Fritz–Klingler, arXiv:2207.05740 v3, Lemma 31 (p. 34)).

## Main definitions

* `CategoryTheory.GsDiagram.restrict` - the diagram with given boxes, wires and global outputs.

## Main results

* `CategoryTheory.GsDiagram.marginal_eq_restrict` - a marginal is a restriction.
* `CategoryTheory.GsDiagram.IsGsDiagram.isPureBloom_outs` - a normalized diagram with each wire as
  a global output is a pure bloom.
* `CategoryTheory.GsDiagram.dSeparates_marginal_iff` - d-separation in the marginal at
  `X ∪ Y ∪ Z`.
* `CategoryTheory.GsDiagram.DSeparates.exists_superset` - the form of Lemma 31 for a normalized
  diagram and any list of global outputs.
* `CategoryTheory.GsDiagram.IsCausalModel.exists_tripartition` - Lemma 31.

## References

* [Fritz, Klingler, *The d-separation criterion in categorical probability*][fritzklingler2022]
  (arXiv:2207.05740 v3), Def. 24, Lemma 31, footnote 11.
-/

@[expose] public section

namespace CategoryTheory

namespace GsDiagram

variable {W B : Type*}

/-! ### The restriction of a diagram -/

/-- For a diagram `φ`, a `Finset` `s` of boxes, a `Finset` `t` of wires and a list `vs` of wires,
the diagram with the boxes `s`, the wires `t`, the global outputs `vs`, and the ports and global
inputs of `φ`. -/
def restrict (φ : GsDiagram W B) (s : Finset B) (t : Finset W) (vs : List W) : GsDiagram W B :=
  { φ with wires := t, boxes := s, outs := vs }

variable [DecidableEq W] (φ : GsDiagram W B)

omit [DecidableEq W] in
-- WITNESS: none (step of interp_restrict; witnessed through it)
/-- For a diagram `φ` and `s ⊆ φ.boxes`, a list of boxes that is runnable from `ws` in
`φ.restrict s t vs` is runnable from `ws` in `φ`. -/
theorem Runnable.of_restrict {φ : GsDiagram W B} {s : Finset B} {t : Finset W} {vs : List W}
    (hs : s ⊆ φ.boxes) {ws : List W} {bs : List B} (h : (φ.restrict s t vs).Runnable ws bs) :
    φ.Runnable ws bs := by
  induction bs generalizing ws with
  | nil => trivial
  | cons b bs ih => exact ⟨hs h.1, h.2.1, ih h.2.2⟩

-- WITNESS: none (step of interp_restrict; witnessed through it)
/-- For gs-monoidal string diagrams `φ` and `φ.restrict s t vs` with `s ⊆ φ.boxes`, a box order of
`φ.restrict s t vs` is the start of a box order of `φ`. -/
theorem IsBoxOrder.exists_append_of_restrict {φ : GsDiagram W B} {s : Finset B} {t : Finset W}
    {vs : List W} (h : φ.IsGsDiagram) (hs : s ⊆ φ.boxes) {l₁ : List B}
    (h₁ : (φ.restrict s t vs).IsBoxOrder l₁) :
    ∃ l₂, φ.IsBoxOrder (l₁ ++ l₂) ∧ ∀ b ∈ l₂, b ∉ s := by
  classical
  obtain ⟨hn₁, hm₁, hr₁⟩ := h₁
  obtain ⟨bs, hbs⟩ := h.exists_isBoxOrder
  obtain ⟨l₂, hn₂, hm₂, hr₂⟩ := h.2.1.exists_runnable (φ.boxes \ s) Finset.sdiff_subset
    (φ.stateAfter φ.ins l₁) fun c hc w hw => by
      have hw' := hbs.mem_stateAfter h (h.1.1 c (Finset.mem_sdiff.1 hc).1 w hw)
      rcases List.mem_append.1 hw' with hi | hi
      · exact Or.inl (List.mem_append_left _ hi)
      · obtain ⟨b, hb, hi⟩ := List.mem_flatMap.1 hi
        by_cases hbs' : b ∈ s
        · exact Or.inl (List.mem_append_right _ (List.mem_flatMap.2 ⟨b, (hm₁ b).2 hbs', hi⟩))
        · exact Or.inr ⟨b, Finset.mem_sdiff.2 ⟨(hbs.2.1 b).1 hb, hbs'⟩, hi⟩
  have hd : ∀ b ∈ l₂, b ∉ s := fun b hb => (Finset.mem_sdiff.1 ((hm₂ b).1 hb)).2
  refine ⟨l₂, ⟨List.nodup_append.2 ⟨hn₁, hn₂, ?_⟩, fun b => ?_, runnable_append.2
    ⟨hr₁.of_restrict hs, hr₂⟩⟩, hd⟩
  · rintro a ha _ hb rfl
    exact hd a hb ((hm₁ a).1 ha)
  · rw [List.mem_append, hm₁, hm₂, Finset.mem_sdiff]
    change b ∈ s ∨ _ ↔ _
    have := @hs b
    tauto

/-! ### Every wire as a global output -/

-- WITNESS: none (step of IsCausalModel.displaysCondIndepAsym_interp; witnessed through it)
/-- For a gs-monoidal string diagram `φ` and a list `l` of wires of `φ`, `{ φ with outs := l }` is a
gs-monoidal string diagram. -/
theorem IsGsDiagram.outs {φ : GsDiagram W B} (h : φ.IsGsDiagram) {l : List W}
    (hl : ∀ v ∈ l, v ∈ φ.wires) : ({ φ with outs := l } : GsDiagram W B).IsGsDiagram :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, hl⟩, h.2.1, h.2.2⟩

-- WITNESS: none (step of IsCausalModel.displaysCondIndepAsym_interp; witnessed through it)
/-- For a normalized gs-monoidal string diagram `φ` and a list `l` with no repeats whose members are
the wires of `φ`, `{ φ with outs := l }` is a pure bloom. -/
theorem IsGsDiagram.isPureBloom_outs {φ : GsDiagram W B} (h : φ.IsGsDiagram) (hn : φ.IsNormalized)
    {l : List W} (hl : l.Nodup) (hw : l.toFinset = φ.wires) :
    ({ φ with outs := l } : GsDiagram W B).IsPureBloom := by
  have hm : ∀ v, v ∈ l ↔ v ∈ φ.wires := fun v => by rw [← hw, List.mem_toFinset]
  refine ⟨⟨h.outs fun v hv => (hm v).1 hv, fun b hb he => hn b hb fun w hwb => ?_, hl⟩, hw⟩
  exact absurd ((hm w).2 (h.1.2.1 b hb w hwb)) (he w hwb).1

/-! ### The shape of a marginal -/

-- WITNESS: none (step of IsCausalModel.displaysCondIndepAsym_interp; witnessed through it)
/-- For `n : ℕ` and a diagram `ψ`, `normalizeAux n ψ` has the global inputs of `ψ`. -/
theorem ins_normalizeAux (n : ℕ) (ψ : GsDiagram W B) : (normalizeAux n ψ).ins = ψ.ins := by
  induction n generalizing ψ with
  | zero => rfl
  | succ n ih =>
    by_cases hψ : ψ.IsNormalized
    · simp [normalizeAux, hψ]
    · simp only [normalizeAux, hψ, ↓reduceIte, ih]
      rfl

-- WITNESS: none (step of IsCausalModel.displaysCondIndepAsym_interp; witnessed through it)
/-- For a diagram `φ` and a `Finset` `Wk` of wires, `φ.marginal Wk` has the global inputs of
`φ`. -/
theorem ins_marginal (Wk : Finset W) : (φ.marginal Wk).ins = φ.ins := ins_normalizeAux _ _

-- WITNESS: none (step of IsCausalModel.displaysCondIndepAsym_interp; witnessed through it)
/-- For a diagram `φ` and a `Finset` `Wk` of wires, `φ.marginal Wk` is the restriction of `φ` to its
own boxes and wires, with the global outputs of `φ` in `Wk`. -/
theorem marginal_eq_restrict (Wk : Finset W) : φ.marginal Wk =
    φ.restrict (φ.marginal Wk).boxes (φ.marginal Wk).wires (φ.outs.filter (· ∈ Wk)) := by
  have key : ∀ (ψ : GsDiagram W B) (vs : List W), ψ.inp = φ.inp → ψ.out = φ.out → ψ.ins = φ.ins →
      ψ.outs = vs → ψ = φ.restrict ψ.boxes ψ.wires vs := by
    rintro ⟨_, _, _, _, _, _⟩ _ rfl rfl rfl rfl
    rfl
  obtain ⟨h₁, h₂, h₃, -⟩ := φ.marginal_data Wk
  exact key _ _ h₁ h₂ (φ.ins_marginal Wk) h₃

section DSeparates

variable {φ : GsDiagram W B} {X Y Z : Finset W}

/-! ### d-separation in the marginal -/

-- WITNESS: none (step of IsCausalModel.displaysCondIndepAsym_interp; witnessed through it)
/-- For a diagram `φ` and `Finset`s `X`, `Y`, `Z` of wires, `Z` d-separates `X` and `Y` in `φ` if
and only if it does in `φ.marginal (X ∪ Y ∪ Z)`. -/
theorem dSeparates_marginal_iff :
    (φ.marginal (X ∪ Y ∪ Z)).DSeparates X Y Z ↔ φ.DSeparates X Y Z := by
  have e : (φ.marginal (X ∪ Y ∪ Z)).marginal (X ∪ Y ∪ Z) = φ.marginal (X ∪ Y ∪ Z) :=
    marginal_eq_self (isNormalized_normalize _) fun w hw => by
      rw [outs_normalize] at hw
      simpa using (List.mem_filter.1 hw).2
  unfold DSeparates
  rw [e]

-- WITNESS: none (step of IsCausalModel.exists_tripartition; witnessed through it)
/-- For a diagram `φ` and `Finset`s `X' ⊆ X`, `Y' ⊆ Y` and `Z` of wires such that every global
output of `φ` in `X ∪ Y ∪ Z` is in `X' ∪ Y' ∪ Z`: if `Z` d-separates `X` and `Y`, then it
d-separates `X'` and `Y'`. -/
theorem DSeparates.mono (h : φ.DSeparates X Y Z) {X' Y' : Finset W} (hX : X' ⊆ X) (hY : Y' ⊆ Y)
    (ho : ∀ w ∈ φ.outs, w ∈ X ∪ Y ∪ Z → w ∈ X' ∪ Y' ∪ Z) : φ.DSeparates X' Y' Z := by
  have e : φ.marginal (X' ∪ Y' ∪ Z) = φ.marginal (X ∪ Y ∪ Z) := by
    unfold marginal
    rw [List.filter_congr fun w hw => decide_eq_decide.2 ⟨fun hs => ?_, ho w hw⟩]
    exact Finset.union_subset_union_left (Finset.union_subset_union hX hY) hs
  intro x hx y hy
  rw [e]
  exact h x (hX hx) y (hY hy)

/-! ### Lemma 31 -/

-- WITNESS: none (the form of IsCausalModel.exists_tripartition for a normalized diagram)
/-- For a normalized diagram `φ` and `Finset`s `X`, `Y`, `Z` of wires such that `X ∪ Y ∪ Z` holds
every global output of `φ` and `Z` is disjoint from `X` and from `Y`: if `Z` d-separates `X` and
`Y`, then there are pairwise disjoint `X' ⊇ X`, `Y' ⊇ Y` and `Z` that hold every wire of `φ`, such
that `Z` d-separates `X'` and `Y'` in `φ` with any list `l` as global outputs. -/
theorem DSeparates.exists_superset (hd : φ.DSeparates X Y Z) (hn : φ.IsNormalized)
    (ho : ∀ w ∈ φ.outs, w ∈ X ∪ Y ∪ Z) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (l : List W) :
    ∃ X' Y' : Finset W, X ⊆ X' ∧ Y ⊆ Y' ∧ φ.wires ⊆ X' ∪ Y' ∪ Z ∧ Disjoint X' Y' ∧
      Disjoint X' Z ∧ Disjoint Y' Z ∧ ({ φ with outs := l }).DSeparates X' Y' Z := by
  classical
  let R : W → Prop := fun w => ∃ x ∈ X, Relation.ReflTransGen (φ.cut Z).Adj x w
  have hR : ∀ x ∈ X, R x := fun x hx => ⟨x, hx, .refl⟩
  have hRY : ∀ w ∈ Y, ¬ R w := by
    rintro w hw ⟨x, hx, hp⟩
    refine hd x hx w hw ?_
    rwa [marginal_eq_self hn ho, uPath_iff_reflTransGen]
  have hRZ : ∀ w, R w → w ∉ Z := by
    rintro w ⟨x, hx, hp⟩
    rcases hp.cases_tail with rfl | ⟨c, -, b, -, -, hw⟩
    · exact Finset.disjoint_left.1 hXZ hx
    · exact (mem_ports_cut.1 hw).2
  have hX' : ∀ w ∈ X ∪ φ.wires.filter R, R w := fun w hw =>
    (Finset.mem_union.1 hw).elim (hR w) fun h => (Finset.mem_filter.1 h).2
  have hY' : ∀ w ∈ Y ∪ φ.wires.filter (fun w => ¬ R w ∧ w ∉ Z), ¬ R w ∧ w ∉ Z := fun w hw =>
    (Finset.mem_union.1 hw).elim (fun h => ⟨hRY w h, Finset.disjoint_left.1 hYZ h⟩)
      fun h => (Finset.mem_filter.1 h).2
  refine ⟨X ∪ φ.wires.filter R, Y ∪ φ.wires.filter (fun w => ¬ R w ∧ w ∉ Z),
    Finset.subset_union_left, Finset.subset_union_left, fun w hw => ?_,
    Finset.disjoint_left.2 fun w h h' => (hY' w h').1 (hX' w h),
    Finset.disjoint_left.2 fun w h => hRZ w (hX' w h),
    Finset.disjoint_left.2 fun w h => (hY' w h).2, fun x hx y hy hp => (hY' y hy).1 ?_⟩
  · simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · obtain ⟨x₀, hx₀, hp₀⟩ := hX' x hx
    refine ⟨x₀, hx₀, hp₀.trans ?_⟩
    rw [uPath_iff_reflTransGen] at hp
    refine Relation.ReflTransGen.mono (fun a c hac => ?_) x y hp
    obtain ⟨b, hb, h1, h2⟩ := hac
    obtain ⟨hi, ho', -, hbs⟩ := marginal_data { φ with outs := l }
      ((X ∪ φ.wires.filter R) ∪ (Y ∪ φ.wires.filter (fun w => ¬ R w ∧ w ∉ Z)) ∪ Z)
    rw [mem_ports_cut, hi, ho'] at h1 h2
    exact ⟨b, hbs hb, mem_ports_cut.2 h1, mem_ports_cut.2 h2⟩

/-- Fritz–Klingler, arXiv:2207.05740 v3, Lemma 31 (p. 34), for a generalized causal model `φ`,
`Finset`s `X`, `Y`, `Z` of wires whose union is the set of the global outputs of `φ`, with `Z`
disjoint from `X` and from `Y`, and a list `l` whose members are the wires of `φ`: if `Z`
d-separates `X` and `Y`, then there are pairwise disjoint `X' ⊇ X`, `Y' ⊇ Y` and `Z` whose union is
the set of the global outputs of `{ φ with outs := l }`, where `Z` d-separates `X'` and `Y'`. For an
`l` with no repeats, `{ φ with outs := l }` is a pure bloom (`IsGsDiagram.isPureBloom_outs`), the
pure-bloom version of the page, which copies each wire that is not an output (footnote 11) and names
no order of the wires; the statement also holds for an `l` that repeats a wire. The page has the
hypothesis `in(φ) ⊆ Y ∪ Z`, which the statement does not have. The statement has no
hypothesis that `X` and `Y` are disjoint, which follows from the d-separation; the page has a
tripartition. The conclusion says that `X'` and `Y'` exist; the proof on the page defines them by
the undirected paths of `Cut_Z(φ_pure-bloom)`. The d-separation is `DSeparates`, which is defined
for every diagram and every three `Finset`s of wires; the page has Def. 24 (p. 25), for three
disjoint sets of outputs of a generalized causal model. -/
theorem IsCausalModel.exists_tripartition (hφ : φ.IsCausalModel)
    (hp : X ∪ Y ∪ Z = φ.outs.toFinset) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hd : φ.DSeparates X Y Z) {l : List W} (hl : l.toFinset = φ.wires) :
    ∃ X' Y' : Finset W, X ⊆ X' ∧ Y ⊆ Y' ∧
      X' ∪ Y' ∪ Z = ({ φ with outs := l } : GsDiagram W B).outs.toFinset ∧ Disjoint X' Y' ∧
      Disjoint X' Z ∧ Disjoint Y' Z ∧ ({ φ with outs := l }).DSeparates X' Y' Z := by
  have hw : X ∪ Y ∪ Z ⊆ φ.wires := fun w hw =>
    hφ.1.1.2.2.2 w (List.mem_toFinset.1 (hp ▸ hw))
  obtain ⟨X', Y', hX, hY, hc, h1, h2, h3, h⟩ := hd.exists_superset hφ.2.1
    (fun w hw => hp ▸ List.mem_toFinset.2 hw) hXZ hYZ l
  have hs : φ.wires ⊆ X' ∩ φ.wires ∪ Y' ∩ φ.wires ∪ Z := fun w hw' => by
    have := hc hw'
    simp only [Finset.mem_union, Finset.mem_inter] at this ⊢
    tauto
  refine ⟨X' ∩ φ.wires, Y' ∩ φ.wires,
    Finset.subset_inter hX fun w h => hw (by simp [h]),
    Finset.subset_inter hY fun w h => hw (by simp [h]), ?_,
    h1.mono Finset.inter_subset_left Finset.inter_subset_left,
    h2.mono_left Finset.inter_subset_left, h3.mono_left Finset.inter_subset_left,
    h.mono Finset.inter_subset_left Finset.inter_subset_left fun w hw' _ =>
      hs (hl ▸ List.mem_toFinset.2 hw')⟩
  change _ = l.toFinset
  rw [hl]
  exact (Finset.union_subset (Finset.union_subset Finset.inter_subset_right
    Finset.inter_subset_right) (Finset.subset_union_right.trans hw)).antisymm hs

end DSeparates

end GsDiagram

end CategoryTheory
