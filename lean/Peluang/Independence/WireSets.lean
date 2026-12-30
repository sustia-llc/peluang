/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Tactic.Tauto
public import Peluang.Independence.Transitional

/-!
# Conditional independence on three sets of wires, and the step of a box

For a list `ws` of wires with objects in a copy-discard category and `Finset`s `X`, `Z`, `Y` of
wires, `sel3W ob ws X Z Y` selects from `wireTensor ob ws` the wires of `ws` in `X`, then those in
`Z`, then those in `Y`, each in the order of `ws`. A morphism `g : A ⟶ wireTensor ob ws` displays
`X ⊥ Y | Z` on `ws` when `g ≫ sel3W ob ws X Z Y` displays it in the sense of
`DisplaysCondIndepAsym` (Fritz–Klingler, arXiv:2207.05740 v3, Def. 20 (p. 24)). This file has the
two steps of the proof of Lemma 30: a step of a morphism that reads and makes wires of `Y ∪ Z`
keeps `X ⊥ Y | Z`, and with conditionals so does a step that reads and makes wires of `X ∪ Z`.

## Main definitions

* `CopyDiscardCategory.sel3W` - the selection of the wires in three `Finset`s from a list of wires.
* `CopyDiscardCategory.filterPos` - the positions in a list of wires of its wires in a `Finset`.
* `CopyDiscardCategory.pairStep` - the step of a morphism on a pair of selections.
* `CopyDiscardCategory.posSelIso` - the isomorphism between the tensors of two lists with no
  repeats and the same wires.

## Main results

* `CopyDiscardCategory.displaysCondIndepAsym_sel3W` - the identity of wires of `Y ∪ Z` displays
  `X ⊥ Y | Z`.
* `CopyDiscardCategory.displaysCondIndepAsym_boxStep_sel3W_right` - the step on the side of `Y`
  (Lemma 30, proof, case (ii) (p. 34)).
* `CopyDiscardCategory.displaysCondIndepAsym_boxStep_sel3W_left` - with conditionals, the step on
  the side of `X` (Lemma 30, proof, case (i) (p. 33), (p. 34)).
* `CopyDiscardCategory.displaysCondIndepAsym_boxStep_sel3W_left_of_forall_mem` - the step on the
  side of `X` that makes no wire of `Z`, with no conditionals.
* `CopyDiscardCategory.DisplaysCondIndepAsym.comp_posSel` - stability under a reordering of the
  list of wires.
* `CopyDiscardCategory.DisplaysCondIndepAsym.comp_copyPair_posSel` - from lists `lx`, `lz`, `ly`
  to wires of `lx ++ lz`, the wires of `lz`, and wires of `lz ++ ly`.
* `CopyDiscardCategory.DisplaysCondIndepAsym.displaysCondIndepAt` - the independence on `ws` gives
  `DisplaysCondIndepAt` at the positions `filterPos`.

## References

* [Fritz, Klingler, *The d-separation criterion in categorical probability*][fritzklingler2022]
  (arXiv:2207.05740 v3), Def. 15, Def. 20, Lemma 30.
-/

@[expose] public section

universe v u

namespace CategoryTheory

namespace CopyDiscardCategory

open MonoidalCategory ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

/-! ### `DisplaysCondIndepAsym` in the form of a pairing -/

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_right; witnessed through it)
/-- In a copy-discard category, `f : A ⟶ X ⊗ (Z ⊗ Y)` displays `X ⊥ Y | Z` if and only if
`f = b ≫ copyPair (projFst Z Y ≫ h) (𝟙 (Z ⊗ Y))` for some `b : A ⟶ Z ⊗ Y` and `h : Z ⟶ X`. -/
theorem displaysCondIndepAsym_iff_copyPair {A X Z Y : C} (f : A ⟶ X ⊗ (Z ⊗ Y)) :
    DisplaysCondIndepAsym f ↔
      ∃ (b : A ⟶ Z ⊗ Y) (h : Z ⟶ X), f = b ≫ copyPair (projFst Z Y ≫ h) (𝟙 (Z ⊗ Y)) := by
  unfold DisplaysCondIndepAsym
  simp only [copyPair_projFst_comp, tensorHom_id]

-- WITNESS: none (step of displaysCondIndepAsym_interpFrom_sel3W; witnessed through it)
/-- In a copy-discard category, for `g : A ⟶ S`, a deterministic `z : S ⟶ Z`, `y : S ⟶ Y` and
`h : Z ⟶ X`, `g ≫ copyPair (z ≫ h) (copyPair z y) : A ⟶ X ⊗ (Z ⊗ Y)` displays `X ⊥ Y | Z`. -/
theorem displaysCondIndepAsym_comp_copyPair {A S X Z Y : C} (g : A ⟶ S) (z : S ⟶ Z)
    [Deterministic z] (y : S ⟶ Y) (h : Z ⟶ X) :
    DisplaysCondIndepAsym (g ≫ copyPair (z ≫ h) (copyPair z y)) := by
  refine ⟨g ≫ copyPair z y, h, ?_⟩
  have e : copyPair z y ≫ Δ[Z] ▷ Y = copyPair (copyPair z z) y := by
    rw [copyPair_comp_whiskerRight, Deterministic.copy_natural]
    rfl
  rw [Category.assoc, reassoc_of% e, copyPair_assoc_assoc, copyPair_comp_whiskerRight]

-- WITNESS: none (step of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- In a copy-discard category, for `f : A ⟶ X ⊗ (Z ⊗ Y)` that displays `X ⊥ Y | Z` and any
`k : A' ⟶ A`, `k ≫ f` displays `X ⊥ Y | Z`. -/
theorem DisplaysCondIndepAsym.precomp {A A' X Z Y : C} {f : A ⟶ X ⊗ (Z ⊗ Y)}
    (hf : DisplaysCondIndepAsym f) (k : A' ⟶ A) : DisplaysCondIndepAsym (k ≫ f) := by
  obtain ⟨b, h, rfl⟩ := hf
  exact ⟨k ≫ b, h, by simp only [Category.assoc]⟩

-- WITNESS: none (step of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- In a copy-discard category, for `f : A ⟶ X ⊗ (Z ⊗ Y)` that displays `X ⊥ Y | Z`, any
`k : A' ⟶ A`, `p : X ⟶ X'` and `q : Y ⟶ Y'`, and an isomorphism `r : Z ≅ Z'` with `r.hom`
deterministic, `k ≫ f ≫ (p ⊗ₘ (r.hom ⊗ₘ q))` displays `X' ⊥ Y' | Z'`. -/
theorem DisplaysCondIndepAsym.comp_tensorHom_iso {A A' X Z Y X' Z' Y' : C}
    {f : A ⟶ X ⊗ (Z ⊗ Y)} (hf : DisplaysCondIndepAsym f) (k : A' ⟶ A) (p : X ⟶ X')
    (r : Z ≅ Z') [Deterministic r.hom] (q : Y ⟶ Y') :
    DisplaysCondIndepAsym (k ≫ f ≫ (p ⊗ₘ (r.hom ⊗ₘ q))) := by
  have e : k ≫ f ≫ (p ⊗ₘ (r.hom ⊗ₘ q)) =
      ((k ≫ f) ≫ (p ⊗ₘ (Z ◁ q))) ≫ X' ◁ (r.hom ▷ Y') := by
    simp only [Category.assoc]
    rw [← id_tensorHom X', tensorHom_comp_tensorHom, Category.comp_id, ← tensorHom_def']
  rw [e]
  exact ((hf.precomp k).comp_tensorHom p q).comp_whiskerLeft_iso r

-- WITNESS: none (step of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- In a copy-discard category, for `f : A ⟶ X ⊗ (Z ⊗ Y)` and isomorphisms `k : A' ≅ A`,
`p : X ≅ X'`, `r : Z ≅ Z'` and `q : Y ≅ Y'` with `r.hom` deterministic,
`k.hom ≫ f ≫ (p.hom ⊗ₘ (r.hom ⊗ₘ q.hom))` displays `X' ⊥ Y' | Z'` if and only if `f` displays
`X ⊥ Y | Z`. -/
theorem displaysCondIndepAsym_iso_comp_iff {A A' X Z Y X' Z' Y' : C} (k : A' ≅ A) (p : X ≅ X')
    (r : Z ≅ Z') [Deterministic r.hom] (q : Y ≅ Y') (f : A ⟶ X ⊗ (Z ⊗ Y)) :
    DisplaysCondIndepAsym (k.hom ≫ f ≫ (p.hom ⊗ₘ (r.hom ⊗ₘ q.hom))) ↔
      DisplaysCondIndepAsym f := by
  refine ⟨fun h => ?_, fun h => h.comp_tensorHom_iso k.hom p.hom r q.hom⟩
  have : Deterministic r.symm.hom := inferInstanceAs (Deterministic r.inv)
  have h' := h.comp_tensorHom_iso k.inv p.inv r.symm q.inv
  simpa using h'

-- WITNESS: none (step of Compatible.displaysCondIndepAt_of_dSeparates; witnessed through it)
/-- In a copy-discard category, for `f : A ⟶ X ⊗ (Z ⊗ Y)` that displays `X ⊥ Y | Z` and
equalities `X = X'`, `Z = Z'` and `Y = Y'` of objects, `f` followed by the three `eqToHom`
displays `X' ⊥ Y' | Z'`. -/
theorem DisplaysCondIndepAsym.comp_eqToHom {A X Z Y X' Z' Y' : C} {f : A ⟶ X ⊗ (Z ⊗ Y)}
    (hf : DisplaysCondIndepAsym f) (hX : X = X') (hZ : Z = Z') (hY : Y = Y') :
    DisplaysCondIndepAsym (f ≫ (eqToHom hX ⊗ₘ (eqToHom hZ ⊗ₘ eqToHom hY))) := by
  subst hX hZ hY
  simpa using hf

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_right; witnessed through it)
/-- In a copy-discard category, for `f : A ⟶ X ⊗ (Z ⊗ Y)` that displays `X ⊥ Y | Z`, and
`j : Z ⊗ Y ⟶ Z' ⊗ Y'` and `q : Z' ⟶ Z` with
`j ≫ copyPair (projFst Z' Y' ≫ q) (𝟙 _) = copyPair (projFst Z Y) j`,
`f ≫ X ◁ j : A ⟶ X ⊗ (Z' ⊗ Y')` displays `X ⊥ Y' | Z'`. -/
theorem DisplaysCondIndepAsym.comp_whiskerLeft_of_peel {A X Z Y Z' Y' : C}
    {f : A ⟶ X ⊗ (Z ⊗ Y)} (hf : DisplaysCondIndepAsym f) (j : Z ⊗ Y ⟶ Z' ⊗ Y') (q : Z' ⟶ Z)
    (hj : j ≫ copyPair (projFst Z' Y' ≫ q) (𝟙 (Z' ⊗ Y')) = copyPair (projFst Z Y) j) :
    DisplaysCondIndepAsym (f ≫ X ◁ j) := by
  rw [displaysCondIndepAsym_iff_copyPair] at hf ⊢
  obtain ⟨b, h, rfl⟩ := hf
  refine ⟨b ≫ j, q ≫ h, ?_⟩
  have e : copyPair (projFst Z' Y' ≫ q ≫ h) (𝟙 (Z' ⊗ Y')) =
      copyPair (projFst Z' Y' ≫ q) (𝟙 (Z' ⊗ Y')) ≫ h ▷ (Z' ⊗ Y') := by
    rw [copyPair_comp_whiskerRight, Category.assoc]
  rw [e]
  simp only [Category.assoc]
  rw [reassoc_of% hj, copyPair_comp_whiskerRight, copyPair_comp_whiskerLeft, Category.id_comp]

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_left; witnessed through it)
/-- In a copy-discard category, for `f : A ⟶ X ⊗ (Z ⊗ Y)` that displays `X ⊥ Y | Z` and
`n : X ⊗ Z ⟶ X' ⊗ Z'` such that, for each `h : Z ⟶ X`, `copyPair h (𝟙 Z) ≫ n` is
`l ≫ copyPair r (𝟙 Z')` for some `l : Z ⟶ Z'` and `r : Z' ⟶ X'`,
`f ≫ (α_ X Z Y).inv ≫ n ▷ Y ≫ (α_ X' Z' Y).hom : A ⟶ X' ⊗ (Z' ⊗ Y)` displays `X' ⊥ Y | Z'`. -/
theorem DisplaysCondIndepAsym.comp_whiskerRight_of_factor {A X Z Y X' Z' : C}
    {f : A ⟶ X ⊗ (Z ⊗ Y)} (hf : DisplaysCondIndepAsym f) (n : X ⊗ Z ⟶ X' ⊗ Z')
    (hn : ∀ h : Z ⟶ X, ∃ (l : Z ⟶ Z') (r : Z' ⟶ X'),
      copyPair h (𝟙 Z) ≫ n = l ≫ copyPair r (𝟙 Z')) :
    DisplaysCondIndepAsym (f ≫ (α_ X Z Y).inv ≫ n ▷ Y ≫ (α_ X' Z' Y).hom) := by
  obtain ⟨b, h, rfl⟩ := hf
  obtain ⟨l, r, e⟩ := hn h
  refine ⟨b ≫ l ▷ Y, r, ?_⟩
  have e' : Δ[Z] ≫ h ▷ Z ≫ n = l ≫ Δ[Z'] ≫ r ▷ Z' := by
    simpa only [copyPair, tensorHom_id, Category.assoc] using e
  calc (b ≫ Δ[Z] ▷ Y ≫ (α_ Z Z Y).hom ≫ h ▷ (Z ⊗ Y)) ≫ (α_ X Z Y).inv ≫ n ▷ Y ≫
        (α_ X' Z' Y).hom
      = b ≫ (Δ[Z] ≫ h ▷ Z ≫ n) ▷ Y ≫ (α_ X' Z' Y).hom := by monoidal
    _ = b ≫ (l ≫ Δ[Z'] ≫ r ▷ Z') ▷ Y ≫ (α_ X' Z' Y).hom := by rw [e']
    _ = (b ≫ l ▷ Y) ≫ Δ[Z'] ▷ Y ≫ (α_ Z' Z' Y).hom ≫ r ▷ (Z' ⊗ Y) := by monoidal

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_left; witnessed through it)
/-- In a copy-discard category, for `n : X ⊗ Z ⟶ X' ⊗ Z` with
`n ≫ copyPair (projSnd X' Z) (𝟙 _) = copyPair (projSnd X Z) n` and `h : Z ⟶ X`,
`copyPair h (𝟙 Z) ≫ n` is `l ≫ copyPair r (𝟙 Z)` for some `l : Z ⟶ Z` and `r : Z ⟶ X'`. -/
theorem exists_comp_copyPair_of_snd {X Z X' : C} (n : X ⊗ Z ⟶ X' ⊗ Z)
    (hn : n ≫ copyPair (projSnd X' Z) (𝟙 (X' ⊗ Z)) = copyPair (projSnd X Z) n) (h : Z ⟶ X) :
    ∃ (l : Z ⟶ Z) (r : Z ⟶ X'), copyPair h (𝟙 Z) ≫ n = l ≫ copyPair r (𝟙 Z) := by
  have e : n = copyPair (n ≫ projFst X' Z) (projSnd X Z) := by
    calc n = n ≫ copyPair (projSnd X' Z) (𝟙 _) ≫ _ ◁ projFst X' Z ≫ (β_ _ _).hom := by
          rw [copyPair_comp_whiskerLeft_assoc, copyPair_comp_braiding, Category.id_comp,
            copyPair_projFst_projSnd, Category.comp_id]
      _ = copyPair (projSnd X Z) n ≫ _ ◁ projFst X' Z ≫ (β_ _ _).hom := by rw [reassoc_of% hn]
      _ = _ := by rw [copyPair_comp_whiskerLeft_assoc, copyPair_comp_braiding]
  have hp := copyPair_id_right_comp_copyPair_projSnd h (𝟙 Z) (n ≫ projFst X' Z)
  rw [Category.comp_id] at hp
  refine ⟨𝟙 Z, copyPair h (𝟙 Z) ≫ n ≫ projFst X' Z, ?_⟩
  rw [Category.id_comp, ← hp, ← e]

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_left; witnessed through it)
/-- In a copy-discard category with conditionals, for `n : X ⊗ Z ⟶ X' ⊗ Z'` and `q : Z' ⟶ Z`
with `n ≫ copyPair (projSnd X' Z' ≫ q) (𝟙 _) = copyPair (projSnd X Z) n`, and `h : Z ⟶ X`,
`copyPair h (𝟙 Z) ≫ n` is `l ≫ copyPair r (𝟙 Z')` for some `l : Z ⟶ Z'` and `r : Z' ⟶ X'`. -/
theorem exists_comp_copyPair_of_hasConditionals [HasConditionals C] {X Z X' Z' : C}
    (n : X ⊗ Z ⟶ X' ⊗ Z') (q : Z' ⟶ Z)
    (hn : n ≫ copyPair (projSnd X' Z' ≫ q) (𝟙 (X' ⊗ Z')) = copyPair (projSnd X Z) n)
    (h : Z ⟶ X) :
    ∃ (l : Z ⟶ Z') (r : Z' ⟶ X'), copyPair h (𝟙 Z) ≫ n = l ≫ copyPair r (𝟙 Z') := by
  obtain ⟨r, hr⟩ :=
    HasConditionals.exists_isConditional (copyPair h (𝟙 Z) ≫ n ≫ (β_ X' Z').hom)
  have hm : marginalFst (copyPair h (𝟙 Z) ≫ n ≫ (β_ X' Z').hom) =
      copyPair h (𝟙 Z) ≫ n ≫ projSnd X' Z' := by
    change (copyPair h (𝟙 Z) ≫ n ≫ (β_ X' Z').hom) ≫ projFst Z' X' = _
    rw [Category.assoc, Category.assoc, braiding_hom_comp_projFst]
  have hn' : n ≫ copyPair (projSnd X' Z') (projSnd X' Z' ≫ q) =
      copyPair (n ≫ projSnd X' Z') (projSnd X Z) := by
    calc n ≫ copyPair (projSnd X' Z') (projSnd X' Z' ≫ q)
        = n ≫ copyPair (projSnd X' Z' ≫ q) (𝟙 _) ≫ _ ◁ projSnd X' Z' ≫ (β_ _ _).hom := by
          rw [copyPair_comp_whiskerLeft_assoc, copyPair_comp_braiding, Category.id_comp]
      _ = copyPair (projSnd X Z) n ≫ _ ◁ projSnd X' Z' ≫ (β_ _ _).hom := by
          rw [reassoc_of% hn]
      _ = _ := by rw [copyPair_comp_whiskerLeft_assoc, copyPair_comp_braiding]
  have hp := copyPair_id_right_comp_copyPair_projSnd h (𝟙 Z) (n ≫ projSnd X' Z')
  rw [Category.comp_id] at hp
  have hs : copyPair (copyPair h (𝟙 Z) ≫ n ≫ projSnd X' Z') (𝟙 Z) =
      (copyPair h (𝟙 Z) ≫ n ≫ projSnd X' Z') ≫ copyPair (𝟙 Z') q := by
    rw [Category.assoc, Category.assoc, comp_copyPair (projSnd X' Z'), Category.comp_id, hn',
      hp]
  have e2 : copyPair (projFst Z' Z) r = Δ[Z'] ▷ Z ≫ (α_ Z' Z' Z).hom ≫ Z' ◁ r := by
    have := copyPair_projFst_comp (𝟙 Z') r
    rwa [Category.comp_id, id_tensorHom] at this
  have e3 : copyPair (copyPair h (𝟙 Z) ≫ n ≫ projSnd X' Z') (𝟙 Z) =
      Δ[Z] ≫ (copyPair h (𝟙 Z) ≫ n ≫ projSnd X' Z') ▷ Z := by
    rw [copyPair.eq_1 (copyPair h (𝟙 Z) ≫ n ≫ projSnd X' Z'), tensorHom_id]
  have hc : copyPair h (𝟙 Z) ≫ n ≫ (β_ X' Z').hom =
      copyPair (copyPair h (𝟙 Z) ≫ n ≫ projSnd X' Z') (𝟙 Z) ≫ copyPair (projFst Z' Z) r := by
    unfold IsConditional at hr
    rw [hm] at hr
    rw [e2, e3, Category.assoc]
    exact hr
  have hq := copyPair_id_comp_copyPair_projFst q (𝟙 Z') r
  rw [Category.comp_id] at hq
  refine ⟨copyPair h (𝟙 Z) ≫ n ≫ projSnd X' Z', copyPair (𝟙 Z') q ≫ r, ?_⟩
  rw [← cancel_mono (β_ X' Z').hom]
  simp only [Category.assoc]
  rw [copyPair_comp_braiding, hc, hs]
  simp only [Category.assoc]
  rw [hq]

section Wires

variable {W : Type*} [DecidableEq W] (ob : W → C)

/-! ### The selection of the wires in three sets -/

/-- For a list `ws` of wires with objects in a copy-discard category and `Finset`s `X`, `Z`, `Y`
of wires, the morphism from `wireTensor ob ws` to the tensor of the wires of `ws` in `X`, then of
those in `Z`, then of those in `Y`, each in the order of `ws`: the pairing of the three
selections. -/
def sel3W (ws : List W) (X Z Y : Finset W) :
    wireTensor ob ws ⟶ wireTensor ob (ws.filter (· ∈ X)) ⊗
      (wireTensor ob (ws.filter (· ∈ Z)) ⊗ wireTensor ob (ws.filter (· ∈ Y))) :=
  copyPair (posSel ob fun _ h => List.mem_of_mem_filter h)
    (copyPair (posSel ob fun _ h => List.mem_of_mem_filter h)
      (posSel ob fun _ h => List.mem_of_mem_filter h))

/-- For a list `ws` of wires, a `Finset` `S` of wires and `n : ℕ` with `n = ws.length`, the
positions, as members of `Fin n`, of the first occurrences in `ws` of the wires of `ws` in `S`, in
the order of `ws`. -/
def filterPos (ws : List W) (S : Finset W) {n : ℕ} (h : n = ws.length) : List (Fin n) :=
  (wirePos ws (ws.filter (· ∈ S)) fun _ hv => List.mem_of_mem_filter hv).map (Fin.cast h.symm)

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_right; a list identity)
/-- For a list `ws ++ us` of wires with no repeats and disjoint `Finset`s `P`, `Q` of wires, the
wires of `ws` in `P`, then those in `Q`, then `us`, is a list with no repeats. -/
theorem nodup_filter_append_filter_append {ws us : List W} {P Q : Finset W}
    (hn : (ws ++ us).Nodup) (hPQ : Disjoint P Q) :
    ((ws.filter (· ∈ P) ++ ws.filter (· ∈ Q)) ++ us).Nodup := by
  obtain ⟨h₁, h₂, h₃⟩ := List.nodup_append.1 hn
  refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨h₁.filter _, h₁.filter _, ?_⟩, h₂, ?_⟩
  · intro a ha b hb e
    subst e
    exact Finset.disjoint_left.1 hPQ (by simpa using (List.mem_filter.1 ha).2)
      (by simpa using (List.mem_filter.1 hb).2)
  · intro a ha b hb
    refine h₃ a ?_ b hb
    simp only [List.mem_append, List.mem_filter] at ha
    tauto

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_right; a list identity)
/-- For a wire `v` of a list `ws` that lies in the union of `Finset`s `P` and `Q`, `v` is among
the wires of `ws` in `P` followed by those in `Q`. -/
theorem mem_filter_append_filter {ws : List W} {P Q : Finset W} {v : W} (hv : v ∈ ws)
    (h : v ∈ P ∪ Q) : v ∈ ws.filter (· ∈ P) ++ ws.filter (· ∈ Q) := by
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  exact (Finset.mem_union.1 h).imp (And.intro hv) (And.intro hv)

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_right; a list identity)
/-- For lists `ws`, `us` of wires and `Finset`s `P`, `Q` of wires, a wire of `ws ++ us` in `P` is
among the wires of `ws` in `P`, those in `Q`, and `us`. -/
theorem mem_append_of_mem_filter_left {ws us : List W} {P : Finset W} (Q : Finset W) {v : W}
    (hv : v ∈ (ws ++ us).filter (· ∈ P)) :
    v ∈ (ws.filter (· ∈ P) ++ ws.filter (· ∈ Q)) ++ us := by
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hv ⊢
  tauto

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_right; a list identity)
/-- For lists `ws`, `us` of wires and `Finset`s `P`, `Q` of wires, a wire of `ws ++ us` in `Q` is
among the wires of `ws` in `P`, those in `Q`, and `us`. -/
theorem mem_append_of_mem_filter_right {ws us : List W} (P : Finset W) {Q : Finset W} {v : W}
    (hv : v ∈ (ws ++ us).filter (· ∈ Q)) :
    v ∈ (ws.filter (· ∈ P) ++ ws.filter (· ∈ Q)) ++ us := by
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at hv ⊢
  tauto

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_right; a list identity)
/-- For a list `us` of wires in the union of `Finset`s `P` and `Q`, each disjoint from a `Finset`
`R`, no wire of `us` is in `R`. -/
theorem filter_eq_nil_of_disjoint {us : List W} {P Q R : Finset W}
    (hu : ∀ v ∈ us, v ∈ P ∪ Q) (hP : Disjoint R P) (hQ : Disjoint R Q) :
    us.filter (· ∈ R) = [] := by
  refine List.filter_eq_nil_iff.2 fun a ha hr => ?_
  have hr' : a ∈ R := of_decide_eq_true hr
  rcases Finset.mem_union.1 (hu a ha) with h | h
  · exact Finset.disjoint_left.1 hP hr' h
  · exact Finset.disjoint_left.1 hQ hr' h

/-! ### The step of a box on a pair of selections -/

/-- For lists `ps`, `qs` of wires with objects in a copy-discard category, a morphism
`m : wireTensor ob rs ⟶ wireTensor ob us` that reads wires `rs` of `ps ++ qs`, and wires `ps'`,
`qs'` of `(ps ++ qs) ++ us`, the morphism
`wireTensor ob ps ⊗ wireTensor ob qs ⟶ wireTensor ob ps' ⊗ wireTensor ob qs'`: the step of `m`
from `ps ++ qs`, followed by the pairing of the selections of `ps'` and `qs'`. -/
def pairStep {ps qs rs us ps' qs' : List W} (m : wireTensor ob rs ⟶ wireTensor ob us)
    (hr : ∀ v ∈ rs, v ∈ ps ++ qs) (hp' : ∀ v ∈ ps', v ∈ (ps ++ qs) ++ us)
    (hq' : ∀ v ∈ qs', v ∈ (ps ++ qs) ++ us) :
    wireTensor ob ps ⊗ wireTensor ob qs ⟶ wireTensor ob ps' ⊗ wireTensor ob qs' :=
  (wireAppend ob ps qs).inv ≫ boxStep ob (posSel ob hr ≫ m) ≫
    copyPair (posSel ob hp') (posSel ob hq')

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_right; witnessed through it)
/-- For wires `ps`, `qs` of `ws` and new wires `us`, with objects in a copy-discard category and
with no repeats in `ws ++ us` and in `(ps ++ qs) ++ us`, the step from `ws` of a morphism `m` that
reads wires `rs` of `ps ++ qs`, followed by the pairing of the selections of `ps'` and `qs'`, is
the pairing of the selections of `ps` and `qs` followed by `pairStep`. -/
theorem boxStep_comp_copyPair_posSel {ws ps qs rs us ps' qs' : List W} (hn : (ws ++ us).Nodup)
    (hn' : ((ps ++ qs) ++ us).Nodup) (m : wireTensor ob rs ⟶ wireTensor ob us)
    (hrs : ∀ v ∈ rs, v ∈ ws) (hr : ∀ v ∈ rs, v ∈ ps ++ qs) (hp : ∀ v ∈ ps, v ∈ ws)
    (hq : ∀ v ∈ qs, v ∈ ws) (hp' : ∀ v ∈ ps', v ∈ (ps ++ qs) ++ us)
    (hq' : ∀ v ∈ qs', v ∈ (ps ++ qs) ++ us) (hp'' : ∀ v ∈ ps', v ∈ ws ++ us)
    (hq'' : ∀ v ∈ qs', v ∈ ws ++ us) :
    boxStep ob (posSel ob hrs ≫ m) ≫ copyPair (posSel ob hp'') (posSel ob hq'') =
      copyPair (posSel ob hp) (posSel ob hq) ≫ pairStep ob m hr hp' hq' := by
  have hpq : ∀ v ∈ ps ++ qs, v ∈ ws := fun v hv => (List.mem_append.1 hv).elim (hp v) (hq v)
  have h' : ∀ v ∈ (ps ++ qs) ++ us, v ∈ ws ++ us := fun v hv =>
    List.mem_append.2 ((List.mem_append.1 hv).imp_left (hpq v))
  have e : copyPair (posSel ob hp) (posSel ob hq) ≫ (wireAppend ob ps qs).inv = posSel ob hpq :=
    (posSel_append ob hn.of_append_left hn'.of_append_left hp hq hpq).symm
  unfold pairStep
  rw [reassoc_of% e, reassoc_of% posSel_comp_boxStep ob hn hn' hpq h' (posSel ob hr ≫ m),
    reassoc_of% posSel_comp_posSel ob hn.of_append_left hpq hr hrs, comp_copyPair (posSel ob h'),
    posSel_comp_posSel ob hn h' hp' hp'', posSel_comp_posSel ob hn h' hq' hq'']

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_right; witnessed through it)
/-- For lists `ps`, `qs`, `us` of wires with objects in a copy-discard category and no repeats in
`(ps ++ qs) ++ us`, and a morphism `t` out of `wireTensor ob ps' ⊗ wireTensor ob qs'` that
after the pairing of the selections of `ps'` and `qs'` is the selection of wires `vs` of
`ps ++ qs`: `pairStep` followed by the pairing of `t` and the identity is the pairing of the
selection of `vs` from `wireTensor ob ps ⊗ wireTensor ob qs` and `pairStep`. -/
theorem pairStep_comp_copyPair {ps qs rs us ps' qs' vs : List W}
    (hn' : ((ps ++ qs) ++ us).Nodup) (m : wireTensor ob rs ⟶ wireTensor ob us)
    (hr : ∀ v ∈ rs, v ∈ ps ++ qs) (hp' : ∀ v ∈ ps', v ∈ (ps ++ qs) ++ us)
    (hq' : ∀ v ∈ qs', v ∈ (ps ++ qs) ++ us) (hv : ∀ v ∈ vs, v ∈ ps ++ qs)
    (hv' : ∀ v ∈ vs, v ∈ (ps ++ qs) ++ us)
    (t : wireTensor ob ps' ⊗ wireTensor ob qs' ⟶ wireTensor ob vs)
    (ht : copyPair (posSel ob hp') (posSel ob hq') ≫ t = posSel ob hv') :
    pairStep ob m hr hp' hq' ≫ copyPair t (𝟙 _) =
      copyPair ((wireAppend ob ps qs).inv ≫ posSel ob hv) (pairStep ob m hr hp' hq') := by
  unfold pairStep
  rw [Category.assoc, Category.assoc, comp_copyPair (copyPair (posSel ob hp') (posSel ob hq')),
    ht, Category.comp_id, posSel_append_left ob hn' hv hv', boxStep_comp_copyPair,
    comp_copyPair (wireAppend ob ps qs).inv]

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_right; witnessed through it)
/-- For lists `ps`, `qs`, `us` of wires with objects in a copy-discard category and no repeats in
`(ps ++ qs) ++ us`, and `ps'` that holds each wire of `ps`: `pairStep` followed by the pairing of
the selection of `ps` from its first output and the identity is the pairing of the first
projection and `pairStep`. -/
theorem pairStep_comp_copyPair_projFst {ps qs rs us ps' qs' : List W}
    (hn' : ((ps ++ qs) ++ us).Nodup) (m : wireTensor ob rs ⟶ wireTensor ob us)
    (hr : ∀ v ∈ rs, v ∈ ps ++ qs) (hp' : ∀ v ∈ ps', v ∈ (ps ++ qs) ++ us)
    (hq' : ∀ v ∈ qs', v ∈ (ps ++ qs) ++ us) (hpp : ∀ v ∈ ps, v ∈ ps') :
    pairStep ob m hr hp' hq' ≫ copyPair (projFst _ _ ≫ posSel ob hpp) (𝟙 _) =
      copyPair (projFst _ _) (pairStep ob m hr hp' hq') := by
  have hl : ∀ v ∈ ps, v ∈ ps ++ qs := fun v hv => List.mem_append_left _ hv
  have hl' : ∀ v ∈ ps, v ∈ (ps ++ qs) ++ us := fun v hv => List.mem_append_left _ (hl v hv)
  have ht : copyPair (posSel ob hp') (posSel ob hq') ≫ projFst _ _ ≫ posSel ob hpp =
      posSel ob hl' := by
    rw [← Category.assoc, copyPair_comp_projFst, posSel_comp_posSel ob hn' hp' hpp hl']
  rw [pairStep_comp_copyPair ob hn' m hr hp' hq' hl hl' _ ht,
    posSel_append_left ob hn'.of_append_left (fun _ => id) hl, Iso.inv_hom_id_assoc,
    posSel_self ob ps hn'.of_append_left.of_append_left, Category.comp_id]

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_left; witnessed through it)
/-- For lists `ps`, `qs`, `us` of wires with objects in a copy-discard category and no repeats in
`(ps ++ qs) ++ us`, and `qs'` that holds each wire of `qs`: `pairStep` followed by the pairing of
the selection of `qs` from its second output and the identity is the pairing of the second
projection and `pairStep`. -/
theorem pairStep_comp_copyPair_projSnd {ps qs rs us ps' qs' : List W}
    (hn' : ((ps ++ qs) ++ us).Nodup) (m : wireTensor ob rs ⟶ wireTensor ob us)
    (hr : ∀ v ∈ rs, v ∈ ps ++ qs) (hp' : ∀ v ∈ ps', v ∈ (ps ++ qs) ++ us)
    (hq' : ∀ v ∈ qs', v ∈ (ps ++ qs) ++ us) (hqq : ∀ v ∈ qs, v ∈ qs') :
    pairStep ob m hr hp' hq' ≫ copyPair (projSnd _ _ ≫ posSel ob hqq) (𝟙 _) =
      copyPair (projSnd _ _) (pairStep ob m hr hp' hq') := by
  have hl : ∀ v ∈ qs, v ∈ ps ++ qs := fun v hv => List.mem_append_right _ hv
  have hl' : ∀ v ∈ qs, v ∈ (ps ++ qs) ++ us := fun v hv => List.mem_append_left _ (hl v hv)
  have ht : copyPair (posSel ob hp') (posSel ob hq') ≫ projSnd _ _ ≫ posSel ob hqq =
      posSel ob hl' := by
    rw [← Category.assoc, copyPair_comp_projSnd, posSel_comp_posSel ob hn' hq' hqq hl']
  rw [pairStep_comp_copyPair ob hn' m hr hp' hq' hl hl' _ ht,
    posSel_append_right ob hn'.of_append_left (fun _ => id) hl, Iso.inv_hom_id_assoc,
    posSel_self ob qs hn'.of_append_left.of_append_right, Category.comp_id]

-- WITNESS: none (step of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- For lists `ws`, `zs` and `xs` of wires with no repeats in `ws ++ (zs ++ xs)`, with objects in
a copy-discard category, and `f : wireTensor ob ws ⟶ wireTensor ob (zs ++ xs)`, the step of `f`
followed by the pairing of the selections of `xs`, of `ws ++ zs` and of no wire is
`copyPair (𝟙 _) f` with the two factors of `wireTensor ob (zs ++ xs)` exchanged, followed by
`tensorLeftComm`, the inverse of `wireAppend ob ws zs` and the inverse of the right unitor. -/
theorem boxStep_comp_copyPair_posSel_nil {ws zs xs : List W} (hn : (ws ++ (zs ++ xs)).Nodup)
    (f : wireTensor ob ws ⟶ wireTensor ob (zs ++ xs)) (hx' : ∀ v ∈ xs, v ∈ ws ++ (zs ++ xs))
    (hz' : ∀ v ∈ ws ++ zs, v ∈ ws ++ (zs ++ xs))
    (hy' : ∀ v ∈ ([] : List W), v ∈ ws ++ (zs ++ xs)) :
    boxStep ob f ≫ copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy')) =
      copyPair (𝟙 _) (f ≫ (wireAppend ob zs xs).hom ≫ (β_ _ _).hom) ≫
        (tensorLeftComm _ _ _).hom ≫ _ ◁ ((wireAppend ob ws zs).inv ≫ (ρ_ _).inv) := by
  have hzx : (zs ++ xs).Nodup := hn.of_append_right
  have hnz : (ws ++ zs).Nodup := hn.sublist ((List.sublist_append_left zs xs).append_left ws)
  have e₁ : posSel ob hx' = (wireAppend ob ws (zs ++ xs)).hom ≫ projSnd _ _ ≫
      (wireAppend ob zs xs).hom ≫ projSnd _ _ := by
    rw [posSel_append_right ob hn (fun v hv => List.mem_append_right _ hv) hx',
      posSel_append_right ob hzx (fun _ => id), posSel_self ob xs hzx.of_append_right,
      Category.comp_id]
  have e₂ : posSel ob hz' = copyPair ((wireAppend ob ws (zs ++ xs)).hom ≫ projFst _ _)
      ((wireAppend ob ws (zs ++ xs)).hom ≫ projSnd _ _ ≫ (wireAppend ob zs xs).hom ≫
        projFst _ _) ≫ (wireAppend ob ws zs).inv := by
    rw [posSel_append ob hn hnz (fun v hv => List.mem_append_left _ hv)
        (fun v hv => List.mem_append_right _ (List.mem_append_left _ hv)) hz',
      posSel_append_left ob hn (fun _ => id),
      posSel_append_right ob hn (fun v hv => List.mem_append_left _ hv),
      posSel_append_left ob hzx (fun _ => id), posSel_self ob ws hn.of_append_left,
      posSel_self ob zs hzx.of_append_left, Category.comp_id, Category.comp_id]
  have e₃ : posSel ob hy' = ε[wireTensor ob (ws ++ (zs ++ xs))] := selectAt_nil ob _
  have e₄ : copyPair ((wireAppend ob zs xs).hom ≫ projSnd _ _)
      ((wireAppend ob zs xs).hom ≫ projFst _ _) =
      (wireAppend ob zs xs).hom ≫ (β_ _ _).hom := by
    rw [← comp_copyPair, ← copyPair_comp_braiding, copyPair_projFst_projSnd, Category.id_comp]
  rw [e₁, e₂, e₃]
  refine (copyPair_id_comp_inv_comp_copyPair (wireAppend ob ws (zs ++ xs)) f _ _ _).trans ?_
  rw [e₄]

/-! ### The start and the two steps -/

-- WITNESS: none (the start of displaysCondIndepAsym_interpFrom_sel3W; witnessed through it)
/-- For a list `ws` of wires in `Y ∪ Z`, with objects in a copy-discard category, and `Finset`s
`X`, `Z`, `Y` of wires with `X` disjoint from `Y` and from `Z`, the identity of `wireTensor ob ws`
displays `X ⊥ Y | Z` on `ws`: `sel3W ob ws X Z Y` displays `X ⊥ Y | Z`. -/
theorem displaysCondIndepAsym_sel3W {ws : List W} {X Z Y : Finset W}
    (hws : ∀ w ∈ ws, w ∈ Y ∪ Z) (hXY : Disjoint X Y) (hXZ : Disjoint X Z) :
    DisplaysCondIndepAsym (sel3W ob ws X Z Y) := by
  have key : ∀ {xs : List W} (_ : xs = []) (hx : ∀ v ∈ xs, v ∈ ws),
      DisplaysCondIndepAsym (copyPair (posSel ob hx)
        (copyPair (posSel ob (vs := ws.filter (· ∈ Z)) fun _ h => List.mem_of_mem_filter h)
          (posSel ob (vs := ws.filter (· ∈ Y)) fun _ h => List.mem_of_mem_filter h))) := by
    rintro _ rfl hx
    have e0 : posSel ob hx = ε[wireTensor ob ws] := selectAt_nil ob _
    have := displaysCondIndepAsym_comp_copyPair (𝟙 (wireTensor ob ws))
      (posSel ob (vs := ws.filter (· ∈ Z)) fun _ h => List.mem_of_mem_filter h)
      (posSel ob (vs := ws.filter (· ∈ Y)) fun _ h => List.mem_of_mem_filter h)
      ε[wireTensor ob (ws.filter (· ∈ Z))]
    rw [Category.id_comp, Deterministic.discard_natural] at this
    rw [e0]
    exact this
  exact key (filter_eq_nil_of_disjoint hws hXY hXZ) _

-- WITNESS: none (the form of displaysCondIndepAsym_boxStep_sel3W_right for any lists of wires)
/-- For wires `xs`, `zs`, `ys` of `ws` and new wires `us`, with objects in a copy-discard category
and no repeats in `ws ++ us` and in `(zs ++ ys) ++ us`: if `g : A ⟶ wireTensor ob ws` displays
`xs ⊥ ys | zs`, then `g` followed by the step of a morphism `m` that reads wires `rs` of
`zs ++ ys` displays `xs ⊥ ys' | zs'`, for `zs'` that holds each wire of `zs` and `zs'`, `ys'`
wires of `(zs ++ ys) ++ us`. -/
theorem displaysCondIndepAsym_boxStep_of_right {A : C} {ws us rs xs zs ys xs' zs' ys' : List W}
    (hn : (ws ++ us).Nodup) (hn' : ((zs ++ ys) ++ us).Nodup) (g : A ⟶ wireTensor ob ws)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hrs : ∀ v ∈ rs, v ∈ ws)
    (hr : ∀ v ∈ rs, v ∈ zs ++ ys) (hx : ∀ v ∈ xs, v ∈ ws) (hz : ∀ v ∈ zs, v ∈ ws)
    (hy : ∀ v ∈ ys, v ∈ ws) (ex : xs' = xs) (hzz : ∀ v ∈ zs, v ∈ zs')
    (hz'' : ∀ v ∈ zs', v ∈ (zs ++ ys) ++ us) (hy'' : ∀ v ∈ ys', v ∈ (zs ++ ys) ++ us)
    (hx' : ∀ v ∈ xs', v ∈ ws ++ us) (hz' : ∀ v ∈ zs', v ∈ ws ++ us)
    (hy' : ∀ v ∈ ys', v ∈ ws ++ us)
    (hg : DisplaysCondIndepAsym
      (g ≫ copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy)))) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫
      copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy'))) := by
  subst ex
  have e : (g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫
      copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy')) =
      (g ≫ copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy))) ≫
        _ ◁ pairStep ob m hr hz'' hy'' := by
    rw [Category.assoc, posSel_append_left ob hn hx hx', boxStep_comp_copyPair,
      boxStep_comp_copyPair_posSel ob hn hn' m hrs hr hz hy hz'' hy'' hz' hy', Category.assoc,
      copyPair_comp_whiskerLeft]
  rw [e]
  exact hg.comp_whiskerLeft_of_peel _ (posSel ob hzz)
    (pairStep_comp_copyPair_projFst ob hn' m hr hz'' hy'' hzz)

/-- The step of a box on the side of `Y` (Fritz–Klingler, arXiv:2207.05740 v3, Lemma 30, proof,
case (ii) (p. 34)), for a list `ws ++ us` of wires with no repeats, with objects in a
copy-discard category, and pairwise disjoint `Finset`s `X`, `Y`, `Z` of wires: if
`g : A ⟶ wireTensor ob ws` displays `X ⊥ Y | Z` on `ws` (Def. 20 (p. 24)), then `g` followed by
the step of a morphism `m` that reads wires `rs` of `ws` in `Y ∪ Z` and makes the wires `us` in
`Y ∪ Z` displays `X ⊥ Y | Z` on `ws ++ us`. The statement fixes one order of the tensor factors:
the wires in `X`, then those in `Z`, then those in `Y`, each in the order of the list of wires.
The category is any copy-discard category, with no conditionals; the page has a strict Markov
category with conditionals. The statement has none of the hypotheses of Lemma 30: no
d-separation, no pure bloom, no cover of the wires and no compatible morphism. `m` is any morphism
that reads wires `rs` and makes wires `us`; the page has `F(b_i)` for a box `b_i` of `φ`. The
wires made so far are the list `ws`, and those in a set are a filter of `ws`; the page has the set
`W_i` and `X ∩ W_i`. The statement has the hypothesis that `ws ++ us` has no repeats; the page has
sets of wires and does not state that the outputs of `b_i` are new. The conclusion is on `g`
followed by the step, with no factor for the boxes that come later; the page proves its step for
`f`, with `F(ψ_{i+1})` on top. The morphisms `h_i`, `k_i`, `ℓ_i` and `r_i` of the page are not
named: they are the morphisms that `DisplaysCondIndepAsym` asks to exist. The sentence of the page
on carrying `(Z ∩ W_i)'` forward on a separate wire (p. 33) and its footnote 10 (p. 32) have no
statement. -/
theorem displaysCondIndepAsym_boxStep_sel3W_right {A : C} {ws us rs : List W} {X Z Y : Finset W}
    (hn : (ws ++ us).Nodup) (g : A ⟶ wireTensor ob ws) (m : wireTensor ob rs ⟶ wireTensor ob us)
    (hrs : ∀ v ∈ rs, v ∈ ws) (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hr : ∀ v ∈ rs, v ∈ Y ∪ Z) (hu : ∀ v ∈ us, v ∈ Y ∪ Z)
    (hg : DisplaysCondIndepAsym (g ≫ sel3W ob ws X Z Y)) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫ sel3W ob (ws ++ us) X Z Y) := by
  have ex : (ws ++ us).filter (· ∈ X) = ws.filter (· ∈ X) := by
    rw [List.filter_append, filter_eq_nil_of_disjoint hu hXY hXZ, List.append_nil]
  have hr' : ∀ v ∈ rs, v ∈ ws.filter (· ∈ Z) ++ ws.filter (· ∈ Y) := fun v hv =>
    mem_filter_append_filter (hrs v hv) (Finset.union_comm Y Z ▸ hr v hv)
  have hzz : ∀ v ∈ ws.filter (· ∈ Z), v ∈ (ws ++ us).filter (· ∈ Z) := fun v hv => by
    rw [List.filter_append]
    exact List.mem_append_left _ hv
  exact displaysCondIndepAsym_boxStep_of_right ob hn
    (nodup_filter_append_filter_append hn hYZ.symm) g m hrs hr'
    (fun _ h => List.mem_of_mem_filter h) (fun _ h => List.mem_of_mem_filter h)
    (fun _ h => List.mem_of_mem_filter h) ex hzz (fun _ h => mem_append_of_mem_filter_left Y h)
    (fun _ h => mem_append_of_mem_filter_right Z h) (fun _ h => List.mem_of_mem_filter h)
    (fun _ h => List.mem_of_mem_filter h) (fun _ h => List.mem_of_mem_filter h) hg

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_left; witnessed through it)
/-- For wires `xs`, `zs`, `ys` of `ws` and new wires `us`, with objects in a copy-discard category
and no repeats in `ws ++ us` and in `(xs ++ zs) ++ us`: if `g : A ⟶ wireTensor ob ws` displays
`xs ⊥ ys | zs`, then `g` followed by the step of a morphism `m` that reads wires `rs` of
`xs ++ zs` displays `xs' ⊥ ys | zs'`, for wires `xs'`, `zs'` of `(xs ++ zs) ++ us` such that, for
each `h : wireTensor ob zs ⟶ wireTensor ob xs`, `copyPair h (𝟙 _) ≫ pairStep ob m hr hx'' hz''` is
`l ≫ copyPair r (𝟙 _)` for some `l` and `r`. -/
theorem displaysCondIndepAsym_boxStep_of_left_of_factor {A : C}
    {ws us rs xs zs ys xs' zs' ys' : List W} (hn : (ws ++ us).Nodup)
    (hn' : ((xs ++ zs) ++ us).Nodup) (g : A ⟶ wireTensor ob ws)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hrs : ∀ v ∈ rs, v ∈ ws)
    (hr : ∀ v ∈ rs, v ∈ xs ++ zs) (hx : ∀ v ∈ xs, v ∈ ws) (hz : ∀ v ∈ zs, v ∈ ws)
    (hy : ∀ v ∈ ys, v ∈ ws) (ey : ys' = ys) (hx'' : ∀ v ∈ xs', v ∈ (xs ++ zs) ++ us)
    (hz'' : ∀ v ∈ zs', v ∈ (xs ++ zs) ++ us) (hx' : ∀ v ∈ xs', v ∈ ws ++ us)
    (hz' : ∀ v ∈ zs', v ∈ ws ++ us) (hy' : ∀ v ∈ ys', v ∈ ws ++ us)
    (hfac : ∀ h : wireTensor ob zs ⟶ wireTensor ob xs,
      ∃ (l : wireTensor ob zs ⟶ wireTensor ob zs') (r : wireTensor ob zs' ⟶ wireTensor ob xs'),
        copyPair h (𝟙 _) ≫ pairStep ob m hr hx'' hz'' = l ≫ copyPair r (𝟙 _))
    (hg : DisplaysCondIndepAsym
      (g ≫ copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy)))) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫
      copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy'))) := by
  subst ey
  have e : (g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫
      copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy')) =
      (g ≫ copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy))) ≫
        (α_ _ _ _).inv ≫ pairStep ob m hr hx'' hz'' ▷ _ ≫ (α_ _ _ _).hom := by
    calc (g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫
          copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy'))
        = g ≫ boxStep ob (posSel ob hrs ≫ m) ≫ copyPair
            (copyPair (posSel ob hx') (posSel ob hz'))
            ((wireAppend ob ws us).hom ≫ projFst _ _ ≫ posSel ob hy) ≫ (α_ _ _ _).hom := by
          rw [Category.assoc, copyPair_assoc, ← posSel_append_left ob hn hy hy']
      _ = g ≫ copyPair (copyPair (posSel ob hx) (posSel ob hz) ≫ pairStep ob m hr hx'' hz'')
            (posSel ob hy) ≫ (α_ _ _ _).hom := by
          rw [reassoc_of% boxStep_comp_copyPair',
            boxStep_comp_copyPair_posSel ob hn hn' m hrs hr hx hz hx'' hz'' hx' hz']
      _ = _ := by
          rw [Category.assoc, copyPair_assoc_inv_assoc, copyPair_comp_whiskerRight_assoc]
  rw [e]
  exact hg.comp_whiskerRight_of_factor _ hfac

-- WITNESS: none (the form of displaysCondIndepAsym_boxStep_sel3W_left for any lists of wires)
/-- For wires `xs`, `zs`, `ys` of `ws` and new wires `us`, with objects in a copy-discard category
with conditionals and no repeats in `ws ++ us` and in `(xs ++ zs) ++ us`: if
`g : A ⟶ wireTensor ob ws` displays `xs ⊥ ys | zs`, then `g` followed by the step of a morphism
`m` that reads wires `rs` of `xs ++ zs` displays `xs' ⊥ ys | zs'`, for `zs'` that holds each wire
of `zs` and `xs'`, `zs'` wires of `(xs ++ zs) ++ us`. -/
theorem displaysCondIndepAsym_boxStep_of_left [HasConditionals C] {A : C}
    {ws us rs xs zs ys xs' zs' ys' : List W} (hn : (ws ++ us).Nodup)
    (hn' : ((xs ++ zs) ++ us).Nodup) (g : A ⟶ wireTensor ob ws)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hrs : ∀ v ∈ rs, v ∈ ws)
    (hr : ∀ v ∈ rs, v ∈ xs ++ zs) (hx : ∀ v ∈ xs, v ∈ ws) (hz : ∀ v ∈ zs, v ∈ ws)
    (hy : ∀ v ∈ ys, v ∈ ws) (ey : ys' = ys) (hzz : ∀ v ∈ zs, v ∈ zs')
    (hx'' : ∀ v ∈ xs', v ∈ (xs ++ zs) ++ us) (hz'' : ∀ v ∈ zs', v ∈ (xs ++ zs) ++ us)
    (hx' : ∀ v ∈ xs', v ∈ ws ++ us) (hz' : ∀ v ∈ zs', v ∈ ws ++ us)
    (hy' : ∀ v ∈ ys', v ∈ ws ++ us)
    (hg : DisplaysCondIndepAsym
      (g ≫ copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy)))) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫
      copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy'))) :=
  displaysCondIndepAsym_boxStep_of_left_of_factor ob hn hn' g m hrs hr hx hz hy ey hx'' hz'' hx'
    hz' hy' (exists_comp_copyPair_of_hasConditionals _ (posSel ob hzz)
      (pairStep_comp_copyPair_projSnd ob hn' m hr hx'' hz'' hzz)) hg

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_left; witnessed through it)
/-- For wires `xs`, `zs`, `ys` of `ws` and new wires `us`, with objects in a copy-discard category
and no repeats in `ws ++ us` and in `(xs ++ zs) ++ us`: if `g : A ⟶ wireTensor ob ws` displays
`xs ⊥ ys | zs`, then `g` followed by the step of a morphism `m` that reads wires `rs` of
`xs ++ zs` displays `xs' ⊥ ys | zs`, for wires `xs'` of `(xs ++ zs) ++ us`. -/
theorem displaysCondIndepAsym_boxStep_of_left_of_eq {A : C}
    {ws us rs xs zs ys xs' zs' ys' : List W} (hn : (ws ++ us).Nodup)
    (hn' : ((xs ++ zs) ++ us).Nodup) (g : A ⟶ wireTensor ob ws)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hrs : ∀ v ∈ rs, v ∈ ws)
    (hr : ∀ v ∈ rs, v ∈ xs ++ zs) (hx : ∀ v ∈ xs, v ∈ ws) (hz : ∀ v ∈ zs, v ∈ ws)
    (hy : ∀ v ∈ ys, v ∈ ws) (ey : ys' = ys) (ez : zs' = zs)
    (hx'' : ∀ v ∈ xs', v ∈ (xs ++ zs) ++ us) (hx' : ∀ v ∈ xs', v ∈ ws ++ us)
    (hz' : ∀ v ∈ zs', v ∈ ws ++ us) (hy' : ∀ v ∈ ys', v ∈ ws ++ us)
    (hg : DisplaysCondIndepAsym
      (g ≫ copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy)))) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫
      copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy'))) := by
  subst ez
  have hz'' : ∀ v ∈ zs', v ∈ (xs ++ zs') ++ us := fun v hv =>
    List.mem_append_left _ (List.mem_append_right _ hv)
  have hs := pairStep_comp_copyPair_projSnd ob hn' m hr hx'' hz'' (fun _ h => h)
  rw [posSel_self ob zs' hn'.of_append_left.of_append_right, Category.comp_id] at hs
  exact displaysCondIndepAsym_boxStep_of_left_of_factor ob hn hn' g m hrs hr hx hz hy ey hx''
    hz'' hx' hz' hy' (exists_comp_copyPair_of_snd _ hs) hg

/-- The step of a box on the side of `X` (Fritz–Klingler, arXiv:2207.05740 v3, Lemma 30, proof,
case (i) (p. 33), (p. 34)), for a list `ws ++ us` of wires with no repeats, with objects in a
copy-discard category with conditionals, and pairwise disjoint `Finset`s `X`, `Y`, `Z` of wires:
if `g : A ⟶ wireTensor ob ws` displays `X ⊥ Y | Z` on `ws` (Def. 20 (p. 24)), then `g` followed by
the step of a morphism `m` that reads wires `rs` of `ws` in `X ∪ Z` and makes the wires `us` in
`X ∪ Z` displays `X ⊥ Y | Z` on `ws ++ us`. The statement fixes one order of the tensor factors:
the wires in `X`, then those in `Z`, then those in `Y`, each in the order of the list of wires.
The category is any copy-discard category with `HasConditionals`; the page has a strict Markov
category with conditionals, and Def. 15 (p. 22) defines conditionals for a Markov category. The
statement has none of the hypotheses of Lemma 30: no d-separation, no pure bloom, no cover of the
wires and no compatible morphism. `m` is any morphism that reads wires `rs` and makes wires `us`;
the page has `F(b_i)` for a box `b_i` of `φ`. The wires made so far are the list `ws`, and those
in a set are a filter of `ws`; the page has the set `W_i` and `X ∩ W_i`. The statement has the
hypothesis that `ws ++ us` has no repeats; the page has sets of wires and does not state that the
outputs of `b_i` are new. The conclusion is on `g` followed by the step, with no factor for the
boxes that come later; the page proves its step for `f`, with `F(ψ_{i+1})` on top. `g` is the
morphism before the step; the page writes `g` for a part of its decomposition (p. 33), which the
statement does not have. The morphisms `h_i`, `k_i`, `ℓ_i` and `r_i` of the page are not named:
they are the morphisms that `DisplaysCondIndepAsym` asks to exist. The sentence of the page on
carrying `(Z ∩ W_i)'` forward on a separate wire (p. 33) and its footnote 10 (p. 32) have no
statement. -/
theorem displaysCondIndepAsym_boxStep_sel3W_left [HasConditionals C] {A : C} {ws us rs : List W}
    {X Z Y : Finset W} (hn : (ws ++ us).Nodup) (g : A ⟶ wireTensor ob ws)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hrs : ∀ v ∈ rs, v ∈ ws) (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hr : ∀ v ∈ rs, v ∈ X ∪ Z)
    (hu : ∀ v ∈ us, v ∈ X ∪ Z) (hg : DisplaysCondIndepAsym (g ≫ sel3W ob ws X Z Y)) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫ sel3W ob (ws ++ us) X Z Y) := by
  have ey : (ws ++ us).filter (· ∈ Y) = ws.filter (· ∈ Y) := by
    rw [List.filter_append, filter_eq_nil_of_disjoint hu hXY.symm hYZ, List.append_nil]
  have hr' : ∀ v ∈ rs, v ∈ ws.filter (· ∈ X) ++ ws.filter (· ∈ Z) := fun v hv =>
    mem_filter_append_filter (hrs v hv) (hr v hv)
  have hzz : ∀ v ∈ ws.filter (· ∈ Z), v ∈ (ws ++ us).filter (· ∈ Z) := fun v hv => by
    rw [List.filter_append]
    exact List.mem_append_left _ hv
  exact displaysCondIndepAsym_boxStep_of_left ob hn (nodup_filter_append_filter_append hn hXZ) g
    m hrs hr' (fun _ h => List.mem_of_mem_filter h) (fun _ h => List.mem_of_mem_filter h)
    (fun _ h => List.mem_of_mem_filter h) ey hzz (fun _ h => mem_append_of_mem_filter_left Z h)
    (fun _ h => mem_append_of_mem_filter_right X h) (fun _ h => List.mem_of_mem_filter h)
    (fun _ h => List.mem_of_mem_filter h) (fun _ h => List.mem_of_mem_filter h) hg

-- WITNESS: none (the case of displaysCondIndepAsym_boxStep_sel3W_left with no new wire in `Z`)
/-- For a list `ws ++ us` of wires with no repeats, with objects in a copy-discard category, and
`Finset`s `X`, `Y`, `Z` of wires with `X` disjoint from `Y` and from `Z`: if
`g : A ⟶ wireTensor ob ws` displays `X ⊥ Y | Z` on `ws`, then `g` followed by the step of a
morphism `m` that reads wires `rs` of `ws` in `X ∪ Z` and makes the wires `us` in `X` displays
`X ⊥ Y | Z` on `ws ++ us`. The statement fixes one order of the tensor factors: the wires in `X`,
then those in `Z`, then those in `Y`, each in the order of the list of wires. -/
theorem displaysCondIndepAsym_boxStep_sel3W_left_of_forall_mem {A : C} {ws us rs : List W}
    {X Z Y : Finset W} (hn : (ws ++ us).Nodup) (g : A ⟶ wireTensor ob ws)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hrs : ∀ v ∈ rs, v ∈ ws) (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) (hr : ∀ v ∈ rs, v ∈ X ∪ Z) (hu : ∀ v ∈ us, v ∈ X)
    (hg : DisplaysCondIndepAsym (g ≫ sel3W ob ws X Z Y)) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫ sel3W ob (ws ++ us) X Z Y) := by
  have hu' : ∀ v ∈ us, v ∈ X ∪ X := fun v hv => Finset.mem_union_left _ (hu v hv)
  have ey : (ws ++ us).filter (· ∈ Y) = ws.filter (· ∈ Y) := by
    rw [List.filter_append, filter_eq_nil_of_disjoint hu' hXY.symm hXY.symm, List.append_nil]
  have ez : (ws ++ us).filter (· ∈ Z) = ws.filter (· ∈ Z) := by
    rw [List.filter_append, filter_eq_nil_of_disjoint hu' hXZ.symm hXZ.symm, List.append_nil]
  have hr' : ∀ v ∈ rs, v ∈ ws.filter (· ∈ X) ++ ws.filter (· ∈ Z) := fun v hv =>
    mem_filter_append_filter (hrs v hv) (hr v hv)
  exact displaysCondIndepAsym_boxStep_of_left_of_eq ob hn
    (nodup_filter_append_filter_append hn hXZ) g m hrs hr'
    (fun _ h => List.mem_of_mem_filter h) (fun _ h => List.mem_of_mem_filter h)
    (fun _ h => List.mem_of_mem_filter h) ey ez (fun _ h => mem_append_of_mem_filter_left Z h)
    (fun _ h => List.mem_of_mem_filter h) (fun _ h => List.mem_of_mem_filter h)
    (fun _ h => List.mem_of_mem_filter h) hg

/-! ### A reordering of the list of wires -/

/-- For lists `ws` and `vs` of wires with no repeats and the same members, with objects in a
copy-discard category, the isomorphism `wireTensor ob ws ≅ wireTensor ob vs` whose two directions
are selections. -/
def posSelIso {ws vs : List W} (hn : ws.Nodup) (hn' : vs.Nodup) (h : ∀ v ∈ vs, v ∈ ws)
    (h' : ∀ v ∈ ws, v ∈ vs) : wireTensor ob ws ≅ wireTensor ob vs where
  hom := posSel ob h
  inv := posSel ob h'
  hom_inv_id := (posSel_comp_posSel ob hn h h' fun _ => id).trans (posSel_self ob ws hn _)
  inv_hom_id := (posSel_comp_posSel ob hn' h' h fun _ => id).trans (posSel_self ob vs hn' _)

/-- For lists `ws` and `vs` of wires with no repeats and the same members, with objects in a
copy-discard category, `(posSelIso ob hn hn' h h').hom` is deterministic. -/
instance deterministic_posSelIso_hom {ws vs : List W} (hn : ws.Nodup) (hn' : vs.Nodup)
    (h : ∀ v ∈ vs, v ∈ ws) (h' : ∀ v ∈ ws, v ∈ vs) :
    Deterministic (posSelIso ob hn hn' h h').hom :=
  inferInstanceAs (Deterministic (posSel ob h))

-- WITNESS: none (step of IsPureBloom.displaysCondIndepAsym_interp; witnessed through it)
/-- In a copy-discard category, for lists `ws` and `vs` of wires with no repeats and the same
members, and `f : A ⟶ wireTensor ob ws` that displays `X ⊥ Y | Z` on `ws`, `f` followed by the
selection of `vs` displays `X ⊥ Y | Z` on `vs`. -/
theorem DisplaysCondIndepAsym.comp_posSel {A : C} {ws vs : List W} {X Z Y : Finset W}
    (hn : ws.Nodup) (hn' : vs.Nodup) (h : ∀ v ∈ vs, v ∈ ws) (h' : ∀ v ∈ ws, v ∈ vs)
    {f : A ⟶ wireTensor ob ws} (hf : DisplaysCondIndepAsym (f ≫ sel3W ob ws X Z Y)) :
    DisplaysCondIndepAsym ((f ≫ posSel ob h) ≫ sel3W ob vs X Z Y) := by
  have aux : ∀ (S : Finset W) {l l' : List W}, (∀ v ∈ l, v ∈ l') →
      ∀ v ∈ l.filter (· ∈ S), v ∈ l'.filter (· ∈ S) := fun S _ _ hl v hv =>
    List.mem_filter.2 ⟨hl v (List.mem_of_mem_filter hv), (List.mem_filter.1 hv).2⟩
  have e : ∀ S : Finset W,
      posSel ob h ≫ posSel ob (fun v (hv : v ∈ vs.filter (· ∈ S)) => List.mem_of_mem_filter hv) =
        posSel ob (fun v (hv : v ∈ ws.filter (· ∈ S)) => List.mem_of_mem_filter hv) ≫
          posSel ob (aux S h) := fun S =>
    (posSel_comp_posSel ob hn h _ fun v hv => h v (List.mem_of_mem_filter hv)).trans
      (posSel_comp_posSel ob hn _ _ _).symm
  have key : posSel ob h ≫ sel3W ob vs X Z Y = sel3W ob ws X Z Y ≫
      (posSel ob (aux X h) ⊗ₘ (_ ◁ posSel ob (aux Y h))) ≫
        _ ◁ ((posSelIso ob (hn.filter _) (hn'.filter _) (aux Z h) (aux Z h')).hom ▷ _) := by
    unfold sel3W
    rw [comp_copyPair, comp_copyPair, e X, e Z, e Y, copyPair_comp_tensorHom_assoc,
      copyPair_comp_whiskerLeft, copyPair_comp_whiskerLeft, copyPair_comp_whiskerRight]
    rfl
  rw [Category.assoc, key]
  simpa only [Category.assoc] using (hf.comp_tensorHom (posSel ob (aux X h))
    (posSel ob (aux Y h))).comp_whiskerLeft_iso
      (posSelIso ob (hn.filter _) (hn'.filter _) (aux Z h) (aux Z h'))

/-! ### A selection of some of the wires -/

-- WITNESS: none (step of IsCausalModel.displaysCondIndepAsym_interp; witnessed through it)
/-- For a list `l` of wires with no repeats, with objects in a copy-discard category, wires `lx`,
`lz`, `ly` of `l` with no repeats in `lx ++ lz` and in `lz ++ ly`, and `g : A ⟶ wireTensor ob l`
that displays `lx ⊥ ly | lz`: `g` displays `xs ⊥ ys | zs` for wires `xs` of `lx ++ lz`, `ys` of
`lz ++ ly`, and `zs` with the members of `lz`; repeats are allowed in `xs`, `zs` and `ys`. -/
theorem DisplaysCondIndepAsym.comp_copyPair_posSel {A : C} {l lx lz ly xs zs ys : List W}
    (hn : l.Nodup) (hnx : (lx ++ lz).Nodup) (hny : (lz ++ ly).Nodup) (hlx : ∀ v ∈ lx, v ∈ l)
    (hlz : ∀ v ∈ lz, v ∈ l) (hly : ∀ v ∈ ly, v ∈ l) (hx : ∀ v ∈ xs, v ∈ lx ++ lz)
    (hz : ∀ v ∈ zs, v ∈ lz) (hzz : ∀ v ∈ lz, v ∈ zs) (hy : ∀ v ∈ ys, v ∈ lz ++ ly)
    (hx' : ∀ v ∈ xs, v ∈ l) (hz' : ∀ v ∈ zs, v ∈ l) (hy' : ∀ v ∈ ys, v ∈ l)
    {g : A ⟶ wireTensor ob l} (hg : DisplaysCondIndepAsym
      (g ≫ copyPair (posSel ob hlx) (copyPair (posSel ob hlz) (posSel ob hly)))) :
    DisplaysCondIndepAsym
      (g ≫ copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy'))) := by
  obtain ⟨n, _, hn₁, hn₂⟩ : ∃ n : wireTensor ob lx ⊗ wireTensor ob lz ⟶
      wireTensor ob xs ⊗ wireTensor ob lz, Deterministic n ∧
        copyPair (posSel ob hlx) (posSel ob hlz) ≫ n = copyPair (posSel ob hx') (posSel ob hlz) ∧
        n ≫ projSnd _ _ = projSnd _ _ := by
    have hr : ∀ v ∈ lz, v ∈ lx ++ lz := fun v hv => List.mem_append_right _ hv
    have hl : ∀ v ∈ lx ++ lz, v ∈ l := fun v hv => (List.mem_append.1 hv).elim (hlx v) (hlz v)
    refine ⟨(wireAppend ob lx lz).inv ≫ copyPair (posSel ob hx) (posSel ob hr), inferInstance,
      ?_, ?_⟩
    · rw [← Category.assoc, ← posSel_append ob hn hnx hlx hlz hl, comp_copyPair,
        posSel_comp_posSel_of_mem ob hl, posSel_comp_posSel_of_mem ob hl]
    · rw [Category.assoc, copyPair_comp_projSnd, posSel_append_right ob hnx (fun _ => id),
        Iso.inv_hom_id_assoc, posSel_self ob lz hnx.of_append_right, Category.comp_id]
  obtain ⟨j, _, hj₁, hj₂⟩ : ∃ j : wireTensor ob lz ⊗ wireTensor ob ly ⟶
      wireTensor ob zs ⊗ wireTensor ob ys, Deterministic j ∧
        copyPair (posSel ob hlz) (posSel ob hly) ≫ j = copyPair (posSel ob hz') (posSel ob hy') ∧
        j ≫ projFst _ _ ≫ posSel ob hzz = projFst _ _ := by
    have hr : ∀ v ∈ zs, v ∈ lz ++ ly := fun v hv => List.mem_append_left _ (hz v hv)
    have hl : ∀ v ∈ lz ++ ly, v ∈ l := fun v hv => (List.mem_append.1 hv).elim (hlz v) (hly v)
    refine ⟨(wireAppend ob lz ly).inv ≫ copyPair (posSel ob hr) (posSel ob hy), inferInstance,
      ?_, ?_⟩
    · rw [← Category.assoc, ← posSel_append ob hn hny hlz hly hl, comp_copyPair,
        posSel_comp_posSel_of_mem ob hl, posSel_comp_posSel_of_mem ob hl]
    · rw [Category.assoc, ← Category.assoc (copyPair _ _), copyPair_comp_projFst,
        posSel_comp_posSel_of_mem ob hr lz hzz fun v hv => List.mem_append_left _ hv,
        posSel_append_left ob hny (fun _ => id), Iso.inv_hom_id_assoc,
        posSel_self ob lz hny.of_append_left, Category.comp_id]
  have h₁ := hg.comp_whiskerRight_of_factor n
    (exists_comp_copyPair_of_snd n (by rw [comp_copyPair n, hn₂, Category.comp_id]))
  rw [Category.assoc, copyPair_assoc_inv_assoc, copyPair_comp_whiskerRight_assoc, hn₁,
    copyPair_assoc] at h₁
  have h₂ := h₁.comp_whiskerLeft_of_peel j (posSel ob hzz)
    (by rw [comp_copyPair j, hj₂, Category.comp_id])
  rwa [Category.assoc, copyPair_comp_whiskerLeft, hj₁] at h₂

/-! ### The positions of the wires in three sets -/

omit [Category.{v} C] [MonoidalCategory C] [CopyDiscardCategory C] [DecidableEq W] in
-- WITNESS: none (step of Compatible.displaysCondIndepAt_of_dSeparates; a list identity)
/-- For a list `ws` of wires with objects `ob`, and a list `idx` of positions of `ws` that hold
the wires `vs`, the entries of `ws.map ob` at the positions `idx` are `vs.map ob`. -/
theorem map_cast_map_get {ws vs : List W} (idx : List (Fin ws.length))
    (h : idx.map ws.get = vs) :
    (idx.map (Fin.cast (List.length_map ob).symm)).map (ws.map ob).get = vs.map ob := by
  simp [← h]

omit [Category.{v} C] [MonoidalCategory C] [CopyDiscardCategory C] in
-- WITNESS: none (step of Compatible.displaysCondIndepAt_of_dSeparates; a list identity)
/-- For a list `ws` of wires with objects `ob` and a `Finset` `S` of wires, the entries of
`ws.map ob` at the positions `filterPos ws S _` are the objects of the wires of `ws` in `S`. -/
theorem map_get_filterPos (ws : List W) (S : Finset W) :
    (filterPos ws S (List.length_map ob)).map (ws.map ob).get = (ws.filter (· ∈ S)).map ob :=
  map_cast_map_get ob _ (map_get_wirePos _)

-- WITNESS: none (step of Compatible.displaysCondIndepAt_of_dSeparates; witnessed through it)
/-- For a list `ws` of wires with objects in a copy-discard category and `Finset`s `X`, `Z`, `Y`
of wires, `sel3W ob ws X Z Y` is `sel3 (ws.map ob)` at the positions `filterPos ws X _`,
`filterPos ws Z _` and `filterPos ws Y _`, up to `eqToHom` of the equalities `map_get_filterPos`
of the object lists. -/
theorem sel3W_eq_sel3 (ws : List W) (X Z Y : Finset W) :
    sel3W ob ws X Z Y =
      sel3 (ws.map ob) (filterPos ws X (List.length_map ob)) (filterPos ws Z (List.length_map ob))
          (filterPos ws Y (List.length_map ob)) ≫
        (eqToHom (congrArg tensorList (map_get_filterPos ob ws X)) ⊗ₘ
          (eqToHom (congrArg tensorList (map_get_filterPos ob ws Z)) ⊗ₘ
            eqToHom (congrArg tensorList (map_get_filterPos ob ws Y)))) := by
  have e : sel3 (ws.map ob) (filterPos ws X (List.length_map ob))
      (filterPos ws Z (List.length_map ob)) (filterPos ws Y (List.length_map ob)) =
      copyPair (select (ws.map ob) (filterPos ws X (List.length_map ob)))
        (copyPair (select (ws.map ob) (filterPos ws Z (List.length_map ob)))
          (select (ws.map ob) (filterPos ws Y (List.length_map ob)))) := rfl
  rw [e, copyPair_comp_tensorHom, copyPair_comp_tensorHom]
  rfl

-- WITNESS: none (step of Compatible.displaysCondIndepAt_of_dSeparates; witnessed through it)
/-- In a copy-discard category, for a list `ws` of wires, `Finset`s `X`, `Z`, `Y` of wires and
`f : A ⟶ wireTensor ob ws` that displays `X ⊥ Y | Z` on `ws`, `f` displays `X ⊥ Y | Z` at the
positions `filterPos ws X _`, `filterPos ws Z _` and `filterPos ws Y _` of `ws.map ob`. -/
theorem DisplaysCondIndepAsym.displaysCondIndepAt {A : C} {ws : List W} {X Z Y : Finset W}
    {f : A ⟶ wireTensor ob ws} (hf : DisplaysCondIndepAsym (f ≫ sel3W ob ws X Z Y)) :
    DisplaysCondIndepAt (L := ws.map ob) f (filterPos ws X (List.length_map ob))
      (filterPos ws Z (List.length_map ob)) (filterPos ws Y (List.length_map ob)) := by
  have h := hf.comp_eqToHom (congrArg tensorList (map_get_filterPos ob ws X)).symm
    (congrArg tensorList (map_get_filterPos ob ws Z)).symm
    (congrArg tensorList (map_get_filterPos ob ws Y)).symm
  unfold DisplaysCondIndepAt
  simpa [sel3W_eq_sel3] using h

end Wires

end CopyDiscardCategory

end CategoryTheory
