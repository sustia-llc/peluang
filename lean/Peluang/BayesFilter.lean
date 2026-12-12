/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.BayesianInverse
public import Peluang.Deterministic.Lemmas

/-!
# One step of the Bayes filter

## Main results

* `CategoryTheory.MarkovCategory.IsConditional.filterStep` - for a conditional `k` of
  `ψ : A ⟶ H ⊗ Z` on `H` and a conditional `u` of `k ≫ f ≫ Δ[X] ≫ (g ▷ X)` on `Y`, `u` with its
  inputs reordered is a conditional of `ψ ≫ (H ◁ (f ≫ Δ[X] ≫ (g ▷ X))) ≫ (α_ H Y X).inv` on
  `H ⊗ Y`.
* `CategoryTheory.MarkovCategory.IsConditional.filterStep_as` - every other such conditional is
  almost surely equal to it.
* `CategoryTheory.MarkovCategory.IsConditional.filterStep_zero` - the case
  `A = H = Z = 𝟙_ C`.
* `CategoryTheory.MarkovCategory.IsConditional.filterStep_zero_as` - in that case, every
  conditional of the joint on `𝟙_ C ⊗ Y` is almost surely equal to the reordered `u`, with
  respect to `f₀ ≫ g` carried by unitors.
* `CategoryTheory.CopyDiscardCategory.isConditional_filterStep_zero_iff` - in that case, the
  conditionals are the Bayesian inverses of `g` with respect to `f₀`.
* `CategoryTheory.CopyDiscardCategory.isBayesianInverse_of_isConditional_filterStep_zero` - in
  that case, a conditional gives a Bayesian inverse of `g` with respect to `f₀`.
* `CategoryTheory.CopyDiscardCategory.IsConditional.instFilterStep` - the step at a deterministic
  state `h : 𝟙_ C ⟶ H`.
* `CategoryTheory.BraidedCategory.filterStep_comp_tensorHom` - the reordered `u` at `A = 𝟙_ C`
  evaluated at states `h : 𝟙_ C ⟶ H` and `y : 𝟙_ C ⟶ Y`.

## References

* [Fritz, Klingler, McNeely, Shah-Mohammed, Wang, *Hidden Markov models and the Bayes filter in
  categorical probability*][fritz_et_al_hmm], arXiv:2401.14669v3, Prop. 4.2, eq. (4.3) and
  (4.4); Remark 4.3; Def. 4.6; Prop. 4.7, eq. (4.5).
* [Fritz, Gonda, Perrone, Rischel, *Representable Markov categories and comparison of
  statistical experiments in categorical probability*], arXiv:2010.07416v3, Lemma 2.10.
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory ComonObj CopyDiscardCategory

namespace MarkovCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory C]

-- WITNESS: none (step of filterStep_as)
/-- For a conditional `k : H ⊗ A ⟶ Z` of `ψ : A ⟶ H ⊗ Z` on `H`, `f : Z ⟶ X`, `g : X ⟶ Y` and a
conditional `u : Y ⊗ (H ⊗ A) ⟶ X` of `k ≫ f ≫ Δ[X] ≫ (g ▷ X)` on `Y`, `u` with its inputs
reordered is a conditional of `ψ ≫ (H ◁ (f ≫ Δ[X] ≫ (g ▷ X))) ≫ (α_ H Y X).inv` on `H ⊗ Y`
(the step of `IsConditional.filterStep_as`). -/
theorem IsConditional.filterStep {A H Z X Y : C} {ψ : A ⟶ H ⊗ Z} {k : H ⊗ A ⟶ Z}
    (f : Z ⟶ X) (g : X ⟶ Y) {u : Y ⊗ (H ⊗ A) ⟶ X}
    (hk : IsConditional ψ k) (hu : IsConditional (k ≫ f ≫ Δ[X] ≫ (g ▷ X)) u) :
    IsConditional (ψ ≫ (H ◁ (f ≫ Δ[X] ≫ (g ▷ X))) ≫ (α_ H Y X).inv)
      (((β_ H Y).hom ▷ A) ≫ (α_ Y H A).hom ≫ u) := by
  have h1 := (IsConditional.comp_whiskerLeft (B := 𝟙_ C) hk
    ((ρ_ Z).hom ≫ f ≫ Δ[X] ≫ (g ▷ X))).deterministic_comp (ρ_ A).inv
  have h2 : IsConditional (ψ ≫ (H ◁ (f ≫ Δ[X] ≫ (g ▷ X)))) (k ≫ f ≫ Δ[X] ≫ (g ▷ X)) := by
    convert h1 using 1 <;> monoidal
  simpa only [Category.assoc] using h2.nest hu

/-- With the hypotheses of `IsConditional.filterStep`, every conditional `b` of
`ψ ≫ (H ◁ (f ≫ Δ[X] ≫ (g ▷ X))) ≫ (α_ H Y X).inv` on `H ⊗ Y` is almost surely equal to
`((β_ H Y).hom ▷ A) ≫ (α_ Y H A).hom ≫ u` with respect to the first marginal of that morphism
copied against `A` (arXiv:2401.14669v3, Prop. 4.2, eq. (4.3)). -/
theorem IsConditional.filterStep_as {A H Z X Y : C} {ψ : A ⟶ H ⊗ Z} {k : H ⊗ A ⟶ Z}
    (f : Z ⟶ X) (g : X ⟶ Y) {u : Y ⊗ (H ⊗ A) ⟶ X} {b : (H ⊗ Y) ⊗ A ⟶ X}
    (hk : IsConditional ψ k) (hu : IsConditional (k ≫ f ≫ Δ[X] ≫ (g ▷ X)) u)
    (hb : IsConditional (ψ ≫ (H ◁ (f ≫ Δ[X] ≫ (g ▷ X))) ≫ (α_ H Y X).inv) b) :
    AlmostSurelyEq (Δ[A] ≫ (marginalFst (ψ ≫ (H ◁ (f ≫ Δ[X] ≫ (g ▷ X))) ≫
      (α_ H Y X).inv) ▷ A)) b (((β_ H Y).hom ▷ A) ≫ (α_ Y H A).hom ≫ u) :=
  isConditional_unique_as hb (IsConditional.filterStep f g hk hu)

-- WITNESS: none (step of filterStep_zero)
/-- `(λ_ (𝟙_ C)).hom` is a conditional of `(λ_ (𝟙_ C)).inv` on `𝟙_ C`. -/
theorem isConditional_leftUnitor_unit :
    IsConditional (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom := by
  unfold IsConditional
  simp only [marginalFst, discard_unit, copy_unit]
  monoidal

-- WITNESS: none (step of filterStep_zero_as)
/-- The case `A = H = Z = 𝟙_ C`, `ψ = (λ_ (𝟙_ C)).inv`, `k = (λ_ (𝟙_ C)).hom` of
`IsConditional.filterStep`: for `f₀ : 𝟙_ C ⟶ X`, `g : X ⟶ Y` and a conditional
`u : Y ⊗ (𝟙_ C ⊗ 𝟙_ C) ⟶ X` of `(λ_ (𝟙_ C)).hom ≫ f₀ ≫ Δ[X] ≫ (g ▷ X)` on `Y`, `u` with its
inputs reordered is a conditional of
`(λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫ (α_ (𝟙_ C) Y X).inv` on `𝟙_ C ⊗ Y`
(the step of `IsConditional.filterStep_zero_as`). -/
theorem IsConditional.filterStep_zero {X Y : C} (f₀ : 𝟙_ C ⟶ X) (g : X ⟶ Y)
    {u : Y ⊗ (𝟙_ C ⊗ 𝟙_ C) ⟶ X}
    (hu : IsConditional ((λ_ (𝟙_ C)).hom ≫ f₀ ≫ Δ[X] ≫ (g ▷ X)) u) :
    IsConditional ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫
      (α_ (𝟙_ C) Y X).inv)
      (((β_ (𝟙_ C) Y).hom ▷ 𝟙_ C) ≫ (α_ Y (𝟙_ C) (𝟙_ C)).hom ≫ u) :=
  IsConditional.filterStep f₀ g isConditional_leftUnitor_unit hu

/-- For `f₀ : 𝟙_ C ⟶ X`, `g : X ⟶ Y`, a conditional `u : Y ⊗ (𝟙_ C ⊗ 𝟙_ C) ⟶ X` of
`(λ_ (𝟙_ C)).hom ≫ f₀ ≫ Δ[X] ≫ (g ▷ X)` on `Y` and a conditional `b : (𝟙_ C ⊗ Y) ⊗ 𝟙_ C ⟶ X` of
`(λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫ (α_ (𝟙_ C) Y X).inv` on `𝟙_ C ⊗ Y`, `b` is
almost surely equal to `((β_ (𝟙_ C) Y).hom ▷ 𝟙_ C) ≫ (α_ Y (𝟙_ C) (𝟙_ C)).hom ≫ u` with respect
to `f₀ ≫ g ≫ (λ_ Y).inv ≫ (ρ_ (𝟙_ C ⊗ Y)).inv` (arXiv:2401.14669v3, Prop. 4.2, eq. (4.4)). -/
theorem IsConditional.filterStep_zero_as {X Y : C} (f₀ : 𝟙_ C ⟶ X) (g : X ⟶ Y)
    {u : Y ⊗ (𝟙_ C ⊗ 𝟙_ C) ⟶ X} {b : (𝟙_ C ⊗ Y) ⊗ 𝟙_ C ⟶ X}
    (hu : IsConditional ((λ_ (𝟙_ C)).hom ≫ f₀ ≫ Δ[X] ≫ (g ▷ X)) u)
    (hb : IsConditional ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫
      (α_ (𝟙_ C) Y X).inv) b) :
    AlmostSurelyEq (f₀ ≫ g ≫ (λ_ Y).inv ≫ (ρ_ (𝟙_ C ⊗ Y)).inv) b
      (((β_ (𝟙_ C) Y).hom ▷ 𝟙_ C) ≫ (α_ Y (𝟙_ C) (𝟙_ C)).hom ≫ u) := by
  have e1 : marginalFst ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫
      (α_ (𝟙_ C) Y X).inv) = marginalFst (f₀ ≫ Δ[X] ≫ (g ▷ X)) ≫ (λ_ Y).inv := by
    simp only [marginalFst]
    monoidal
  have e : Δ[𝟙_ C] ≫ (marginalFst ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫
      (α_ (𝟙_ C) Y X).inv) ▷ 𝟙_ C) = f₀ ≫ g ≫ (λ_ Y).inv ≫ (ρ_ (𝟙_ C ⊗ Y)).inv := by
    rw [e1, marginalFst_comp_copy_whiskerRight, copy_unit]
    monoidal
  rw [← e]
  exact isConditional_unique_as hb (IsConditional.filterStep_zero f₀ g hu)

end MarkovCategory

namespace CopyDiscardCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

/-- For `f₀ : 𝟙_ C ⟶ X`, `g : X ⟶ Y` and `b : (𝟙_ C ⊗ Y) ⊗ 𝟙_ C ⟶ X`, `b` is a conditional of
`(λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫ (α_ (𝟙_ C) Y X).inv` on `𝟙_ C ⊗ Y` iff
`(λ_ Y).inv ≫ (ρ_ (𝟙_ C ⊗ Y)).inv ≫ b` is a Bayesian inverse of `g` with respect to `f₀`. -/
theorem isConditional_filterStep_zero_iff {X Y : C} (f₀ : 𝟙_ C ⟶ X) (g : X ⟶ Y)
    (b : (𝟙_ C ⊗ Y) ⊗ 𝟙_ C ⟶ X) :
    IsConditional ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫
      (α_ (𝟙_ C) Y X).inv) b ↔
      IsBayesianInverse f₀ g ((λ_ Y).inv ≫ (ρ_ (𝟙_ C ⊗ Y)).inv ≫ b) := by
  rw [isBayesianInverse_iff_isConditional]
  unfold IsConditional
  generalize f₀ ≫ Δ[X] ≫ (g ▷ X) = m
  have e1 : marginalFst ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ m) ≫ (α_ (𝟙_ C) Y X).inv) =
      marginalFst m ≫ (λ_ Y).inv := by
    simp only [marginalFst]
    monoidal
  rw [e1, copy_tensor, copy_unit]
  generalize marginalFst m = n
  have e2 : (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ m) ≫ (α_ (𝟙_ C) Y X).inv = m ≫ ((λ_ Y).inv ▷ X) := by
    monoidal
  have e3 : (λ_ (𝟙_ C)).inv ≫ ((n ≫ (λ_ Y).inv) ▷ 𝟙_ C) ≫
      ((((λ_ (𝟙_ C)).inv ⊗ₘ Δ[Y]) ≫ tensorμ (𝟙_ C) (𝟙_ C) Y Y) ▷ 𝟙_ C) ≫
      (α_ (𝟙_ C ⊗ Y) (𝟙_ C ⊗ Y) (𝟙_ C)).hom ≫ ((𝟙_ C ⊗ Y) ◁ b) =
      ((λ_ (𝟙_ C)).inv ≫ (n ▷ 𝟙_ C) ≫ (Δ[Y] ▷ 𝟙_ C) ≫ (α_ Y Y (𝟙_ C)).hom ≫
        (Y ◁ ((ρ_ Y).hom ≫ (λ_ Y).inv ≫ (ρ_ (𝟙_ C ⊗ Y)).inv ≫ b))) ≫ ((λ_ Y).inv ▷ X) := by
    simp only [tensorμ, braiding_tensorUnit_left]
    monoidal
  rw [e2, e3]
  exact cancel_mono _

/-- For `f₀ : 𝟙_ C ⟶ X`, `g : X ⟶ Y` and a conditional `b : (𝟙_ C ⊗ Y) ⊗ 𝟙_ C ⟶ X` of
`(λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫ (α_ (𝟙_ C) Y X).inv` on `𝟙_ C ⊗ Y`,
`(λ_ Y).inv ≫ (ρ_ (𝟙_ C ⊗ Y)).inv ≫ b` is a Bayesian inverse of `g` with respect to `f₀`
(arXiv:2401.14669v3, Prop. 4.2, the sentence after eq. (4.4)). -/
theorem isBayesianInverse_of_isConditional_filterStep_zero {X Y : C} (f₀ : 𝟙_ C ⟶ X)
    (g : X ⟶ Y) {b : (𝟙_ C ⊗ Y) ⊗ 𝟙_ C ⟶ X}
    (hb : IsConditional ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫
      (α_ (𝟙_ C) Y X).inv) b) :
    IsBayesianInverse f₀ g ((λ_ Y).inv ≫ (ρ_ (𝟙_ C ⊗ Y)).inv ≫ b) :=
  (isConditional_filterStep_zero_iff f₀ g b).mp hb

/-- For a deterministic `h : 𝟙_ C ⟶ H`, `k : H ⊗ 𝟙_ C ⟶ Z`, `f : Z ⟶ X`, `g : X ⟶ Y` and a
conditional `u : Y ⊗ (H ⊗ 𝟙_ C) ⟶ X` of `k ≫ f ≫ Δ[X] ≫ (g ▷ X)` on `Y`,
`(Y ◁ (h ≫ (ρ_ H).inv)) ≫ u` is a conditional of
`((h ≫ (ρ_ H).inv) ≫ k) ≫ f ≫ Δ[X] ≫ (g ▷ X)` on `Y` (arXiv:2401.14669v3, Prop. 4.7,
eq. (4.5)). -/
theorem IsConditional.instFilterStep {H Z X Y : C} (h : 𝟙_ C ⟶ H) [Deterministic h]
    {k : H ⊗ 𝟙_ C ⟶ Z} (f : Z ⟶ X) (g : X ⟶ Y) {u : Y ⊗ (H ⊗ 𝟙_ C) ⟶ X}
    (hu : IsConditional (k ≫ f ≫ Δ[X] ≫ (g ▷ X)) u) :
    IsConditional (((h ≫ (ρ_ H).inv) ≫ k) ≫ f ≫ Δ[X] ≫ (g ▷ X))
      ((Y ◁ (h ≫ (ρ_ H).inv)) ≫ u) := by
  rw [Category.assoc]
  exact hu.deterministic_comp (h ≫ (ρ_ H).inv)

end CopyDiscardCategory

namespace BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

/-- For states `h : 𝟙_ C ⟶ H` and `y : 𝟙_ C ⟶ Y` and `u : Y ⊗ (H ⊗ 𝟙_ C) ⟶ X`,
`((β_ H Y).hom ▷ 𝟙_ C) ≫ (α_ Y H (𝟙_ C)).hom ≫ u` precomposed with
`(λ_ (𝟙_ C)).inv ≫ (h ⊗ₘ y) ≫ (ρ_ (H ⊗ Y)).inv` equals
`y ≫ (ρ_ Y).inv ≫ (Y ◁ (h ≫ (ρ_ H).inv)) ≫ u` (arXiv:2401.14669v3, Def. 4.6). -/
theorem filterStep_comp_tensorHom {H X Y : C} (h : 𝟙_ C ⟶ H) (y : 𝟙_ C ⟶ Y)
    (u : Y ⊗ (H ⊗ 𝟙_ C) ⟶ X) :
    (λ_ (𝟙_ C)).inv ≫ (h ⊗ₘ y) ≫ (ρ_ (H ⊗ Y)).inv ≫
        ((β_ H Y).hom ▷ 𝟙_ C) ≫ (α_ Y H (𝟙_ C)).hom ≫ u =
      y ≫ (ρ_ Y).inv ≫ (Y ◁ (h ≫ (ρ_ H).inv)) ≫ u := by
  calc (λ_ (𝟙_ C)).inv ≫ (h ⊗ₘ y) ≫ (ρ_ (H ⊗ Y)).inv ≫
        ((β_ H Y).hom ▷ 𝟙_ C) ≫ (α_ Y H (𝟙_ C)).hom ≫ u =
      (λ_ (𝟙_ C)).inv ≫ ((h ⊗ₘ y) ≫ (β_ H Y).hom) ≫ (ρ_ (Y ⊗ H)).inv ≫
        (α_ Y H (𝟙_ C)).hom ≫ u := by monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ ((β_ (𝟙_ C) (𝟙_ C)).hom ≫ (y ⊗ₘ h)) ≫ (ρ_ (Y ⊗ H)).inv ≫
        (α_ Y H (𝟙_ C)).hom ≫ u := by rw [BraidedCategory.braiding_naturality]
    _ = y ≫ (ρ_ Y).inv ≫ (Y ◁ (h ≫ (ρ_ H).inv)) ≫ u := by
      rw [braiding_tensorUnit_left, tensorHom_def, rightUnitor_inv_naturality_assoc]
      monoidal

end BraidedCategory

end CategoryTheory
