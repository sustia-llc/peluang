/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.BayesFilter
public import Peluang.Instances.FinStoch.BayesFilter
import PeluangLint

/-!
# Tests for `Peluang.Instances.FinStoch.BayesFilter`

Each theorem applied at variables, eq. (4.7) of arXiv:2401.14669v3 from `comp_mass`, and
`IsConditional.filterStep` and `IsConditional.instFilterStep` at the conditionals `cond` of a
pair of `bernoulli` states and of the morphisms `boolObj ⟶ Fin 3 ⟶ boolObj`.
-/

public section

open CategoryTheory MonoidalCategory ComonObj CopyDiscardCategory
open scoped NNRat

namespace FinStoch

variable {Z X Y : FinStoch}

example (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X) (g : X ⟶ Y) (y : Y.carrier) (x : X.carrier) :
    (filterStep q f g y).mass PUnit.unit x =
      (cond ((q ≫ f) ≫ Δ[X] ≫ (g ▷ X))).mass (y, PUnit.unit) x :=
  filterStep_mass q f g y x

example (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X) (g : X ⟶ Y) (y : Y.carrier) (x : X.carrier)
    (h : ∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' ≠ 0) :
    (filterStep q f g y).mass PUnit.unit x =
      g.mass x y * (q ≫ f).mass PUnit.unit x /
        ∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' :=
  filterStep_mass_of_sum_ne_zero q f g y x h

example (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X) (g : X ⟶ Y) (y : Y.carrier) (x : X.carrier)
    (h : ∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' = 0) :
    (filterStep q f g y).mass PUnit.unit x = (Fintype.card X.carrier : ℚ≥0)⁻¹ :=
  filterStep_mass_of_sum_eq_zero q f g y x h

example (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X) (g : X ⟶ Y) (y : Y.carrier) :
    filterStep q f g y = point y ≫ (ρ_ Y).inv ≫ cond (q ≫ f ≫ Δ[X] ≫ (g ▷ X)) :=
  filterStep_eq_cond q f g y

example (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X) (g : X ⟶ Y) (y : Y.carrier)
    {c : Y ⊗ 𝟙_ FinStoch ⟶ X} (hc : IsConditional (q ≫ f ≫ Δ[X] ≫ (g ▷ X)) c)
    (h : ∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' ≠ 0) :
    filterStep q f g y = point y ≫ (ρ_ Y).inv ≫ c :=
  filterStep_eq_of_isConditional q f g y hc h

example (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X) (g : X ⟶ Y) (y : Y.carrier) (x : X.carrier)
    {c : Y ⊗ 𝟙_ FinStoch ⟶ X} (hc : IsConditional (q ≫ f ≫ Δ[X] ≫ (g ▷ X)) c)
    (h : ∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' ≠ 0) :
    (point y ≫ (ρ_ Y).inv ≫ c).mass PUnit.unit x =
      g.mass x y * (q ≫ f).mass PUnit.unit x /
        ∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' :=
  point_comp_isConditional_mass_of_sum_ne_zero q f g y x hc h

example (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X) (x : X.carrier) :
    (q ≫ f).mass PUnit.unit x = ∑ x', f.mass x' x * q.mass PUnit.unit x' := by
  rw [comp_mass]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

example :
    IsConditional (C := FinStoch)
      (((λ_ (𝟙_ FinStoch)).inv ≫ (bernoulli ⊗ₘ bernoulli)) ≫
        (boolObj ◁ ((Hom.ofFun (X := boolObj) (Y := ⟨Fin 3⟩) fun b => bif b then 0 else 2) ≫
          Δ[_] ≫ ((Hom.ofFun (X := ⟨Fin 3⟩) (Y := boolObj) fun i => decide (i = 0)) ▷ _))) ≫
        (α_ boolObj boolObj _).inv)
      (((β_ boolObj boolObj).hom ▷ 𝟙_ FinStoch) ≫ (α_ boolObj boolObj (𝟙_ FinStoch)).hom ≫
        cond (cond ((λ_ (𝟙_ FinStoch)).inv ≫ (bernoulli ⊗ₘ bernoulli)) ≫
          (Hom.ofFun (X := boolObj) (Y := ⟨Fin 3⟩) fun b => bif b then 0 else 2) ≫
          Δ[_] ≫ ((Hom.ofFun (X := ⟨Fin 3⟩) (Y := boolObj) fun i => decide (i = 0)) ▷ _))) :=
  MarkovCategory.IsConditional.filterStep _ _ (isConditional_cond _) (isConditional_cond _)

example :
    IsConditional (C := FinStoch)
      (((point (K := boolObj) true ≫ (ρ_ boolObj).inv) ≫
        cond ((λ_ (𝟙_ FinStoch)).inv ≫ (bernoulli ⊗ₘ bernoulli))) ≫
        (Hom.ofFun (X := boolObj) (Y := ⟨Fin 3⟩) fun b => bif b then 0 else 2) ≫
        Δ[_] ≫ ((Hom.ofFun (X := ⟨Fin 3⟩) (Y := boolObj) fun i => decide (i = 0)) ▷ _))
      ((boolObj ◁ (point (K := boolObj) true ≫ (ρ_ boolObj).inv)) ≫
        cond (cond ((λ_ (𝟙_ FinStoch)).inv ≫ (bernoulli ⊗ₘ bernoulli)) ≫
          (Hom.ofFun (X := boolObj) (Y := ⟨Fin 3⟩) fun b => bif b then 0 else 2) ≫
          Δ[_] ≫ ((Hom.ofFun (X := ⟨Fin 3⟩) (Y := boolObj) fun i => decide (i = 0)) ▷ _))) := by
  have : Deterministic (point (K := boolObj) true) := deterministic_ofFun _
  exact IsConditional.instFilterStep _ _ _ (isConditional_cond _)

end FinStoch
