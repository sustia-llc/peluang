/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.BayesFilter
import PeluangLint

/-!
# Tests for `Peluang.BayesFilter`

Each theorem applied at variables, and `inferInstance` finding `Deterministic (h ≫ (ρ_ H).inv)`
from `[Deterministic h]`.
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory ComonObj CopyDiscardCategory

section Markov

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory C]

example {A H Z X Y : C} {ψ : A ⟶ H ⊗ Z} {k : H ⊗ A ⟶ Z} (f : Z ⟶ X) (g : X ⟶ Y)
    {u : Y ⊗ (H ⊗ A) ⟶ X} (hk : IsConditional ψ k)
    (hu : IsConditional (k ≫ f ≫ Δ[X] ≫ (g ▷ X)) u) :
    IsConditional (ψ ≫ (H ◁ (f ≫ Δ[X] ≫ (g ▷ X))) ≫ (α_ H Y X).inv)
      (((β_ H Y).hom ▷ A) ≫ (α_ Y H A).hom ≫ u) :=
  MarkovCategory.IsConditional.filterStep f g hk hu

example {A H Z X Y : C} {ψ : A ⟶ H ⊗ Z} {k : H ⊗ A ⟶ Z} (f : Z ⟶ X) (g : X ⟶ Y)
    {u : Y ⊗ (H ⊗ A) ⟶ X} {b : (H ⊗ Y) ⊗ A ⟶ X} (hk : IsConditional ψ k)
    (hu : IsConditional (k ≫ f ≫ Δ[X] ≫ (g ▷ X)) u)
    (hb : IsConditional (ψ ≫ (H ◁ (f ≫ Δ[X] ≫ (g ▷ X))) ≫ (α_ H Y X).inv) b) :
    AlmostSurelyEq (Δ[A] ≫ (marginalFst (ψ ≫ (H ◁ (f ≫ Δ[X] ≫ (g ▷ X))) ≫
      (α_ H Y X).inv) ▷ A)) b (((β_ H Y).hom ▷ A) ≫ (α_ Y H A).hom ≫ u) :=
  MarkovCategory.IsConditional.filterStep_as f g hk hu hb

example : IsConditional (λ_ (𝟙_ C)).inv (λ_ (𝟙_ C)).hom :=
  MarkovCategory.isConditional_leftUnitor_unit

example {X Y : C} (f₀ : 𝟙_ C ⟶ X) (g : X ⟶ Y) {u : Y ⊗ (𝟙_ C ⊗ 𝟙_ C) ⟶ X}
    (hu : IsConditional ((λ_ (𝟙_ C)).hom ≫ f₀ ≫ Δ[X] ≫ (g ▷ X)) u) :
    IsConditional ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫
      (α_ (𝟙_ C) Y X).inv)
      (((β_ (𝟙_ C) Y).hom ▷ 𝟙_ C) ≫ (α_ Y (𝟙_ C) (𝟙_ C)).hom ≫ u) :=
  MarkovCategory.IsConditional.filterStep_zero f₀ g hu

example {X Y : C} (f₀ : 𝟙_ C ⟶ X) (g : X ⟶ Y) {u : Y ⊗ (𝟙_ C ⊗ 𝟙_ C) ⟶ X}
    {b : (𝟙_ C ⊗ Y) ⊗ 𝟙_ C ⟶ X}
    (hu : IsConditional ((λ_ (𝟙_ C)).hom ≫ f₀ ≫ Δ[X] ≫ (g ▷ X)) u)
    (hb : IsConditional ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫
      (α_ (𝟙_ C) Y X).inv) b) :
    AlmostSurelyEq (f₀ ≫ g ≫ (λ_ Y).inv ≫ (ρ_ (𝟙_ C ⊗ Y)).inv) b
      (((β_ (𝟙_ C) Y).hom ▷ 𝟙_ C) ≫ (α_ Y (𝟙_ C) (𝟙_ C)).hom ≫ u) :=
  MarkovCategory.IsConditional.filterStep_zero_as f₀ g hu hb

end Markov

section CopyDiscard

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

example {X Y : C} (f₀ : 𝟙_ C ⟶ X) (g : X ⟶ Y) (b : (𝟙_ C ⊗ Y) ⊗ 𝟙_ C ⟶ X) :
    IsConditional ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫
      (α_ (𝟙_ C) Y X).inv) b ↔
      IsBayesianInverse f₀ g ((λ_ Y).inv ≫ (ρ_ (𝟙_ C ⊗ Y)).inv ≫ b) :=
  isConditional_filterStep_zero_iff f₀ g b

example {X Y : C} (f₀ : 𝟙_ C ⟶ X) (g : X ⟶ Y) {b : (𝟙_ C ⊗ Y) ⊗ 𝟙_ C ⟶ X}
    (hb : IsConditional ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (f₀ ≫ Δ[X] ≫ (g ▷ X))) ≫
      (α_ (𝟙_ C) Y X).inv) b) :
    IsBayesianInverse f₀ g ((λ_ Y).inv ≫ (ρ_ (𝟙_ C ⊗ Y)).inv ≫ b) :=
  isBayesianInverse_of_isConditional_filterStep_zero f₀ g hb

example {H Z X Y : C} (h : 𝟙_ C ⟶ H) [Deterministic h] {k : H ⊗ 𝟙_ C ⟶ Z} (f : Z ⟶ X)
    (g : X ⟶ Y) {u : Y ⊗ (H ⊗ 𝟙_ C) ⟶ X} (hu : IsConditional (k ≫ f ≫ Δ[X] ≫ (g ▷ X)) u) :
    IsConditional (((h ≫ (ρ_ H).inv) ≫ k) ≫ f ≫ Δ[X] ≫ (g ▷ X))
      ((Y ◁ (h ≫ (ρ_ H).inv)) ≫ u) :=
  IsConditional.instFilterStep h f g hu

example {H : C} (h : 𝟙_ C ⟶ H) [Deterministic h] : Deterministic (h ≫ (ρ_ H).inv) :=
  inferInstance

end CopyDiscard

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory C]

example {H X Y : C} (h : 𝟙_ C ⟶ H) (y : 𝟙_ C ⟶ Y) (u : Y ⊗ (H ⊗ 𝟙_ C) ⟶ X) :
    (λ_ (𝟙_ C)).inv ≫ (h ⊗ₘ y) ≫ (ρ_ (H ⊗ Y)).inv ≫
        ((β_ H Y).hom ▷ 𝟙_ C) ≫ (α_ Y H (𝟙_ C)).hom ≫ u =
      y ≫ (ρ_ Y).inv ≫ (Y ◁ (h ≫ (ρ_ H).inv)) ≫ u :=
  BraidedCategory.filterStep_comp_tensorHom h y u

end Braided

end CategoryTheory
