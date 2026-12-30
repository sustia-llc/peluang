/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.Stoch.Conditional
import PeluangLint

/-!
# Tests for `Peluang.Instances.Stoch.Conditional`

Each theorem applied at variables, the kernels of `ofKernel` and `ofMeasure` by `rfl`, and a
conditional of a morphism into `ℝ ⊗ ℝ` with a parameter space `ℝ`.
-/

public section

open CategoryTheory MonoidalCategory CopyDiscardCategory MeasureTheory ProbabilityTheory
open scoped SFinKer

universe u

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ}

example (m : Kernel α β) [IsMarkovKernel m] (η : Kernel (β × α) γ) [IsMarkovKernel η] :
    ((((Kernel.id ∥ₖ η) ∘ₖ deterministic MeasurableEquiv.prodAssoc (by fun_prop)) ∘ₖ
      (copy β ∥ₖ Kernel.id)) ∘ₖ (m ∥ₖ Kernel.id)) ∘ₖ copy α = m ⊗ₖ η.swapLeft :=
  conditional_form_eq_compProd m η

example (κ : Kernel α (β × γ)) :
    (Kernel.id.map (Prod.fst : β × PUnit.{u + 1} → β) ∘ₖ
      (Kernel.id ∥ₖ discard γ)) ∘ₖ κ = fst κ :=
  marginal_form_eq_fst κ

end ProbabilityTheory.Kernel

namespace Stoch

variable {A X Y : Stoch.{u}}

example (κ : Kernel X.obj Y.obj) [IsMarkovKernel κ] : ker (ofKernel κ) = κ := rfl

example (μ : Measure X.obj) [IsProbabilityMeasure μ] : ker (ofMeasure μ) PUnit.unit = μ := rfl

example (f : A ⟶ X ⊗ Y) (g : X ⊗ A ⟶ Y) :
    IsConditional f g ↔ ker₂ f = Kernel.fst (ker₂ f) ⊗ₖ (ker g).swapLeft :=
  isConditional_iff f g

example [StandardBorelSpace Y.obj] [Nonempty Y.obj]
    [MeasurableSpace.CountableOrCountablyGenerated A.obj X.obj] (f : A ⟶ X ⊗ Y) :
    IsConditional f (cond f) :=
  isConditional_cond f

example [StandardBorelSpace Y.obj]
    [MeasurableSpace.CountableOrCountablyGenerated A.obj X.obj] (f : A ⟶ X ⊗ Y) :
    ∃ g, IsConditional f g :=
  exists_isConditional f

example (f : of ℝ ⟶ of ℝ ⊗ of ℝ) : IsConditional f (cond f) :=
  isConditional_cond f

variable (μ : Measure (X.obj × Y.obj)) [IsProbabilityMeasure μ] (κ : Kernel X.obj Y.obj)
  [IsMarkovKernel κ]

example : IsConditional (ofMeasure (X := X ⊗ Y) μ) ((ρ_ X).hom ≫ ofKernel κ) ↔ μ = μ.fst ⊗ₘ κ :=
  isConditional_ofMeasure_iff μ κ

example : IsConditional (ofMeasure (X := X ⊗ Y) μ) ((ρ_ X).hom ≫ ofKernel κ) ↔
    ∀ S T, MeasurableSet S → MeasurableSet T → μ (S ×ˢ T) = ∫⁻ x in S, κ x T ∂μ.fst :=
  isConditional_ofMeasure_iff_setLIntegral μ κ

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → X.obj} {V : Ω → Y.obj}
    [IsProbabilityMeasure (P.map fun ω ↦ (U ω, V ω))] (h : HasCondDistrib V U κ P) :
    IsConditional (ofMeasure (X := X ⊗ Y) (P.map fun ω ↦ (U ω, V ω)))
      ((ρ_ X).hom ≫ ofKernel κ) :=
  isConditional_of_hasCondDistrib h

end Stoch
