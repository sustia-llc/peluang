/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Kernel.Posterior
public import Peluang.BayesianInverse
public import Peluang.Instances.Stoch.AlmostSure

/-!
# Bayesian inverses in `Stoch`

## Main definitions

* `Stoch.posterior` - the morphism of Mathlib's posterior kernel, for a state `p` and `f : X ⟶ Y`.

## Main results

* `Stoch.isBayesianInverse_iff` - Bayesian inverses in `Stoch` as an equation of measures.
* `Stoch.isBayesianInverse_posterior` - `posterior p f` is a Bayesian inverse of `f`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ComonObj CopyDiscardCategory MeasureTheory ProbabilityTheory
open scoped SFinKer

universe u

namespace Stoch

-- WITNESS: none (about measures; no engine meaning)
/-- For `p : A ⟶ X`, `f : X ⟶ Y` and `g : Y ⟶ X` in `Stoch`, `g` is a Bayesian inverse of `f` with
respect to `p` iff, for each `a`, the composition-product of `p a` and `f` is that of the law
`f ∘ₘ p a` and `g` with its two components swapped. -/
theorem isBayesianInverse_iff {A X Y : Stoch.{u}} (p : A ⟶ X) (f : X ⟶ Y) (g : Y ⟶ X) :
    IsBayesianInverse p f g ↔
      ∀ a, ker p a ⊗ₘ ker f = ((ker f ∘ₘ ker p a) ⊗ₘ ker g).map Prod.swap := by
  have key : IsBayesianInverse p f g ↔
      ((Kernel.id ∥ₖ ker f) ∘ₖ Kernel.copy X.obj) ∘ₖ ker p =
      ((ker g ∥ₖ Kernel.id) ∘ₖ Kernel.copy Y.obj) ∘ₖ (ker f ∘ₖ ker p) :=
    ⟨fun h => congrArg (fun k => ker k) h,
      fun h => WideSubcategory.hom_ext _ (SFinKer.hom_ext h)⟩
  rw [key, DFunLike.ext_iff]
  refine forall_congr' fun a => ?_
  rw [Kernel.copy_left_form_apply, Kernel.comp_apply, ← Measure.comp_assoc,
    ← Measure.compProd_eq_parallelComp_comp_copy_comp, Kernel.comp_apply]

/-- For a state `p` on a nonempty standard Borel `X` and `f : X ⟶ Y` in `Stoch`, the morphism
`Y ⟶ X` of the kernel `(ker f)†(ker p PUnit.unit)`. -/
noncomputable def posterior {X Y : Stoch.{u}} [StandardBorelSpace X.obj] [Nonempty X.obj]
    (p : 𝟙_ Stoch.{u} ⟶ X) (f : X ⟶ Y) : Y ⟶ X :=
  ⟨⟨(ker f)†(ker p PUnit.unit), inferInstance⟩,
    inferInstanceAs (IsMarkovKernel ((ker f)†(ker p PUnit.unit)))⟩

-- WITNESS: none (about measures; the finite form is FinStoch.isBayesianInverse_bayesInv)
/-- For a state `p` on a nonempty standard Borel `X` and `f : X ⟶ Y` in `Stoch`, `posterior p f` is
a Bayesian inverse of `f` with respect to `p`. -/
theorem isBayesianInverse_posterior {X Y : Stoch.{u}} [StandardBorelSpace X.obj]
    [Nonempty X.obj] (p : 𝟙_ Stoch.{u} ⟶ X) (f : X ⟶ Y) :
    IsBayesianInverse p f (posterior p f) := by
  rw [isBayesianInverse_iff]
  rintro ⟨⟩
  change _ = ((ker f ∘ₘ ker p PUnit.unit) ⊗ₘ (ker f)†(ker p PUnit.unit)).map Prod.swap
  rw [compProd_posterior_eq_map_swap, Measure.map_map measurable_swap measurable_swap,
    Prod.swap_swap_eq, Measure.map_id]

end Stoch
