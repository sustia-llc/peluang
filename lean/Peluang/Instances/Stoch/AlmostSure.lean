/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Kernel.CompProdEqIff
public import Peluang.Instances.Stoch.Conditional

/-!
# Almost-sure equality in `Stoch`

## Main results

* `Stoch.almostSurelyEq_iff_setLIntegral` - `p`-almost sure equality as an equation of integrals.
* `Stoch.almostSurelyEq_iff_forall_ae` - as almost-everywhere equality of the values at each
  measurable set.
* `Stoch.almostSurelyEq_iff` - as almost-everywhere equality of the kernels, for `X`, `Y` with
  `CountableOrCountablyGenerated X Y`.

## References

* [Fritz, *A synthetic approach to Markov kernels, conditional independence
  and theorems on sufficient statistics*][fritz2020], Def. 13.1, Example 13.3.
-/

public section

open CategoryTheory MonoidalCategory ComonObj CopyDiscardCategory MeasureTheory ProbabilityTheory
open scoped SFinKer

universe u

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ}

-- WITNESS: none (a step of the proof of Stoch.almostSurelyEq_iff_compProd)
/-- For a Markov kernel `p` from `α` to `β` and a kernel `f` from `β` to `γ`, applying `p` at `a`,
copying its output and applying `f` to the left copy gives the composition-product of `p a` and `f`
with its two components swapped. -/
theorem copy_left_form_apply (p : Kernel α β) [IsMarkovKernel p] (f : Kernel β γ) (a : α) :
    (((f ∥ₖ Kernel.id) ∘ₖ copy β) ∘ₖ p) a = (p a ⊗ₘ f).map Prod.swap := by
  have h : (f ∥ₖ Kernel.id) ∘ₖ copy β = swap β γ ∘ₖ ((Kernel.id ∥ₖ f) ∘ₖ copy β) := by
    rw [← comp_assoc, swap_parallelComp, comp_assoc, swap_copy]
  rw [comp_apply, h, ← Measure.comp_assoc, ← Measure.comp_assoc,
    ← Measure.compProd_eq_parallelComp_comp_copy_comp, Measure.swap_comp]

end ProbabilityTheory.Kernel

namespace Stoch

variable {A X Y : Stoch.{u}}

-- WITNESS: none (about measures; the finite form is FinStoch.copy_comp_whiskerRight_mass)
/-- For `p : A ⟶ X` and `f g : X ⟶ Y` in `Stoch`, `f` and `g` are `p`-almost surely equal iff the
composition-products of `p a` with `f` and with `g` are equal for each `a` (Fritz 2020, Def. 13.1
(p. 73), whose equation is of morphisms of any Markov category). -/
theorem almostSurelyEq_iff_compProd (p : A ⟶ X) (f g : X ⟶ Y) :
    AlmostSurelyEq p f g ↔ ∀ a, ker p a ⊗ₘ ker f = ker p a ⊗ₘ ker g := by
  have key : AlmostSurelyEq p f g ↔
      ((ker f ∥ₖ Kernel.id) ∘ₖ Kernel.copy X.obj) ∘ₖ ker p =
      ((ker g ∥ₖ Kernel.id) ∘ₖ Kernel.copy X.obj) ∘ₖ ker p :=
    ⟨fun h => congrArg (fun k => ker k) h,
      fun h => WideSubcategory.hom_ext _ (SFinKer.hom_ext h)⟩
  rw [key, DFunLike.ext_iff]
  refine forall_congr' fun a => ?_
  rw [Kernel.copy_left_form_apply, Kernel.copy_left_form_apply]
  exact (MeasurableEquiv.prodComm.map_measurableEquiv_injective).eq_iff

-- WITNESS: none (about integrals; the finite form is FinStoch.almostSurelyEq_iff)
/-- For `p : A ⟶ X` and `f g : X ⟶ Y` in `Stoch`, `f` and `g` are `p`-almost surely equal iff the
integrals over `S` of `f x T` and of `g x T` with respect to `p a` are equal for each `a` and all
measurable `S` and `T` (Fritz 2020, Example 13.3, eq. (13.1) (p. 74)). -/
theorem almostSurelyEq_iff_setLIntegral (p : A ⟶ X) (f g : X ⟶ Y) :
    AlmostSurelyEq p f g ↔ ∀ a S T, MeasurableSet S → MeasurableSet T →
      ∫⁻ x in S, ker f x T ∂ker p a = ∫⁻ x in S, ker g x T ∂ker p a := by
  rw [almostSurelyEq_iff_compProd]
  refine forall_congr' fun a => ⟨fun h S T hS hT => ?_, fun h => Measure.ext_prod fun hS hT => ?_⟩
  · rw [← Measure.compProd_apply_prod hS hT, h, Measure.compProd_apply_prod hS hT]
  · rw [Measure.compProd_apply_prod hS hT, h _ _ hS hT, Measure.compProd_apply_prod hS hT]

-- WITNESS: none (about null sets; the finite form is FinStoch.almostSurelyEq_iff)
/-- For `p : A ⟶ X` and `f g : X ⟶ Y` in `Stoch`, `f` and `g` are `p`-almost surely equal iff, for
each `a` and each measurable `T`, `f x T = g x T` for `p a`-almost every `x`, with a null set that
can depend on `T` (Fritz 2020, Example 13.3 (p. 74), the text after eq. (13.1)). -/
theorem almostSurelyEq_iff_forall_ae (p : A ⟶ X) (f g : X ⟶ Y) :
    AlmostSurelyEq p f g ↔ ∀ a T, MeasurableSet T →
      (fun x => ker f x T) =ᵐ[ker p a] fun x => ker g x T := by
  rw [almostSurelyEq_iff_setLIntegral]
  exact ⟨fun h a T hT => ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (Kernel.measurable_coe _ hT) (Kernel.measurable_coe _ hT) fun S hS _ => h a S T hS hT,
    fun h a S T _ hT => lintegral_congr_ae (ae_restrict_of_ae (h a T hT))⟩

-- WITNESS: none (about null sets; the finite form is FinStoch.almostSurelyEq_iff)
/-- For `p : A ⟶ X` and `f g : X ⟶ Y` in `Stoch` with `X` countable or `Y` countably generated, `f`
and `g` are `p`-almost surely equal iff, for each `a`, the measures `f x` and `g x` are equal for
`p a`-almost every `x`. Fritz 2020, Example 13.3 (p. 74) states it for the images of measurable maps
and countably generated σ-algebras. -/
theorem almostSurelyEq_iff [MeasurableSpace.CountableOrCountablyGenerated X.obj Y.obj]
    (p : A ⟶ X) (f g : X ⟶ Y) : AlmostSurelyEq p f g ↔ ∀ a, ker f =ᵐ[ker p a] ker g := by
  rw [almostSurelyEq_iff_compProd]
  exact forall_congr' fun a => Kernel.compProd_eq_iff

end Stoch
