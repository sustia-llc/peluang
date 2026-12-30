/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Gaussian
public import Peluang.Instances.Stoch.Conditional

/-!
# Conditionals of Gaussian laws in `Stoch`

The conditionals, on one coordinate, of the pair of that coordinate and the vector.

## Main results

* `isConditional_condKernel` - for a Gaussian state, `condKernel` is the conditional.
* `isConditional_condKernel_map_restrict` - the same with the other coordinates as second output.
* `isConditional_gaussianKernel` - for a Gaussian kernel with an input.

## References

* [Fritz, *A synthetic approach to Markov kernels, conditional independence
  and theorems on sufficient statistics*][fritz2020], Example 11.8.
-/

public section

open CategoryTheory MonoidalCategory CopyDiscardCategory MeasureTheory Matrix WithLp
open scoped SFinKer

namespace ProbabilityTheory.Gaussian

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

-- WITNESS: none (about measures; the conditional law is hasCondDistrib_multivariateGaussian)
/-- For the Gaussian law with the mean `μ` and a positive semidefinite covariance `S`,
`(ρ_ ℝ).hom ≫ condKernel μ S s` is a conditional in `Stoch` of the state of the pair of the
coordinate `s` and the vector. -/
theorem isConditional_condKernel (hS : S.PosSemidef) (μ : ι → ℝ) (s : ι) :
    IsConditional
      (Stoch.ofMeasure (X := Stoch.of ℝ ⊗ Stoch.of (EuclideanSpace ℝ ι))
        ((multivariateGaussian (toLp 2 μ) S).map fun ω ↦ (ω s, id ω)))
      ((ρ_ (Stoch.of ℝ)).hom ≫
        Stoch.ofKernel (X := Stoch.of ℝ) (Y := Stoch.of (EuclideanSpace ℝ ι))
          (condKernel μ S s)) :=
  Stoch.isConditional_of_hasCondDistrib (hasCondDistrib_multivariateGaussian hS μ s)

-- WITNESS: none (about measures; the conditional law is hasCondDistrib_multivariateGaussian)
/-- For the Gaussian law with the mean `μ` and a positive semidefinite covariance `S`, the image of
`condKernel μ S s` under the restriction to the coordinates other than `s` gives a conditional in
`Stoch` of the state of the pair of the coordinate `s` and that restriction. -/
theorem isConditional_condKernel_map_restrict (hS : S.PosSemidef) (μ : ι → ℝ) (s : ι) :
    letI r : EuclideanSpace ℝ ι → ({i // i ≠ s} → ℝ) := fun ω i ↦ ω i
    haveI hr : Measurable r := by fun_prop
    haveI := Kernel.IsMarkovKernel.map (condKernel μ S s) hr
    IsConditional
      (Stoch.ofMeasure (X := Stoch.of ℝ ⊗ Stoch.of ({i // i ≠ s} → ℝ))
        ((multivariateGaussian (toLp 2 μ) S).map fun ω ↦ (ω s, (r ∘ id) ω)))
      ((ρ_ (Stoch.of ℝ)).hom ≫
        Stoch.ofKernel (X := Stoch.of ℝ) (Y := Stoch.of ({i // i ≠ s} → ℝ))
          ((condKernel μ S s).map r)) := by
  have hr : Measurable fun (ω : EuclideanSpace ℝ ι) (i : {i // i ≠ s}) ↦ ω i := by fun_prop
  have := Kernel.IsMarkovKernel.map (condKernel μ S s) hr
  exact Stoch.isConditional_of_hasCondDistrib
    ((hasCondDistrib_multivariateGaussian hS μ s).comp_left hr)

-- WITNESS: none (about measures; the conditional law is hasCondDistrib_read)
/-- For a measurable `m : A → ι → ℝ` and a positive semidefinite `C`, let `f : A ⟶ ℝ ⊗ ℝ^ι` in
`Stoch` take `a` to the law of the pair of the coordinate `s` and the vector, under the Gaussian law
with the mean `m a` and the covariance `C`. The kernel that takes `(y, a)` to the Gaussian law with
the mean `condMean (m a) C s y` and the covariance `condCov C s` is a conditional of `f` on `ℝ`.
Fritz 2020, Example 11.8 (p. 43) has an affine mean, an output `X` of any finite dimension and an
output `Y` in place of the vector. -/
theorem isConditional_gaussianKernel {A : Type} [MeasurableSpace A] {m : A → ι → ℝ}
    (hm : Measurable m) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (s : ι) :
    haveI := Kernel.IsMarkovKernel.map (gaussianKernel m hm C)
      (by fun_prop : Measurable fun ω : EuclideanSpace ℝ ι ↦ (ω s, ω))
    IsConditional
      (Stoch.ofKernel (X := Stoch.of A) (Y := Stoch.of ℝ ⊗ Stoch.of (EuclideanSpace ℝ ι))
        ((gaussianKernel m hm C).map fun ω ↦ (ω s, ω)))
      (Stoch.ofKernel (X := Stoch.of ℝ ⊗ Stoch.of A) (Y := Stoch.of (EuclideanSpace ℝ ι))
        (gaussianKernel (fun p : ℝ × A ↦ condMean (m p.2) C s p.1)
          ((measurable_condMean hm C s).comp measurable_swap) (condCov C s))) := by
  refine (Stoch.isConditional_iff _ _).2 ((map_gaussianKernel_eq_compProd hm hC s).trans ?_)
  have h : ((gaussianKernel m hm C).map fun ω : EuclideanSpace ℝ ι ↦ (ω s, ω)).fst =
      (gaussianKernel m hm C).map fun ω ↦ ω s := by
    rw [Kernel.fst_eq, ← Kernel.map_comp_right _ (by fun_prop) measurable_fst]
    rfl
  rw [← h]
  rfl

end ProbabilityTheory.Gaussian
