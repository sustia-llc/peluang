/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.Stoch.Borel
public import Peluang.Instances.Stoch.Gaussian
import PeluangLint

/-!
# Tests for `Peluang.Instances.Stoch.Gaussian`

Each theorem applied at variables, and `isConditional_condKernel` read in `BorelStoch`.
-/

public section

open CategoryTheory MonoidalCategory CopyDiscardCategory MeasureTheory Matrix WithLp

namespace ProbabilityTheory.Gaussian

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

example (hS : S.PosSemidef) (μ : ι → ℝ) (s : ι) :
    IsConditional
      (Stoch.ofMeasure (X := Stoch.of ℝ ⊗ Stoch.of (EuclideanSpace ℝ ι))
        ((multivariateGaussian (toLp 2 μ) S).map fun ω ↦ (ω s, id ω)))
      ((ρ_ (Stoch.of ℝ)).hom ≫
        Stoch.ofKernel (X := Stoch.of ℝ) (Y := Stoch.of (EuclideanSpace ℝ ι))
          (condKernel μ S s)) :=
  isConditional_condKernel hS μ s

example (hS : S.PosSemidef) (μ : ι → ℝ) (s : ι)
    (hr : Measurable fun (ω : EuclideanSpace ℝ ι) (i : {i // i ≠ s}) ↦ ω i) :
    haveI := Kernel.IsMarkovKernel.map (condKernel μ S s) hr
    IsConditional
      (Stoch.ofMeasure (X := Stoch.of ℝ ⊗ Stoch.of ({i // i ≠ s} → ℝ))
        ((multivariateGaussian (toLp 2 μ) S).map
          fun ω ↦ (ω s, fun i : {i // i ≠ s} ↦ ω i)))
      ((ρ_ (Stoch.of ℝ)).hom ≫
        Stoch.ofKernel (X := Stoch.of ℝ) (Y := Stoch.of ({i // i ≠ s} → ℝ))
          ((condKernel μ S s).map fun ω i ↦ ω i)) :=
  isConditional_condKernel_map_restrict hS μ s

example {A : Type} [MeasurableSpace A] {m : A → ι → ℝ} (hm : Measurable m) {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) (s : ι)
    [IsMarkovKernel ((gaussianKernel m hm C).map fun ω : EuclideanSpace ℝ ι ↦ (ω s, ω))]
    (hc : Measurable fun p : ℝ × A ↦ condMean (m p.2) C s p.1) :
    IsConditional
      (Stoch.ofKernel (X := Stoch.of A) (Y := Stoch.of ℝ ⊗ Stoch.of (EuclideanSpace ℝ ι))
        ((gaussianKernel m hm C).map fun ω ↦ (ω s, ω)))
      (Stoch.ofKernel (X := Stoch.of ℝ ⊗ Stoch.of A) (Y := Stoch.of (EuclideanSpace ℝ ι))
        (gaussianKernel (fun p : ℝ × A ↦ condMean (m p.2) C s p.1) hc (condCov C s))) :=
  isConditional_gaussianKernel hm hC s

example (hS : S.PosSemidef) (μ : ι → ℝ) (s : ι) :
    IsConditional (C := BorelStoch.{0}) (A := 𝟙_ BorelStoch.{0})
      (X := ⟨Stoch.of ℝ, inferInstanceAs (StandardBorelSpace ℝ)⟩)
      (Y := ⟨Stoch.of (EuclideanSpace ℝ ι),
        inferInstanceAs (StandardBorelSpace (EuclideanSpace ℝ ι))⟩)
      (ObjectProperty.homMk (Stoch.ofMeasure (X := Stoch.of ℝ ⊗ Stoch.of (EuclideanSpace ℝ ι))
        ((multivariateGaussian (toLp 2 μ) S).map fun ω ↦ (ω s, id ω))))
      ((ρ_ _).hom ≫ ObjectProperty.homMk
        (Stoch.ofKernel (X := Stoch.of ℝ) (Y := Stoch.of (EuclideanSpace ℝ ι))
          (condKernel μ S s))) :=
  (ObjectProperty.isConditional_iff_hom _ _).2 (isConditional_condKernel hS μ s)

end ProbabilityTheory.Gaussian
