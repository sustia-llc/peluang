/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Gaussian
meta import Peluang.Gaussian
import PeluangLint

/-!
# Tests for `Peluang.Gaussian`

Each theorem applied at variables, instance search for the two `IsMarkovKernel` instances, and
values of `condMean` and `condCov` over `ℚ` by `#guard`, one of them at a diagonal entry `0`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp

namespace ProbabilityTheory.Gaussian

section Field

variable {ι K L : Type*} [Field K] [Field L]

example (μ : ι → K) (S : Matrix ι ι K) (s : ι) (x : K) (i : ι) :
    condMean μ S s x i = μ i + S i s * (S s s)⁻¹ * (x - μ s) :=
  rfl

example (S : Matrix ι ι K) (s i j : ι) : condCov S s i j = S i j - S i s * (S s s)⁻¹ * S s j :=
  rfl

example (f : K →+* L) (μ : ι → K) (S : Matrix ι ι K) (s : ι) (x : K) (i : ι) :
    condMean (f ∘ μ) (S.map f) s (f x) i = f (condMean μ S s x i) :=
  condMean_map f μ S s x i

example (f : K →+* L) (S : Matrix ι ι K) (s : ι) : condCov (S.map f) s = (condCov S s).map f :=
  condCov_map f S s

end Field

set_option linter.hashCommand false in
#guard condMean ![5, 7] (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) 0 6 1 = 15 / 2

set_option linter.hashCommand false in
#guard condCov (!![2, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 1 = 3 / 2

set_option linter.hashCommand false in
#guard condMean ![5, 7] (!![0, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℚ) 0 6 0 = 5

section Real

variable {ι : Type*} {S : Matrix ι ι ℝ}

example (hS : S.PosSemidef) {s : ι} (h : S s s = 0) (i : ι) : S i s = 0 :=
  hS.apply_eq_zero_of_diag_eq_zero h i

example (hS : S.PosSemidef) (s i : ι) : S i s * (S s s)⁻¹ * S s s = S i s :=
  hS.mul_inv_mul_self s i

example [Finite ι] (hS : S.PosSemidef) (s : ι) : (condCov S s).PosSemidef :=
  posSemidef_condCov hS s

example (m x : ℝ) {v : NNReal} (hv : v ≠ 0) :
    Real.log (gaussianPDFReal m v x) =
      -(1 / 2) * ((x - m) ^ 2 / v + Real.log v + Real.log (2 * Real.pi)) :=
  log_gaussianPDFReal m x hv

variable [Fintype ι] [DecidableEq ι]

example (s : ι) (x : ι → ℝ) (i : ι) :
    (residualMatrix S s *ᵥ x) i = x i - S i s * (S s s)⁻¹ * x s :=
  residualMatrix_mulVec s x i

example (s : ι) (T : Matrix ι ι ℝ) (i j : ι) :
    (residualMatrix S s * T) i j = T i j - S i s * (S s s)⁻¹ * T s j :=
  residualMatrix_mul s T i j

example (hS : S.PosSemidef) (s : ι) :
    residualMatrix S s * S * (residualMatrix S s)ᵀ = condCov S s :=
  residualMatrix_conj hS s

example (hS : S.PosSemidef) (m c : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    (multivariateGaussian m S).map (fun ω ↦ c + toEuclideanCLM (𝕜 := ℝ) A ω) =
      multivariateGaussian (c + toEuclideanCLM (𝕜 := ℝ) A m) (A * S * Aᵀ) :=
  map_multivariateGaussian hS m c A

example (hS : S.PosSemidef) (μ : ι → ℝ) (s : ι) (x : ℝ) :
    condKernel μ S s x =
      (multivariateGaussian (toLp 2 μ) (condCov S s)).map
        (toLp 2 (fun i ↦ S i s * (S s s)⁻¹ * (x - μ s)) + ·) :=
  condKernel_apply hS μ s x

example (μ : ι → ℝ) (s : ι) : IsMarkovKernel (condKernel μ S s) :=
  inferInstance

example (hS : S.PosSemidef) (μ : ι → ℝ) (s : ι) :
    HasCondDistrib id (fun ω : EuclideanSpace ℝ ι ↦ ω s) (condKernel μ S s)
      (multivariateGaussian (toLp 2 μ) S) :=
  hasCondDistrib_multivariateGaussian hS μ s

example (hS : S.PosSemidef) (μ : ι → ℝ) {s : ι} (hs : 0 < S s s) :
    (multivariateGaussian (toLp 2 μ) S).map (fun ω ↦ ω s) =
      volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp
        (-(1 / 2) * ((x - μ s) ^ 2 / S s s + Real.log (S s s) + Real.log (2 * Real.pi)))) :=
  map_eval_multivariateGaussian_eq_withDensity hS μ hs

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {m : 𝓧 → ι → ℝ}

example (hm : Measurable m) (C : Matrix ι ι ℝ) : IsMarkovKernel (gaussianKernel m hm C) :=
  inferInstance

example (hm : Measurable m) (C : Matrix ι ι ℝ) (s : ι) :
    Measurable fun p : 𝓧 × ℝ ↦ condMean (m p.1) C s p.2 :=
  measurable_condMean hm C s

example (hm : Measurable m) {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (s : ι) :
    (gaussianKernel m hm C).map (fun ω : EuclideanSpace ℝ ι ↦ (ω s, ω)) =
      (gaussianKernel m hm C).map (fun ω : EuclideanSpace ℝ ι ↦ ω s) ⊗ₖ
        gaussianKernel (fun p : 𝓧 × ℝ ↦ condMean (m p.1) C s p.2) (measurable_condMean hm C s)
          (condCov C s) :=
  map_gaussianKernel_eq_compProd hm hC s

example {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    {X : EuclideanSpace ℝ ι → 𝓧} (hm : Measurable m) {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (s : ι) (h : HasCondDistrib id X (gaussianKernel m hm C) P) :
    HasCondDistrib id (fun ω ↦ (X ω, ω s))
      (gaussianKernel (fun p : 𝓧 × ℝ ↦ condMean (m p.1) C s p.2) (measurable_condMean hm C s)
        (condCov C s)) P :=
  hasCondDistrib_read hm hC s h

end Real

end ProbabilityTheory.Gaussian
