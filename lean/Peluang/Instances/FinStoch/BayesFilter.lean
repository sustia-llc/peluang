/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.FinStoch.BayesianInverse
public import Peluang.Instances.FinStoch.Table

/-!
# One step of the Bayes filter in `FinStoch`

## Main definitions

* `FinStoch.filterStep` - for a state `q : 𝟙_ FinStoch ⟶ Z`, `f : Z ⟶ X`, `g : X ⟶ Y` and
  `y : Y.carrier`, the state `point y ≫ bayesInv (q ≫ f) g : 𝟙_ FinStoch ⟶ X`.

## Main results

* `FinStoch.filterStep_mass_of_sum_ne_zero` - for a nonzero sum
  `∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x'`, the entries of `filterStep q f g y`.
* `FinStoch.filterStep_mass_of_sum_eq_zero` - for a zero sum, the entries of
  `filterStep q f g y`.
* `FinStoch.filterStep_eq_cond` - `filterStep q f g y` is `point y` followed by `(ρ_ Y).inv` and
  the conditional `cond (q ≫ f ≫ Δ[X] ≫ (g ▷ X))` on `Y`.
* `FinStoch.filterStep_eq_of_isConditional` - for a nonzero sum, `filterStep q f g y` is
  `point y` followed by `(ρ_ Y).inv` and any conditional `c` of `q ≫ f ≫ Δ[X] ≫ (g ▷ X)` on `Y`.
* `FinStoch.point_comp_isConditional_mass_of_sum_ne_zero` - for a nonzero sum and any such
  conditional `c`, the entries of `point y ≫ (ρ_ Y).inv ≫ c`.

## References

* [Fritz, Klingler, McNeely, Shah-Mohammed, Wang, *Hidden Markov models and the Bayes filter in
  categorical probability*][fritz_et_al_hmm], arXiv:2401.14669v3, eq. (4.8); Prop. 4.7,
  eq. (4.5).
-/

@[expose] public section

open CategoryTheory MonoidalCategory ComonObj CopyDiscardCategory
open scoped NNRat

namespace FinStoch

/-- For a state `q : 𝟙_ FinStoch ⟶ Z`, `f : Z ⟶ X`, `g : X ⟶ Y` and `y : Y.carrier`, the state
`point y ≫ bayesInv (q ≫ f) g : 𝟙_ FinStoch ⟶ X` (arXiv:2401.14669v3, eq. (4.8)). -/
def filterStep {Z X Y : FinStoch} (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X) (g : X ⟶ Y)
    (y : Y.carrier) : 𝟙_ FinStoch ⟶ X :=
  point y ≫ bayesInv (q ≫ f) g

-- WITNESS: none (unfolds filterStep)
/-- The entry of `filterStep q f g y` at `x` is the entry of `cond ((q ≫ f) ≫ Δ[X] ≫ (g ▷ X))`
at input `(y, PUnit.unit)` and output `x`. -/
theorem filterStep_mass {Z X Y : FinStoch} (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X) (g : X ⟶ Y)
    (y : Y.carrier) (x : X.carrier) :
    (filterStep q f g y).mass PUnit.unit x =
      (cond ((q ≫ f) ≫ Δ[X] ≫ (g ▷ X))).mass (y, PUnit.unit) x := by
  have hρ : (ρ_ Y).inv = Hom.ofFun fun y : Y.carrier => (y, PUnit.unit) := rfl
  rw [filterStep, bayesInv, point_comp_mass, hρ, ofFun_comp_mass]

-- WITNESS: none (step of point_comp_isConditional_mass_of_sum_ne_zero)
/-- For `∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' ≠ 0`, the entry of
`filterStep q f g y` at `x` is `g.mass x y * (q ≫ f).mass PUnit.unit x` divided by that sum
(the step of `point_comp_isConditional_mass_of_sum_ne_zero`). -/
theorem filterStep_mass_of_sum_ne_zero {Z X Y : FinStoch} (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X)
    (g : X ⟶ Y) (y : Y.carrier) (x : X.carrier)
    (h : ∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' ≠ 0) :
    (filterStep q f g y).mass PUnit.unit x =
      g.mass x y * (q ≫ f).mass PUnit.unit x /
        ∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' := by
  have hs (x' : X.carrier) : ((q ≫ f) ≫ Δ[X] ≫ (g ▷ X)).mass PUnit.unit (y, x') =
      g.mass x' y * (q ≫ f).mass PUnit.unit x' := by
    rw [copy_comp_whiskerRight_mass, mul_comm]
  rw [filterStep_mass, cond_mass_of_sum_ne_zero _ _ _ _ (by simpa only [hs] using h)]
  simp only [hs]

/-- For `∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' = 0`, the entry of `filterStep q f g y`
at `x` is `1 / |X|`. -/
theorem filterStep_mass_of_sum_eq_zero {Z X Y : FinStoch} (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X)
    (g : X ⟶ Y) (y : Y.carrier) (x : X.carrier)
    (h : ∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' = 0) :
    (filterStep q f g y).mass PUnit.unit x = (Fintype.card X.carrier : ℚ≥0)⁻¹ := by
  have hs (x' : X.carrier) : ((q ≫ f) ≫ Δ[X] ≫ (g ▷ X)).mass PUnit.unit (y, x') =
      g.mass x' y * (q ≫ f).mass PUnit.unit x' := by
    rw [copy_comp_whiskerRight_mass, mul_comm]
  rw [filterStep_mass, cond_mass_of_sum_eq_zero _ _ _ _ (by simpa only [hs] using h)]

-- WITNESS: none (step of filterStep_eq_of_isConditional)
/-- `filterStep q f g y` is `point y` followed by `(ρ_ Y).inv` and the conditional
`cond (q ≫ f ≫ Δ[X] ≫ (g ▷ X))` on `Y` (the step of `filterStep_eq_of_isConditional`). -/
theorem filterStep_eq_cond {Z X Y : FinStoch} (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X) (g : X ⟶ Y)
    (y : Y.carrier) :
    filterStep q f g y = point y ≫ (ρ_ Y).inv ≫ cond (q ≫ f ≫ Δ[X] ≫ (g ▷ X)) := by
  rw [filterStep, bayesInv, Category.assoc q f]

/-- For a state `q : 𝟙_ FinStoch ⟶ Z`, `f : Z ⟶ X`, `g : X ⟶ Y`, `y : Y.carrier` with
`∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' ≠ 0`, and any conditional
`c : Y ⊗ 𝟙_ FinStoch ⟶ X` of `q ≫ f ≫ Δ[X] ≫ (g ▷ X)` on `Y`, `filterStep q f g y` is
`point y ≫ (ρ_ Y).inv ≫ c` (arXiv:2401.14669v3, Prop. 4.7, eq. (4.5)). -/
theorem filterStep_eq_of_isConditional {Z X Y : FinStoch} (q : 𝟙_ FinStoch ⟶ Z) (f : Z ⟶ X)
    (g : X ⟶ Y) (y : Y.carrier) {c : Y ⊗ 𝟙_ FinStoch ⟶ X}
    (hc : IsConditional (q ≫ f ≫ Δ[X] ≫ (g ▷ X)) c)
    (h : ∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' ≠ 0) :
    filterStep q f g y = point y ≫ (ρ_ Y).inv ≫ c := by
  have hs (x' : X.carrier) : (q ≫ f ≫ Δ[X] ≫ (g ▷ X)).mass PUnit.unit (y, x') =
      g.mass x' y * (q ≫ f).mass PUnit.unit x' := by
    rw [← Category.assoc q f, copy_comp_whiskerRight_mass, mul_comm]
  have has := (almostSurelyEq_iff _ _ _).mp (isConditional_unique_as hc (isConditional_cond _))
    PUnit.unit (y, PUnit.unit)
    (by rw [copy_unit_comp_whiskerRight_mass, marginalFst_mass]; simpa only [hs] using h)
  have hρ : (ρ_ Y).inv = Hom.ofFun fun y : Y.carrier => (y, PUnit.unit) := rfl
  rw [filterStep_eq_cond]
  ext ⟨⟩ x : 1
  rw [point_comp_mass, point_comp_mass, hρ, ofFun_comp_mass, ofFun_comp_mass]
  exact (has x).symm

/-- For a state `q : 𝟙_ FinStoch ⟶ Z`, `f : Z ⟶ X`, `g : X ⟶ Y`, `y : Y.carrier`,
`x : X.carrier` with `∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' ≠ 0`, and any conditional
`c : Y ⊗ 𝟙_ FinStoch ⟶ X` of `q ≫ f ≫ Δ[X] ≫ (g ▷ X)` on `Y`, the entry of
`point y ≫ (ρ_ Y).inv ≫ c` at `x` is `g.mass x y * (q ≫ f).mass PUnit.unit x` divided by that
sum (arXiv:2401.14669v3, eq. (4.8)). -/
theorem point_comp_isConditional_mass_of_sum_ne_zero {Z X Y : FinStoch} (q : 𝟙_ FinStoch ⟶ Z)
    (f : Z ⟶ X) (g : X ⟶ Y) (y : Y.carrier) (x : X.carrier) {c : Y ⊗ 𝟙_ FinStoch ⟶ X}
    (hc : IsConditional (q ≫ f ≫ Δ[X] ≫ (g ▷ X)) c)
    (h : ∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' ≠ 0) :
    (point y ≫ (ρ_ Y).inv ≫ c).mass PUnit.unit x =
      g.mass x y * (q ≫ f).mass PUnit.unit x /
        ∑ x', g.mass x' y * (q ≫ f).mass PUnit.unit x' := by
  rw [← filterStep_eq_of_isConditional q f g y hc h]
  exact filterStep_mass_of_sum_ne_zero q f g y x h

end FinStoch
