/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Independence
public import Peluang.Independence.Transitional
public import Peluang.Instances.FinStoch.Deterministic
public import Peluang.Instances.FinStoch.Markov
public import Peluang.Monoidal.Reorder

/-!
# Independence in `FinStoch`

## Main definitions

* `FinStoch.copyUnits` - the morphism `boolObj ⟶ boolObj ⊗ (𝟙_ FinStoch ⊗ 𝟙_ FinStoch)` that
  sends `a` to `(a, (unit, unit))`.
* `FinStoch.unitsId` - the morphism `boolObj ⟶ 𝟙_ FinStoch ⊗ (𝟙_ FinStoch ⊗ boolObj)` that
  sends `a` to `(unit, (unit, a))`.

## Main results

* `FinStoch.not_displaysIndep_coin_copy` - the fair coin `bernoulli` copied does not display
  the independence of `boolObj` and `boolObj` given `𝟙_ FinStoch`.
* `FinStoch.exists_displaysCondIndep_not_displaysCondIndepAsym` - Fritz 2020, Def. 12.16 does
  not give arXiv:2207.05740, Def. 20.
* `FinStoch.exists_displaysCondIndepAsym_not_symm` - arXiv:2207.05740, Def. 20 is not symmetric
  in `X` and `Y` (Remark 21).

## References

* [Fritz, *A synthetic approach to Markov kernels, conditional independence
  and theorems on sufficient statistics*][fritz2020], Lemma 12.11, Def. 12.12, Def. 12.16.
* [Fritz, Klingler, *The d-separation criterion in categorical probability*][fritzklingler2022]
  (arXiv:2207.05740 v3), Def. 20, Remark 21.
-/

public section

open CategoryTheory MonoidalCategory ComonObj CopyDiscardCategory
open scoped NNRat

namespace FinStoch

/-- In `FinStoch`, the fair coin `bernoulli` copied, `bernoulli ≫ Δ[boolObj]`, does not display
`boolObj ⊥ boolObj ‖ 𝟙_ FinStoch` (Fritz 2020, Def. 12.12, Lemma 12.11). -/
theorem not_displaysIndep_coin_copy : ¬ DisplaysIndep (bernoulli ≫ Δ[boolObj]) := by
  intro hc
  unfold DisplaysIndep at hc
  simp only [marginalFst_comp, marginalSnd_comp, marginalFst_copy, marginalSnd_copy,
    Category.comp_id] at hc
  have e := congrArg (fun k => k.mass PUnit.unit (true, false)) hc
  simp only [comp_mass, copy_eq_ofFun, ofFun_mass] at e
  simp [bernoulli, boolObj, Hom.tensor, MonoidalCategoryStruct.tensorHom,
    MonoidalCategoryStruct.tensorObj] at e

/-- The morphism `boolObj ⟶ boolObj ⊗ (𝟙_ FinStoch ⊗ 𝟙_ FinStoch)` of `FinStoch` that sends `a`
to `(a, (unit, unit))`. -/
def copyUnits : boolObj ⟶ boolObj ⊗ (𝟙_ FinStoch ⊗ 𝟙_ FinStoch) :=
  Hom.ofFun (X := boolObj) (Y := boolObj ⊗ (𝟙_ FinStoch ⊗ 𝟙_ FinStoch))
    fun a => (a, PUnit.unit, PUnit.unit)

/-- The morphism `boolObj ⟶ 𝟙_ FinStoch ⊗ (𝟙_ FinStoch ⊗ boolObj)` of `FinStoch` that sends `a`
to `(unit, (unit, a))`. -/
def unitsId : boolObj ⟶ 𝟙_ FinStoch ⊗ (𝟙_ FinStoch ⊗ boolObj) :=
  Hom.ofFun (X := boolObj) (Y := 𝟙_ FinStoch ⊗ (𝟙_ FinStoch ⊗ boolObj))
    fun a => (PUnit.unit, PUnit.unit, a)

-- WITNESS: none (step of exists_displaysCondIndep_not_displaysCondIndepAsym; witnessed through it)
/-- In `FinStoch`, `copyUnits : boolObj ⟶ boolObj ⊗ (𝟙_ FinStoch ⊗ 𝟙_ FinStoch)` displays the
conditional independence of `boolObj` and `𝟙_ FinStoch` given `𝟙_ FinStoch` and `boolObj`
(Fritz 2020, Def. 12.16). -/
theorem displaysCondIndep_copyUnits : DisplaysCondIndep copyUnits := by
  refine ⟨ε[boolObj], (ρ_ boolObj).hom, Hom.ofFun fun _ => PUnit.unit, ?_⟩
  unfold condIndepForm copyUnits
  simp only [copy_eq_ofFun, discard_eq_ofFun, associator_hom_eq_ofFun, associator_inv_eq_ofFun,
    rightUnitor_hom_eq_ofFun, whiskerLeft_ofFun, whiskerRight_ofFun, tensorHom_ofFun, ofFun_comp]
  rfl

-- WITNESS: none (step of exists_displaysCondIndep_not_displaysCondIndepAsym; witnessed through it)
/-- In `FinStoch`, `copyUnits : boolObj ⟶ boolObj ⊗ (𝟙_ FinStoch ⊗ 𝟙_ FinStoch)` does not
display `boolObj ⊥ 𝟙_ FinStoch | 𝟙_ FinStoch` in the sense of arXiv:2207.05740, Def. 20. -/
theorem not_displaysCondIndepAsym_copyUnits : ¬ DisplaysCondIndepAsym copyUnits := by
  rintro ⟨b, h, hf⟩
  have hb : b = ε[boolObj] ≫ (λ_ (𝟙_ FinStoch)).inv := by
    rw [← MarkovCategory.eq_discard _ (b ≫ (λ_ _).hom), Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [hb, Category.assoc] at hf
  generalize (λ_ (𝟙_ FinStoch)).inv ≫ _ = R at hf
  have e : ∀ a, copyUnits.mass a (true, PUnit.unit, PUnit.unit) =
      R.mass PUnit.unit (true, PUnit.unit, PUnit.unit) := fun a => by
    rw [hf, discard_eq_ofFun, ofFun_comp_mass]
  have e1 := (e true).trans (e false).symm
  change (if ((true, PUnit.unit, PUnit.unit) : Bool × PUnit.{1} × PUnit.{1}) =
      (true, PUnit.unit, PUnit.unit) then (1 : ℚ≥0) else 0) =
    (if ((false, PUnit.unit, PUnit.unit) : Bool × PUnit.{1} × PUnit.{1}) =
      (true, PUnit.unit, PUnit.unit) then 1 else 0) at e1
  simp at e1

/-- In `FinStoch`, some `f : boolObj ⟶ boolObj ⊗ (𝟙_ FinStoch ⊗ 𝟙_ FinStoch)` displays the
conditional independence of `boolObj` and `𝟙_ FinStoch` given `𝟙_ FinStoch` and `boolObj` in
the sense of Fritz 2020, Def. 12.16, and does not display
`boolObj ⊥ 𝟙_ FinStoch | 𝟙_ FinStoch` in the sense of arXiv:2207.05740, Def. 20. -/
theorem exists_displaysCondIndep_not_displaysCondIndepAsym :
    ∃ f : boolObj ⟶ boolObj ⊗ (𝟙_ FinStoch ⊗ 𝟙_ FinStoch),
      DisplaysCondIndep f ∧ ¬ DisplaysCondIndepAsym f :=
  ⟨copyUnits, displaysCondIndep_copyUnits, not_displaysCondIndepAsym_copyUnits⟩

-- WITNESS: none (step of exists_displaysCondIndepAsym_not_symm; witnessed through it)
/-- In `FinStoch`, `unitsId : boolObj ⟶ 𝟙_ FinStoch ⊗ (𝟙_ FinStoch ⊗ boolObj)` displays
`𝟙_ FinStoch ⊥ boolObj | 𝟙_ FinStoch` (arXiv:2207.05740, Def. 20). -/
theorem displaysCondIndepAsym_unitsId : DisplaysCondIndepAsym unitsId := by
  refine ⟨Hom.ofFun (X := boolObj) (Y := 𝟙_ FinStoch ⊗ boolObj)
    fun a => (PUnit.unit, a), 𝟙 _, ?_⟩
  unfold unitsId
  simp only [copy_eq_ofFun, associator_hom_eq_ofFun, whiskerRight_ofFun, id_whiskerRight,
    Category.comp_id, ofFun_comp]
  rfl

-- WITNESS: none (step of exists_displaysCondIndepAsym_not_symm; witnessed through it)
/-- In `FinStoch`, `unitsId ≫ (tensorRev₃ (𝟙_ FinStoch) (𝟙_ FinStoch) boolObj).hom`, the
factors of the codomain of `unitsId` in reverse order, is `copyUnits`. -/
theorem unitsId_tensorRev₃ :
    unitsId ≫ (tensorRev₃ (𝟙_ FinStoch) (𝟙_ FinStoch) boolObj).hom = copyUnits := by
  rw [tensorRev₃_hom, braiding_eq_ofFun, braiding_eq_ofFun, whiskerRight_ofFun,
    associator_hom_eq_ofFun]
  simp only [unitsId, copyUnits, ofFun_comp]
  rfl

/-- In `FinStoch`, some `f : boolObj ⟶ 𝟙_ FinStoch ⊗ (𝟙_ FinStoch ⊗ boolObj)` displays
`𝟙_ FinStoch ⊥ boolObj | 𝟙_ FinStoch`, and
`f ≫ (tensorRev₃ (𝟙_ FinStoch) (𝟙_ FinStoch) boolObj).hom :
boolObj ⟶ boolObj ⊗ (𝟙_ FinStoch ⊗ 𝟙_ FinStoch)` does not display
`boolObj ⊥ 𝟙_ FinStoch | 𝟙_ FinStoch` (arXiv:2207.05740, Def. 20 and Remark 21). -/
theorem exists_displaysCondIndepAsym_not_symm :
    ∃ f : boolObj ⟶ 𝟙_ FinStoch ⊗ (𝟙_ FinStoch ⊗ boolObj),
      DisplaysCondIndepAsym f ∧
        ¬ DisplaysCondIndepAsym (f ≫ (tensorRev₃ (𝟙_ FinStoch) (𝟙_ FinStoch) boolObj).hom) :=
  ⟨unitsId, displaysCondIndepAsym_unitsId, by
    rw [unitsId_tensorRev₃]
    exact not_displaysCondIndepAsym_copyUnits⟩

end FinStoch
