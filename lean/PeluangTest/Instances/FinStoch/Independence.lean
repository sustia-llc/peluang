/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.FinStoch.Independence
import PeluangLint

/-!
# Tests for `Peluang.Instances.FinStoch.Independence`

Each of `not_displaysIndep_coin_copy`, `displaysCondIndep_copyUnits`,
`not_displaysCondIndepAsym_copyUnits`, `exists_displaysCondIndep_not_displaysCondIndepAsym`,
`displaysCondIndepAsym_unitsId`, `unitsId_tensorRev₃` and
`exists_displaysCondIndepAsym_not_symm` at its statement. Instance search for the comonoid
structure of the nested tensor objects `boolObj ⊗ (𝟙_ FinStoch ⊗ 𝟙_ FinStoch)` and
`𝟙_ FinStoch ⊗ (𝟙_ FinStoch ⊗ boolObj)`.
-/

public section

open CategoryTheory MonoidalCategory ComonObj CopyDiscardCategory

namespace FinStoch

example : ComonObj (boolObj ⊗ (𝟙_ FinStoch ⊗ 𝟙_ FinStoch)) := inferInstance

example : ComonObj (𝟙_ FinStoch ⊗ (𝟙_ FinStoch ⊗ boolObj)) := inferInstance

example : ¬ DisplaysIndep (bernoulli ≫ Δ[boolObj]) :=
  not_displaysIndep_coin_copy

example : DisplaysCondIndep copyUnits :=
  displaysCondIndep_copyUnits

example : ¬ DisplaysCondIndepAsym copyUnits :=
  not_displaysCondIndepAsym_copyUnits

example : ∃ f : boolObj ⟶ boolObj ⊗ (𝟙_ FinStoch ⊗ 𝟙_ FinStoch),
    DisplaysCondIndep f ∧ ¬ DisplaysCondIndepAsym f :=
  exists_displaysCondIndep_not_displaysCondIndepAsym

example : DisplaysCondIndepAsym unitsId :=
  displaysCondIndepAsym_unitsId

example : unitsId ≫ (tensorRev₃ (𝟙_ FinStoch) (𝟙_ FinStoch) boolObj).hom = copyUnits :=
  unitsId_tensorRev₃

example : ∃ f : boolObj ⟶ 𝟙_ FinStoch ⊗ (𝟙_ FinStoch ⊗ boolObj),
    DisplaysCondIndepAsym f ∧
      ¬ DisplaysCondIndepAsym (f ≫ (tensorRev₃ (𝟙_ FinStoch) (𝟙_ FinStoch) boolObj).hom) :=
  exists_displaysCondIndepAsym_not_symm

end FinStoch
