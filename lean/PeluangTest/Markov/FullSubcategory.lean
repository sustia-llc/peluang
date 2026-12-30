/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Markov.FullSubcategory
import PeluangLint

/-!
# Tests for `Peluang.Markov.FullSubcategory`

Instance search for the comonoid, commutativity, copy-discard and Markov instances, also at a nested
tensor object, the two `@[simp]` lemmas of `fullComonObj` by `simp`, also under the copy-discard
instance, and each theorem applied at variables.
-/

public section

universe v u

open CategoryTheory MonoidalCategory ComonObj CopyDiscardCategory

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : ObjectProperty C) [P.IsMonoidal]

example (X : P.FullSubcategory) [ComonObj X.obj] : ComonObj X := inferInstance

example (X : P.FullSubcategory) [ComonObj X.obj] : ε[X] = homMk ε[X.obj] := by simp

example (X : P.FullSubcategory) [ComonObj X.obj] : Δ[X] = homMk Δ[X.obj] := by simp

example [BraidedCategory C] (X : P.FullSubcategory) [ComonObj X.obj] [IsCommComonObj X.obj] :
    IsCommComonObj X := inferInstance

section CopyDiscard

variable [CopyDiscardCategory C]

example : CopyDiscardCategory P.FullSubcategory := inferInstance

example (X : P.FullSubcategory) : ε[X] = homMk ε[X.obj] := by simp

example (X : P.FullSubcategory) : Δ[X] = homMk Δ[X.obj] := by simp

example (X Y Z : P.FullSubcategory) : IsCommComonObj ((X ⊗ Y) ⊗ Z) := inferInstance

variable {P} {A X Y : P.FullSubcategory}

example (f : A ⟶ X ⊗ Y) (g : X ⊗ A ⟶ Y) :
    IsConditional f g ↔ IsConditional (C := C) (X := X.obj) (Y := Y.obj) f.hom g.hom :=
  isConditional_iff_hom f g

example (p : A ⟶ X) (f g : X ⟶ Y) :
    AlmostSurelyEq p f g ↔ AlmostSurelyEq p.hom f.hom g.hom :=
  almostSurelyEq_iff_hom p f g

example (p : A ⟶ X) (f : X ⟶ Y) (g : Y ⟶ X) :
    IsBayesianInverse p f g ↔ IsBayesianInverse p.hom f.hom g.hom :=
  isBayesianInverse_iff_hom p f g

end CopyDiscard

example [MarkovCategory C] : MarkovCategory P.FullSubcategory := inferInstance

end CategoryTheory.ObjectProperty
