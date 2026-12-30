/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Peluang.BayesianInverse

/-!
# Copy-discard and Markov structure on a full monoidal subcategory

`P.FullSubcategory` is a copy-discard category for a monoidal property `P` of the objects of a
copy-discard category, and a Markov category for a property of the objects of a Markov category.
Conditionals, almost-sure equality and Bayesian inverses in it are those of the ambient category.

## Main results

* `ObjectProperty.fullCopyDiscard`, `ObjectProperty.fullMarkov` - the two structures.
* `ObjectProperty.isConditional_iff_hom`, `ObjectProperty.almostSurelyEq_iff_hom`,
  `ObjectProperty.isBayesianInverse_iff_hom` - the three notions read in the ambient category.
-/

public section

universe v u

namespace CategoryTheory.ObjectProperty

open MonoidalCategory ComonObj CopyDiscardCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (P : ObjectProperty C) [P.IsMonoidal]

/-- The comonoid structure of `X.obj`, on an object `X` of a full monoidal subcategory. -/
@[simps]
instance fullComonObj (X : P.FullSubcategory) [ComonObj X.obj] : ComonObj X where
  counit := homMk ε[X.obj]
  comul := homMk Δ[X.obj]

/-- An object `X` of a full monoidal subcategory is commutative when `X.obj` is. -/
instance fullIsCommComonObj [BraidedCategory C] (X : P.FullSubcategory) [ComonObj X.obj]
    [IsCommComonObj X.obj] : IsCommComonObj X where
  comul_comm := by
    ext
    exact IsCommComonObj.comul_comm _

/-- A full monoidal subcategory of a copy-discard category is a copy-discard category. -/
instance fullCopyDiscard [CopyDiscardCategory C] : CopyDiscardCategory P.FullSubcategory where
  copy_tensor X Y := by
    ext
    exact copy_tensor X.obj Y.obj
  discard_tensor X Y := by
    ext
    exact discard_tensor X.obj Y.obj
  copy_unit := by
    ext
    exact copy_unit
  discard_unit := by
    ext
    exact discard_unit

/-- A full monoidal subcategory of a Markov category is a Markov category. -/
instance fullMarkov [MarkovCategory C] : MarkovCategory P.FullSubcategory where
  discard_natural f := by
    ext
    exact MarkovCategory.discard_natural f.hom

variable [CopyDiscardCategory C] {P} {A X Y : P.FullSubcategory}

-- WITNESS: none (transport along an inclusion; no engine meaning)
/-- In a full monoidal subcategory, `g` is a conditional of `f` on `X` iff it is one in the
ambient copy-discard category. -/
theorem isConditional_iff_hom (f : A ⟶ X ⊗ Y) (g : X ⊗ A ⟶ Y) :
    IsConditional f g ↔ IsConditional (C := C) (X := X.obj) (Y := Y.obj) f.hom g.hom :=
  ⟨fun h => congrArg InducedCategory.Hom.hom h, fun h => hom_ext _ h⟩

-- WITNESS: none (transport along an inclusion; no engine meaning)
/-- In a full monoidal subcategory, `f` and `g` are `p`-almost surely equal iff they are in the
ambient copy-discard category. -/
theorem almostSurelyEq_iff_hom (p : A ⟶ X) (f g : X ⟶ Y) :
    AlmostSurelyEq p f g ↔ AlmostSurelyEq p.hom f.hom g.hom :=
  ⟨fun h => congrArg InducedCategory.Hom.hom h, fun h => hom_ext _ h⟩

-- WITNESS: none (transport along an inclusion; no engine meaning)
/-- In a full monoidal subcategory, `g` is a Bayesian inverse of `f` with respect to `p` iff it is
one in the ambient copy-discard category. -/
theorem isBayesianInverse_iff_hom (p : A ⟶ X) (f : X ⟶ Y) (g : Y ⟶ X) :
    IsBayesianInverse p f g ↔ IsBayesianInverse p.hom f.hom g.hom :=
  ⟨fun h => congrArg InducedCategory.Hom.hom h, fun h => hom_ext _ h⟩

end CategoryTheory.ObjectProperty
