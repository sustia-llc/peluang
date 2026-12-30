/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Causal
public import Peluang.Instances.Stoch.AlmostSure
public import Peluang.Markov.FullSubcategory

/-!
# The Markov category of standard Borel spaces

## Main definitions

* `Stoch.isStandardBorel` - the property of the standard Borel objects of `Stoch`.
* `BorelStoch` - the full subcategory of `Stoch` on the standard Borel spaces.

## Main results

* `BorelStoch.instHasConditionals`, `BorelStoch.instCausalCategory` - `BorelStoch` has conditionals
  and is a causal Markov category.
* `BorelStoch.almostSurelyEq_iff` - almost-sure equality in `BorelStoch` is almost-everywhere
  equality of the kernels.

## References

* [Fritz, *A synthetic approach to Markov kernels, conditional independence
  and theorems on sufficient statistics*][fritz2020], §4, Example 11.7, Example 13.3.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ComonObj CopyDiscardCategory MeasureTheory ProbabilityTheory
open scoped SFinKer

universe u

/-- The objects of `Stoch` whose measurable space is standard Borel. -/
def Stoch.isStandardBorel : ObjectProperty Stoch.{u} := fun X => StandardBorelSpace X.obj

instance : Stoch.isStandardBorel.{u}.IsMonoidal where
  prop_unit := inferInstanceAs (StandardBorelSpace PUnit)
  prop_tensor X Y (_ : StandardBorelSpace X.obj) (_ : StandardBorelSpace Y.obj) :=
    inferInstanceAs (StandardBorelSpace (X.obj × Y.obj))

/-- The category of standard Borel spaces and Markov kernels, the full subcategory of `Stoch` on
the standard Borel spaces, the empty space included. The text of Fritz 2020, §4 (p. 21) has
"measurable maps as morphisms" for this full subcategory. -/
abbrev BorelStoch := Stoch.isStandardBorel.{u}.FullSubcategory

namespace BorelStoch

instance (X : BorelStoch.{u}) : StandardBorelSpace X.obj.obj := X.property

/-- `BorelStoch` has conditionals (Fritz 2020, Example 11.7 (p. 43), which cites Bogachev and
Malofeev for the proof). -/
instance : HasConditionals BorelStoch.{u} where
  exists_isConditional {A X Y} f := by
    obtain ⟨g, hg⟩ := Stoch.exists_isConditional (X := X.obj) (Y := Y.obj) f.hom
    exact ⟨ObjectProperty.homMk g, (ObjectProperty.isConditional_iff_hom f _).2 hg⟩

-- WITNESS: none (about null sets; the finite form is FinStoch.almostSurelyEq_iff)
/-- For `p : A ⟶ X` and `f g : X ⟶ Y` in `BorelStoch`, `f` and `g` are `p`-almost surely equal iff,
for each `a`, the measures `f x` and `g x` are equal for `p a`-almost every `x`. Fritz 2020,
Example 13.3 (p. 74) states it for the images of measurable maps and countably generated
σ-algebras. -/
theorem almostSurelyEq_iff {A X Y : BorelStoch.{u}} (p : A ⟶ X) (f g : X ⟶ Y) :
    AlmostSurelyEq p f g ↔ ∀ a, Stoch.ker f.hom =ᵐ[Stoch.ker p.hom a] Stoch.ker g.hom := by
  rw [ObjectProperty.almostSurelyEq_iff_hom, Stoch.almostSurelyEq_iff]

/-- `BorelStoch` is a causal Markov category. -/
noncomputable instance : CausalCategory BorelStoch.{u} := CausalCategory.ofHasConditionals

end BorelStoch
