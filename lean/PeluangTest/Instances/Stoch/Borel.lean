/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Conditional.Snd
public import Peluang.Diagram.Soundness
public import Peluang.Independence.Semigraphoid
public import Peluang.Independence.Transitional
public import Peluang.Instances.Stoch.Borel
public import Peluang.Positive
public import Peluang.ProbStoch.Dagger
import PeluangLint

/-!
# Tests for `Peluang.Instances.Stoch.Borel`

Instance search on `BorelStoch`, also at a nested tensor object, the theorem of the file applied at
variables, theorems on categories with conditionals and on causal Markov categories applied at
`BorelStoch`, and conditionals at the empty space and at `ℝ`.
-/

public section

open CategoryTheory MonoidalCategory ComonObj CopyDiscardCategory MeasureTheory ProbabilityTheory

universe u

namespace BorelStoch

example : Stoch.isStandardBorel.{u}.IsMonoidal := inferInstance

noncomputable example : MarkovCategory BorelStoch.{u} := inferInstance

example : HasConditionals BorelStoch.{u} := inferInstance

noncomputable example : CausalCategory BorelStoch.{u} := inferInstance

noncomputable example : RelativelyPositiveCategory BorelStoch.{u} := inferInstance

noncomputable example : PositiveCategory BorelStoch.{u} := inferInstance

noncomputable example : Category (ProbStoch BorelStoch.{u}) := inferInstance

example (X Y Z : BorelStoch.{u}) : StandardBorelSpace ((X ⊗ Y) ⊗ Z).obj.obj := inferInstance

example : (instCausalCategory.{u}).toMarkovCategory =
    ObjectProperty.fullMarkov Stoch.isStandardBorel.{u} := rfl

section Variables

variable {A X Y : BorelStoch.{u}}

example (p : A ⟶ X) (f g : X ⟶ Y) :
    AlmostSurelyEq p f g ↔ ∀ a, Stoch.ker f.hom =ᵐ[Stoch.ker p.hom a] Stoch.ker g.hom :=
  almostSurelyEq_iff p f g

example (p : 𝟙_ BorelStoch.{u} ⟶ X) (f : X ⟶ Y) : ∃ g, IsBayesianInverse p f g :=
  exists_isBayesianInverse p f

example (f : A ⟶ X ⊗ Y) : ∃ g, IsConditionalSnd f g :=
  exists_isConditionalSnd f

example {f : A ⟶ X ⊗ Y} {g₁ g₂ : X ⊗ A ⟶ Y} (h₁ : IsConditional f g₁)
    (h₂ : IsConditional f g₂) : AlmostSurelyEq (Δ[A] ≫ (marginalFst f ▷ A)) g₁ g₂ :=
  isConditional_unique_as h₁ h₂

example {X Y : ProbStoch BorelStoch.{u}} (f : X ⟶ Y) :
    ProbStoch.dagger (ProbStoch.dagger f) = f :=
  ProbStoch.dagger_dagger f

example {X₁ X₂ W : BorelStoch.{u}} {f : A ⟶ (X₁ ⊗ X₂) ⊗ W ⊗ Y} (h : DisplaysCondIndep f) :
    DisplaysCondIndep (f ≫ (tensorWeakUnionIso X₁ X₂ W Y).hom) :=
  h.weak_union

example {Z : BorelStoch.{u}} (f : A ⟶ X ⊗ Z ⊗ Y) :
    DisplaysCondIndepAsym f ↔ ∃ m h k, f = condIndepForm m (ε ▷ Z ≫ (λ_ Z).hom ≫ h) k :=
  displaysCondIndepAsym_iff_exists f

example {W B S T : Type*} [DecidableEq W] {φ : GsDiagram W B} {Sg : GsDiagram.Signature S T}
    {L : φ.Labeling Sg} (hφ : φ.IsPureBloom) {Ws Vs : List BorelStoch.{u}}
    {f : tensorList Ws ⟶ tensorList Vs} (hf : GsDiagram.Compatible L hφ.1.1 f) {X Z Y : Finset W}
    (h : φ.wires ⊆ X ∪ Y ∪ Z) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hi : ∀ w ∈ φ.ins, w ∈ Y ∪ Z) (hs : φ.DSeparates X Y Z) :=
  hf.displaysCondIndepAt_of_dSeparates hφ h hXZ hYZ hi hs

end Variables

example (A X : BorelStoch.{0})
    (f : A ⟶ X ⊗ ⟨Stoch.of Empty, inferInstanceAs (StandardBorelSpace Empty)⟩) :
    ∃ g, IsConditional f g :=
  HasConditionals.exists_isConditional f

example (A X : BorelStoch.{0})
    (f : A ⟶ X ⊗ ⟨Stoch.of ℝ, inferInstanceAs (StandardBorelSpace ℝ)⟩) :
    ∃ g, IsConditional f g :=
  HasConditionals.exists_isConditional f

end BorelStoch
