/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.Stoch.AlmostSure
import PeluangLint

/-!
# Tests for `Peluang.Instances.Stoch.AlmostSure`

Each theorem applied at variables.
-/

public section

open CategoryTheory MonoidalCategory CopyDiscardCategory MeasureTheory ProbabilityTheory

universe u

example {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} (p : Kernel α β) [IsMarkovKernel p] (f : Kernel β γ) (a : α) :
    (((f ∥ₖ Kernel.id) ∘ₖ Kernel.copy β) ∘ₖ p) a = (p a ⊗ₘ f).map Prod.swap :=
  Kernel.copy_left_form_apply p f a

namespace Stoch

variable {A X Y : Stoch.{u}} (p : A ⟶ X) (f g : X ⟶ Y)

example : AlmostSurelyEq p f g ↔ ∀ a, ker p a ⊗ₘ ker f = ker p a ⊗ₘ ker g :=
  almostSurelyEq_iff_compProd p f g

example : AlmostSurelyEq p f g ↔ ∀ a S T, MeasurableSet S → MeasurableSet T →
    ∫⁻ x in S, ker f x T ∂ker p a = ∫⁻ x in S, ker g x T ∂ker p a :=
  almostSurelyEq_iff_setLIntegral p f g

example : AlmostSurelyEq p f g ↔ ∀ a T, MeasurableSet T →
    (fun x => ker f x T) =ᵐ[ker p a] fun x => ker g x T :=
  almostSurelyEq_iff_forall_ae p f g

example [MeasurableSpace.CountableOrCountablyGenerated X.obj Y.obj] :
    AlmostSurelyEq p f g ↔ ∀ a, ker f =ᵐ[ker p a] ker g :=
  almostSurelyEq_iff p f g

end Stoch
