/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.Stoch.BayesianInverse
import PeluangLint

/-!
# Tests for `Peluang.Instances.Stoch.BayesianInverse`

Each theorem applied at variables, and the kernel of `posterior` by `rfl`.
-/

public section

open CategoryTheory MonoidalCategory CopyDiscardCategory MeasureTheory ProbabilityTheory

universe u

namespace Stoch

variable {A X Y : Stoch.{u}}

example (p : A ⟶ X) (f : X ⟶ Y) (g : Y ⟶ X) :
    IsBayesianInverse p f g ↔
      ∀ a, ker p a ⊗ₘ ker f = ((ker f ∘ₘ ker p a) ⊗ₘ ker g).map Prod.swap :=
  isBayesianInverse_iff p f g

variable [StandardBorelSpace X.obj] [Nonempty X.obj] (p : 𝟙_ Stoch.{u} ⟶ X) (f : X ⟶ Y)

example : ker (posterior p f) = (ker f)†(ker p PUnit.unit) := rfl

example : IsBayesianInverse p f (posterior p f) :=
  isBayesianInverse_posterior p f

end Stoch
