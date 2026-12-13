/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.Basic
import PeluangLint

/-!
# Tests for `Peluang.Diagram.Basic`

The `Decidable` instances of `WellFormed`, `Arrow`, `IsAcyclic`, `IsLeftMonogamous`,
`IsGsDiagram`, `Eliminable`, `IsNormalized`, `IsCausalModel` and `IsPureBloom` at a diagram with
wires in `Fin 3` and boxes in `Fin 2`; and `decide` on a two-box diagram whose second box is
eliminable: a gs-monoidal string diagram that is not normalized, whose `normalize` has one box
and is a generalized causal model.
-/

public section

namespace CategoryTheory.GsDiagram

variable (φ : GsDiagram (Fin 3) (Fin 2))

example : Decidable φ.WellFormed :=
  inferInstance

example : DecidableRel φ.Arrow :=
  inferInstance

example : Decidable φ.IsAcyclic :=
  inferInstance

example : Decidable φ.IsLeftMonogamous :=
  inferInstance

example : Decidable φ.IsGsDiagram :=
  inferInstance

example : DecidablePred φ.Eliminable :=
  inferInstance

example : Decidable φ.IsNormalized :=
  inferInstance

example : Decidable φ.IsCausalModel :=
  inferInstance

example : Decidable φ.IsPureBloom :=
  inferInstance

example :
    let ψ : GsDiagram (Fin 2) (Fin 2) :=
      { wires := Finset.univ, boxes := Finset.univ, inp := fun b => if b = 0 then [] else [0],
        out := fun b => if b = 0 then [0] else [1], ins := [], outs := [0] }
    ψ.IsGsDiagram ∧ ¬ ψ.IsNormalized ∧ ψ.normalize.boxes = {0} ∧ ψ.normalize.IsCausalModel := by
  decide

end CategoryTheory.GsDiagram
