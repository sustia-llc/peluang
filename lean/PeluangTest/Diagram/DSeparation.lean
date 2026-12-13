/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.DSeparation
import PeluangLint

/-!
# Tests for `Peluang.Diagram.DSeparation`

The `Decidable` instances of `Adj`, `wireGraph.Adj`, `UPath` and `DSeparates` at a diagram with
wires in `Fin 3` and boxes in `Fin 2`; `decide` on `IsPureBloom` of `fork` and on its failure
for `forkInput`, whose wire `A` is a global input and no global output.
-/

public section

namespace CategoryTheory.GsDiagram

variable (φ : GsDiagram (Fin 3) (Fin 2))

example : DecidableRel φ.Adj :=
  inferInstance

example : DecidableRel φ.wireGraph.Adj :=
  inferInstance

example : DecidableRel φ.UPath :=
  inferInstance

example (X Y Z : Finset (Fin 3)) : Decidable (φ.DSeparates X Y Z) :=
  inferInstance

example : fork.IsPureBloom := by
  decide

example : ¬ forkInput.IsPureBloom := by
  decide

end CategoryTheory.GsDiagram
