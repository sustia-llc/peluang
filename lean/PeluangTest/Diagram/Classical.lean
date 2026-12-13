/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.Classical
import PeluangLint

/-!
# Tests for `Peluang.Diagram.Classical`

The `Decidable` instances of `IsDagModel`, `Ancestor`, `DagAdj`, `IsCollider`, `BlocksAt`,
`Blocked` and `ClassicalDSeparates` at a diagram with wires in `Fin 3` and boxes in `Fin 2`;
`decide` on `IsDagModel` of `fork`, `chain` and `collider` and on its failure for `forkInput`,
which has a global input; `decide` on `An({Z})` and `Dec({X})` in `collider`.
-/

public section

namespace CategoryTheory.GsDiagram

variable (φ : GsDiagram (Fin 3) (Fin 2))

example : Decidable φ.IsDagModel :=
  inferInstance

example : DecidableRel φ.Ancestor :=
  inferInstance

example : DecidableRel φ.DagAdj :=
  inferInstance

example (a m c : Fin 3) : Decidable (φ.IsCollider a m c) :=
  inferInstance

example (Z : Finset (Fin 3)) (a m c : Fin 3) : Decidable (φ.BlocksAt Z a m c) :=
  inferInstance

example (Z : Finset (Fin 3)) (p : List (Fin 3)) : Decidable (φ.Blocked Z p) :=
  inferInstance

example (X Y Z : Finset (Fin 3)) : Decidable (φ.ClassicalDSeparates X Y Z) :=
  inferInstance

example : fork.IsDagModel := by
  decide

example : chain.IsDagModel := by
  decide

example : collider.IsDagModel := by
  decide

example : ¬ forkInput.IsDagModel := by
  decide

example : collider.ancestors {3} = Finset.univ := by
  decide

example : collider.descendants {0} = {0, 2, 3} := by
  decide

end CategoryTheory.GsDiagram
