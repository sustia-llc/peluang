/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
import PeluangModelLint

/-!
# Declaration plant, plain form

A `theorem` in a plain (non-`module`) file. The `#guard_msgs` docstring holds the
`PeluangModelLint` Check B error for the constant it adds to the module.
-/

/--
error: peluangModelTest: the command adds constants to the module:
[PeluangModelTest.Plant.plainTheorem]
-/
#guard_msgs in
theorem PeluangModelTest.Plant.plainTheorem : True := trivial
