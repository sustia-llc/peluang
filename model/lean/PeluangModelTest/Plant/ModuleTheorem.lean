/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

import PeluangModelLint

/-!
# Declaration plant, `module` form

A `theorem` in a `public section` of a `module` file. The `#guard_msgs` docstring holds the
`PeluangModelLint` Check B error for the constant it adds to the module.
-/

public section

/--
error: peluangModelTest: the command adds constants to the module:
[PeluangModelTest.Plant.moduleTheorem]
-/
#guard_msgs in
theorem PeluangModelTest.Plant.moduleTheorem : True := trivial

end
