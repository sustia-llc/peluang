/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import PeluangModel.Resize
import PeluangModelLint

/-!
# Tests for `PeluangModel.Resize`

`resize_nil`, applied at variables.
-/

public section

namespace PeluangModel

universe u

example {α : Type u} (n : ℕ) (a : α) : ([] : List α).resize n a = List.replicate n a :=
  resize_nil n a

end PeluangModel
