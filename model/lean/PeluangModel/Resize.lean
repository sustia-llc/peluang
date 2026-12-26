/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Aeneas.Data.List.List
import all Aeneas.Data.List.List

/-!
# `List.resize` on the empty list

## Main results

* `PeluangModel.resize_nil` - `[].resize n a` is `List.replicate n a`.
-/

public section

namespace PeluangModel

universe u

-- MODEL_MAP: none (step of resize_new_spec)
/-- `[].resize n a` is `List.replicate n a`, for each `n : ℕ` and each `a`. -/
theorem resize_nil {α : Type u} (n : ℕ) (a : α) :
    ([] : List α).resize n a = List.replicate n a := by
  simp [List.resize]

end PeluangModel
