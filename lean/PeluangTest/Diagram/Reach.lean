/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.Reach
import PeluangLint

/-!
# Tests for `Peluang.Diagram.Reach`

`reachSet` decided by `decide` on the successor relation of `Fin 4`, in both directions;
`mem_reachSet_iff` on it; and the failure of instance search for `Decidable (TransGen r a b)`
on a decidable relation of a finite type.
-/

public section

namespace Relation

example : (3 : Fin 4) ∈ reachSet (fun a b : Fin 4 => b.val = a.val + 1) 0 := by
  decide

example : (0 : Fin 4) ∉ reachSet (fun a b : Fin 4 => b.val = a.val + 1) 1 := by
  decide

example : ReflTransGen (fun a b : Fin 4 => b.val = a.val + 1) 0 3 :=
  mem_reachSet_iff.1 (by decide)

example : True := by
  fail_if_success
    have (r : Fin 4 → Fin 4 → Prop) [DecidableRel r] (a b : Fin 4) :
        Decidable (TransGen r a b) := inferInstance
  trivial

end Relation
