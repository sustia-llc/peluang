/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import PeluangModel.Model
import PeluangModelLint

/-!
# Tests for `PeluangModel.Model`

Each theorem of `PeluangModel.Model`, applied at its statement.
-/

public section

open Aeneas Aeneas.Std Result
open CategoryTheory
open scoped NNRat

namespace PeluangModel

example : ∃ g, HReserve g :=
  hreserve_model

example : ∃ inst : peluang.prob.Prob ℚ≥0,
    inst.zero ⦃ z => z = 0 ⦄ ∧ inst.one ⦃ o => o = 1 ⦄ ∧
    inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => c = z ⦄ ⦄ ∧ ReadsAdd inst id ∧
    ReadsMul inst id :=
  carrier_model

example {n m l : ℕ}
    (f : (⟨Fin n⟩ : FinStoch) ⟶ ⟨Fin m⟩) (g : (⟨Fin m⟩ : FinStoch) ⟶ ⟨Fin l⟩)
    (hnm : n * m ≤ Std.Usize.max) (hml : m * l ≤ Std.Usize.max)
    (hn : n ≤ Std.Usize.max) (hm : m ≤ Std.Usize.max) (hl : l ≤ Std.Usize.max) :
    ∃ k1 k2 : peluang.kernel.Kernel ℚ≥0, Rel id k1 f ∧ Rel id k2 g ∧ k1.cod = k2.dom :=
  rel_pair_model f g hnm hml hn hm hl

example : ∃ inst : peluang.prob.Prob ℚ≥0,
    inst.zero ⦃ z => z = 0 ⦄ ∧ inst.one ⦃ o => o = 1 ⦄ ∧
    ∀ {T1 : Type} (fnInst : core.ops.function.Fn T1 Std.Usize Std.Usize) (f : T1)
      (dom cod : peluang.finset.FinObj), dom.card.val * cod.card.val ≤ Std.Usize.max →
      HReserve @alloc.vec.Vec.try_reserve_exact →
      ∀ post : core.result.Result (peluang.kernel.Kernel ℚ≥0) peluang.error.Error → Prop,
        ¬ (peluang.kernel.Kernel.from_fn inst fnInst dom cod f ⦃ post ⦄) :=
  from_fn_no_result_of_clone_fail

end PeluangModel
