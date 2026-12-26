/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import PeluangModel.Maps
import PeluangModelLint

/-!
# Tests for `PeluangModel.Maps`

Each theorem of `PeluangModel.Maps`, applied at variables.
-/

public section

open Aeneas Aeneas.Std Result
open CategoryTheory MonoidalCategory ComonObj
open scoped NNRat

namespace PeluangModel

variable {P : Type}

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    (x : peluang.finset.FinObj)
    (hfits : x.card.val * (x.card.val * x.card.val) ≤ Std.Usize.max)
    (hlen : x.factors.val.length + x.factors.val.length ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.markov.Kernel.copy inst x
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧
        Rel toQ k (Δ[(⟨Fin x.card.val⟩ : FinStoch)] ≫
          (FinStoch.isoOfEquiv finProdFinEquiv).hom) ⦄ :=
  copy_spec_copy inst toQ hzero hone hclone x hfits hlen hreserve

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    (x : peluang.finset.FinObj)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.markov.Kernel.del inst x
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧
        Rel toQ k (ε[(⟨Fin x.card.val⟩ : FinStoch)] ≫
          (FinStoch.isoOfEquiv finOneEquiv.symm).hom) ⦄ :=
  del_spec_discard inst toQ hzero hone hclone x hreserve

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    (x y : peluang.finset.FinObj)
    (hfits : x.card.val * y.card.val * (y.card.val * x.card.val) ≤ Std.Usize.max)
    (hlen : x.factors.val.length + y.factors.val.length ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.markov.Kernel.swap inst x y
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧
        Rel toQ k ((FinStoch.isoOfEquiv finProdFinEquiv.symm).hom ≫
          (β_ (⟨Fin x.card.val⟩ : FinStoch) ⟨Fin y.card.val⟩).hom ≫
          (FinStoch.isoOfEquiv finProdFinEquiv).hom) ⦄ :=
  swap_spec_braiding inst toQ hzero hone hclone x y hfits hlen hreserve

end PeluangModel
