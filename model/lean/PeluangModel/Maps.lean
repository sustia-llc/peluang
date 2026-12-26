/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.FinStoch.Markov
public import PeluangModel.Spec

/-!
# The model of `copy`, `del` and `swap` holds the structure maps of `FinStoch`

## Main results

* `PeluangModel.copy_spec_copy` - `copy x` returns a kernel that holds `Δ[X]`.
* `PeluangModel.del_spec_discard` - `del x` returns a kernel that holds `ε[X]`.
* `PeluangModel.swap_spec_braiding` - `swap x y` returns a kernel that holds `(β_ X Y).hom`.

Here `X` and `Y` are the objects of `FinStoch` with carriers `Fin x.card` and `Fin y.card`. A
product carrier and the carrier of the unit are numbered by `finProdFinEquiv` and by
`finOneEquiv.symm`.
-/

open Aeneas Aeneas.Std Result
open CategoryTheory MonoidalCategory ComonObj
open scoped NNRat

namespace PeluangModel

variable {P : Type}

public section

/-- `copy x` returns a kernel that holds `Δ[X]` followed by the numbering `finProdFinEquiv` of
the product carrier, for `X` with carrier `Fin x.card`, under the hypotheses of `copy_spec`. -/
theorem copy_spec_copy (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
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
          (FinStoch.isoOfEquiv finProdFinEquiv).hom) ⦄ := by
  rw [FinStoch.copy_eq_ofFun, FinStoch.isoOfEquiv_hom, FinStoch.ofFun_comp]
  exact copy_spec inst toQ hzero hone hclone x hfits hlen hreserve

/-- `del x` returns a kernel that holds `ε[X]` followed by the numbering `finOneEquiv.symm` of
the carrier of the unit, for `X` with carrier `Fin x.card`, under the hypotheses of
`del_spec`. -/
theorem del_spec_discard (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    (x : peluang.finset.FinObj)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.markov.Kernel.del inst x
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧
        Rel toQ k (ε[(⟨Fin x.card.val⟩ : FinStoch)] ≫
          (FinStoch.isoOfEquiv finOneEquiv.symm).hom) ⦄ := by
  rw [FinStoch.discard_eq_ofFun, FinStoch.isoOfEquiv_hom, FinStoch.ofFun_comp]
  exact del_spec inst toQ hzero hone hclone x hreserve

/-- `swap x y` returns a kernel that holds `(β_ X Y).hom` between the numberings
`finProdFinEquiv` of the two product carriers, for `X` and `Y` with carriers `Fin x.card` and
`Fin y.card`, under the hypotheses of `swap_spec`. -/
theorem swap_spec_braiding (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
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
          (FinStoch.isoOfEquiv finProdFinEquiv).hom) ⦄ := by
  rw [FinStoch.braiding_eq_ofFun, FinStoch.isoOfEquiv_hom, FinStoch.isoOfEquiv_hom,
    FinStoch.ofFun_comp, FinStoch.ofFun_comp]
  exact swap_spec inst toQ hzero hone hclone x y hfits hlen hreserve

end

end PeluangModel
