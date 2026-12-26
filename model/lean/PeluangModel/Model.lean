/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import PeluangModel.Spec

/-!
# Models of the hypotheses of `PeluangModel.Spec`

## Main results

* `PeluangModel.hreserve_model` - a function that satisfies `HReserve`.
* `PeluangModel.carrier_model` - a `peluang.prob.Prob ℚ≥0` that satisfies the carrier hypotheses
  of `from_fn_spec` at `toQ := id`, and `ReadsAdd`.
* `PeluangModel.from_fn_no_result_of_clone_fail` - a `peluang.prob.Prob ℚ≥0` that satisfies the
  hypotheses of `from_fn_spec` on `zero` and `one`, on which `from_fn` has no result.
-/

open Aeneas Aeneas.Std Result
open scoped NNRat

namespace PeluangModel

public section

/-- A function of the type of the entry at `Type` satisfies `HReserve`. -/
theorem hreserve_model : ∃ g, HReserve g :=
  ⟨fun _ v _ => ok (core.result.Result.Ok (), v), fun _ _ => rfl⟩

/-- A `peluang.prob.Prob ℚ≥0` with the three carrier hypotheses of
`from_fn_spec` at `toQ := id`, and with `ReadsAdd`. -/
theorem carrier_model : ∃ inst : peluang.prob.Prob ℚ≥0,
    inst.zero ⦃ z => z = 0 ⦄ ∧ inst.one ⦃ o => o = 1 ⦄ ∧
    inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => c = z ⦄ ⦄ ∧ ReadsAdd inst id := by
  refine ⟨{
    corecloneCloneInst := { clone := fun a => ok a }
    corecmpPartialEqInst := { eq := fun a b => ok (decide (a = b)) }
    corefmtDebugInst := { fmt := fun _ fmt => ok (core.result.Result.Ok (), fmt) }
    zero := ok 0
    one := ok 1
    add := fun a b => ok (a + b)
    mul := fun a b => ok (a * b)
    div_checked := fun _ _ => ok none
    is_nonneg := fun _ => ok true
    approx_eq := fun a b => ok (decide (a = b))
    approx_eq_scaled := fun a b _ => ok (decide (a = b))
    is_normalized := fun _ _ => fail .panic }, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp

-- MODEL_MAP: none (countermodel: from_fn_spec needs its hypothesis hclone)
/-- A `peluang.prob.Prob ℚ≥0` satisfies the hypotheses of `from_fn_spec` on `zero` and `one` at
`toQ := id`, and under `HReserve`, `from_fn` on it has no result, for each closure and for each
`dom` and `cod` with `dom.card * cod.card ≤ Usize.max`. -/
theorem from_fn_no_result_of_clone_fail : ∃ inst : peluang.prob.Prob ℚ≥0,
    inst.zero ⦃ z => z = 0 ⦄ ∧ inst.one ⦃ o => o = 1 ⦄ ∧
    ∀ {T1 : Type} (fnInst : core.ops.function.Fn T1 Std.Usize Std.Usize) (f : T1)
      (dom cod : peluang.finset.FinObj), dom.card.val * cod.card.val ≤ Std.Usize.max →
      HReserve @alloc.vec.Vec.try_reserve_exact →
      ∀ post : core.result.Result (peluang.kernel.Kernel ℚ≥0) peluang.error.Error → Prop,
        ¬ (peluang.kernel.Kernel.from_fn inst fnInst dom cod f ⦃ post ⦄) := by
  refine ⟨{
    corecloneCloneInst := { clone := fun _ => fail .panic }
    corecmpPartialEqInst := { eq := fun a b => ok (decide (a = b)) }
    corefmtDebugInst := { fmt := fun _ fmt => ok (core.result.Result.Ok (), fmt) }
    zero := ok 0
    one := ok 1
    add := fun a b => ok (a + b)
    mul := fun a b => ok (a * b)
    div_checked := fun _ _ => ok none
    is_nonneg := fun _ => ok true
    approx_eq := fun a b => ok (decide (a = b))
    approx_eq_scaled := fun a b _ => ok (decide (a = b))
    is_normalized := fun _ _ => fail .panic }, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro T1 fnInst f dom cod hfits hreserve post h
    obtain ⟨r, hr, v, rfl, hv⟩ :=
      exists_eq_ok_of_spec (product_spec dom.card cod.card hfits)
    obtain ⟨r1, hr1, rfl⟩ :=
      exists_eq_ok_of_spec (reserve_spec ℚ≥0 dom.card cod.card hfits hreserve)
    unfold peluang.kernel.Kernel.from_fn at h
    simp [peluang.finset.FinObj.impl.card, hr, hr1, core.result.Result.Insts.CoreOpsTry.branch,
      alloc.vec.Vec.resize] at h

end

end PeluangModel
