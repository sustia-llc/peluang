/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import PeluangModel.Compose

/-!
# Models of the hypotheses of `PeluangModel.Spec` and of `PeluangModel.Compose`

## Main results

* `PeluangModel.hreserve_model` - a function that satisfies `HReserve`.
* `PeluangModel.carrier_model` - a `peluang.prob.Prob ℚ≥0` that satisfies the carrier hypotheses
  of `from_fn_spec` at `toQ := id`, `ReadsAdd` and `ReadsMul`.
* `PeluangModel.rel_pair_model` - two kernels over `ℚ≥0` that satisfy the hypotheses of
  `compose_spec` on the kernels at `toQ := id`.
* `PeluangModel.from_fn_no_result_of_clone_fail` - a `peluang.prob.Prob ℚ≥0` that satisfies the
  hypotheses of `from_fn_spec` on `zero` and `one`, on which `from_fn` has no result.
-/

open Aeneas Aeneas.Std Result
open CategoryTheory
open scoped NNRat

namespace PeluangModel

public section

/-- A function of the type of the entry at `Type` satisfies `HReserve`. -/
theorem hreserve_model : ∃ g, HReserve g :=
  ⟨fun _ v _ => ok (core.result.Result.Ok (), v), fun _ _ => rfl⟩

/-- A `peluang.prob.Prob ℚ≥0` with the three carrier hypotheses of
`from_fn_spec` at `toQ := id`, with `ReadsAdd` and with `ReadsMul`. -/
theorem carrier_model : ∃ inst : peluang.prob.Prob ℚ≥0,
    inst.zero ⦃ z => z = 0 ⦄ ∧ inst.one ⦃ o => o = 1 ⦄ ∧
    inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => c = z ⦄ ⦄ ∧ ReadsAdd inst id ∧
    ReadsMul inst id := by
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
    is_normalized := fun _ _ => fail .panic }, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_⟩⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp

/-- Two kernels over `ℚ≥0` with the hypotheses `hk1`, `hk2` and `hcomp` of `compose_spec` at
`toQ := id`, for `f : Fin n ⟶ Fin m` and `g : Fin m ⟶ Fin l` in `FinStoch` with `n`, `m`, `l`,
`n * m` and `m * l` at most `Usize.max`. -/
theorem rel_pair_model {n m l : ℕ}
    (f : (⟨Fin n⟩ : FinStoch) ⟶ ⟨Fin m⟩) (g : (⟨Fin m⟩ : FinStoch) ⟶ ⟨Fin l⟩)
    (hnm : n * m ≤ Std.Usize.max) (hml : m * l ≤ Std.Usize.max)
    (hn : n ≤ Std.Usize.max) (hm : m ≤ Std.Usize.max) (hl : l ≤ Std.Usize.max) :
    ∃ k1 k2 : peluang.kernel.Kernel ℚ≥0, Rel id k1 f ∧ Rel id k2 g ∧ k1.cod = k2.dom := by
  have obj : ∀ a : ℕ, a ≤ Std.Usize.max → ∃ o : peluang.finset.FinObj, o.card.val = a :=
    fun a ha => ⟨{ factors := alloc.vec.Vec.new _, card := Usize.ofNatCore a (by agrind) },
      by agrind⟩
  have ker : ∀ {a b : ℕ} (h : FinStoch.Hom ⟨Fin a⟩ ⟨Fin b⟩) (da db : peluang.finset.FinObj),
      da.card.val = a → db.card.val = b → a * b ≤ Std.Usize.max →
      ∃ k : peluang.kernel.Kernel ℚ≥0, Rel id k h ∧ k.dom = da ∧ k.cod = db := by
    intro a b h da db hda hdb hab
    have hlen : (List.ofFn fun i : Fin (a * b) =>
        h.mass (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).length ≤
        Std.Usize.max := by
      simpa using hab
    obtain ⟨data, hdata⟩ : ∃ d : alloc.vec.Vec ℚ≥0, d.val = List.ofFn fun i : Fin (a * b) =>
        h.mass (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 :=
      ⟨alloc.vec.Vec.from _ hlen, alloc.vec.Vec.from_val _ _⟩
    refine ⟨{ dom := da, cod := db, data := data },
      ⟨hda, hdb, by simp [hdata], fun x y => ?_⟩, rfl, rfl⟩
    have hi := index_lt x.isLt y.isLt
    have hxy : (⟨x.val * b + y.val, hi⟩ : Fin (a * b)) = finProdFinEquiv (x, y) := by
      ext
      simp only [finProdFinEquiv_apply_val]
      agrind
    have hs := finProdFinEquiv.symm_apply_apply (x, y)
    simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at hs
    simp [hdata, hi, hxy, hs.1, hs.2]
  obtain ⟨on, hon⟩ := obj n hn
  obtain ⟨om, hom⟩ := obj m hm
  obtain ⟨ol, hol⟩ := obj l hl
  obtain ⟨k1, hk1, -, hc1⟩ := ker f on om hon hom hnm
  obtain ⟨k2, hk2, hd2, -⟩ := ker g om ol hom hol hml
  exact ⟨k1, k2, hk1, hk2, hc1.trans hd2.symm⟩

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
