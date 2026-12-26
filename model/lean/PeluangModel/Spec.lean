/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Peluang.Instances.FinStoch.Basic
public import PeluangModelGen.Funs
import PeluangModel.Resize

/-!
# Statements about the model of `from_fn`, `identity`, `del`, `copy`, `swap` and `sum`

## Main definitions

* `PeluangModel.Rel` - a model kernel holds the entries of a morphism of `FinStoch`, row-major.
* `PeluangModel.HReserve` - the statement of the hypothesis on
  `alloc.vec.Vec.try_reserve_exact`.
* `PeluangModel.ReadsAdd` - a map to `ℚ≥0` reads `zero` as `0` and `add` as `+`.

## Main results

* `PeluangModel.from_fn_spec` - `from_fn` returns a kernel that holds `FinStoch.Hom.ofFun g`.
* `PeluangModel.identity_spec`, `PeluangModel.del_spec`, `PeluangModel.copy_spec`,
  `PeluangModel.swap_spec` - the four structure maps.
* `PeluangModel.from_fn_too_large_spec`, `PeluangModel.from_fn_not_a_function_spec` - the two
  error results of `from_fn`.
* `PeluangModel.sum_spec` - `sum` returns the sum of the terms.
-/

open Aeneas Aeneas.Std Result
open CategoryTheory
open scoped NNRat

namespace PeluangModel

variable {P : Type}

@[expose] public section

/-- The model kernel `k` holds the entries of `h`, row-major. -/
def Rel (toQ : P → ℚ≥0) {n m : ℕ} (k : peluang.kernel.Kernel P)
    (h : FinStoch.Hom ⟨Fin n⟩ ⟨Fin m⟩) : Prop :=
  k.dom.card.val = n ∧ k.cod.card.val = m ∧ k.data.val.length = n * m ∧
    ∀ (x : Fin n) (y : Fin m),
      (k.data.val[x.val * m + y.val]?).map toQ = some (h.mass x y)

/-- The statement of the hypothesis on `alloc.vec.Vec.try_reserve_exact`,
about `g` in place of the entry. -/
def HReserve (g : ∀ {T : Type} (_A : Type), alloc.vec.Vec T → Std.Usize →
    Result ((core.result.Result Unit alloc.collections.TryReserveError) ×
      (alloc.vec.Vec T))) : Prop :=
  ∀ {T : Type} (v : alloc.vec.Vec T) (c : Std.Usize),
    g alloc.alloc.Global v c = ok (core.result.Result.Ok (), v)

/-- `toQ` reads `inst.zero` as `0` and `inst.add` as `+`. -/
structure ReadsAdd (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0) : Prop where
  zero : inst.zero ⦃ z => toQ z = 0 ⦄
  add : ∀ a b, inst.add a b ⦃ c => toQ c = toQ a + toQ b ⦄

end

public section

-- MODEL_MAP: none (step of from_fn_spec)
/-- `product rows cols` returns `Ok` of `rows * cols` when `rows * cols ≤ Usize.max`. -/
theorem product_spec (rows cols : Std.Usize) (h : rows.val * cols.val ≤ Std.Usize.max) :
    peluang.finset.product rows cols
      ⦃ r => ∃ v, r = core.result.Result.Ok v ∧ v.val = rows.val * cols.val ⦄ := by
  unfold peluang.finset.product
  step as ⟨o, ho⟩
  cases o with
  | none => exact absurd h (Nat.not_le.mpr ho)
  | some z => simpa using ho.2.1

-- MODEL_MAP: none (step of from_fn_spec)
/-- Under `HReserve`, `reserve T rows cols` returns `Ok` of the empty vector when
`rows * cols ≤ Usize.max`. -/
theorem reserve_spec (T : Type) (rows cols : Std.Usize)
    (h : rows.val * cols.val ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.finset.reserve T rows cols
      ⦃ r => r = core.result.Result.Ok (alloc.vec.Vec.new T) ⦄ := by
  unfold peluang.finset.reserve
  step with product_spec as ⟨r, v, hr, hv⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [hreserve]
  simp [core.result.Result.map_err]

-- MODEL_MAP: none (step of from_fn_spec)
/-- `Vec.resize` of the empty vector to length `n` with the value `a` returns `n` copies of one
value `c` with `toQ c = toQ a`, when the clone of `a` returns such a value. -/
theorem resize_new_spec (cloneInst : core.clone.Clone P) (toQ : P → ℚ≥0) (n : Std.Usize) (a : P)
    (hclone : cloneInst.clone a ⦃ c => toQ c = toQ a ⦄) :
    alloc.vec.Vec.resize cloneInst (alloc.vec.Vec.new P) n a
      ⦃ v => ∃ c, toQ c = toQ a ∧ v.val = List.replicate n.val c ⦄ := by
  unfold alloc.vec.Vec.resize
  simp only [alloc.vec.Vec.length, alloc.vec.Vec.from_val, List.length_nil, Nat.not_lt_zero,
    ↓reduceIte, resize_nil]
  step with hclone as ⟨c, hc⟩
  exact ⟨c, hc, by simp⟩

-- MODEL_MAP: none (step of from_fn_loop_spec)
/-- The row-major index of `(x, y)` with `x < n` and `y < m` is less than `n * m`. -/
theorem index_lt {n m x y : ℕ} (hx : x < n) (hy : y < m) : x * m + y < n * m :=
  calc x * m + y < x * m + m := by lia
    _ = (x + 1) * m := by ring
    _ ≤ n * m := Nat.mul_le_mul_right m hx

-- MODEL_MAP: none (step of from_fn_loop_spec)
/-- The row-major index `x * m + y` determines `x` and `y`, for `y < m`. -/
theorem index_inj {m x y x' y' : ℕ} (hy : y < m) (hy' : y' < m)
    (h : x * m + y = x' * m + y') : x = x' ∧ y = y' := by
  have hx : x = x' := by
    have h1 := congrArg (· / m) h
    simpa [Nat.add_comm, Nat.add_mul_div_right, Nat.div_eq_of_lt hy, Nat.div_eq_of_lt hy',
      Nat.pos_of_ne_zero (Nat.ne_zero_of_lt hy)] using h1
  subst hx
  exact ⟨rfl, Nat.add_left_cancel h⟩

-- MODEL_MAP: none (step of from_fn_spec)
/-- The loop of `from_fn` returns a kernel on `dom` and `cod` that holds `FinStoch.Hom.ofFun g`.
The closure computes `g`, the range `iter` ends at `dom.card`, and `data` has length
`dom.card * cod.card`: under `toQ`, its rows below `iter.start` hold `FinStoch.Hom.ofFun g` and
its other rows hold `0`. -/
theorem from_fn_loop_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    {T1 : Type} (fnInst : core.ops.function.Fn T1 Std.Usize Std.Usize) (f : T1)
    (dom cod : peluang.finset.FinObj)
    (g : Fin dom.card.val → Fin cod.card.val)
    (hf : ∀ (x : Fin dom.card.val) (i : Std.Usize), i.val = x.val →
      fnInst.call f i ⦃ o => o.val = (g x).val ⦄)
    (hfits : dom.card.val * cod.card.val ≤ Std.Usize.max)
    (iter : core.ops.range.Range Std.Usize) (data : alloc.vec.Vec P)
    (hend : iter.end = dom.card)
    (hlen : data.val.length = dom.card.val * cod.card.val)
    (hdata : ∀ (x : Fin dom.card.val) (y : Fin cod.card.val),
      (data.val[x.val * cod.card.val + y.val]?).map toQ =
        some (if x.val < iter.start.val ∧ g x = y then 1 else 0)) :
    peluang.kernel.Kernel.from_fn_loop inst fnInst iter dom cod f cod.card data
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧ k.dom = dom ∧ k.cod = cod ∧
        Rel toQ k (FinStoch.Hom.ofFun g) ⦄ := by
  unfold peluang.kernel.Kernel.from_fn_loop
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × alloc.vec.Vec P) =>
      dom.card.val - p.1.start.val)
    (inv := fun p => p.1.end = dom.card ∧ p.2.val.length = dom.card.val * cod.card.val ∧
      ∀ (x : Fin dom.card.val) (y : Fin cod.card.val),
        (p.2.val[x.val * cod.card.val + y.val]?).map toQ =
          some (if x.val < p.1.start.val ∧ g x = y then 1 else 0))
  · rintro ⟨iter1, data1⟩ ⟨hend1, hlen1, hdata1⟩
    simp only at hend1 hlen1 hdata1
    unfold peluang.kernel.Kernel.from_fn_loop.body
    simp only
    step as ⟨o, iter2, hnext, hend2⟩
    by_cases hlt : iter1.start.val < iter1.end.val
    · simp only [hlt, ↓reduceIte] at hnext
      obtain ⟨rfl, hstart2⟩ := hnext
      simp only
      have hx : iter1.start.val < dom.card.val := by rw [hend1] at hlt; exact hlt
      step with hf ⟨iter1.start.val, hx⟩ iter1.start rfl as ⟨output, hout⟩
      have hom : output.val < cod.card.val := by rw [hout]; exact (g _).isLt
      split
      · exfalso; scalar_tac
      · step with hone as ⟨t, ht⟩
        have hi := index_lt hx hom
        step as ⟨i, hi'⟩
        step as ⟨i1, hi1⟩
        step as ⟨_, back, _, hback⟩
        subst hback
        have hi1' : i1.val = iter1.start.val * cod.card.val + output.val := by rw [hi1, hi']
        refine ⟨hend2.trans hend1, by simpa using hlen1, fun x y => ?_, by lia⟩
        simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set, hi1']
        by_cases hxy :
            iter1.start.val * cod.card.val + output.val = x.val * cod.card.val + y.val
        · obtain ⟨hx', hy'⟩ := index_inj hom y.isLt hxy
          have hxe : x = ⟨iter1.start.val, hx⟩ := Fin.ext hx'.symm
          have hgx : g x = y := by rw [hxe]; exact Fin.ext (hout.symm.trans hy')
          have hlt2 : x.val < iter2.start.val := by lia
          have hlen2 : x.val * cod.card.val + y.val < data1.val.length := by
            rw [← hxy, hlen1]; exact hi
          simp only [hxy, hlen2, hlt2, hgx, and_self, ↓reduceIte, Option.map_some, ht]
        · simp only [hxy, ↓reduceIte]
          rw [hdata1 x y]
          congr 1
          refine if_congr ⟨fun h => ⟨by lia, h.2⟩, fun h => ⟨?_, h.2⟩⟩ rfl rfl
          by_contra hnlt
          have hx' : x.val = iter1.start.val := by lia
          have hxe : x = ⟨iter1.start.val, hx⟩ := Fin.ext hx'
          apply hxy
          rw [hx', hout, ← h.2, hxe]
    · simp only [hlt, ↓reduceIte] at hnext
      obtain ⟨rfl, hstart2⟩ := hnext
      simp only [WP.spec_ok]
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, hlen1, fun x y => ?_⟩
      rw [hdata1 x y]
      have hx : x.val < iter1.start.val := by
        rw [hend1] at hlt; exact lt_of_lt_of_le x.isLt (not_lt.mp hlt)
      simp [hx]
  · exact ⟨hend, hlen, hdata⟩

/-- `from_fn` returns a kernel on `dom` and `cod` that holds `FinStoch.Hom.ofFun g`, for a
closure that computes `g : Fin dom.card → Fin cod.card` and for
`dom.card * cod.card ≤ Usize.max`, under `HReserve` and the hypotheses on `zero`, on `one` and
on the clone of the value of `zero` of the carrier. -/
theorem from_fn_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    {T1 : Type} (fnInst : core.ops.function.Fn T1 Std.Usize Std.Usize) (f : T1)
    (dom cod : peluang.finset.FinObj)
    (g : Fin dom.card.val → Fin cod.card.val)
    (hf : ∀ (x : Fin dom.card.val) (i : Std.Usize), i.val = x.val →
      fnInst.call f i ⦃ o => o.val = (g x).val ⦄)
    (hfits : dom.card.val * cod.card.val ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.kernel.Kernel.from_fn inst fnInst dom cod f
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧ k.dom = dom ∧ k.cod = cod ∧
        Rel toQ k (FinStoch.Hom.ofFun g) ⦄ := by
  unfold peluang.kernel.Kernel.from_fn
  simp only [peluang.finset.FinObj.impl.card, bind_ok]
  step with product_spec as ⟨r, v, hr, hv⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with reserve_spec as ⟨r1, hr1⟩
  subst hr1
  simp only [bind_ok]
  step with WP.spec_and hzero hclone as ⟨z, hz, hzc⟩
  step with resize_new_spec _ toQ v z hzc as ⟨val2, c, hc, hval2⟩
  apply from_fn_loop_spec inst toQ hone fnInst f dom cod g hf hfits
  · rfl
  · simp [hval2, hv]
  · intro x y
    have hi := index_lt x.isLt y.isLt
    simp [hval2, hv, hi, hc, hz]

-- MODEL_MAP: none (step of del_spec, copy_spec and swap_spec)
/-- `from_fn_spec` for `g : Fin n → Fin m`, where `dom.card = n` and `cod.card = m`. -/
theorem from_fn_spec_of_eq (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    {T1 : Type} (fnInst : core.ops.function.Fn T1 Std.Usize Std.Usize) (f : T1)
    (dom cod : peluang.finset.FinObj) {n m : ℕ}
    (hn : dom.card.val = n) (hm : cod.card.val = m) (g : Fin n → Fin m)
    (hf : ∀ (x : Fin n) (i : Std.Usize), i.val = x.val →
      fnInst.call f i ⦃ o => o.val = (g x).val ⦄)
    (hfits : n * m ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.kernel.Kernel.from_fn inst fnInst dom cod f
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧ k.dom = dom ∧ k.cod = cod ∧
        Rel toQ k (FinStoch.Hom.ofFun g) ⦄ := by
  subst hn hm
  exact from_fn_spec inst toQ hzero hone hclone fnInst f dom cod g hf hfits hreserve

-- MODEL_MAP: none (step of eq_ok_of_spec)
/-- A computation with a specification `p` is `ok a` for a value `a` with `p a`. -/
theorem exists_eq_ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ a, m = ok a ∧ p a := by
  cases m <;> simp_all

-- MODEL_MAP: none (step of vec_clone)
/-- A computation whose result is specified to equal `a` is `ok a`. -/
theorem eq_ok_of_spec {α : Type} {m : Result α} {a : α} (h : m ⦃ r => r = a ⦄) : m = ok a := by
  obtain ⟨b, hb, rfl⟩ := exists_eq_ok_of_spec h
  exact hb

-- MODEL_MAP: none (step of factor_clone and finObj_clone)
/-- The clone of a vector `v` is `ok v` when the clone of each element `x` of `v` is `ok x`. -/
theorem vec_clone {T : Type} (cloneInst : core.clone.Clone T) (v : alloc.vec.Vec T)
    (h : ∀ x ∈ v.val, cloneInst.clone x = ok x) :
    alloc.vec.CloneVec.clone cloneInst v = ok v := by
  apply eq_ok_of_spec
  unfold alloc.vec.CloneVec.clone
  step with Slice.clone_spec (h := h) as ⟨s, hs⟩
  subst hs
  rfl

-- MODEL_MAP: none (step of finObj_clone and tensor_spec)
/-- The clone of a `Factor` `a` is `ok a`. -/
theorem factor_clone (a : peluang.finset.Factor) :
    peluang.finset.Factor.Insts.CoreCloneClone.clone a = ok a := by
  obtain ⟨card, labels⟩ := a
  unfold peluang.finset.Factor.Insts.CoreCloneClone.clone
  cases labels with
  | none => simp [core.option.Option.Insts.CoreCloneClone.clone, lift]
  | some v =>
    have hv := vec_clone peluang.alloc.string.String.Insts.CoreCloneClone v (fun x _ => rfl)
    simp [core.option.Option.Insts.CoreCloneClone.clone, lift, hv]

-- MODEL_MAP: none (step of identity_spec)
/-- The clone of a `FinObj` `x` is `ok x`. -/
theorem finObj_clone (x : peluang.finset.FinObj) :
    peluang.finset.FinObj.Insts.CoreCloneClone.clone x = ok x := by
  obtain ⟨factors, card⟩ := x
  unfold peluang.finset.FinObj.Insts.CoreCloneClone.clone
  have hv := vec_clone peluang.finset.Factor.Insts.CoreCloneClone factors
    (fun a _ => factor_clone a)
  simp [lift, hv]

-- MODEL_MAP: none (step of tensor_spec)
/-- `extend_from_slice` returns `v ++ s` when the two lengths sum to at most `Usize.max` and the
clone of each element `x` of `s` is `ok x`. -/
theorem extend_from_slice_spec {T : Type} (cloneInst : core.clone.Clone T)
    (v : alloc.vec.Vec T) (s : Slice T)
    (hlen : v.val.length + s.val.length ≤ Std.Usize.max)
    (h : ∀ x ∈ s.val, cloneInst.clone x = ok x) :
    alloc.vec.Vec.extend_from_slice cloneInst v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  simp only [alloc.vec.Vec.length, Slice.length, hlen, ↓reduceDIte]
  step with List.clone_spec h as ⟨s', hs'⟩
  simp [hs']

-- MODEL_MAP: none (step of copy_spec and swap_spec)
/-- Under `HReserve`, `tensor x y` returns an object of cardinality `x.card * y.card` whose
factor list is that of `x` followed by that of `y`, when `x.card * y.card ≤ Usize.max` and the
two factor-list lengths sum to at most `Usize.max`. -/
theorem tensor_spec (x y : peluang.finset.FinObj)
    (hfits : x.card.val * y.card.val ≤ Std.Usize.max)
    (hlen : x.factors.val.length + y.factors.val.length ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.finset.FinObj.tensor x y
      ⦃ r => ∃ z, r = core.result.Result.Ok z ∧ z.card.val = x.card.val * y.card.val ∧
        z.factors.val = x.factors.val ++ y.factors.val ⦄ := by
  unfold peluang.finset.FinObj.tensor
  step with product_spec as ⟨r, v, hr, hv⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step as ⟨i2, hi2⟩
  step with reserve_spec as ⟨r1, hr1⟩
  subst hr1
  simp only [bind_ok]
  have h1 : (alloc.vec.Vec.new peluang.finset.Factor).val.length +
      x.factors.deref.val.length ≤ Std.Usize.max := by
    simp [alloc.vec.Vec.deref]
  step with extend_from_slice_spec peluang.finset.Factor.Insts.CoreCloneClone _ _ h1
    (fun a _ => factor_clone a) as ⟨val2, hval2⟩
  have h2 : val2.val.length + y.factors.deref.val.length ≤ Std.Usize.max := by
    simpa [hval2, alloc.vec.Vec.deref] using hlen
  step with extend_from_slice_spec peluang.finset.Factor.Insts.CoreCloneClone _ _ h2
    (fun a _ => factor_clone a) as ⟨val3, hval3⟩
  exact ⟨_, rfl, hv, by simp [hval3, hval2, alloc.vec.Vec.deref]⟩

/-- `identity x` returns a kernel that holds `𝟙` of `Fin x.card`, when
`x.card * x.card ≤ Usize.max`. -/
theorem identity_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    (x : peluang.finset.FinObj)
    (hfits : x.card.val * x.card.val ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.markov.Kernel.identity inst x
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧
        Rel toQ k (𝟙 (⟨Fin x.card.val⟩ : FinStoch)) ⦄ := by
  unfold peluang.markov.Kernel.identity
  rw [finObj_clone]
  simp only [bind_ok]
  have h := from_fn_spec inst toQ hzero hone hclone
    (peluang.markov.Kernel.identity.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize inst) () x x id
    (fun a i hi => by
      simp [peluang.markov.Kernel.identity.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call,
        hi])
    hfits hreserve
  apply WP.spec_mono h
  rintro r ⟨k, rfl, -, -, hk⟩
  rw [FinStoch.ofFun_id] at hk
  exact ⟨k, rfl, hk⟩

-- MODEL_MAP: none (index form; step of del_spec_discard)
/-- `del x` returns a kernel that holds the morphism of the function from `Fin x.card` to
`Fin 1`. -/
theorem del_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    (x : peluang.finset.FinObj)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.markov.Kernel.del inst x
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧
        Rel toQ k (FinStoch.Hom.ofFun fun _ : Fin x.card.val => (0 : Fin 1)) ⦄ := by
  unfold peluang.markov.Kernel.del
  rw [finObj_clone]
  simp only [bind_ok, peluang.finset.FinObj.unit]
  have h := from_fn_spec_of_eq inst toQ hzero hone hclone
    (peluang.markov.Kernel.del.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize inst) () x
    { factors := alloc.vec.Vec.new peluang.finset.Factor, card := 1#usize } rfl (by simp)
    (fun _ : Fin x.card.val => (0 : Fin 1))
    (fun a i hi => by
      simp [peluang.markov.Kernel.del.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call])
    (by scalar_tac) hreserve
  apply WP.spec_mono h
  rintro r ⟨k, rfl, -, -, hk⟩
  exact ⟨k, rfl, hk⟩

-- MODEL_MAP: none (index form; step of copy_spec_copy)
/-- `copy x` returns a kernel that holds the morphism of `i ↦ finProdFinEquiv (i, i)` on
`Fin x.card`, when `x.card * (x.card * x.card) ≤ Usize.max` and twice the factor-list length of
`x` is at most `Usize.max`. -/
theorem copy_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    (x : peluang.finset.FinObj)
    (hfits : x.card.val * (x.card.val * x.card.val) ≤ Std.Usize.max)
    (hlen : x.factors.val.length + x.factors.val.length ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.markov.Kernel.copy inst x
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧
        Rel toQ k (FinStoch.Hom.ofFun fun i : Fin x.card.val =>
          finProdFinEquiv (i, i)) ⦄ := by
  unfold peluang.markov.Kernel.copy
  have hsq : x.card.val * x.card.val ≤ Std.Usize.max := by
    rcases Nat.eq_zero_or_pos x.card.val with h0 | hpos
    · simp [h0]
    · exact le_trans (Nat.le_mul_of_pos_left _ hpos) hfits
  have hf : ∀ (a : Fin x.card.val) (i : Std.Usize), i.val = a.val →
      (peluang.markov.Kernel.copy.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize inst).call
        x.card i ⦃ o => o.val = (finProdFinEquiv (a, a)).val ⦄ := by
    intro a i hi
    simp only [peluang.markov.Kernel.copy.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call]
    have hb := index_lt a.isLt a.isLt
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    simp only [finProdFinEquiv_apply_val, hi2, hi1, hi]
    ring
  simp only [peluang.finset.FinObj.impl.card, bind_ok]
  rw [finObj_clone]
  simp only [bind_ok]
  step with tensor_spec x x hsq hlen hreserve as ⟨r, z, hr, hz⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have h := from_fn_spec_of_eq inst toQ hzero hone hclone
    (peluang.markov.Kernel.copy.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize inst) x.card x z
    rfl hz (fun i : Fin x.card.val => finProdFinEquiv (i, i)) hf hfits hreserve
  apply WP.spec_mono h
  rintro r ⟨k, rfl, -, -, hk⟩
  exact ⟨k, rfl, hk⟩

-- MODEL_MAP: none (index form; step of swap_spec_braiding)
/-- `swap x y` returns a kernel that holds the morphism of the swap of the two factors of
`Fin (x.card * y.card)`, when `x.card * y.card * (y.card * x.card) ≤ Usize.max` and the two
factor-list lengths sum to at most `Usize.max`. -/
theorem swap_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    (x y : peluang.finset.FinObj)
    (hfits : x.card.val * y.card.val * (y.card.val * x.card.val) ≤ Std.Usize.max)
    (hlen : x.factors.val.length + y.factors.val.length ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.markov.Kernel.swap inst x y
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧
        Rel toQ k (FinStoch.Hom.ofFun fun i : Fin (x.card.val * y.card.val) =>
          finProdFinEquiv (Prod.swap (finProdFinEquiv.symm i))) ⦄ := by
  unfold peluang.markov.Kernel.swap
  have hxy : x.card.val * y.card.val ≤ Std.Usize.max := by
    rcases Nat.eq_zero_or_pos (y.card.val * x.card.val) with h0 | hpos
    · rw [Nat.mul_comm, h0]; exact Nat.zero_le _
    · exact le_trans (Nat.le_mul_of_pos_right _ hpos) hfits
  have hyx : y.card.val * x.card.val ≤ Std.Usize.max := by rw [Nat.mul_comm]; exact hxy
  have hlen' : y.factors.val.length + x.factors.val.length ≤ Std.Usize.max := by
    rw [Nat.add_comm]; exact hlen
  have hf : ∀ (a : Fin (x.card.val * y.card.val)) (i : Std.Usize), i.val = a.val →
      (peluang.markov.Kernel.swap.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize inst).call
        (y.card, x.card) i
        ⦃ o => o.val = (finProdFinEquiv (Prod.swap (finProdFinEquiv.symm a))).val ⦄ := by
    intro a i hi
    simp only [peluang.markov.Kernel.swap.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize.call]
    have hy : 0 < y.card.val := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt a.isLt)
    have h1 : i.val % y.card.val < y.card.val := Nat.mod_lt _ hy
    have h2 : i.val / y.card.val < x.card.val :=
      Nat.div_lt_of_lt_mul (by rw [hi]; exact lt_of_lt_of_eq a.isLt (Nat.mul_comm _ _))
    have hb := index_lt h1 h2
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    simp only [hi5, hi3, hi2, hi, hi4, finProdFinEquiv_symm_apply, Prod.swap_prod_mk,
      finProdFinEquiv_apply_val, Fin.coe_divNat, Fin.coe_modNat]
    ring
  simp only [peluang.finset.FinObj.impl.card, bind_ok]
  step with tensor_spec x y hxy hlen hreserve as ⟨r, z, hr, hz⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with tensor_spec y x hyx hlen' hreserve as ⟨r1, z1, hr1, hz1⟩
  subst hr1
  simp only [bind_ok]
  have h := from_fn_spec_of_eq inst toQ hzero hone hclone
    (peluang.markov.Kernel.swap.closure.Insts.CoreOpsFunctionFnTupleUsizeUsize inst)
    (y.card, x.card) z z1 hz hz1
    (fun i : Fin (x.card.val * y.card.val) =>
      finProdFinEquiv (Prod.swap (finProdFinEquiv.symm i)))
    hf hfits hreserve
  apply WP.spec_mono h
  rintro r ⟨k, rfl, -, -, hk⟩
  exact ⟨k, rfl, hk⟩

-- MODEL_MAP: none (step of from_fn_too_large_spec)
/-- `product rows cols` returns `Err (TooLarge rows cols none)` when
`Usize.max < rows * cols`. -/
theorem product_too_large_spec (rows cols : Std.Usize)
    (h : Std.Usize.max < rows.val * cols.val) :
    peluang.finset.product rows cols
      ⦃ r => r = core.result.Result.Err (peluang.error.Error.TooLarge rows cols none) ⦄ := by
  unfold peluang.finset.product
  step as ⟨o, ho⟩
  cases o with
  | none => simp
  | some z => exact absurd ho.1 (Nat.not_le.mpr h)

/-- `from_fn` returns `Err (TooLarge dom.card cod.card none)` when
`Usize.max < dom.card * cod.card`. -/
theorem from_fn_too_large_spec (inst : peluang.prob.Prob P)
    {T1 : Type} (fnInst : core.ops.function.Fn T1 Std.Usize Std.Usize) (f : T1)
    (dom cod : peluang.finset.FinObj)
    (hlarge : Std.Usize.max < dom.card.val * cod.card.val) :
    peluang.kernel.Kernel.from_fn inst fnInst dom cod f
      ⦃ r => r = core.result.Result.Err
        (peluang.error.Error.TooLarge dom.card cod.card none) ⦄ := by
  unfold peluang.kernel.Kernel.from_fn
  simp only [peluang.finset.FinObj.impl.card, bind_ok]
  step with product_too_large_spec as ⟨r, hr⟩
  subst hr
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

-- MODEL_MAP: none (step of from_fn_not_a_function_spec)
/-- The loop of `from_fn` returns `Err (NotAFunction x (g x))`, for a closure that computes `g`
on the inputs below `dom.card`, when `x < dom.card` is the least input with
`cod.card ≤ g x`, the range `iter` starts at most at `x` and ends at `dom.card`, and `data` has
length `dom.card * cod.card`. -/
theorem from_fn_loop_not_a_function_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    {T1 : Type} (fnInst : core.ops.function.Fn T1 Std.Usize Std.Usize) (f : T1)
    (dom cod : peluang.finset.FinObj) (g : Std.Usize → Std.Usize)
    (hf : ∀ i : Std.Usize, i.val < dom.card.val → fnInst.call f i ⦃ o => o = g i ⦄)
    (x : Std.Usize) (hx : x.val < dom.card.val) (hbad : cod.card.val ≤ (g x).val)
    (hmin : ∀ j : Std.Usize, j.val < x.val → (g j).val < cod.card.val)
    (hfits : dom.card.val * cod.card.val ≤ Std.Usize.max)
    (iter : core.ops.range.Range Std.Usize) (data : alloc.vec.Vec P)
    (hend : iter.end = dom.card) (hstart : iter.start.val ≤ x.val)
    (hlen : data.val.length = dom.card.val * cod.card.val) :
    peluang.kernel.Kernel.from_fn_loop inst fnInst iter dom cod f cod.card data
      ⦃ r => r = core.result.Result.Err (peluang.error.Error.NotAFunction x (g x)) ⦄ := by
  unfold peluang.kernel.Kernel.from_fn_loop
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × alloc.vec.Vec P) =>
      dom.card.val - p.1.start.val)
    (inv := fun p => p.1.end = dom.card ∧ p.1.start.val ≤ x.val ∧
      p.2.val.length = dom.card.val * cod.card.val)
  · rintro ⟨iter1, data1⟩ ⟨hend1, hstart1, hlen1⟩
    simp only at hend1 hstart1 hlen1
    unfold peluang.kernel.Kernel.from_fn_loop.body
    simp only
    step as ⟨o, iter2, hnext, hend2⟩
    have hlt : iter1.start.val < iter1.end.val := by rw [hend1]; lia
    simp only [hlt, ↓reduceIte] at hnext
    obtain ⟨rfl, hstart2⟩ := hnext
    simp only
    step with hf iter1.start (by lia) as ⟨output, hout⟩
    subst hout
    by_cases hsx : iter1.start.val = x.val
    · have hxe : iter1.start = x := by scalar_tac
      subst hxe
      have hge : g iter1.start ≥ cod.card := by scalar_tac
      simp [hge]
    · have hlo : (g iter1.start).val < cod.card.val := hmin _ (by lia)
      have hnge : ¬ g iter1.start ≥ cod.card := by scalar_tac
      simp only [hnge, ↓reduceIte]
      step with hone as ⟨t, ht⟩
      have hi := index_lt (lt_of_le_of_lt hstart1 hx) hlo
      step as ⟨i, hi'⟩
      step as ⟨i1, hi1⟩
      step as ⟨_, back, _, hback⟩
      subst hback
      exact ⟨hend2.trans hend1, by lia, by simpa using hlen1, by lia⟩
  · exact ⟨hend, hstart, hlen⟩

/-- `from_fn` returns `Err (NotAFunction x (g x))`, for a closure that computes `g` on the inputs
below `dom.card`, when `x < dom.card` is the least input with `cod.card ≤ g x` and
`dom.card * cod.card ≤ Usize.max`. -/
theorem from_fn_not_a_function_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    {T1 : Type} (fnInst : core.ops.function.Fn T1 Std.Usize Std.Usize) (f : T1)
    (dom cod : peluang.finset.FinObj) (g : Std.Usize → Std.Usize)
    (hf : ∀ i : Std.Usize, i.val < dom.card.val → fnInst.call f i ⦃ o => o = g i ⦄)
    (x : Std.Usize) (hx : x.val < dom.card.val) (hbad : cod.card.val ≤ (g x).val)
    (hmin : ∀ j : Std.Usize, j.val < x.val → (g j).val < cod.card.val)
    (hfits : dom.card.val * cod.card.val ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.kernel.Kernel.from_fn inst fnInst dom cod f
      ⦃ r => r = core.result.Result.Err (peluang.error.Error.NotAFunction x (g x)) ⦄ := by
  unfold peluang.kernel.Kernel.from_fn
  simp only [peluang.finset.FinObj.impl.card, bind_ok]
  step with product_spec as ⟨r, v, hr, hv⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with reserve_spec as ⟨r1, hr1⟩
  subst hr1
  simp only [bind_ok]
  step with WP.spec_and hzero hclone as ⟨z, hz, hzc⟩
  step with resize_new_spec _ toQ v z hzc as ⟨val2, c, hc, hval2⟩
  apply from_fn_loop_not_a_function_spec inst toQ hone fnInst f dom cod g hf x hx hbad hmin
    hfits
  · rfl
  · simp
  · simp [hval2, hv]

/-- `sum inst terms` returns a value that `toQ` reads as the sum of the `toQ` of the terms, when
`toQ` reads `inst.zero` as `0` and `inst.add` as `+`. -/
theorem sum_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (h : ReadsAdd inst toQ) (terms : Slice P) :
    peluang.prob.sum inst terms ⦃ r => toQ r = (terms.val.map toQ).sum ⦄ := by
  have key : ∀ (l : List P) (acc : P),
      foldCallMut (peluang.prob.sum.closure.Insts.CoreOpsFunctionFnMutPairPShared1PP inst)
        l acc () ⦃ r => toQ r = toQ acc + (l.map toQ).sum ⦄ := by
    intro l
    induction l with
    | nil =>
      intro acc
      simp [foldCallMut]
    | cons x xs ih =>
      intro acc
      simp only [foldCallMut,
        peluang.prob.sum.closure.Insts.CoreOpsFunctionFnMutPairPShared1PP.call_mut,
        Std.bind_assoc, bind_ok, uncurry_apply_pair]
      apply WP.spec_bind (h.add acc x)
      intro t ht
      apply WP.spec_mono (ih t)
      intro r hr
      rw [hr, ht, List.map_cons, List.sum_cons, add_assoc]
  unfold peluang.prob.sum
  simp only [core.slice.Slice.iter,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold, bind_ok,
    List.drop_zero]
  apply WP.spec_bind h.zero
  intro z hz
  apply WP.spec_mono (key _ z)
  intro r hr
  rw [hr, hz, zero_add]

end

end PeluangModel
