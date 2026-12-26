/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import PeluangModel.Spec
import PeluangModelLint

/-!
# Tests for `PeluangModel.Spec`

Each theorem of `PeluangModel.Spec`, applied at variables.
-/

public section

open Aeneas Aeneas.Std Result
open CategoryTheory
open scoped NNRat

namespace PeluangModel

variable {P : Type}

example (rows cols : Std.Usize) (h : rows.val * cols.val ≤ Std.Usize.max) :
    peluang.finset.product rows cols
      ⦃ r => ∃ v, r = core.result.Result.Ok v ∧ v.val = rows.val * cols.val ⦄ :=
  product_spec rows cols h

example (T : Type) (rows cols : Std.Usize)
    (h : rows.val * cols.val ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.finset.reserve T rows cols
      ⦃ r => r = core.result.Result.Ok (alloc.vec.Vec.new T) ⦄ :=
  reserve_spec T rows cols h hreserve

example (cloneInst : core.clone.Clone P) (toQ : P → ℚ≥0) (n : Std.Usize) (a : P)
    (hclone : cloneInst.clone a ⦃ c => toQ c = toQ a ⦄) :
    alloc.vec.Vec.resize cloneInst (alloc.vec.Vec.new P) n a
      ⦃ v => ∃ c, toQ c = toQ a ∧ v.val = List.replicate n.val c ⦄ :=
  resize_new_spec cloneInst toQ n a hclone

example {n m x y : ℕ} (hx : x < n) (hy : y < m) : x * m + y < n * m :=
  index_lt hx hy

example {m x y x' y' : ℕ} (hy : y < m) (hy' : y' < m)
    (h : x * m + y = x' * m + y') : x = x' ∧ y = y' :=
  index_inj hy hy' h

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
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
        Rel toQ k (FinStoch.Hom.ofFun g) ⦄ :=
  from_fn_loop_spec inst toQ hone fnInst f dom cod g hf hfits iter data hend hlen hdata

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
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
        Rel toQ k (FinStoch.Hom.ofFun g) ⦄ :=
  from_fn_spec inst toQ hzero hone hclone fnInst f dom cod g hf hfits hreserve

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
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
        Rel toQ k (FinStoch.Hom.ofFun g) ⦄ :=
  from_fn_spec_of_eq inst toQ hzero hone hclone fnInst f dom cod hn hm g hf hfits hreserve

example {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ a, m = ok a ∧ p a :=
  exists_eq_ok_of_spec h

example {α : Type} {m : Result α} {a : α} (h : m ⦃ r => r = a ⦄) : m = ok a :=
  eq_ok_of_spec h

example {T : Type} (cloneInst : core.clone.Clone T) (v : alloc.vec.Vec T)
    (h : ∀ x ∈ v.val, cloneInst.clone x = ok x) :
    alloc.vec.CloneVec.clone cloneInst v = ok v :=
  vec_clone cloneInst v h

example (a : peluang.finset.Factor) :
    peluang.finset.Factor.Insts.CoreCloneClone.clone a = ok a :=
  factor_clone a

example (x : peluang.finset.FinObj) :
    peluang.finset.FinObj.Insts.CoreCloneClone.clone x = ok x :=
  finObj_clone x

example {T : Type} (cloneInst : core.clone.Clone T)
    (v : alloc.vec.Vec T) (s : Slice T)
    (hlen : v.val.length + s.val.length ≤ Std.Usize.max)
    (h : ∀ x ∈ s.val, cloneInst.clone x = ok x) :
    alloc.vec.Vec.extend_from_slice cloneInst v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_from_slice_spec cloneInst v s hlen h

example (x y : peluang.finset.FinObj)
    (hfits : x.card.val * y.card.val ≤ Std.Usize.max)
    (hlen : x.factors.val.length + y.factors.val.length ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.finset.FinObj.tensor x y
      ⦃ r => ∃ z, r = core.result.Result.Ok z ∧ z.card.val = x.card.val * y.card.val ∧
        z.factors.val = x.factors.val ++ y.factors.val ⦄ :=
  tensor_spec x y hfits hlen hreserve

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    (x : peluang.finset.FinObj)
    (hfits : x.card.val * x.card.val ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.markov.Kernel.identity inst x
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧
        Rel toQ k (𝟙 (⟨Fin x.card.val⟩ : FinStoch)) ⦄ :=
  identity_spec inst toQ hzero hone hclone x hfits hreserve

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hzero : inst.zero ⦃ z => toQ z = 0 ⦄)
    (hone : inst.one ⦃ o => toQ o = 1 ⦄)
    (hclone : inst.zero ⦃ z => inst.corecloneCloneInst.clone z ⦃ c => toQ c = toQ z ⦄ ⦄)
    (x : peluang.finset.FinObj)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.markov.Kernel.del inst x
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧
        Rel toQ k (FinStoch.Hom.ofFun fun _ : Fin x.card.val => (0 : Fin 1)) ⦄ :=
  del_spec inst toQ hzero hone hclone x hreserve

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
        Rel toQ k (FinStoch.Hom.ofFun fun i : Fin x.card.val =>
          finProdFinEquiv (i, i)) ⦄ :=
  copy_spec inst toQ hzero hone hclone x hfits hlen hreserve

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
        Rel toQ k (FinStoch.Hom.ofFun fun i : Fin (x.card.val * y.card.val) =>
          finProdFinEquiv (Prod.swap (finProdFinEquiv.symm i))) ⦄ :=
  swap_spec inst toQ hzero hone hclone x y hfits hlen hreserve

example (rows cols : Std.Usize)
    (h : Std.Usize.max < rows.val * cols.val) :
    peluang.finset.product rows cols
      ⦃ r => r = core.result.Result.Err (peluang.error.Error.TooLarge rows cols none) ⦄ :=
  product_too_large_spec rows cols h

example (inst : peluang.prob.Prob P)
    {T1 : Type} (fnInst : core.ops.function.Fn T1 Std.Usize Std.Usize) (f : T1)
    (dom cod : peluang.finset.FinObj)
    (hlarge : Std.Usize.max < dom.card.val * cod.card.val) :
    peluang.kernel.Kernel.from_fn inst fnInst dom cod f
      ⦃ r => r = core.result.Result.Err
        (peluang.error.Error.TooLarge dom.card cod.card none) ⦄ :=
  from_fn_too_large_spec inst fnInst f dom cod hlarge

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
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
      ⦃ r => r = core.result.Result.Err (peluang.error.Error.NotAFunction x (g x)) ⦄ :=
  from_fn_loop_not_a_function_spec inst toQ hone fnInst f dom cod g hf x hx hbad hmin hfits
    iter data hend hstart hlen

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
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
      ⦃ r => r = core.result.Result.Err (peluang.error.Error.NotAFunction x (g x)) ⦄ :=
  from_fn_not_a_function_spec inst toQ hzero hone hclone fnInst f dom cod g hf x hx hbad hmin
    hfits hreserve

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (h : ReadsAdd inst toQ) (terms : Slice P) :
    peluang.prob.sum inst terms ⦃ r => toQ r = (terms.val.map toQ).sum ⦄ :=
  sum_spec inst toQ h terms

end PeluangModel
