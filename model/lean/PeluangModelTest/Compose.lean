/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import PeluangModel.Compose
import PeluangModelLint

/-!
# Tests for `PeluangModel.Compose`

Each theorem of `PeluangModel.Compose`, applied at variables.
-/

public section

open Aeneas Aeneas.Std Result
open CategoryTheory
open scoped NNRat

namespace PeluangModel

variable {P : Type}

example {α : Type} (p : α → α → Result Bool)
    (hp : ∀ x y, p x y ⦃ b => b = true ↔ x = y ⦄) (l1 l2 : List α)
    (hlen : l1.length = l2.length) :
    List.allM (fun xy : α × α => p xy.1 xy.2) (List.zip l1 l2) ⦃ b => b = true ↔ l1 = l2 ⦄ :=
  allM_zip_spec p hp l1 l2 hlen

example {T : Type} (eqInst : core.cmp.PartialEq T T)
    (hp : ∀ x y, eqInst.eq x y ⦃ b => b = true ↔ x = y ⦄) (v0 v1 : alloc.vec.Vec T) :
    alloc.vec.partial_eq.PartialEqVec.eq eqInst v0 v1 ⦃ b => b = true ↔ v0 = v1 ⦄ :=
  vec_eq_spec eqInst hp v0 v1

example {T : Type} (eqInst : core.cmp.PartialEq T T)
    (hp : ∀ x y, eqInst.eq x y ⦃ b => b = true ↔ x = y ⦄) (a b : Option T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq eqInst a b
      ⦃ r => r = true ↔ a = b ⦄ :=
  option_eq_spec eqInst hp a b

example (a b : peluang.finset.Factor) :
    peluang.finset.Factor.Insts.CoreCmpPartialEqFactor.eq a b ⦃ r => r = true ↔ a = b ⦄ :=
  factor_eq_spec a b

example (x y : peluang.finset.FinObj) :
    peluang.finset.FinObj.Insts.CoreCmpPartialEqFinObj.eq x y ⦃ r => r = true ↔ x = y ⦄ :=
  finObj_eq_spec x y

example (inst : peluang.prob.Prob P) (k1 k2 : peluang.kernel.Kernel P)
    (hcomp : k1.cod = k2.dom) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.composable inst k1 k2
      ⦃ r => r = core.result.Result.Ok () ⦄ :=
  composable_spec inst k1 k2 hcomp

example (inst : peluang.prob.Prob P)
    (k1 k2 : peluang.kernel.Kernel P) (hne : k1.cod ≠ k2.dom) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.composable inst k1 k2
      ⦃ r => r = core.result.Result.Err
        (peluang.error.Error.NotComposable k1.cod k2.dom) ⦄ :=
  composable_not_composable_spec inst k1 k2 hne

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0) {n m : ℕ}
    (k : peluang.kernel.Kernel P) (h : FinStoch.Hom ⟨Fin n⟩ ⟨Fin m⟩) (hk : Rel toQ k h)
    (x y : Std.Usize) (hx : x.val < n) (hy : y.val < m) :
    peluang.kernel.Kernel.weight inst k x y
      ⦃ t => toQ t = h.mass ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⦄ :=
  weight_spec inst toQ k h hk x y hx hy

example (inst : peluang.prob.Prob P) (dom cod : peluang.finset.FinObj)
    (data : alloc.vec.Vec P) (hlen : data.val.length = dom.card.val * cod.card.val) :
    peluang.kernel.Kernel.from_parts inst dom cod data ⦃ k => k = { dom, cod, data } ⦄ :=
  from_parts_spec inst dom cod data hlen

example (T : Type) (inputs terms : Std.Usize)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.markov.terms_buffer T inputs terms
      ⦃ r => r = core.result.Result.Ok (alloc.vec.Vec.new T) ⦄ :=
  terms_buffer_spec T inputs terms hreserve

example (T : Type) (rows cols : Std.Usize)
    (h : Std.Usize.max < rows.val * cols.val) :
    peluang.finset.reserve T rows cols
      ⦃ r => r = core.result.Result.Err (peluang.error.Error.TooLarge rows cols none) ⦄ :=
  reserve_too_large_spec T rows cols h

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hmul : ReadsMul inst toQ) {n m l : ℕ} (k1 k2 : peluang.kernel.Kernel P)
    (f : (⟨Fin n⟩ : FinStoch) ⟶ ⟨Fin m⟩) (g : (⟨Fin m⟩ : FinStoch) ⟶ ⟨Fin l⟩)
    (hk1 : Rel toQ k1 f) (hk2 : Rel toQ k2 g)
    (middle x z : Std.Usize) (hmid : middle.val = m) (hx : x.val < n) (hz : z.val < l)
    (terms : alloc.vec.Vec P) (hterms : terms.val = []) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose_loop0_loop0_loop0 inst
        { start := 0#usize, «end» := middle } k1 k2 terms x z
      ⦃ r => r.val.map toQ =
        List.ofFn fun y : Fin m => f.mass ⟨x.val, hx⟩ y * g.mass y ⟨z.val, hz⟩ ⦄ :=
  compose_loop0_loop0_loop0_spec inst toQ hmul k1 k2 f g hk1 hk2 middle x z hmid hx hz terms
    hterms

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hadd : ReadsAdd inst toQ) (hmul : ReadsMul inst toQ)
    {n m l : ℕ} (k1 k2 : peluang.kernel.Kernel P)
    (f : (⟨Fin n⟩ : FinStoch) ⟶ ⟨Fin m⟩) (g : (⟨Fin m⟩ : FinStoch) ⟶ ⟨Fin l⟩)
    (hk1 : Rel toQ k1 f) (hk2 : Rel toQ k2 g)
    (middle outputs x : Std.Usize) (hmid : middle.val = m) (hout : outputs.val = l)
    (hx : x.val < n) (hfits : n * l ≤ Std.Usize.max)
    (data terms : alloc.vec.Vec P) (hlen : data.val.length = x.val * l)
    (hdata : ∀ (x' : Fin n) (z : Fin l), x'.val * l + z.val < x.val * l →
      (data.val[x'.val * l + z.val]?).map toQ = some ((f ≫ g).mass x' z)) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose_loop0_loop0 inst
        { start := 0#usize, «end» := outputs } k1 k2 middle data terms x
      ⦃ r => r.1.val.length = (x.val + 1) * l ∧
        ∀ (x' : Fin n) (z : Fin l), x'.val * l + z.val < (x.val + 1) * l →
          (r.1.val[x'.val * l + z.val]?).map toQ = some ((f ≫ g).mass x' z) ⦄ :=
  compose_loop0_loop0_spec inst toQ hadd hmul k1 k2 f g hk1 hk2 middle outputs x hmid hout hx
    hfits data terms hlen hdata

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hadd : ReadsAdd inst toQ) (hmul : ReadsMul inst toQ)
    {n m l : ℕ} (k1 k2 : peluang.kernel.Kernel P)
    (f : (⟨Fin n⟩ : FinStoch) ⟶ ⟨Fin m⟩) (g : (⟨Fin m⟩ : FinStoch) ⟶ ⟨Fin l⟩)
    (hk1 : Rel toQ k1 f) (hk2 : Rel toQ k2 g)
    (inputs middle outputs : Std.Usize) (hin : inputs.val = n) (hmid : middle.val = m)
    (hout : outputs.val = l) (hfits : n * l ≤ Std.Usize.max)
    (data terms : alloc.vec.Vec P) (hdata : data.val = []) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose_loop0 inst
        { start := 0#usize, «end» := inputs } k1 k2 middle outputs data terms
      ⦃ r => r.val.length = n * l ∧
        ∀ (x : Fin n) (z : Fin l),
          (r.val[x.val * l + z.val]?).map toQ = some ((f ≫ g).mass x z) ⦄ :=
  compose_loop0_spec inst toQ hadd hmul k1 k2 f g hk1 hk2 inputs middle outputs hin hmid hout
    hfits data terms hdata

example (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hadd : ReadsAdd inst toQ) (hmul : ReadsMul inst toQ)
    {n m l : ℕ} (k1 k2 : peluang.kernel.Kernel P)
    (f : (⟨Fin n⟩ : FinStoch) ⟶ ⟨Fin m⟩) (g : (⟨Fin m⟩ : FinStoch) ⟶ ⟨Fin l⟩)
    (hk1 : Rel toQ k1 f) (hk2 : Rel toQ k2 g)
    (hcomp : k1.cod = k2.dom)
    (hfits : n * l ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose inst k1 k2
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧ k.dom = k1.dom ∧ k.cod = k2.cod ∧
        Rel toQ k (f ≫ g) ⦄ :=
  compose_spec inst toQ hadd hmul k1 k2 f g hk1 hk2 hcomp hfits hreserve

example (inst : peluang.prob.Prob P)
    (k1 k2 : peluang.kernel.Kernel P) (hne : k1.cod ≠ k2.dom) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose inst k1 k2
      ⦃ r => r = core.result.Result.Err
        (peluang.error.Error.NotComposable k1.cod k2.dom) ⦄ :=
  compose_not_composable_spec inst k1 k2 hne

example (inst : peluang.prob.Prob P)
    (k1 k2 : peluang.kernel.Kernel P) (hcomp : k1.cod = k2.dom)
    (hlarge : Std.Usize.max < k1.dom.card.val * k2.cod.card.val) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose inst k1 k2
      ⦃ r => r = core.result.Result.Err
        (peluang.error.Error.TooLarge k1.dom.card k2.cod.card none) ⦄ :=
  compose_too_large_spec inst k1 k2 hcomp hlarge

end PeluangModel
