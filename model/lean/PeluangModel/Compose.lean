/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import PeluangModel.Spec

/-!
# The model of `compose` holds the composite of `FinStoch`

## Main definitions

* `PeluangModel.ReadsMul` - a map to `ℚ≥0` reads `mul` as `*`.

## Main results

* `PeluangModel.compose_spec` - `compose` returns a kernel that holds `f ≫ g`.
* `PeluangModel.compose_not_composable_spec` - `compose` returns `NotComposable` when
  `k1.cod ≠ k2.dom`.
* `PeluangModel.compose_too_large_spec` - `compose` returns `TooLarge` with no source when
  `k1.cod = k2.dom` and `k1.dom.card * k2.cod.card` is above `Usize.max`.
-/

open Aeneas Aeneas.Std Result
open CategoryTheory
open scoped NNRat

namespace PeluangModel

variable {P : Type}

@[expose] public section

/-- `toQ` reads `inst.mul` as `*`. -/
structure ReadsMul (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0) : Prop where
  mul : ∀ a b, inst.mul a b ⦃ c => toQ c = toQ a * toQ b ⦄

end

public section

-- MODEL_MAP: none (step of vec_eq_spec)
/-- `List.allM` of a test `p` over `List.zip l1 l2` returns `true` exactly when `l1 = l2`, for
lists of equal length and a `p` that returns `true` exactly on equal arguments. -/
theorem allM_zip_spec {α : Type} (p : α → α → Result Bool)
    (hp : ∀ x y, p x y ⦃ b => b = true ↔ x = y ⦄) (l1 l2 : List α)
    (hlen : l1.length = l2.length) :
    List.allM (fun xy : α × α => p xy.1 xy.2) (List.zip l1 l2) ⦃ b => b = true ↔ l1 = l2 ⦄ := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp [pure]
    | cons y ys => simp at hlen
  | cons x xs ih =>
    cases l2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.allM_cons]
      apply WP.spec_bind (hp x y)
      intro r hr
      cases r with
      | true =>
        have hxy : x = y := hr.mp rfl
        subst hxy
        apply WP.spec_mono (ih ys hlen)
        intro b hb
        simpa using hb
      | false =>
        have hne : x ≠ y := fun h => by simpa using hr.mpr h
        simp [hne, pure]

-- MODEL_MAP: none (step of factor_eq_spec and finObj_eq_spec)
/-- The `eq` of two vectors returns `true` exactly when they are equal, for an `eq` of the
elements that returns `true` exactly on equal arguments. -/
theorem vec_eq_spec {T : Type} (eqInst : core.cmp.PartialEq T T)
    (hp : ∀ x y, eqInst.eq x y ⦃ b => b = true ↔ x = y ⦄) (v0 v1 : alloc.vec.Vec T) :
    alloc.vec.partial_eq.PartialEqVec.eq eqInst v0 v1 ⦃ b => b = true ↔ v0 = v1 ⦄ := by
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hlen : v0.length = v1.length
  · simp only [hlen, ↓reduceIte]
    apply WP.spec_mono (allM_zip_spec eqInst.eq hp v0.val v1.val hlen)
    intro b hb
    rw [alloc.vec.Vec.eq_iff]
    exact hb
  · simp only [hlen, ↓reduceIte, WP.spec_ok]
    have hne : v0 ≠ v1 := fun h => hlen (by rw [h])
    simp [hne]

-- MODEL_MAP: none (step of factor_eq_spec)
/-- The `eq` of two options returns `true` exactly when they are equal, for an `eq` of the
elements that returns `true` exactly on equal arguments. -/
theorem option_eq_spec {T : Type} (eqInst : core.cmp.PartialEq T T)
    (hp : ∀ x y, eqInst.eq x y ⦃ b => b = true ↔ x = y ⦄) (a b : Option T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq eqInst a b
      ⦃ r => r = true ↔ a = b ⦄ := by
  cases a with
  | none => cases b <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  | some x =>
    cases b with
    | none => simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
    | some y =>
      simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, Option.some.injEq]
      exact hp x y

-- MODEL_MAP: none (step of finObj_eq_spec)
/-- The `eq` of two `Factor`s returns `true` exactly when they are equal. -/
theorem factor_eq_spec (a b : peluang.finset.Factor) :
    peluang.finset.Factor.Insts.CoreCmpPartialEqFactor.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  obtain ⟨c1, l1⟩ := a
  obtain ⟨c2, l2⟩ := b
  unfold peluang.finset.Factor.Insts.CoreCmpPartialEqFactor.eq
  by_cases hc : c1 = c2
  · subst hc
    simp only [↓reduceIte]
    apply WP.spec_mono (option_eq_spec _ (fun v0 v1 => vec_eq_spec _ (fun x y => by
      simp [alloc.string.String.Insts.CoreCmpPartialEqString.eq]) v0 v1) l1 l2)
    intro r hr
    simpa using hr
  · simp [hc]

-- MODEL_MAP: none (step of composable_spec and composable_not_composable_spec)
/-- The `eq` of two `FinObj`s returns `true` exactly when they are equal. -/
theorem finObj_eq_spec (x y : peluang.finset.FinObj) :
    peluang.finset.FinObj.Insts.CoreCmpPartialEqFinObj.eq x y ⦃ r => r = true ↔ x = y ⦄ := by
  obtain ⟨f1, c1⟩ := x
  obtain ⟨f2, c2⟩ := y
  unfold peluang.finset.FinObj.Insts.CoreCmpPartialEqFinObj.eq
  apply WP.spec_bind (vec_eq_spec _ factor_eq_spec f1 f2)
  intro b hb
  cases b with
  | true =>
    have hf : f1 = f2 := hb.mp rfl
    subst hf
    simp
  | false =>
    have hne : f1 ≠ f2 := fun h => by simpa using hb.mpr h
    simp [hne]

-- MODEL_MAP: none (step of compose_spec and compose_too_large_spec)
/-- `composable k1 k2` returns `Ok ()` when `k1.cod = k2.dom`. -/
theorem composable_spec (inst : peluang.prob.Prob P) (k1 k2 : peluang.kernel.Kernel P)
    (hcomp : k1.cod = k2.dom) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.composable inst k1 k2
      ⦃ r => r = core.result.Result.Ok () ⦄ := by
  unfold peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.composable
  simp only [peluang.kernel.Kernel.impl.cod, peluang.kernel.Kernel.impl.dom, bind_ok]
  apply WP.spec_bind (finObj_eq_spec k1.cod k2.dom)
  intro b hb
  have hbt : b = true := hb.mpr hcomp
  subst hbt
  simp

-- MODEL_MAP: none (step of compose_not_composable_spec)
/-- `composable k1 k2` returns `Err (NotComposable k1.cod k2.dom)` when `k1.cod ≠ k2.dom`. -/
theorem composable_not_composable_spec (inst : peluang.prob.Prob P)
    (k1 k2 : peluang.kernel.Kernel P) (hne : k1.cod ≠ k2.dom) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.composable inst k1 k2
      ⦃ r => r = core.result.Result.Err
        (peluang.error.Error.NotComposable k1.cod k2.dom) ⦄ := by
  unfold peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.composable
  simp only [peluang.kernel.Kernel.impl.cod, peluang.kernel.Kernel.impl.dom, bind_ok]
  apply WP.spec_bind (finObj_eq_spec k1.cod k2.dom)
  intro b hb
  have hbf : b = false := by
    cases b with
    | false => rfl
    | true => exact absurd (hb.mp rfl) hne
  subst hbf
  simp [finObj_clone]

-- MODEL_MAP: none (step of compose_loop0_loop0_loop0_spec)
/-- `weight k x y` returns a value that `toQ` reads as the entry of `h` at `x` and `y`, for a
kernel `k` that holds `h`, `x < n` and `y < m`. -/
theorem weight_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0) {n m : ℕ}
    (k : peluang.kernel.Kernel P) (h : FinStoch.Hom ⟨Fin n⟩ ⟨Fin m⟩) (hk : Rel toQ k h)
    (x y : Std.Usize) (hx : x.val < n) (hy : y.val < m) :
    peluang.kernel.Kernel.weight inst k x y
      ⦃ t => toQ t = h.mass ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⦄ := by
  obtain ⟨hn, hm, hlen, hdata⟩ := hk
  unfold peluang.kernel.Kernel.weight
  simp only [peluang.finset.FinObj.impl.card, bind_ok]
  have hi := index_lt hx hy
  have hb : x.val * k.cod.card.val + y.val < k.data.val.length := by agrind
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨t, ht⟩
  have hi2' : i2.val = x.val * m + y.val := by agrind
  have hlt : x.val * m + y.val < k.data.val.length := by agrind
  have hd := hdata ⟨x.val, hx⟩ ⟨y.val, hy⟩
  simp only [List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hd
  subst ht
  simp only [hi2']
  exact hd

-- MODEL_MAP: none (step of compose_spec)
/-- `from_parts dom cod data` returns the kernel of its three arguments when `data` has length
`dom.card * cod.card`. -/
theorem from_parts_spec (inst : peluang.prob.Prob P) (dom cod : peluang.finset.FinObj)
    (data : alloc.vec.Vec P) (hlen : data.val.length = dom.card.val * cod.card.val) :
    peluang.kernel.Kernel.from_parts inst dom cod data ⦃ k => k = { dom, cod, data } ⦄ := by
  unfold peluang.kernel.Kernel.from_parts
  simp only [peluang.finset.FinObj.impl.card, bind_ok]
  step as ⟨o, ho⟩
  cases o with
  | none =>
    exfalso
    have hle := data.property
    agrind
  | some v =>
    have hv : alloc.vec.Vec.len data = v := by agrind
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, hv]

-- MODEL_MAP: none (step of compose_spec)
/-- Under `HReserve`, `terms_buffer T inputs terms` returns `Ok` of the empty vector. -/
theorem terms_buffer_spec (T : Type) (inputs terms : Std.Usize)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.markov.terms_buffer T inputs terms
      ⦃ r => r = core.result.Result.Ok (alloc.vec.Vec.new T) ⦄ := by
  unfold peluang.markov.terms_buffer
  split
  · simp
  · exact reserve_spec T terms 1#usize (by agrind) hreserve

-- MODEL_MAP: none (step of compose_too_large_spec)
/-- `reserve T rows cols` returns `Err (TooLarge rows cols none)` when
`Usize.max < rows * cols`. -/
theorem reserve_too_large_spec (T : Type) (rows cols : Std.Usize)
    (h : Std.Usize.max < rows.val * cols.val) :
    peluang.finset.reserve T rows cols
      ⦃ r => r = core.result.Result.Err (peluang.error.Error.TooLarge rows cols none) ⦄ := by
  unfold peluang.finset.reserve
  step with product_too_large_spec as ⟨r, hr⟩
  subst hr
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

-- MODEL_MAP: none (step of compose_loop0_loop0_spec)
/-- The inner loop of `compose`, from the start of the range to `middle` and on the empty
vector, returns the vector that `toQ` reads as the terms `f.mass x y * g.mass y z` over
`y : Fin m`, for kernels `k1` and `k2` that hold `f` and `g`, `x < n`, `z < l` and
`middle = m`. -/
theorem compose_loop0_loop0_loop0_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hmul : ReadsMul inst toQ) {n m l : ℕ} (k1 k2 : peluang.kernel.Kernel P)
    (f : (⟨Fin n⟩ : FinStoch) ⟶ ⟨Fin m⟩) (g : (⟨Fin m⟩ : FinStoch) ⟶ ⟨Fin l⟩)
    (hk1 : Rel toQ k1 f) (hk2 : Rel toQ k2 g)
    (middle x z : Std.Usize) (hmid : middle.val = m) (hx : x.val < n) (hz : z.val < l)
    (terms : alloc.vec.Vec P) (hterms : terms.val = []) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose_loop0_loop0_loop0 inst
        { start := 0#usize, «end» := middle } k1 k2 terms x z
      ⦃ r => r.val.map toQ =
        List.ofFn fun y : Fin m => f.mass ⟨x.val, hx⟩ y * g.mass y ⟨z.val, hz⟩ ⦄ := by
  unfold peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose_loop0_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × alloc.vec.Vec P) =>
      m - p.1.start.val)
    (inv := fun p => p.1.end = middle ∧ p.1.start.val ≤ m ∧
      p.2.val.length = p.1.start.val ∧
      ∀ y : Fin m, y.val < p.1.start.val →
        (p.2.val[y.val]?).map toQ = some (f.mass ⟨x.val, hx⟩ y * g.mass y ⟨z.val, hz⟩))
  · rintro ⟨iter1, terms1⟩ ⟨hend1, hstart1, hlen1, hterms1⟩
    simp only at hend1 hstart1 hlen1 hterms1
    unfold
      peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose_loop0_loop0_loop0.body
    simp only
    step as ⟨o, iter2, hnext, hend2⟩
    by_cases hlt : iter1.start.val < iter1.end.val
    · simp only [hlt, ↓reduceIte] at hnext
      obtain ⟨rfl, hstart2⟩ := hnext
      simp only
      have hy : iter1.start.val < m := by agrind
      step with weight_spec inst toQ k1 f hk1 x iter1.start hx hy as ⟨t, ht⟩
      step with weight_spec inst toQ k2 g hk2 iter1.start z hy hz as ⟨t1, ht1⟩
      step with hmul.mul t t1 as ⟨t2, ht2⟩
      have hmax : terms1.val.length < Std.Usize.max := by agrind
      step as ⟨terms2, hterms2⟩
      refine ⟨hend2.trans hend1, by agrind, by agrind, fun y hy' => ?_, by agrind⟩
      rw [hterms2]
      by_cases hyl : y.val < iter1.start.val
      · rw [List.getElem?_append_left (by agrind)]
        exact hterms1 y hyl
      · have hye : y.val = iter1.start.val := by agrind
        have hyf : y = ⟨iter1.start.val, hy⟩ := Fin.ext hye
        subst hyf
        simp [← hlen1, ht2, ht, ht1]
    · simp only [hlt, ↓reduceIte] at hnext
      obtain ⟨rfl, hstart2⟩ := hnext
      simp only [WP.spec_ok]
      have hs : iter1.start.val = m := by agrind
      apply List.ext_getElem?
      intro i
      by_cases hi : i < m
      · rw [List.getElem?_map, hterms1 ⟨i, hi⟩ (by agrind)]
        simp [hi]
      · simp [hlen1, hs, hi]
  · exact ⟨rfl, by agrind, by agrind, fun y hy => by agrind⟩

-- MODEL_MAP: none (step of compose_loop0_spec)
/-- The middle loop of `compose`, from the start of the range to `outputs`, returns a vector of
length `(x + 1) * l` that `toQ` reads as the entries of `f ≫ g` in row-major order, for kernels
`k1` and `k2` that hold `f` and `g`, `x < n`, `middle = m`, `outputs = l`,
`n * l ≤ Usize.max` and a vector `data` of length `x * l` that `toQ` reads as the entries of
`f ≫ g`. -/
theorem compose_loop0_loop0_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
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
          (r.1.val[x'.val * l + z.val]?).map toQ = some ((f ≫ g).mass x' z) ⦄ := by
  unfold peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × alloc.vec.Vec P × alloc.vec.Vec P) =>
      l - p.1.start.val)
    (inv := fun p => p.1.end = outputs ∧ p.1.start.val ≤ l ∧
      p.2.1.val.length = x.val * l + p.1.start.val ∧
      ∀ (x' : Fin n) (z : Fin l), x'.val * l + z.val < x.val * l + p.1.start.val →
        (p.2.1.val[x'.val * l + z.val]?).map toQ = some ((f ≫ g).mass x' z))
  · rintro ⟨iter1, data1, terms1⟩ ⟨hend1, hstart1, hlen1, hdata1⟩
    simp only at hend1 hstart1 hlen1 hdata1
    unfold peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose_loop0_loop0.body
    simp only
    step as ⟨o, iter2, hnext, hend2⟩
    by_cases hlt : iter1.start.val < iter1.end.val
    · simp only [hlt, ↓reduceIte] at hnext
      obtain ⟨rfl, hstart2⟩ := hnext
      simp only [alloc.vec.Vec.clear, bind_ok]
      have hz : iter1.start.val < l := by agrind
      step with compose_loop0_loop0_loop0_spec inst toQ hmul k1 k2 f g hk1 hk2 middle x
        iter1.start hmid hx hz (alloc.vec.Vec.new P) (by simp) as ⟨terms2, hterms2⟩
      step with sum_spec inst toQ hadd as ⟨t, ht⟩
      have hi := index_lt hx hz
      have hmax : data1.val.length < Std.Usize.max := by agrind
      step as ⟨data2, hdata2⟩
      refine ⟨hend2.trans hend1, by agrind, by agrind, fun x' z' hlt' => ?_, by agrind⟩
      rw [hdata2]
      by_cases hold : x'.val * l + z'.val < x.val * l + iter1.start.val
      · rw [List.getElem?_append_left (by agrind)]
        exact hdata1 x' z' hold
      · have he : x'.val * l + z'.val = x.val * l + iter1.start.val := by agrind
        obtain ⟨hx', hz'⟩ := index_inj z'.isLt hz he
        have hxe : x' = ⟨x.val, hx⟩ := Fin.ext hx'
        have hze : z' = ⟨iter1.start.val, hz⟩ := Fin.ext hz'
        subst hxe hze
        simp [← hlen1, ht, hterms2, alloc.vec.Vec.deref, List.sum_ofFn]
    · simp only [hlt, ↓reduceIte] at hnext
      obtain ⟨rfl, hstart2⟩ := hnext
      simp only [WP.spec_ok]
      have hs : iter1.start.val = l := by agrind
      exact ⟨by agrind, fun x' z' h => hdata1 x' z' (by agrind)⟩
  · exact ⟨rfl, by agrind, by agrind, fun x' z' h => hdata x' z' (by agrind)⟩

-- MODEL_MAP: none (step of compose_spec)
/-- The outer loop of `compose`, from the start of the range to `inputs` and on the empty
vector, returns a vector of length `n * l` that `toQ` reads as the entries of `f ≫ g` in
row-major order, for kernels `k1` and `k2` that hold `f` and `g`, `inputs = n`, `middle = m`,
`outputs = l` and `n * l ≤ Usize.max`. -/
theorem compose_loop0_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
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
          (r.val[x.val * l + z.val]?).map toQ = some ((f ≫ g).mass x z) ⦄ := by
  unfold peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × alloc.vec.Vec P × alloc.vec.Vec P) =>
      n - p.1.start.val)
    (inv := fun p => p.1.end = inputs ∧ p.1.start.val ≤ n ∧
      p.2.1.val.length = p.1.start.val * l ∧
      ∀ (x' : Fin n) (z : Fin l), x'.val * l + z.val < p.1.start.val * l →
        (p.2.1.val[x'.val * l + z.val]?).map toQ = some ((f ≫ g).mass x' z))
  · rintro ⟨iter1, data1, terms1⟩ ⟨hend1, hstart1, hlen1, hdata1⟩
    simp only at hend1 hstart1 hlen1 hdata1
    unfold peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose_loop0.body
    simp only
    step as ⟨o, iter2, hnext, hend2⟩
    by_cases hlt : iter1.start.val < iter1.end.val
    · simp only [hlt, ↓reduceIte] at hnext
      obtain ⟨rfl, hstart2⟩ := hnext
      simp only
      have hx : iter1.start.val < n := by agrind
      step with compose_loop0_loop0_spec inst toQ hadd hmul k1 k2 f g hk1 hk2 middle outputs
        iter1.start hmid hout hx hfits data1 terms1 hlen1 hdata1 as ⟨data2, terms2, hlen2, hdata2⟩
      exact ⟨hend2.trans hend1, by agrind, by agrind,
        fun x' z' h => hdata2 x' z' (by agrind), by agrind⟩
    · simp only [hlt, ↓reduceIte] at hnext
      obtain ⟨rfl, hstart2⟩ := hnext
      simp only [WP.spec_ok]
      have hs : iter1.start.val = n := by agrind
      refine ⟨by agrind, fun x' z' => hdata1 x' z' ?_⟩
      rw [hs]
      exact index_lt x'.isLt z'.isLt
  · exact ⟨rfl, by agrind, by agrind, fun x' z' h => by agrind⟩

/-- `compose k1 k2` returns a kernel on `k1.dom` and `k2.cod` that holds `f ≫ g`, for kernels
`k1` and `k2` that hold `f` and `g` with `k1.cod = k2.dom` and `n * l ≤ Usize.max`, under
`HReserve`, `ReadsAdd` and `ReadsMul`. -/
theorem compose_spec (inst : peluang.prob.Prob P) (toQ : P → ℚ≥0)
    (hadd : ReadsAdd inst toQ) (hmul : ReadsMul inst toQ)
    {n m l : ℕ} (k1 k2 : peluang.kernel.Kernel P)
    (f : (⟨Fin n⟩ : FinStoch) ⟶ ⟨Fin m⟩) (g : (⟨Fin m⟩ : FinStoch) ⟶ ⟨Fin l⟩)
    (hk1 : Rel toQ k1 f) (hk2 : Rel toQ k2 g)
    (hcomp : k1.cod = k2.dom)
    (hfits : n * l ≤ Std.Usize.max)
    (hreserve : HReserve @alloc.vec.Vec.try_reserve_exact) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose inst k1 k2
      ⦃ r => ∃ k, r = core.result.Result.Ok k ∧ k.dom = k1.dom ∧ k.cod = k2.cod ∧
        Rel toQ k (f ≫ g) ⦄ := by
  have hn1 := hk1.1
  have hm1 := hk1.2.1
  have hl2 := hk2.2.1
  unfold peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose
  step with composable_spec inst k1 k2 hcomp as ⟨r, hr⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    peluang.kernel.Kernel.impl.dom, peluang.kernel.Kernel.impl.cod,
    peluang.finset.FinObj.impl.card]
  step with reserve_spec P k1.dom.card k2.cod.card (by agrind) hreserve as ⟨r1, hr1⟩
  subst hr1
  simp only [bind_ok]
  step with terms_buffer_spec P k1.dom.card k1.cod.card hreserve as ⟨r2, hr2⟩
  subst hr2
  simp only [bind_ok]
  step with compose_loop0_spec inst toQ hadd hmul k1 k2 f g hk1 hk2 k1.dom.card k1.cod.card
    k2.cod.card hn1 hm1 hl2 hfits (alloc.vec.Vec.new P) (alloc.vec.Vec.new P) (by simp)
    as ⟨data, hlen, hdata⟩
  rw [finObj_clone, finObj_clone]
  simp only [bind_ok]
  step with from_parts_spec inst k1.dom k2.cod data (by agrind) as ⟨k, hk⟩
  subst hk
  exact ⟨_, rfl, rfl, rfl, hn1, hl2, hlen, hdata⟩

/-- `compose k1 k2` returns `Err (NotComposable k1.cod k2.dom)` when `k1.cod ≠ k2.dom`. -/
theorem compose_not_composable_spec (inst : peluang.prob.Prob P)
    (k1 k2 : peluang.kernel.Kernel P) (hne : k1.cod ≠ k2.dom) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose inst k1 k2
      ⦃ r => r = core.result.Result.Err
        (peluang.error.Error.NotComposable k1.cod k2.dom) ⦄ := by
  unfold peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose
  step with composable_not_composable_spec inst k1 k2 hne as ⟨r, hr⟩
  subst hr
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `compose k1 k2` returns `Err (TooLarge k1.dom.card k2.cod.card none)` when
`k1.cod = k2.dom` and `Usize.max < k1.dom.card * k2.cod.card`. -/
theorem compose_too_large_spec (inst : peluang.prob.Prob P)
    (k1 k2 : peluang.kernel.Kernel P) (hcomp : k1.cod = k2.dom)
    (hlarge : Std.Usize.max < k1.dom.card.val * k2.cod.card.val) :
    peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose inst k1 k2
      ⦃ r => r = core.result.Result.Err
        (peluang.error.Error.TooLarge k1.dom.card k2.cod.card none) ⦄ := by
  unfold peluang.kernel.Kernel.Insts.PeluangMarkovComposeFinObj.compose
  step with composable_spec inst k1 k2 hcomp as ⟨r, hr⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    peluang.kernel.Kernel.impl.dom, peluang.kernel.Kernel.impl.cod,
    peluang.finset.FinObj.impl.card]
  step with reserve_too_large_spec P k1.dom.card k2.cod.card hlarge as ⟨r1, hr1⟩
  subst hr1
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end

end PeluangModel
