/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Peluang.Conditional
public import Peluang.Instances.FinStoch.Deterministic
public import Peluang.Instances.FinStoch.Markov

/-!
# Conditionals in `FinStoch`

## Main definitions

* `FinStoch.cond` - the conditional of `f : A ⟶ X ⊗ Y` on `X`, with the uniform distribution
  on the rows `(x, a)` where `f` gives `x` mass zero.

## Main results

* `FinStoch.marginalFst_mass` - the entries of the first marginal of `f : A ⟶ X ⊗ Y`.
* `FinStoch.cond_mass_of_sum_ne_zero` - the entries of `cond f` at a row `(x, a)` with
  `∑ y', f.mass a (x, y') ≠ 0`.
* `FinStoch.cond_mass_of_sum_eq_zero` - the entries of `cond f` at a row `(x, a)` with
  `∑ y', f.mass a (x, y') = 0`.
* `FinStoch.isConditional_cond` - `cond f` is a conditional of `f` on `X`.
* `FinStoch.instHasConditionals` - `FinStoch` has conditionals.
* `FinStoch.isConditional_not_unique` - conditionals in `FinStoch` are not unique: some
  `f : 𝟙_ FinStoch ⟶ boolObj ⊗ boolObj` has two distinct conditionals.
* `FinStoch.not_isConditional_comp_of_coin` - for some state `g : 𝟙_ FinStoch ⟶ boolObj`, some
  `f : boolObj ⟶ boolObj ⊗ boolObj` and a conditional `k` of `f` on `boolObj`,
  `(boolObj ◁ g) ≫ k` is not a conditional of `g ≫ f`.

## References

* [Fritz, *A synthetic approach to Markov kernels, conditional independence
  and theorems on sufficient statistics*][fritz2020], Notation 2.8, Def. 10.1, Def. 11.5,
  Example 11.6, Prop. 11.15.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ComonObj CopyDiscardCategory
open scoped NNRat

namespace FinStoch

variable {A X Y : FinStoch}

/-- For `f : A ⟶ X ⊗ Y`, the entry of the first marginal of `f` at input `a` and output `x` is
`∑ y, f.mass a (x, y)` (Fritz 2020, Notation 2.8). -/
theorem marginalFst_mass (f : A ⟶ X ⊗ Y) (a x) :
    (marginalFst f).mass a x = ∑ y, f.mass a (x, y) := by
  simp only [marginalFst, discard_eq_ofFun, whiskerLeft_ofFun, rightUnitor_hom_eq_ofFun,
    ofFun_comp, comp_mass, ofFun_mass, Function.comp_apply, Prod.map_fst, id_eq, mul_ite, mul_one,
    mul_zero, sum_tensor]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- For `f : A ⟶ X ⊗ Y`, the conditional of `f` on `X`, with inputs ordered `X ⊗ A`: the entry
at input `(x, a)` and output `y` is `f.mass a (x, y) / ∑ y', f.mass a (x, y')` when
`∑ y', f.mass a (x, y') ≠ 0`, and `1 / |Y|` otherwise (Fritz 2020, Example 11.6). -/
def cond (f : A ⟶ X ⊗ Y) : X ⊗ A ⟶ Y where
  mass p y :=
    if ∑ y', f.mass p.2 (p.1, y') = 0 then (Fintype.card Y.carrier : ℚ≥0)⁻¹
    else f.mass p.2 (p.1, y) / ∑ y', f.mass p.2 (p.1, y')
  sum_one p := by
    split_ifs with h
    · have hY : Fintype.card Y.carrier ≠ 0 := by
        intro h0
        have hE : IsEmpty Y.carrier := Fintype.card_eq_zero_iff.mp h0
        have := f.sum_one p.2
        rw [sum_tensor] at this
        simp at this
      have hY' : (Fintype.card Y.carrier : ℚ≥0) ≠ 0 := by exact_mod_cast hY
      simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hY']
    · rw [← Finset.sum_div, div_self h]

/-- For `f : A ⟶ X ⊗ Y` with `∑ y', f.mass a (x, y') ≠ 0`, the entry of `cond f` at input
`(x, a)` and output `y` is `f.mass a (x, y) / ∑ y', f.mass a (x, y')` (Fritz 2020,
Example 11.6). -/
theorem cond_mass_of_sum_ne_zero (f : A ⟶ X ⊗ Y) (x a y)
    (h : ∑ y', f.mass a (x, y') ≠ 0) :
    (cond f).mass (x, a) y = f.mass a (x, y) / ∑ y', f.mass a (x, y') := by
  unfold cond
  exact ite_eq_right h

/-- For `f : A ⟶ X ⊗ Y` with `∑ y', f.mass a (x, y') = 0`, the entry of `cond f` at input
`(x, a)` and output `y` is `1 / |Y|` (Fritz 2020, Example 11.6). -/
theorem cond_mass_of_sum_eq_zero (f : A ⟶ X ⊗ Y) (x a y)
    (h : ∑ y', f.mass a (x, y') = 0) :
    (cond f).mass (x, a) y = (Fintype.card Y.carrier : ℚ≥0)⁻¹ := by
  unfold cond
  exact ite_eq_left h

-- WITNESS: none (entry step; witnessed through isConditional_cond)
/-- For `m : A ⟶ X` and `g : X ⊗ A ⟶ Y`, the entry of
`Δ[A] ≫ (m ▷ A) ≫ (Δ[X] ▷ A) ≫ (α_ X X A).hom ≫ (X ◁ g)` at input `a` and output `(x, y)` is
`m.mass a x * g.mass (x, a) y` (Fritz 2020, Def. 11.5). -/
theorem conditional_form_mass (m : A ⟶ X) (g : X ⊗ A ⟶ Y) (a x y) :
    (Δ[A] ≫ (m ▷ A) ≫ (Δ[X] ▷ A) ≫ (α_ X X A).hom ≫ (X ◁ g)).mass a (x, y) =
      m.mass a x * g.mass (x, a) y := by
  have h1 : (Δ[X] ▷ A) ≫ (α_ X X A).hom =
      Hom.ofFun (fun p : X.carrier × A.carrier => (p.1, p.1, p.2)) := by
    rw [copy_eq_ofFun, whiskerRight_ofFun, associator_hom_eq_ofFun, ofFun_comp]
    rfl
  rw [reassoc_of% h1, copy_eq_ofFun, ofFun_comp_mass, comp_mass]
  simp only [ofFun_comp_mass, sum_tensor]
  change ∑ x₁, ∑ a₁, (m.mass a x₁ * (if a = a₁ then 1 else 0)) *
      ((if x₁ = x then 1 else 0) * g.mass (x₁, a₁) y) = _
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul]
  rw [Fintype.sum_eq_single x (fun b hb => by simp [hb])]
  simp

/-- For `f : A ⟶ X ⊗ Y`, `cond f` is a conditional of `f` on `X` (Fritz 2020, Def. 11.5,
Example 11.6). -/
theorem isConditional_cond (f : A ⟶ X ⊗ Y) : IsConditional f (cond f) := by
  unfold IsConditional
  ext a ⟨x, y⟩ : 1
  rw [conditional_form_mass, marginalFst_mass]
  simp only [cond]
  split_ifs with h
  · have := (Finset.sum_eq_zero_iff.mp h) y (Finset.mem_univ _)
    rw [h, zero_mul]
    exact this
  · exact (mul_div_cancel₀ _ h).symm

/-- `FinStoch` has conditionals, given by `cond` (Fritz 2020, Example 11.6). -/
instance : HasConditionals FinStoch := ⟨fun f => ⟨cond f, isConditional_cond f⟩⟩

-- WITNESS: none (step of isConditional_not_unique; witnessed through it)
/-- For `x₀ : X.carrier` and `y₀ : Y.carrier`, the deterministic map `Hom.ofFun fun _ => y₀` is a
conditional on `X` of the constant `Hom.ofFun fun _ => (x₀, y₀) : A ⟶ X ⊗ Y`
(Fritz 2020, Def. 11.5). -/
theorem isConditional_ofFun_const (x₀ : X.carrier) (y₀ : Y.carrier) :
    IsConditional (C := FinStoch) (A := A) (Hom.ofFun fun _ => (x₀, y₀))
      (Hom.ofFun fun _ => y₀) := by
  have hpair (a c : X.carrier) (b d : Y.carrier) :
      @Eq (X ⊗ Y).carrier (a, b) (c, d) ↔ a = c ∧ b = d := Prod.mk_inj
  unfold IsConditional
  ext a ⟨x, y⟩ : 1
  rw [conditional_form_mass, marginalFst_mass]
  simp only [ofFun_mass, hpair, ite_and]
  split_ifs <;> simp

-- WITNESS: none (step of isConditional_not_unique; witnessed through it)
/-- For `x₀ ≠ x` in `X.carrier`, `y₀ y : Y.carrier` and `a : A.carrier`, the entry of
`cond (Hom.ofFun fun _ => (x₀, y₀) : A ⟶ X ⊗ Y)` at input `(x, a)` and output `y` is
`1 / |Y|` (Fritz 2020, Example 11.6). -/
theorem cond_ofFun_const_mass_of_ne {x₀ x : X.carrier} (y₀ : Y.carrier) (a : A.carrier)
    (y : Y.carrier) (h : x₀ ≠ x) :
    (cond (A := A) (X := X) (Y := Y) (Hom.ofFun fun _ => (x₀, y₀))).mass (x, a) y =
      (Fintype.card Y.carrier : ℚ≥0)⁻¹ := by
  have hpair (a c : X.carrier) (b d : Y.carrier) :
      @Eq (X ⊗ Y).carrier (a, b) (c, d) ↔ a = c ∧ b = d := Prod.mk_inj
  simp [cond, ofFun_mass, hpair, h]

/-- In `FinStoch`, conditionals are not unique: some `f : 𝟙_ FinStoch ⟶ boolObj ⊗ boolObj` has two
distinct conditionals on `boolObj` (Fritz 2020, Prop. 11.15). -/
theorem isConditional_not_unique :
    ∃ (f : 𝟙_ FinStoch ⟶ boolObj ⊗ boolObj) (g₁ g₂ : boolObj ⊗ 𝟙_ FinStoch ⟶ boolObj),
      IsConditional f g₁ ∧ IsConditional f g₂ ∧ g₁ ≠ g₂ := by
  refine ⟨Hom.ofFun fun _ => (true, true), cond _, Hom.ofFun fun _ => true,
    isConditional_cond _, isConditional_ofFun_const _ _, fun h => ?_⟩
  have hc := cond_ofFun_const_mass_of_ne (A := 𝟙_ FinStoch) (X := boolObj) (Y := boolObj)
    (x₀ := true) (x := false) true PUnit.unit true nofun
  have hg : (Hom.ofFun fun _ => true : boolObj ⊗ 𝟙_ FinStoch ⟶ boolObj).mass (false, PUnit.unit)
      true = 1 :=
    (ofFun_mass _ _ _).trans (ite_eq_left rfl)
  have hcard : Fintype.card boolObj.carrier = 2 := Fintype.card_bool
  have e : (Fintype.card boolObj.carrier : ℚ≥0)⁻¹ = 1 :=
    hc.symm.trans ((congrArg (fun g => g.mass (false, PUnit.unit) true) h).trans hg)
  rw [hcard] at e
  norm_num at e

/-- In `FinStoch`, for some state `g : 𝟙_ FinStoch ⟶ boolObj`, some
`f : boolObj ⟶ boolObj ⊗ boolObj` and a conditional `k` of `f` on `boolObj`,
`(boolObj ◁ g) ≫ k` is not a conditional of `g ≫ f` (the n-Category Café post
"Introduction to Categorical Probability", T16; Fritz 2020, Def. 10.1, Def. 11.5). -/
theorem not_isConditional_comp_of_coin :
    ∃ (g : 𝟙_ FinStoch ⟶ boolObj) (f : boolObj ⟶ boolObj ⊗ boolObj)
      (k : boolObj ⊗ boolObj ⟶ boolObj),
      IsConditional f k ∧ ¬ IsConditional (g ≫ f) ((boolObj ◁ g) ≫ k) := by
  have hpair (a c b d : boolObj.carrier) :
      @Eq (boolObj ⊗ boolObj).carrier (a, b) (c, d) ↔ a = c ∧ b = d := Prod.mk_inj
  refine ⟨bernoulli, Δ[boolObj], Hom.ofFun Prod.snd, ?_, fun hc => ?_⟩
  · unfold IsConditional
    rw [marginalFst_copy]
    ext a ⟨x, y⟩ : 1
    rw [conditional_form_mass]
    simp only [copy_eq_ofFun, ofFun_mass, id_mass, hpair, ite_and]
    split_ifs <;> simp_all
  · have key (x y : boolObj.carrier) := (congrArg (fun k => k.mass PUnit.unit (x, y)) hc).trans
      (conditional_form_mass _ _ _ _ _)
    have e := key true false
    simp only [marginalFst_comp, marginalFst_copy, Category.comp_id] at e
    simp only [comp_mass, copy_eq_ofFun, ofFun_mass] at e
    change (∑ b : Bool, (1 / 2 : ℚ≥0) * if ((b, b) : Bool × Bool) = (true, false) then 1 else 0) =
      (1 / 2) * ∑ p : Bool × Bool,
        ((if id true = p.1 then 1 else 0) * (1 / 2)) * (if p.2 = false then 1 else 0) at e
    simp [Fintype.sum_prod_type] at e

end FinStoch
