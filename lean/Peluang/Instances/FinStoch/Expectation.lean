/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.NNRat.BigOperators
public import Peluang.Instances.FinStoch.Table

/-!
# The expectation of a function with values in `ℚ` in `FinStoch`

## Main definitions

* `FinStoch.expectAt` - the expectation of `c : Y.carrier → ℚ` under the column of `f : X ⟶ Y`
  at `x`.
* `FinStoch.expect` - the expectation of `c : X.carrier → ℚ` under a state of `X`.

## Main results

* `FinStoch.expectAt_comp` - the expectation under a composite.
* `FinStoch.expectAt_ofFun` - the expectation under `Hom.ofFun f`.
* `FinStoch.expectAt_id`, `FinStoch.expectAt_mono`, `FinStoch.expectAt_const`,
  `FinStoch.expectAt_add`, `FinStoch.expectAt_smul`, `FinStoch.expectAt_neg` - the expectation
  under a column of `𝟙 X` is the value of the function, and the expectation under a column of
  `f : X ⟶ Y` is monotone in the function, preserves constants, and commutes with the sum, with
  the multiplication by `t : ℚ` and with the negation.
* `FinStoch.expect_point_comp_table` - the expectation under a column of `table`.
* `FinStoch.expect_comp` - the expectation under `w ≫ T`, for a state `w`, is the sum of the
  expectations under the columns of `T` with the weights of `w`.
* `FinStoch.expect_tensor_point_comp` - the same for the state
  `(λ_ (𝟙_ FinStoch)).inv ≫ (w ⊗ₘ point π)` of `M ⊗ P`.
* `FinStoch.isLeast_expect_comp`, `FinStoch.isGreatest_expect_comp` - over the states `w` of a
  nonempty `K`, the least and the greatest value of the expectation under `w ≫ T` are the least
  and the greatest expectation under a column of `T`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped NNRat

namespace FinStoch

variable {K M P S O X Y Z : FinStoch}

/-- The expectation of `c` under the column of `f` at `x`: the sum over `y` of
`f.mass x y * c y`, in `ℚ`. -/
def expectAt (f : X ⟶ Y) (c : Y.carrier → ℚ) (x : X.carrier) : ℚ :=
  ∑ y, (f.mass x y : ℚ) * c y

/-- The expectation of `c` under the state `p`: the sum over `x` of `p.mass PUnit.unit x * c x`,
in `ℚ`. -/
def expect (p : 𝟙_ FinStoch ⟶ X) (c : X.carrier → ℚ) : ℚ :=
  expectAt p c PUnit.unit

/-- The expectation of `c` under the column of `f ≫ g` at `x` is the expectation under the column
of `f` at `x` of the function `expectAt g c`. -/
theorem expectAt_comp (f : X ⟶ Y) (g : Y ⟶ Z) (c : Z.carrier → ℚ) (x : X.carrier) :
    expectAt (f ≫ g) c x = expectAt f (expectAt g c) x := by
  simp only [expectAt, comp_mass]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The expectation of `c` under the column of `Hom.ofFun f` at `x` is `c (f x)`. -/
theorem expectAt_ofFun (f : X.carrier → Y.carrier) (c : Y.carrier → ℚ) (x : X.carrier) :
    expectAt (Hom.ofFun f) c x = c (f x) := by
  rw [expectAt, Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

-- WITNESS: none (step of lowerExpect_id; witnessed through it)
/-- The expectation of `c` under the column of `𝟙 X` at `x` is `c x`. -/
theorem expectAt_id (c : X.carrier → ℚ) : expectAt (𝟙 X) c = c :=
  funext (expectAt_ofFun id c)

/-- For `c ≤ d`, the expectation of `c` under the column of `f` at `x` is at most that of
`d`. -/
theorem expectAt_mono (f : X ⟶ Y) {c d : Y.carrier → ℚ} (h : c ≤ d) (x : X.carrier) :
    expectAt f c x ≤ expectAt f d x :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (NNRat.coe_nonneg _)

/-- The expectation of the constant function with value `a` under the column of `f` at `x` is
`a`. -/
theorem expectAt_const (f : X ⟶ Y) (a : ℚ) (x : X.carrier) : expectAt f (fun _ => a) x = a := by
  have hf : ∑ y, (f.mass x y : ℚ) = 1 := by exact_mod_cast f.sum_one x
  rw [expectAt, ← Finset.sum_mul, hf, one_mul]

/-- The expectation of `c + d` under the column of `f` at `x` is the sum of the expectations of
`c` and of `d`. -/
theorem expectAt_add (f : X ⟶ Y) (c d : Y.carrier → ℚ) (x : X.carrier) :
    expectAt f (c + d) x = expectAt f c x + expectAt f d x := by
  simp only [expectAt, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The expectation of `t • c` under the column of `f` at `x` is `t` times the expectation of
`c`. -/
theorem expectAt_smul (f : X ⟶ Y) (t : ℚ) (c : Y.carrier → ℚ) (x : X.carrier) :
    expectAt f (t • c) x = t * expectAt f c x := by
  simp only [expectAt, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

-- WITNESS: none (step of lowerExpect_eq_neg_upperExpect_neg; witnessed through it)
/-- The expectation of `-c` under the column of `f` at `x` is the negative of the expectation of
`c`. -/
theorem expectAt_neg (f : X ⟶ Y) (c : Y.carrier → ℚ) (x : X.carrier) :
    expectAt f (-c) x = -expectAt f c x := by
  simp only [expectAt, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

-- WITNESS: none (step of expect_comp; witnessed through it)
/-- The expectation of `c` under the state `point k ≫ T` is the expectation of `c` under the
column of `T` at `k`. -/
theorem expect_point_comp (k : K.carrier) (T : K ⟶ O) (c : O.carrier → ℚ) :
    expect (point k ≫ T) c = expectAt T c k := by
  simp only [expect, expectAt, point_comp_mass]

/-- For a state `w` of `K` and `T : K ⟶ O`, the expectation of `c` under `w ≫ T` is the sum over
`k` of `w.mass PUnit.unit k` times the expectation of `c` under `point k ≫ T`. -/
theorem expect_comp (w : 𝟙_ FinStoch ⟶ K) (T : K ⟶ O) (c : O.carrier → ℚ) :
    expect (w ≫ T) c = ∑ k, (w.mass PUnit.unit k : ℚ) * expect (point k ≫ T) c := by
  simp only [expect_point_comp]
  exact expectAt_comp w T c PUnit.unit

/-- The expectation of `c` under the column of `table s₀ B A pol` at `(k, π)` is the expectation
of `c` under the rollout from `s₀ k` of the transitions `B k u` for the actions `u` of `pol π`,
followed by `A k`. -/
theorem expect_point_comp_table {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S))
    (B : M.carrier → U → (S ⟶ S)) (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U)
    (c : O.carrier → ℚ) (k : M.carrier) (π : P.carrier) :
    expectAt (table s₀ B A pol) c (k, π) =
      expect (rollout (s₀ k) ((pol π).map (B k)) ≫ A k) c := by
  rw [← expect_point_comp, point_comp_table]

-- WITNESS: none (expect_point_comp_table at the cut policies; witnessed through it)
/-- For the table of the policies cut to their first `t` actions, the expectation of `c` under
its column at `(k, π)` is the expectation of `c` under the rollout from `s₀ k` of the first `t`
transitions of policy `π` under model `k`, followed by `A k`. -/
theorem expectAt_table_take {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S))
    (B : M.carrier → U → (S ⟶ S)) (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U)
    (c : O.carrier → ℚ) (t : ℕ) (k : M.carrier) (π : P.carrier) :
    expectAt (table s₀ B A (fun π' => (pol π').take t)) c (k, π) =
      expect (rollout (s₀ k) (((pol π).map (B k)).take t) ≫ A k) c := by
  rw [expect_point_comp_table, List.map_take]

/-- For a state `w` of `M`, `π : P.carrier` and `T : M ⊗ P ⟶ O`, the expectation of `c` under
`(λ_ (𝟙_ FinStoch)).inv ≫ (w ⊗ₘ point π) ≫ T` is the sum over `k` of `w.mass PUnit.unit k` times
the expectation of `c` under the column of `T` at `(k, π)`. -/
theorem expect_tensor_point_comp (w : 𝟙_ FinStoch ⟶ M) (π : P.carrier) (T : M ⊗ P ⟶ O)
    (c : O.carrier → ℚ) :
    expect ((λ_ (𝟙_ FinStoch)).inv ≫ (w ⊗ₘ point π) ≫ T) c =
      ∑ k, (w.mass PUnit.unit k : ℚ) * expectAt T c (k, π) := by
  have h : (λ_ (𝟙_ FinStoch)).inv = Hom.ofFun (fun u : PUnit => (PUnit.unit, u)) := rfl
  rw [expect, ← Category.assoc, expectAt_comp, expectAt, h]
  simp only [ofFun_comp_mass]
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [Finset.sum_eq_single π]
  · rw [tensorHom_mass]
    simp [point]
  · intro p _ hp
    rw [tensorHom_mass]
    simp [point, Ne.symm hp]
  · simp

-- WITNESS: none (step of isLeast_expect_comp; witnessed through it)
/-- For a nonempty `K`, a state `w` of `K` and `T : K ⟶ O`, the least of the expectations of `c`
under the columns of `T` is at most the expectation of `c` under `w ≫ T`. -/
theorem inf'_le_expect_comp [Nonempty K.carrier] (w : 𝟙_ FinStoch ⟶ K) (T : K ⟶ O)
    (c : O.carrier → ℚ) :
    Finset.univ.inf' Finset.univ_nonempty (expectAt T c) ≤ expect (w ≫ T) c := by
  have hw : ∑ k, (w.mass PUnit.unit k : ℚ) = 1 := by exact_mod_cast w.sum_one PUnit.unit
  rw [expect_comp]
  simp only [expect_point_comp]
  calc Finset.univ.inf' Finset.univ_nonempty (expectAt T c)
      = ∑ k, (w.mass PUnit.unit k : ℚ) * Finset.univ.inf' Finset.univ_nonempty (expectAt T c) := by
        rw [← Finset.sum_mul, hw, one_mul]
    _ ≤ ∑ k, (w.mass PUnit.unit k : ℚ) * expectAt T c k :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ k)) (NNRat.coe_nonneg _)

-- WITNESS: none (step of isGreatest_expect_comp; witnessed through it)
/-- For a nonempty `K`, a state `w` of `K` and `T : K ⟶ O`, the expectation of `c` under `w ≫ T`
is at most the greatest of the expectations of `c` under the columns of `T`. -/
theorem expect_comp_le_sup' [Nonempty K.carrier] (w : 𝟙_ FinStoch ⟶ K) (T : K ⟶ O)
    (c : O.carrier → ℚ) :
    expect (w ≫ T) c ≤ Finset.univ.sup' Finset.univ_nonempty (expectAt T c) := by
  have hw : ∑ k, (w.mass PUnit.unit k : ℚ) = 1 := by exact_mod_cast w.sum_one PUnit.unit
  rw [expect_comp]
  simp only [expect_point_comp]
  calc ∑ k, (w.mass PUnit.unit k : ℚ) * expectAt T c k
      ≤ ∑ k, (w.mass PUnit.unit k : ℚ) * Finset.univ.sup' Finset.univ_nonempty (expectAt T c) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ k)) (NNRat.coe_nonneg _)
    _ = Finset.univ.sup' Finset.univ_nonempty (expectAt T c) := by
        rw [← Finset.sum_mul, hw, one_mul]

/-- For a nonempty `K` and `T : K ⟶ O`, the least value of the expectation of `c` under `w ≫ T`,
over the states `w` of `K`, is the least of the expectations of `c` under the columns of `T`. -/
theorem isLeast_expect_comp [Nonempty K.carrier] (T : K ⟶ O) (c : O.carrier → ℚ) :
    IsLeast (Set.range fun w : 𝟙_ FinStoch ⟶ K => expect (w ≫ T) c)
      (Finset.univ.inf' Finset.univ_nonempty (expectAt T c)) := by
  constructor
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (expectAt T c)
    exact ⟨point k, (expect_point_comp k T c).trans hk.symm⟩
  · rintro _ ⟨w, rfl⟩
    exact inf'_le_expect_comp w T c

/-- For a nonempty `K` and `T : K ⟶ O`, the greatest value of the expectation of `c` under
`w ≫ T`, over the states `w` of `K`, is the greatest of the expectations of `c` under the columns
of `T`. -/
theorem isGreatest_expect_comp [Nonempty K.carrier] (T : K ⟶ O) (c : O.carrier → ℚ) :
    IsGreatest (Set.range fun w : 𝟙_ FinStoch ⟶ K => expect (w ≫ T) c)
      (Finset.univ.sup' Finset.univ_nonempty (expectAt T c)) := by
  constructor
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (expectAt T c)
    exact ⟨point k, (expect_point_comp k T c).trans hk.symm⟩
  · rintro _ ⟨w, rfl⟩
    exact expect_comp_le_sup' w T c

end FinStoch
