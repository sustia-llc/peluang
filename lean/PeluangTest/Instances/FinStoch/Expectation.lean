/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.FinStoch.Expectation
meta import Peluang.Instances.FinStoch.Expectation
import Mathlib.Tactic.NormNum
import PeluangLint

/-!
# Tests for `Peluang.Instances.FinStoch.Expectation`

Each theorem applied at variables, `expect` at `point k`, instance search for `Nonempty` on the
carrier of `FinStoch.mk Bool`, its failure on the carrier of the unit and of the tensor objects
`M ⊗ P`, `(M ⊗ P) ⊗ S` and `M ⊗ P ⊗ S`, the two bounds at the index object `FinStoch.mk Bool`,
the two bounds at `M ⊗ P` with the `Nonempty` instance given by `inferInstanceAs` and their
failure without it, and values of `expectAt` and `expect` in `ℚ` by `#guard`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped NNRat

namespace FinStoch

variable {K M P S O X Y Z : FinStoch}

example (f : X ⟶ Y) (c : Y.carrier → ℚ) (x : X.carrier) :
    expectAt f c x = ∑ y, (f.mass x y : ℚ) * c y :=
  rfl

example (p : 𝟙_ FinStoch ⟶ X) (c : X.carrier → ℚ) : expect p c = expectAt p c PUnit.unit :=
  rfl

example (f : X ⟶ Y) (g : Y ⟶ Z) (c : Z.carrier → ℚ) (x : X.carrier) :
    expectAt (f ≫ g) c x = expectAt f (expectAt g c) x :=
  expectAt_comp f g c x

example (f : X.carrier → Y.carrier) (c : Y.carrier → ℚ) (x : X.carrier) :
    expectAt (Hom.ofFun f) c x = c (f x) :=
  expectAt_ofFun f c x

example (k : K.carrier) (c : K.carrier → ℚ) : expect (point k) c = c k :=
  expectAt_ofFun (X := 𝟙_ FinStoch) (fun _ => k) c PUnit.unit

example (k : K.carrier) (T : K ⟶ O) (c : O.carrier → ℚ) :
    expect (point k ≫ T) c = expectAt T c k :=
  expect_point_comp k T c

example (w : 𝟙_ FinStoch ⟶ K) (T : K ⟶ O) (c : O.carrier → ℚ) :
    expect (w ≫ T) c = ∑ k, (w.mass PUnit.unit k : ℚ) * expect (point k ≫ T) c :=
  expect_comp w T c

example {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S)) (B : M.carrier → U → (S ⟶ S))
    (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U) (c : O.carrier → ℚ) (k : M.carrier)
    (π : P.carrier) :
    expectAt (table s₀ B A pol) c (k, π) =
      expect (rollout (s₀ k) ((pol π).map (B k)) ≫ A k) c :=
  expect_point_comp_table s₀ B A pol c k π

example {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S)) (B : M.carrier → U → (S ⟶ S))
    (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U) (c : O.carrier → ℚ) (t : ℕ)
    (k : M.carrier) (π : P.carrier) :
    expectAt (table s₀ B A (fun π' => (pol π').take t)) c (k, π) =
      expect (rollout (s₀ k) (((pol π).map (B k)).take t) ≫ A k) c :=
  expectAt_table_take s₀ B A pol c t k π

example (w : 𝟙_ FinStoch ⟶ M) (π : P.carrier) (T : M ⊗ P ⟶ O) (c : O.carrier → ℚ) :
    expect ((λ_ (𝟙_ FinStoch)).inv ≫ (w ⊗ₘ point π) ≫ T) c =
      ∑ k, (w.mass PUnit.unit k : ℚ) * expectAt T c (k, π) :=
  expect_tensor_point_comp w π T c

example [Nonempty K.carrier] (w : 𝟙_ FinStoch ⟶ K) (T : K ⟶ O) (c : O.carrier → ℚ) :
    Finset.univ.inf' Finset.univ_nonempty (expectAt T c) ≤ expect (w ≫ T) c :=
  inf'_le_expect_comp w T c

example [Nonempty K.carrier] (w : 𝟙_ FinStoch ⟶ K) (T : K ⟶ O) (c : O.carrier → ℚ) :
    expect (w ≫ T) c ≤ Finset.univ.sup' Finset.univ_nonempty (expectAt T c) :=
  expect_comp_le_sup' w T c

example [Nonempty K.carrier] (T : K ⟶ O) (c : O.carrier → ℚ) :
    IsLeast (Set.range fun w : 𝟙_ FinStoch ⟶ K => expect (w ≫ T) c)
      (Finset.univ.inf' Finset.univ_nonempty (expectAt T c)) :=
  isLeast_expect_comp T c

example [Nonempty K.carrier] (T : K ⟶ O) (c : O.carrier → ℚ) :
    IsGreatest (Set.range fun w : 𝟙_ FinStoch ⟶ K => expect (w ≫ T) c)
      (Finset.univ.sup' Finset.univ_nonempty (expectAt T c)) :=
  isGreatest_expect_comp T c

example : Nonempty (FinStoch.mk Bool).carrier := inferInstance

example : Nonempty (𝟙_ FinStoch).carrier := by
  fail_if_success infer_instance
  exact inferInstanceAs (Nonempty PUnit)

example : Nonempty (FinStoch.mk Bool ⊗ FinStoch.mk Bool).carrier := by
  fail_if_success infer_instance
  exact inferInstanceAs (Nonempty (Bool × Bool))

example [Nonempty M.carrier] [Nonempty P.carrier] : Nonempty (M ⊗ P).carrier := by
  fail_if_success infer_instance
  exact inferInstanceAs (Nonempty (M.carrier × P.carrier))

example [Nonempty M.carrier] [Nonempty P.carrier] [Nonempty S.carrier] :
    Nonempty ((M ⊗ P) ⊗ S).carrier := by
  fail_if_success infer_instance
  exact inferInstanceAs (Nonempty ((M.carrier × P.carrier) × S.carrier))

example [Nonempty M.carrier] [Nonempty P.carrier] [Nonempty S.carrier] :
    Nonempty (M ⊗ P ⊗ S).carrier := by
  fail_if_success infer_instance
  exact inferInstanceAs (Nonempty (M.carrier × P.carrier × S.carrier))

example (T : FinStoch.mk Bool ⟶ O) (c : O.carrier → ℚ) :
    IsLeast (Set.range fun w : 𝟙_ FinStoch ⟶ FinStoch.mk Bool => expect (w ≫ T) c)
      (Finset.univ.inf' Finset.univ_nonempty (expectAt T c)) :=
  isLeast_expect_comp T c

example (T : FinStoch.mk Bool ⟶ O) (c : O.carrier → ℚ) :
    IsGreatest (Set.range fun w : 𝟙_ FinStoch ⟶ FinStoch.mk Bool => expect (w ≫ T) c)
      (Finset.univ.sup' Finset.univ_nonempty (expectAt T c)) :=
  isGreatest_expect_comp T c

example [Nonempty M.carrier] [Nonempty P.carrier] (T : M ⊗ P ⟶ O) (c : O.carrier → ℚ) :
    ∃ r, IsLeast (Set.range fun w : 𝟙_ FinStoch ⟶ M ⊗ P => expect (w ≫ T) c) r := by
  fail_if_success exact ⟨_, isLeast_expect_comp T c⟩
  have : Nonempty (M ⊗ P).carrier := inferInstanceAs (Nonempty (M.carrier × P.carrier))
  exact ⟨_, isLeast_expect_comp T c⟩

example [Nonempty M.carrier] [Nonempty P.carrier] (T : M ⊗ P ⟶ O) (c : O.carrier → ℚ) :
    ∃ r, IsGreatest (Set.range fun w : 𝟙_ FinStoch ⟶ M ⊗ P => expect (w ≫ T) c) r := by
  fail_if_success exact ⟨_, isGreatest_expect_comp T c⟩
  have : Nonempty (M ⊗ P).carrier := inferInstanceAs (Nonempty (M.carrier × P.carrier))
  exact ⟨_, isGreatest_expect_comp T c⟩

set_option linter.hashCommand false in
#guard
  let X : FinStoch := ⟨Bool⟩
  let g : X ⟶ X := ⟨fun x y => if x = y then 3 / 4 else 1 / 4, fun x => by
    rw [Fintype.sum_bool]
    cases x <;> norm_num⟩
  let c : X.carrier → ℚ := fun y => if y then 2 else -1
  expectAt g c true == 5 / 4 && expectAt g c false == -1 / 4 &&
    expect (point true ≫ g) c == 5 / 4

set_option linter.hashCommand false in
#guard
  let X : FinStoch := ⟨Bool⟩
  let h : X ⟶ X := ⟨fun x y => if x = y then 1 / 3 else 2 / 3, fun x => by
    rw [Fintype.sum_bool]
    cases x <;> norm_num⟩
  let g : X ⟶ X := ⟨fun x y => if x = y then 3 / 4 else 1 / 4, fun x => by
    rw [Fintype.sum_bool]
    cases x <;> norm_num⟩
  let T : X ⊗ X ⟶ X :=
    table (fun k => point k) (fun _ u => if u then h else 𝟙 X) (fun _ => g)
      (fun π => if π then [true, false, true] else [true])
  let c : X.carrier → ℚ := fun y => if y then 2 else -1
  expectAt T c (true, true) == 7 / 12 && expectAt T c (true, false) == 1 / 4

end FinStoch
