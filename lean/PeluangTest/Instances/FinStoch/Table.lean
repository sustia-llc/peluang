/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.FinStoch.Table
meta import Peluang.Instances.FinStoch.Table
import Mathlib.Tactic.NormNum
import PeluangLint

/-!
# Tests for `Peluang.Instances.FinStoch.Table`

Each `simp` lemma on its own statement and its failure without that lemma, `point_comp_mass` as a
rewrite and the form `simp` gives the entry of `point x ≫ f`, each theorem applied at variables,
`getElem?_trajectory_map_comp` at a policy of two actions and each `t` of `0`, `1` and `2`, the
value `none` of its left side at `t = 3` and at each `t` past the length of a policy, two
entries of `table` in `ℚ≥0` by `#guard`, `inferInstance` finding `Deterministic (point k)` at `Y`,
`H ⊗ Y` and `(H ⊗ Y) ⊗ Z` and failing at `bernoulli`, `inferInstance` failing at
`point (K := boolObj) true` and finding the instance at `true` ascribed the type
`boolObj.carrier`, and the theorems of `Hom.ofFamily`,
`family`, `rolloutParam` and `tableParam` at variables.
-/

public section

open CategoryTheory MonoidalCategory
open scoped NNRat

namespace FinStoch

variable {K M P S O X Y : FinStoch}

example (col : K.carrier → (𝟙_ FinStoch ⟶ O)) (k : K.carrier) (o : O.carrier) :
    (Hom.ofStates col).mass k o = (col k).mass PUnit.unit o := by
  simp

example (col : K.carrier → (𝟙_ FinStoch ⟶ O)) (k : K.carrier) (o : O.carrier) :
    (Hom.ofStates col).mass k o = (col k).mass PUnit.unit o := by
  fail_if_success simp [-ofStates_mass]
  simp

example (col : K.carrier → (𝟙_ FinStoch ⟶ O)) (k : K.carrier) :
    point k ≫ Hom.ofStates col = col k := by
  simp

example (col : K.carrier → (𝟙_ FinStoch ⟶ O)) (k : K.carrier) :
    point k ≫ Hom.ofStates col = col k := by
  fail_if_success simp [-point_comp_ofStates]
  simp

example (f : X ⟶ Y) (x : X.carrier) (u : PUnit) (y : Y.carrier) :
    (point x ≫ f).mass u y = f.mass x y :=
  point_comp_mass f x u y

example (f : X ⟶ Y) (x : X.carrier) (u : PUnit) (y : Y.carrier) :
    (point x ≫ f).mass u y = f.mass x y := by
  rw [point_comp_mass]

example (f : X ⟶ Y) (x : X.carrier) (u : PUnit) (y : Y.carrier) :
    (point x ≫ f).mass u y = ∑ x', (point x).mass u x' * f.mass x' y := by
  simp

example (f : X ⟶ Y) (x : X.carrier) (u : PUnit) (y : Y.carrier) :
    (point x ≫ f).mass u y = f.mass x y := by
  fail_if_success solve | simp
  rw [point_comp_mass]

example (col : K.carrier → (𝟙_ FinStoch ⟶ O)) (k : K.carrier) :
    point k ≫ Hom.ofStates col = col k :=
  point_comp_ofStates col k

example (f : K ⟶ O) : Hom.ofStates (fun k => point k ≫ f) = f :=
  ofStates_point_comp f

example {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S)) (B : M.carrier → U → (S ⟶ S))
    (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U) (k : M.carrier) (π : P.carrier) :
    point (K := M ⊗ P) (k, π) ≫ table s₀ B A pol =
      rollout (s₀ k) ((pol π).map (B k)) ≫ A k :=
  point_comp_table s₀ B A pol k π

example {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S)) (B : M.carrier → U → (S ⟶ S))
    (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U) (t : ℕ) (k : M.carrier)
    (π : P.carrier) :
    point (K := M ⊗ P) (k, π) ≫ table s₀ B A (fun π' => (pol π').take t) =
      rollout (s₀ k) (((pol π).map (B k)).take t) ≫ A k :=
  point_comp_table_take s₀ B A pol t k π

example {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S)) (B : M.carrier → U → (S ⟶ S))
    (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U) (t : ℕ) (k : M.carrier)
    (π : P.carrier) (ht : t ≤ (pol π).length) :
    ((trajectory (s₀ k) ((pol π).map (B k)))[t]?).map (· ≫ A k) =
      some (point (K := M ⊗ P) (k, π) ≫ table s₀ B A (fun π' => (pol π').take t)) :=
  getElem?_trajectory_map_comp s₀ B A pol t k π ht

example {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S)) (B : M.carrier → U → (S ⟶ S))
    (A : M.carrier → (S ⟶ O)) (u₁ u₂ : U) (k : M.carrier) (π : P.carrier) :
    ((trajectory (s₀ k) [B k u₁, B k u₂])[0]?).map (· ≫ A k) =
      some (point (K := M ⊗ P) (k, π) ≫ table s₀ B A (fun _ => [])) :=
  getElem?_trajectory_map_comp s₀ B A (fun _ => [u₁, u₂]) 0 k π (Nat.zero_le _)

example {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S)) (B : M.carrier → U → (S ⟶ S))
    (A : M.carrier → (S ⟶ O)) (u₁ u₂ : U) (k : M.carrier) (π : P.carrier) :
    ((trajectory (s₀ k) [B k u₁, B k u₂])[1]?).map (· ≫ A k) =
      some (point (K := M ⊗ P) (k, π) ≫ table s₀ B A (fun _ => [u₁])) :=
  getElem?_trajectory_map_comp s₀ B A (fun _ => [u₁, u₂]) 1 k π (Nat.le_succ 1)

example {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S)) (B : M.carrier → U → (S ⟶ S))
    (A : M.carrier → (S ⟶ O)) (u₁ u₂ : U) (k : M.carrier) (π : P.carrier) :
    ((trajectory (s₀ k) [B k u₁, B k u₂])[2]?).map (· ≫ A k) =
      some (point (K := M ⊗ P) (k, π) ≫ table s₀ B A (fun _ => [u₁, u₂])) :=
  getElem?_trajectory_map_comp s₀ B A (fun _ => [u₁, u₂]) 2 k π (Nat.le_refl 2)

example {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S)) (B : M.carrier → U → (S ⟶ S))
    (A : M.carrier → (S ⟶ O)) (u₁ u₂ : U) (k : M.carrier) :
    ((trajectory (s₀ k) [B k u₁, B k u₂])[3]?).map (· ≫ A k) = none := by
  rw [List.getElem?_eq_none, Option.map_none]
  rw [length_trajectory]
  exact Nat.le_refl 3

example {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S)) (B : M.carrier → U → (S ⟶ S))
    (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U) (t : ℕ) (k : M.carrier) (π : P.carrier)
    (ht : (pol π).length < t) :
    ((trajectory (s₀ k) ((pol π).map (B k)))[t]?).map (· ≫ A k) = none := by
  have ht' : (trajectory (s₀ k) ((pol π).map (B k))).length ≤ t := by
    rw [length_trajectory, List.length_map]
    exact ht
  rw [List.getElem?_eq_none ht', Option.map_none]

example {S S' : FinStoch} (s : 𝟙_ FinStoch ⟶ S) (s' : 𝟙_ FinStoch ⟶ S')
    (ps : List ((S ⟶ S) × (S' ⟶ S'))) (x : S.carrier) (x' : S'.carrier) :
    (rollout ((λ_ (𝟙_ FinStoch)).inv ≫ (s ⊗ₘ s')) (ps.map fun p => p.1 ⊗ₘ p.2)).mass
        PUnit.unit (x, x') =
      (rollout s (ps.map Prod.fst)).mass PUnit.unit x *
        (rollout s' (ps.map Prod.snd)).mass PUnit.unit x' :=
  rollout_tensorHom_map_mass s s' ps x x'

example (y : Y.carrier) : Deterministic (point y) := inferInstance

example {H : FinStoch} (h : H.carrier) (y : Y.carrier) :
    Deterministic (point (K := H ⊗ Y) (h, y)) := inferInstance

example {H Z : FinStoch} (h : H.carrier) (y : Y.carrier) (z : Z.carrier) :
    Deterministic (point (K := (H ⊗ Y) ⊗ Z) ((h, y), z)) := inferInstance

example : Deterministic (point (K := boolObj) true) := by
  fail_if_success exact inferInstance
  exact inferInstanceAs (Deterministic (point (K := boolObj) (show boolObj.carrier from true)))

example : ¬ Deterministic bernoulli := by
  fail_if_success have : Deterministic bernoulli := inferInstance
  exact not_deterministic_bernoulli

example {U : FinStoch} (B : U.carrier → (S ⟶ S)) (u : U.carrier) (s s' : S.carrier) :
    (Hom.ofFamily B).mass (u, s) s' = (B u).mass s s' := by
  simp

example {U : FinStoch} (B : U.carrier → (S ⟶ S)) (u : U.carrier) (s s' : S.carrier) :
    (Hom.ofFamily B).mass (u, s) s' = (B u).mass s s' := by
  fail_if_success simp [-ofFamily_mass]
  simp

example {U : FinStoch} (K : U ⊗ S ⟶ S) (u : U.carrier) (s s' : S.carrier) :
    (family K u).mass s s' = K.mass (u, s) s' := by
  simp

example {U : FinStoch} (K : U ⊗ S ⟶ S) (u : U.carrier) (s s' : S.carrier) :
    (family K u).mass s s' = K.mass (u, s) s' := by
  fail_if_success simp [-family_mass]
  simp

example {U : FinStoch} (B : U.carrier → (S ⟶ S)) (u : U.carrier) (s s' : S.carrier) :
    (Hom.ofFamily B).mass (u, s) s' = (B u).mass s s' :=
  ofFamily_mass B u s s'

example {U : FinStoch} (K : U ⊗ S ⟶ S) (u : U.carrier) (s s' : S.carrier) :
    (family K u).mass s s' = K.mass (u, s) s' :=
  family_mass K u s s'

example {U : FinStoch} (B : U.carrier → (S ⟶ S)) : family (Hom.ofFamily B) = B :=
  family_ofFamily B

example {U : FinStoch} (K : U ⊗ S ⟶ S) : Hom.ofFamily (family K) = K :=
  ofFamily_family K

example {U : FinStoch} (s : 𝟙_ FinStoch ⟶ S) (K : U ⊗ S ⟶ S) (us : List U.carrier) :
    rolloutParam s K us = rollout s (us.map (family K)) :=
  rolloutParam_eq_rollout s K us

example {U : FinStoch} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S)) (K : M.carrier → (U ⊗ S ⟶ S))
    (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U.carrier) :
    tableParam s₀ K A pol = table s₀ (fun k => family (K k)) A pol :=
  tableParam_eq_table s₀ K A pol

example {U : FinStoch} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S))
    (B : M.carrier → U.carrier → (S ⟶ S)) (A : M.carrier → (S ⟶ O))
    (pol : P.carrier → List U.carrier) :
    table s₀ B A pol = tableParam s₀ (fun k => Hom.ofFamily (B k)) A pol :=
  table_eq_tableParam s₀ B A pol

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
  T.mass (true, true) true == 19 / 36 && T.mass (true, false) true == 5 / 12 &&
    T.mass (false, true) true == 17 / 36

end FinStoch
