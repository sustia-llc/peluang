/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.FinStoch.Deterministic
public import Peluang.Instances.FinStoch.Monoidal
public import Peluang.Rollout

/-!
# The table of rollouts in `FinStoch`

## Main definitions

* `FinStoch.Hom.ofStates` - the morphism `K ⟶ O` with a given state of `O` as its column at each
  `k : K.carrier`.
* `FinStoch.point` - the state of `K` with mass `1` at `k`.
* `FinStoch.table` - the morphism `M ⊗ P ⟶ O` whose column at `(k, π)` is the rollout of the
  transitions of model `k` along the actions of policy `π`, followed by the observation morphism
  of model `k`.
* `FinStoch.Hom.ofFamily` - the morphism `U ⊗ S ⟶ S` of a family of endomorphisms of `S` indexed
  by `U.carrier`.
* `FinStoch.family` - the family of endomorphisms of `S` of a morphism `U ⊗ S ⟶ S`.
* `FinStoch.rolloutParam` - the rollout from a state of `S` over a list of actions, through a
  parameter kernel `U ⊗ S ⟶ S`.
* `FinStoch.tableParam` - the table of `rolloutParam` over the models and the policies.
* `FinStoch.instDeterministicPoint` - `point k` is deterministic.

## Main results

* `FinStoch.point_comp_ofStates`, `FinStoch.ofStates_point_comp` - `Hom.ofStates` and the family
  of columns `fun k => point k ≫ f` are inverse to each other.
* `FinStoch.point_comp_table` - the column of `table` at `(k, π)`.
* `FinStoch.point_comp_table_take` - the column at `(k, π)` of the table of the policies cut to
  their first `t` actions.
* `FinStoch.getElem?_trajectory_map_comp` - for `t ≤ (pol π).length`, entry `t` of the trajectory
  of policy `π` under model `k`, followed by the observation morphism, is that column.
* `FinStoch.rollout_tensorHom_map_mass` - the entries of a rollout of tensors from the tensor of
  two states.
* `FinStoch.family_ofFamily`, `FinStoch.ofFamily_family` - `Hom.ofFamily` and `family` are
  inverse to each other.
* `FinStoch.rolloutParam_eq_rollout` - `rolloutParam s K us` is the rollout from `s` of the
  endomorphisms `family K u` for the actions `u` of `us`.
* `FinStoch.tableParam_eq_table`, `FinStoch.table_eq_tableParam` - `tableParam` and `table`
  through `family` and `Hom.ofFamily`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped NNRat

namespace FinStoch

variable {K M P S O X Y : FinStoch}

/-- The morphism `K ⟶ O` whose entry at `k` and `o` is the entry of the state `col k` at `o`. -/
def Hom.ofStates (col : K.carrier → (𝟙_ FinStoch ⟶ O)) : K ⟶ O where
  mass k o := (col k).mass PUnit.unit o
  sum_one k := (col k).sum_one PUnit.unit

/-- The state of `K` with mass `1` at `k` and `0` elsewhere. -/
def point (k : K.carrier) : 𝟙_ FinStoch ⟶ K :=
  Hom.ofFun fun _ => k

-- WITNESS: none (entry step; witnessed through point_comp_ofStates)
/-- The entry of `point x ≫ f` at `y` is the entry of `f` at `x` and `y`. -/
theorem point_comp_mass (f : X ⟶ Y) (x : X.carrier) (u : PUnit) (y : Y.carrier) :
    (point x ≫ f).mass u y = f.mass x y :=
  ofFun_comp_mass _ _ _ _

-- WITNESS: none (unfolds Hom.ofStates; witnessed through point_comp_ofStates)
/-- The entry of `Hom.ofStates col` at `k` and `o` is the entry of `col k` at `o`. -/
@[simp]
theorem ofStates_mass (col : K.carrier → (𝟙_ FinStoch ⟶ O)) (k : K.carrier) (o : O.carrier) :
    (Hom.ofStates col).mass k o = (col k).mass PUnit.unit o :=
  rfl

/-- `point k ≫ Hom.ofStates col` is `col k`. -/
@[simp]
theorem point_comp_ofStates (col : K.carrier → (𝟙_ FinStoch ⟶ O)) (k : K.carrier) :
    point k ≫ Hom.ofStates col = col k := by
  ext ⟨⟩ o : 1
  rw [point_comp_mass, ofStates_mass]

/-- `Hom.ofStates` of the family `fun k => point k ≫ f` is `f`. -/
theorem ofStates_point_comp (f : K ⟶ O) : Hom.ofStates (fun k => point k ≫ f) = f := by
  ext k o : 1
  rw [ofStates_mass, point_comp_mass]

/-- For starts `s₀ k`, transitions `B k u` and observation morphisms `A k` indexed by
`k : M.carrier`, and a list of actions `pol π` for each `π : P.carrier`, the morphism
`M ⊗ P ⟶ O` whose column at `(k, π)` is the rollout from `s₀ k` of the transitions `B k u` for
the actions `u` of `pol π`, followed by `A k`. -/
def table {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S)) (B : M.carrier → U → (S ⟶ S))
    (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U) : M ⊗ P ⟶ O :=
  Hom.ofStates fun kp : M.carrier × P.carrier =>
    rollout (s₀ kp.1) ((pol kp.2).map (B kp.1)) ≫ A kp.1

/-- `point (k, π) ≫ table s₀ B A pol` is the rollout from `s₀ k` of the transitions `B k u` for
the actions `u` of `pol π`, followed by `A k`. -/
theorem point_comp_table {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S))
    (B : M.carrier → U → (S ⟶ S)) (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U)
    (k : M.carrier) (π : P.carrier) :
    point (K := M ⊗ P) (k, π) ≫ table s₀ B A pol =
      rollout (s₀ k) ((pol π).map (B k)) ≫ A k :=
  point_comp_ofStates _ _

/-- For the table of the policies cut to their first `t` actions,
`point (k, π) ≫ table s₀ B A fun π' => (pol π').take t` is the rollout from `s₀ k` of the first
`t` transitions of policy `π` under model `k`, followed by `A k`. -/
theorem point_comp_table_take {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S))
    (B : M.carrier → U → (S ⟶ S)) (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U)
    (t : ℕ) (k : M.carrier) (π : P.carrier) :
    point (K := M ⊗ P) (k, π) ≫ table s₀ B A (fun π' => (pol π').take t) =
      rollout (s₀ k) (((pol π).map (B k)).take t) ≫ A k := by
  rw [point_comp_table, List.map_take]

-- WITNESS: none (step form of point_comp_table_take; witnessed through it)
/-- For `t ≤ (pol π).length`, entry `t` of the trajectory of policy `π` under model `k`, followed
by `A k`, is `point (k, π) ≫ table s₀ B A fun π' => (pol π').take t`. -/
theorem getElem?_trajectory_map_comp {U : Type*} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S))
    (B : M.carrier → U → (S ⟶ S)) (A : M.carrier → (S ⟶ O)) (pol : P.carrier → List U)
    (t : ℕ) (k : M.carrier) (π : P.carrier) (ht : t ≤ (pol π).length) :
    ((trajectory (s₀ k) ((pol π).map (B k)))[t]?).map (· ≫ A k) =
      some (point (K := M ⊗ P) (k, π) ≫ table s₀ B A (fun π' => (pol π').take t)) := by
  have ht' : t ≤ ((pol π).map (B k)).length := by rwa [List.length_map]
  rw [getElem?_trajectory _ _ t ht', Option.map_some, point_comp_table_take]

-- WITNESS: none (entry form of rollout_tensorHom_map; witnessed through it)
/-- For states `s` of `S` and `s'` of `S'` and a list `ps` of pairs of endomorphisms of `S` and
`S'`, the entry at `(x, x')` of the rollout from `(λ_ (𝟙_ FinStoch)).inv ≫ (s ⊗ₘ s')` of the
tensors of the pairs is the product of the entry at `x` of the rollout from `s` of the first
components and the entry at `x'` of the rollout from `s'` of the second components. -/
theorem rollout_tensorHom_map_mass {S S' : FinStoch} (s : 𝟙_ FinStoch ⟶ S)
    (s' : 𝟙_ FinStoch ⟶ S') (ps : List ((S ⟶ S) × (S' ⟶ S'))) (x : S.carrier)
    (x' : S'.carrier) :
    (rollout ((λ_ (𝟙_ FinStoch)).inv ≫ (s ⊗ₘ s')) (ps.map fun p => p.1 ⊗ₘ p.2)).mass
        PUnit.unit (x, x') =
      (rollout s (ps.map Prod.fst)).mass PUnit.unit x *
        (rollout s' (ps.map Prod.snd)).mass PUnit.unit x' := by
  have h : (λ_ (𝟙_ FinStoch)).inv = Hom.ofFun (fun u : PUnit => (PUnit.unit, u)) := rfl
  rw [rollout_leftUnitor_inv_comp_tensorHom, h, ofFun_comp_mass, tensorHom_mass]

/-- `point k` is deterministic. -/
instance instDeterministicPoint (k : K.carrier) : Deterministic (point k) :=
  deterministic_ofFun _

/-- For a family `B : U.carrier → (S ⟶ S)`, the morphism `U ⊗ S ⟶ S` whose entry at `(u, s)`
and `s'` is `(B u).mass s s'`. -/
def Hom.ofFamily {U S : FinStoch} (B : U.carrier → (S ⟶ S)) : U ⊗ S ⟶ S where
  mass p s' := (B p.1).mass p.2 s'
  sum_one p := (B p.1).sum_one p.2

-- WITNESS: none (unfolds Hom.ofFamily)
/-- The entry of `Hom.ofFamily B` at `(u, s)` and `s'` is `(B u).mass s s'`. -/
@[simp]
theorem ofFamily_mass {U S : FinStoch} (B : U.carrier → (S ⟶ S)) (u : U.carrier)
    (s s' : S.carrier) : (Hom.ofFamily B).mass (u, s) s' = (B u).mass s s' :=
  rfl

/-- For `K : U ⊗ S ⟶ S` and `u : U.carrier`, the morphism
`(λ_ S).inv ≫ (point u ▷ S) ≫ K : S ⟶ S`. -/
def family {U S : FinStoch} (K : U ⊗ S ⟶ S) (u : U.carrier) : S ⟶ S :=
  (λ_ S).inv ≫ (point u ▷ S) ≫ K

-- WITNESS: none (step of the round trips)
/-- The entry of `family K u` at `s` and `s'` is `K.mass (u, s) s'`. -/
@[simp]
theorem family_mass {U S : FinStoch} (K : U ⊗ S ⟶ S) (u : U.carrier) (s s' : S.carrier) :
    (family K u).mass s s' = K.mass (u, s) s' := by
  have hl : (λ_ S).inv = Hom.ofFun fun s : S.carrier => (PUnit.unit, s) := rfl
  rw [family, hl, point, whiskerRight_ofFun, ← Category.assoc, ofFun_comp, ofFun_comp_mass]
  rfl

/-- `family (Hom.ofFamily B) = B`. -/
theorem family_ofFamily {U S : FinStoch} (B : U.carrier → (S ⟶ S)) :
    family (Hom.ofFamily B) = B := by
  funext u
  ext s s' : 1
  rw [family_mass, ofFamily_mass]

/-- `Hom.ofFamily (family K) = K`. -/
theorem ofFamily_family {U S : FinStoch} (K : U ⊗ S ⟶ S) : Hom.ofFamily (family K) = K := by
  ext ⟨u, s⟩ s' : 1
  rw [ofFamily_mass, family_mass]

/-- The rollout from `s` over the actions of a list, where the action `u` sends the state `t` to
`(λ_ (𝟙_ FinStoch)).inv ≫ (point u ⊗ₘ t) ≫ K`. -/
def rolloutParam {S U : FinStoch} (s : 𝟙_ FinStoch ⟶ S) (K : U ⊗ S ⟶ S) :
    List U.carrier → (𝟙_ FinStoch ⟶ S)
  | [] => s
  | u :: us => rolloutParam ((λ_ (𝟙_ FinStoch)).inv ≫ (point u ⊗ₘ s) ≫ K) K us

/-- `rolloutParam s K us` is the rollout from `s` of the endomorphisms `family K u` for the
actions `u` of `us`. -/
theorem rolloutParam_eq_rollout {S U : FinStoch} (s : 𝟙_ FinStoch ⟶ S) (K : U ⊗ S ⟶ S)
    (us : List U.carrier) :
    rolloutParam s K us = rollout s (us.map (family K)) := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih =>
    rw [rolloutParam, ih, List.map_cons, rollout_cons, family, ← Category.assoc s,
      leftUnitor_inv_naturality, Category.assoc, ← Category.assoc (_ ◁ s), ← tensorHom_def']

/-- For starts `s₀ k`, parameter kernels `K k` and observation morphisms `A k` indexed by
`k : M.carrier`, and a list of actions `pol π` for each `π : P.carrier`, the morphism
`M ⊗ P ⟶ O` whose column at `(k, π)` is `rolloutParam (s₀ k) (K k) (pol π)` followed by
`A k`. -/
def tableParam {M P S O U : FinStoch} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S))
    (K : M.carrier → (U ⊗ S ⟶ S)) (A : M.carrier → (S ⟶ O))
    (pol : P.carrier → List U.carrier) : M ⊗ P ⟶ O :=
  Hom.ofStates fun kp => rolloutParam (s₀ kp.1) (K kp.1) (pol kp.2) ≫ A kp.1

/-- `tableParam s₀ K A pol` is the table of the families `family (K k)`. -/
theorem tableParam_eq_table {M P S O U : FinStoch} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S))
    (K : M.carrier → (U ⊗ S ⟶ S)) (A : M.carrier → (S ⟶ O))
    (pol : P.carrier → List U.carrier) :
    tableParam s₀ K A pol = table s₀ (fun k => family (K k)) A pol := by
  simp only [tableParam, table, rolloutParam_eq_rollout]
  rfl

/-- `table s₀ B A pol` is the table over the parameter kernels `Hom.ofFamily (B k)`. -/
theorem table_eq_tableParam {M P S O U : FinStoch} (s₀ : M.carrier → (𝟙_ FinStoch ⟶ S))
    (B : M.carrier → U.carrier → (S ⟶ S)) (A : M.carrier → (S ⟶ O))
    (pol : P.carrier → List U.carrier) :
    table s₀ B A pol = tableParam s₀ (fun k => Hom.ofFamily (B k)) A pol := by
  simp only [tableParam_eq_table, family_ofFamily]

end FinStoch
