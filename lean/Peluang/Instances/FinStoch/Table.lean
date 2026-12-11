/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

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

end FinStoch
