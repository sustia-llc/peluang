/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Monoidal.TensorList
import PeluangLint

/-!
# Tests for `Peluang.Monoidal.TensorList`

`tensorList` at `[]` and at a cons by `rfl`; `select` at `[]` and at a cons by `rfl`; `reidx` by
`rfl`. Instance search for `ComonObj (tensorList L)`, at a variable list and at a list of nested
tensor objects. The instance that `ε[tensorList L]` elaborates to: `CopyDiscardCategory.comonObj`
at a variable list, and `Comon.instComonObjTensorObj` at the list `[X ⊗ Y, Z]`. `Deterministic
(select L idx)` and `Deterministic (tensorListProj L i)` through `deterministic_select` and
`deterministic_tensorListProj`, at a variable list and at a list of nested tensor objects, and
their failure under `inferInstance`. Each of `map_reidx_map_get`, `eqToHom_tensorHom_eqToHom`,
`select_comp_tensorListProj`, `select_comp_select`, `select_map_reidx`, `select_singleton`,
`copy_whiskerLeft_fst`, `copy_whiskerLeft_fst_comp`, `copy_whiskerLeft_snd` and
`copy_whiskerLeft_snd_comp` applied at variables.
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory ComonObj CopyDiscardCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

example : tensorList ([] : List C) = 𝟙_ C := rfl

example (X : C) (L : List C) : tensorList (X :: L) = X ⊗ tensorList L := rfl

example (X Y Z : C) : tensorList [X ⊗ Y, Z] = (X ⊗ Y) ⊗ (Z ⊗ 𝟙_ C) := rfl

example (L L' : List C) : tensorList (L ++ L') ≅ tensorList L ⊗ tensorList L' :=
  tensorListAppend L L'

example (L' : List C) : (tensorListAppend [] L').hom = (λ_ (tensorList L')).inv := rfl

variable [CopyDiscardCategory C]

example (L : List C) : ComonObj (tensorList L) := inferInstance

example (X Y Z : C) : ComonObj (tensorList [X ⊗ Y, Z]) := inferInstance

example (X Y Z : C) : ComonObj (tensorList [(X ⊗ Y) ⊗ Z]) := inferInstance

example (L : List C) :
    (ε[tensorList L] : _) =
      @ComonObj.counit C _ _ (tensorList L) (CopyDiscardCategory.comonObj (tensorList L)) := by
  with_reducible rfl

example (X Y Z : C) :
    (ε[tensorList [X ⊗ Y, Z]] : _) =
      @ComonObj.counit C _ _ _ (Comon.instComonObjTensorObj (X ⊗ Y) (tensorList [Z])) := by
  with_reducible rfl

example : True := by
  fail_if_success
    have (X Y Z : C) : (ε[tensorList [X ⊗ Y, Z]] : _) =
        @ComonObj.counit C _ _ _ (CopyDiscardCategory.comonObj (tensorList [X ⊗ Y, Z])) := by
      with_reducible rfl
  trivial

example (L : List C) : select L [] = ε[tensorList L] := rfl

example (L : List C) (i : Fin L.length) (idx : List (Fin L.length)) :
    select L (i :: idx) = Δ[tensorList L] ≫ (tensorListProj L i ⊗ₘ select L idx) :=
  rfl

example {L : List C} (idx : List (Fin L.length)) (j : Fin (idx.map L.get).length) :
    reidx idx j = idx.get (j.cast (List.length_map _)) :=
  rfl

example (L : List C) (i : Fin L.length) : Deterministic (tensorListProj L i) :=
  deterministic_tensorListProj L i

example (X Y Z : C) (i : Fin 2) : Deterministic (tensorListProj [X ⊗ Y, Z] i) :=
  deterministic_tensorListProj [X ⊗ Y, Z] i

example (L : List C) (idx : List (Fin L.length)) : Deterministic (select L idx) :=
  deterministic_select L idx

example (X Y Z : C) (idx : List (Fin 2)) : Deterministic (select [(X ⊗ Y) ⊗ Z, Z] idx) :=
  deterministic_select [(X ⊗ Y) ⊗ Z, Z] idx

example : True := by
  fail_if_success
    have (L : List C) (idx : List (Fin L.length)) : Deterministic (select L idx) :=
      inferInstance
  trivial

example : True := by
  fail_if_success
    have (L : List C) (i : Fin L.length) : Deterministic (tensorListProj L i) :=
      inferInstance
  trivial

example {L : List C} (idx : List (Fin L.length)) (jdx : List (Fin (idx.map L.get).length)) :
    (jdx.map (reidx idx)).map L.get = jdx.map (idx.map L.get).get :=
  map_reidx_map_get idx jdx

example {X X' Y Y' : C} (h₁ : X = X') (h₂ : Y = Y') :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (by rw [h₁, h₂]) :=
  eqToHom_tensorHom_eqToHom h₁ h₂

example (L : List C) (idx : List (Fin L.length)) (j : Fin (idx.map L.get).length) :
    select L idx ≫ tensorListProj (idx.map L.get) j =
      tensorListProj L (reidx idx j) ≫ eqToHom (by simp [reidx]) :=
  select_comp_tensorListProj L idx j

example (L : List C) (idx : List (Fin L.length)) (jdx : List (Fin (idx.map L.get).length)) :
    select L idx ≫ select (idx.map L.get) jdx =
      select L (jdx.map (reidx idx)) ≫ eqToHom (congrArg tensorList (map_reidx_map_get idx jdx)) :=
  select_comp_select L idx jdx

example (L : List C) (idx : List (Fin L.length)) (jdx : List (Fin (idx.map L.get).length)) :
    select L (jdx.map (reidx idx)) =
      select L idx ≫ select (idx.map L.get) jdx ≫
        eqToHom (congrArg tensorList (map_reidx_map_get idx jdx).symm) :=
  select_map_reidx L idx jdx

example (L : List C) (i : Fin L.length) :
    select L [i] = tensorListProj L i ≫ (ρ_ (L.get i)).inv :=
  select_singleton L i

example (X R : C) :
    @ComonObj.comul C _ _ (X ⊗ R) (CopyDiscardCategory.comonObj (X ⊗ R)) ≫
        (X ⊗ R) ◁ (X ◁ ε[R] ≫ (ρ_ X).hom) =
      (Δ[X] ▷ R) ≫ (α_ X X R).hom ≫ X ◁ (β_ X R).hom ≫ (α_ X R X).inv :=
  copy_whiskerLeft_fst X R

example (X R : C) {Y : C} (q : X ⟶ Y) :
    @ComonObj.comul C _ _ (X ⊗ R) (CopyDiscardCategory.comonObj (X ⊗ R)) ≫
        (X ⊗ R) ◁ (X ◁ ε[R] ≫ (ρ_ X).hom ≫ q) =
      (Δ[X] ▷ R) ≫ (α_ X X R).hom ≫ X ◁ (β_ X R).hom ≫ (α_ X R X).inv ≫ (X ⊗ R) ◁ q :=
  copy_whiskerLeft_fst_comp X R q

example (X R : C) :
    @ComonObj.comul C _ _ (X ⊗ R) (CopyDiscardCategory.comonObj (X ⊗ R)) ≫
        (X ⊗ R) ◁ (ε[X] ▷ R ≫ (λ_ R).hom) =
      X ◁ Δ[R] ≫ (α_ X R R).inv :=
  copy_whiskerLeft_snd X R

example (X R : C) {Y : C} (p : R ⟶ Y) :
    @ComonObj.comul C _ _ (X ⊗ R) (CopyDiscardCategory.comonObj (X ⊗ R)) ≫
        (X ⊗ R) ◁ (ε[X] ▷ R ≫ (λ_ R).hom ≫ p) =
      X ◁ (Δ[R] ≫ R ◁ p) ≫ (α_ X R Y).inv :=
  copy_whiskerLeft_snd_comp X R p

end CategoryTheory
