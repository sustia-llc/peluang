/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Deterministic.Lemmas

/-!
# The tensor of a list of objects and the marginal at a list of positions

For a list `L` of objects of a monoidal category, `tensorList L` is the right-nested tensor of
its entries, `L₀ ⊗ (L₁ ⊗ (⋯ ⊗ 𝟙_ C))`. In a copy-discard category, `select L idx` copies and
discards the factors of `tensorList L` to give the factors at the positions `idx`, in the order
of `idx`, with repeats.

## Main definitions

* `MonoidalCategory.tensorList` - the right-nested tensor of a list of objects, `𝟙_ C` for
  the empty list.
* `MonoidalCategory.tensorListAppend` - `tensorList (L ++ L') ≅ tensorList L ⊗ tensorList L'`.
* `CopyDiscardCategory.tensorListProj` - the projection of `tensorList L` to its factor at a
  position.
* `CopyDiscardCategory.select` - the marginal of `tensorList L` at a list of positions.
* `CopyDiscardCategory.reidx` - the position in `L` of an entry of `idx.map L.get`.

## Main results

* `CopyDiscardCategory.select_comp_select` - selecting `idx` and then `jdx` is selecting
  `jdx.map (reidx idx)`, up to `eqToHom` of the equality of the object lists.
-/

@[expose] public section

universe v u

namespace CategoryTheory

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- For a list `L` of objects of a monoidal category, the right-nested tensor
`L₀ ⊗ (L₁ ⊗ (⋯ ⊗ 𝟙_ C))` of its entries; `𝟙_ C` for the empty list. -/
abbrev tensorList : List C → C
  | [] => 𝟙_ C
  | X :: L => X ⊗ tensorList L

/-- For lists `L` and `L'` of objects of a monoidal category, the isomorphism
`tensorList (L ++ L') ≅ tensorList L ⊗ tensorList L'` built from left unitors and associators. -/
def tensorListAppend : (L L' : List C) → (tensorList (L ++ L') ≅ tensorList L ⊗ tensorList L')
  | [], L' => (λ_ (tensorList L')).symm
  | X :: L, L' =>
      whiskerLeftIso X (tensorListAppend L L') ≪≫ (α_ X (tensorList L) (tensorList L')).symm

-- WITNESS: none (step of select_comp_select; an `eqToHom` identity)
/-- For equalities `h₁ : X = X'` and `h₂ : Y = Y'` of objects of a monoidal category,
`eqToHom h₁ ⊗ₘ eqToHom h₂` is `eqToHom` of the equality `X ⊗ Y = X' ⊗ Y'`. -/
theorem eqToHom_tensorHom_eqToHom {X X' Y Y' : C} (h₁ : X = X') (h₂ : Y = Y') :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (by rw [h₁, h₂]) := by
  subst h₁ h₂
  simp

end MonoidalCategory

namespace CopyDiscardCategory

open MonoidalCategory ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

/-- For a list `L` of objects of a copy-discard category and a position `i` of `L`, the morphism
`tensorList L ⟶ L.get i` that discards every factor of `tensorList L` other than the one at
`i`. -/
def tensorListProj : (L : List C) → (i : Fin L.length) → (tensorList L ⟶ L.get i)
  | [], i => i.elim0
  | X :: L, ⟨0, _⟩ => (X ◁ ε[tensorList L]) ≫ (ρ_ X).hom
  | X :: L, ⟨i + 1, h⟩ =>
      (ε[X] ▷ tensorList L) ≫ (λ_ (tensorList L)).hom ≫
        tensorListProj L ⟨i, Nat.lt_of_succ_lt_succ h⟩

/-- For a list `L` of objects of a copy-discard category and a list `idx` of positions of `L`,
the morphism `tensorList L ⟶ tensorList (idx.map L.get)` that copies `tensorList L` once for
each entry of `idx` and projects the copy for the entry `i` to the factor at `i`; the factors
come in the order of `idx`, with repeats, and the empty list gives `ε[tensorList L]`. -/
def select (L : List C) :
    (idx : List (Fin L.length)) → (tensorList L ⟶ tensorList (idx.map L.get))
  | [] => ε[tensorList L]
  | i :: idx => Δ[tensorList L] ≫ (tensorListProj L i ⊗ₘ select L idx)

-- WITNESS: none (step of select_comp_select; witnessed through it)
/-- For a list `L` of objects of a copy-discard category and a position `i` of `L`,
`tensorListProj L i` is deterministic. -/
theorem deterministic_tensorListProj : (L : List C) → (i : Fin L.length) →
    Deterministic (tensorListProj L i)
  | [], i => i.elim0
  | X :: L, ⟨0, _⟩ => by
    dsimp only [tensorListProj, tensorList, List.get]
    infer_instance
  | X :: L, ⟨i + 1, h⟩ => by
    dsimp only [tensorListProj, tensorList, List.get]
    have := deterministic_tensorListProj L ⟨i, Nat.lt_of_succ_lt_succ h⟩
    infer_instance

-- WITNESS: none (step of select_comp_select; witnessed through it)
/-- For a list `L` of objects of a copy-discard category and a list `idx` of positions of `L`,
`select L idx` is deterministic. -/
theorem deterministic_select (L : List C) : (idx : List (Fin L.length)) →
    Deterministic (select L idx)
  | [] => Deterministic.instDiscard _
  | i :: idx => by
    dsimp only [select, List.map, tensorList]
    have := deterministic_tensorListProj L i
    have := deterministic_select L idx
    infer_instance

/-- For a list `L` of objects, a list `idx` of positions of `L` and a position `j` of
`idx.map L.get`, the position `idx.get j` of `L`, the entry `j` of `idx`. -/
def reidx {L : List C} (idx : List (Fin L.length)) (j : Fin (idx.map L.get).length) :
    Fin L.length :=
  idx.get (j.cast (List.length_map _))

omit [Category.{v, u} C] [MonoidalCategory C] [CopyDiscardCategory C] in
-- WITNESS: none (step of select_comp_select; a list identity)
/-- For a list `L` of objects, a list `idx` of positions of `L` and a list `jdx` of positions of
`idx.map L.get`, `(jdx.map (reidx idx)).map L.get = jdx.map (idx.map L.get).get`. -/
theorem map_reidx_map_get {L : List C} (idx : List (Fin L.length))
    (jdx : List (Fin (idx.map L.get).length)) :
    (jdx.map (reidx idx)).map L.get = jdx.map (idx.map L.get).get := by
  rw [List.map_map]
  exact List.map_congr_left fun j _ => by simp [reidx]

-- WITNESS: none (step of select_comp_select; witnessed through it)
/-- For a list `L` of objects of a copy-discard category, a list `idx` of positions of `L` and
a position `j` of `idx.map L.get`, projecting `select L idx` to its factor at `j` is projecting
`tensorList L` to its factor at `reidx idx j`, up to `eqToHom` of the equality of the two
factors. -/
theorem select_comp_tensorListProj (L : List C) : (idx : List (Fin L.length)) →
    (j : Fin (idx.map L.get).length) →
    select L idx ≫ tensorListProj (idx.map L.get) j =
      tensorListProj L (reidx idx j) ≫ eqToHom (by simp [reidx])
  | [], j => j.elim0
  | i :: idx, ⟨0, _⟩ => by
    have := deterministic_select L idx
    dsimp only [select, List.map, tensorListProj, tensorList, reidx]
    rw [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      Deterministic.discard_natural, comul_counit_hom_assoc, Iso.inv_hom_id]
    simp only [Category.comp_id]
    exact (Category.comp_id _).symm
  | i :: idx, ⟨j + 1, h⟩ => by
    have := deterministic_tensorListProj L i
    dsimp only [select, List.map, tensorListProj, tensorList, reidx]
    rw [← tensorHom_id, Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      Deterministic.discard_natural, counit_comul_hom_assoc, Iso.inv_hom_id_assoc,
      select_comp_tensorListProj L idx ⟨j, Nat.lt_of_succ_lt_succ h⟩]
    rfl

/-- For a list `L` of objects of a copy-discard category, a list `idx` of positions of `L` and
a list `jdx` of positions of `idx.map L.get`, selecting `idx` and then `jdx` is selecting
`jdx.map (reidx idx)`, up to `eqToHom` of the equality `map_reidx_map_get` of the object
lists. -/
theorem select_comp_select (L : List C) (idx : List (Fin L.length)) :
    (jdx : List (Fin (idx.map L.get).length)) →
    select L idx ≫ select (idx.map L.get) jdx =
      select L (jdx.map (reidx idx)) ≫ eqToHom (congrArg tensorList (map_reidx_map_get idx jdx))
  | [] => by
    have := deterministic_select L idx
    dsimp only [select, List.map]
    erw [Deterministic.discard_natural]
    simp only [eqToHom_refl]
    exact (Category.comp_id _).symm
  | j :: jdx => by
    have := deterministic_select L idx
    dsimp only [select, List.map, tensorList]
    rw [← Category.assoc, Deterministic.copy_natural, Category.assoc, tensorHom_comp_tensorHom,
      select_comp_tensorListProj, select_comp_select L idx jdx, ← tensorHom_comp_tensorHom]
    erw [eqToHom_tensorHom_eqToHom]
    rw [Category.assoc]

-- WITNESS: none (step of DisplaysCondIndepAt.reidx; witnessed through it)
/-- For a list `L` of objects of a copy-discard category, a list `idx` of positions of `L` and
a list `jdx` of positions of `idx.map L.get`, selecting `jdx.map (reidx idx)` is selecting
`idx` and then `jdx`, up to `eqToHom` of the equality `map_reidx_map_get` of the object
lists. -/
theorem select_map_reidx (L : List C) (idx : List (Fin L.length))
    (jdx : List (Fin (idx.map L.get).length)) :
    select L (jdx.map (reidx idx)) =
      select L idx ≫ select (idx.map L.get) jdx ≫
        eqToHom (congrArg tensorList (map_reidx_map_get idx jdx).symm) := by
  rw [reassoc_of% select_comp_select]
  simp

-- WITNESS: none (a restatement of the definition of `select` at one position)
/-- For a list `L` of objects of a copy-discard category and a position `i` of `L`,
`select L [i] = tensorListProj L i ≫ (ρ_ (L.get i)).inv`. -/
theorem select_singleton (L : List C) (i : Fin L.length) :
    select L [i] = tensorListProj L i ≫ (ρ_ (L.get i)).inv :=
  comul_counit_hom _

-- WITNESS: none (a structural identity of the copy of a tensor product)
/-- For objects `X` and `R` of a copy-discard category, copying `X ⊗ R` (at the copy-discard
structure of `X ⊗ R`) and projecting the second copy to `X` is
`(Δ[X] ▷ R) ≫ (α_ X X R).hom ≫ X ◁ (β_ X R).hom ≫ (α_ X R X).inv : X ⊗ R ⟶ (X ⊗ R) ⊗ X`. -/
theorem copy_whiskerLeft_fst (X R : C) :
    @ComonObj.comul C _ _ (X ⊗ R) (CopyDiscardCategory.comonObj (X ⊗ R)) ≫
        (X ⊗ R) ◁ (X ◁ ε[R] ≫ (ρ_ X).hom) =
      (Δ[X] ▷ R) ≫ (α_ X X R).hom ≫ X ◁ (β_ X R).hom ≫ (α_ X R X).inv := by
  have e : (X ⊗ R) ◁ (X ◁ ε[R] ≫ (ρ_ X).hom) =
      ((𝟙 X ⊗ₘ 𝟙 R) ⊗ₘ (𝟙 X ⊗ₘ ε[R])) ≫ ((X ⊗ R) ◁ (ρ_ X).hom) := by
    simp only [id_tensorHom, whiskerLeft_id, whiskerLeft_comp]
  rw [copy_tensor, e, Category.assoc, ← tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    comul_counit_hom]
  simp only [id_tensorHom_id, Category.comp_id, Category.id_comp, tensorμ]
  monoidal

-- WITNESS: none (a structural identity of the copy of a tensor product)
/-- For objects `X` and `R` and a morphism `q : X ⟶ Y` of a copy-discard category, copying
`X ⊗ R` (at the copy-discard structure of `X ⊗ R`) and applying to the second copy its
projection to `X` followed by `q` is
`(Δ[X] ▷ R) ≫ (α_ X X R).hom ≫ X ◁ (β_ X R).hom ≫ (α_ X R X).inv ≫ (X ⊗ R) ◁ q :
X ⊗ R ⟶ (X ⊗ R) ⊗ Y`. -/
@[reassoc]
theorem copy_whiskerLeft_fst_comp (X R : C) {Y : C} (q : X ⟶ Y) :
    @ComonObj.comul C _ _ (X ⊗ R) (CopyDiscardCategory.comonObj (X ⊗ R)) ≫
        (X ⊗ R) ◁ (X ◁ ε[R] ≫ (ρ_ X).hom ≫ q) =
      (Δ[X] ▷ R) ≫ (α_ X X R).hom ≫ X ◁ (β_ X R).hom ≫ (α_ X R X).inv ≫ (X ⊗ R) ◁ q := by
  rw [← Category.assoc (X ◁ ε[R]), whiskerLeft_comp, ← Category.assoc, copy_whiskerLeft_fst]
  simp only [Category.assoc]

-- WITNESS: none (a structural identity of the copy of a tensor product)
/-- For objects `X` and `R` of a copy-discard category, copying `X ⊗ R` (at the copy-discard
structure of `X ⊗ R`) and projecting the second copy to `R` is
`X ◁ Δ[R] ≫ (α_ X R R).inv : X ⊗ R ⟶ (X ⊗ R) ⊗ R`. -/
theorem copy_whiskerLeft_snd (X R : C) :
    @ComonObj.comul C _ _ (X ⊗ R) (CopyDiscardCategory.comonObj (X ⊗ R)) ≫
        (X ⊗ R) ◁ (ε[X] ▷ R ≫ (λ_ R).hom) =
      X ◁ Δ[R] ≫ (α_ X R R).inv := by
  have e : (X ⊗ R) ◁ (ε[X] ▷ R ≫ (λ_ R).hom) =
      ((𝟙 X ⊗ₘ 𝟙 R) ⊗ₘ (ε[X] ⊗ₘ 𝟙 R)) ≫ ((X ⊗ R) ◁ (λ_ R).hom) := by
    simp only [id_tensorHom, tensorHom_id, id_whiskerRight, whiskerLeft_comp]
  rw [copy_tensor, e, Category.assoc, ← tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    comul_counit_hom]
  simp only [id_tensorHom_id, Category.comp_id, Category.id_comp, tensorμ,
    braiding_tensorUnit_left]
  monoidal

-- WITNESS: none (a structural identity of the copy of a tensor product)
/-- For objects `X` and `R` and a morphism `p : R ⟶ Y` of a copy-discard category, copying
`X ⊗ R` (at the copy-discard structure of `X ⊗ R`) and applying to the second copy its
projection to `R` followed by `p` is `X ◁ (Δ[R] ≫ R ◁ p) ≫ (α_ X R Y).inv :
X ⊗ R ⟶ (X ⊗ R) ⊗ Y`. -/
@[reassoc]
theorem copy_whiskerLeft_snd_comp (X R : C) {Y : C} (p : R ⟶ Y) :
    @ComonObj.comul C _ _ (X ⊗ R) (CopyDiscardCategory.comonObj (X ⊗ R)) ≫
        (X ⊗ R) ◁ (ε[X] ▷ R ≫ (λ_ R).hom ≫ p) =
      X ◁ (Δ[R] ≫ R ◁ p) ≫ (α_ X R Y).inv := by
  rw [← Category.assoc (ε[X] ▷ R), whiskerLeft_comp, ← Category.assoc, copy_whiskerLeft_snd]
  monoidal

end CopyDiscardCategory

end CategoryTheory
