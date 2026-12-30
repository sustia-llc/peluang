/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.List.Nodup
public import Peluang.Markov.CopyPair
public import Peluang.Monoidal.TensorList

/-!
# The tensor of a list of wires, the selection of wires and the step of a box

For a type `W` of wires with an object `ob w` for each wire `w`, `wireTensor ob ws` is the tensor
of the objects of the wires of the list `ws`. In a copy-discard category, `posSel ob h` is the
marginal of `wireTensor ob ws` at the wires `vs`, for `h : ∀ v ∈ vs, v ∈ ws`, and `boxStep ob f`
copies `wireTensor ob ws` and applies `f : wireTensor ob ws ⟶ wireTensor ob us` to the second
copy.

## Main definitions

* `MonoidalCategory.wireTensor` - the tensor of the objects of a list of wires.
* `MonoidalCategory.wireAppend` - `wireTensor ob (ws ++ us) ≅ wireTensor ob ws ⊗ wireTensor ob us`.
* `CopyDiscardCategory.projFst`, `CopyDiscardCategory.projSnd` - the two projections of `X ⊗ Y`.
* `CopyDiscardCategory.selectAt` - `select` at a list of positions of a list of wires, with the
  selected wires named by an equation.
* `CopyDiscardCategory.posSel` - `selectAt` at the first positions of given wires.
* `CopyDiscardCategory.boxStep` - a copy of the wires `ws` beside a morphism to the wires `us`.

## Main results

* `CopyDiscardCategory.posSel_comp_posSel` - from a list with no repeats, two selections compose
  to one.
* `CopyDiscardCategory.posSel_comp_posSel_of_mem` - the same from any list, repeats allowed.
* `CopyDiscardCategory.posSel_comp_boxStep` - a selection before a step is a selection after it.
* `CopyDiscardCategory.boxStep_comp_boxStep` - two steps that read the same list commute, up to
  the selection that reorders their outputs.
-/

@[expose] public section

universe v u

namespace CategoryTheory

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] {W : Type*} (ob : W → C)

/-- For an object `ob w` of a monoidal category for each wire `w`, the right-nested tensor of the
objects of a list `ws` of wires; `𝟙_ C` for the empty list. -/
abbrev wireTensor (ws : List W) : C := tensorList (ws.map ob)

/-- For lists `ws` and `us` of wires with objects in a monoidal category, the isomorphism
`wireTensor ob (ws ++ us) ≅ wireTensor ob ws ⊗ wireTensor ob us` built from left unitors and
associators. -/
def wireAppend : (ws us : List W) →
    (wireTensor ob (ws ++ us) ≅ wireTensor ob ws ⊗ wireTensor ob us)
  | [], us => (λ_ (wireTensor ob us)).symm
  | w :: ws, us => whiskerLeftIso (ob w) (wireAppend ws us) ≪≫
      (α_ (ob w) (wireTensor ob ws) (wireTensor ob us)).symm

-- WITNESS: none (relates `wireAppend` and `tensorListAppend`; an `eqToHom` identity)
/-- For lists `ws` and `us` of wires with objects in a monoidal category, `wireAppend ob ws us` is
`tensorListAppend (ws.map ob) (us.map ob)` after `eqToHom` of the equality `List.map_append` of
the object lists. -/
theorem wireAppend_hom_eq : (ws us : List W) →
    (wireAppend ob ws us).hom = eqToHom (congrArg tensorList List.map_append) ≫
      (tensorListAppend (ws.map ob) (us.map ob)).hom
  | [], us => (Category.id_comp _).symm
  | w :: ws, us => by
    have e : eqToHom (congrArg tensorList (List.map_append (f := ob) (l₁ := w :: ws) (l₂ := us))) =
        ob w ◁ eqToHom (congrArg tensorList (List.map_append (f := ob) (l₁ := ws) (l₂ := us))) := by
      rw [← id_tensorHom, ← eqToHom_refl _ rfl, eqToHom_tensorHom_eqToHom]
    rw [e]
    change ob w ◁ (wireAppend ob ws us).hom ≫ (α_ _ _ _).inv =
      _ ≫ ob w ◁ (tensorListAppend (ws.map ob) (us.map ob)).hom ≫ (α_ _ _ _).inv
    rw [wireAppend_hom_eq ws us, whiskerLeft_comp, Category.assoc]

-- WITNESS: none (step of the definition of `GsDiagram.Assignment.boxHom`; an equality of objects)
/-- For `obj : S → C` in a monoidal category, a type `tw w : S` of each wire `w`, and a list `ws`
of wires whose types are the list `l`, `wireTensor (obj ∘ tw) ws = wireTensor obj l`. -/
theorem wireTensor_comp {S : Type*} (obj : S → C) (tw : W → S) (ws : List W) (l : List S)
    (h : ws.map tw = l) : wireTensor (obj ∘ tw) ws = wireTensor obj l := by
  subst h
  simp [wireTensor]

end MonoidalCategory

namespace CopyDiscardCategory

open MonoidalCategory ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

/-! ### The two projections of a tensor product -/

/-- For objects `X`, `Y` of a copy-discard category, the projection `X ⊗ Y ⟶ X` that discards
`Y`. -/
def projFst (X Y : C) : X ⊗ Y ⟶ X := X ◁ ε[Y] ≫ (ρ_ X).hom

/-- For objects `X`, `Y` of a copy-discard category, the projection `X ⊗ Y ⟶ Y` that discards
`X`. -/
def projSnd (X Y : C) : X ⊗ Y ⟶ Y := ε[X] ▷ Y ≫ (λ_ Y).hom

/-- For objects `X`, `Y` of a copy-discard category, `projFst X Y` is deterministic. -/
instance deterministic_projFst (X Y : C) : Deterministic (projFst X Y) := by
  unfold projFst
  infer_instance

/-- For objects `X`, `Y` of a copy-discard category, `projSnd X Y` is deterministic. -/
instance deterministic_projSnd (X Y : C) : Deterministic (projSnd X Y) := by
  unfold projSnd
  infer_instance

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For objects `X`, `Y` of a copy-discard category, the pairing of the two projections of
`X ⊗ Y` is `𝟙 (X ⊗ Y)`. -/
theorem copyPair_projFst_projSnd (X Y : C) : copyPair (projFst X Y) (projSnd X Y) = 𝟙 (X ⊗ Y) :=
  copyPair_fst_snd X Y

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For `x : Z ⟶ P` and a deterministic `y : Z ⟶ Q` in a copy-discard category,
`copyPair x y ≫ projFst P Q = x`. -/
theorem copyPair_comp_projFst {Z P Q : C} (x : Z ⟶ P) (y : Z ⟶ Q) [Deterministic y] :
    copyPair x y ≫ projFst P Q = x := by
  rw [projFst, copyPair_comp_whiskerLeft_assoc, Deterministic.discard_natural, copyPair,
    tensorHom_def', Category.assoc, Category.assoc, rightUnitor_naturality,
    comul_counit_assoc, Iso.inv_hom_id_assoc]

-- WITNESS: none (step of interp_restrict; witnessed through it)
/-- For `x : Z ⟶ P` and `y : Z ⟶ Q` with `y ≫ ε[Q] = ε[Z]` in a copy-discard category,
`copyPair x y ≫ projFst P Q = x`. -/
theorem copyPair_comp_projFst_of_discard {Z P Q : C} (x : Z ⟶ P) (y : Z ⟶ Q)
    (hy : y ≫ ε[Q] = ε[Z]) : copyPair x y ≫ projFst P Q = x := by
  rw [projFst, copyPair_comp_whiskerLeft_assoc, hy, copyPair, tensorHom_def', Category.assoc,
    Category.assoc, rightUnitor_naturality, comul_counit_assoc, Iso.inv_hom_id_assoc]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a deterministic `x : Z ⟶ P` and `y : Z ⟶ Q` in a copy-discard category,
`copyPair x y ≫ projSnd P Q = y`. -/
theorem copyPair_comp_projSnd {Z P Q : C} (x : Z ⟶ P) (y : Z ⟶ Q) [Deterministic x] :
    copyPair x y ≫ projSnd P Q = y := by
  rw [projSnd, copyPair_comp_whiskerRight_assoc, Deterministic.discard_natural, copyPair,
    tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality,
    counit_comul_assoc, Iso.inv_hom_id_assoc]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For an object `X` and `k : Y ⟶ Z` in a copy-discard category,
`X ◁ k ≫ projSnd X Z = projSnd X Y ≫ k`. -/
theorem whiskerLeft_comp_projSnd (X : C) {Y Z : C} (k : Y ⟶ Z) :
    X ◁ k ≫ projSnd X Z = projSnd X Y ≫ k := by
  rw [projSnd, projSnd, whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For an object `X` and a deterministic `k : Y ⟶ Z` in a copy-discard category,
`X ◁ k ≫ projFst X Z = projFst X Y`. -/
theorem whiskerLeft_comp_projFst (X : C) {Y Z : C} (k : Y ⟶ Z) [Deterministic k] :
    X ◁ k ≫ projFst X Z = projFst X Y := by
  rw [projFst, projFst, ← whiskerLeft_comp_assoc, Deterministic.discard_natural]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For an object `Z` and `k : X ⟶ Y` in a copy-discard category,
`k ▷ Z ≫ projFst Y Z = projFst X Z ≫ k`. -/
theorem whiskerRight_comp_projFst (Z : C) {X Y : C} (k : X ⟶ Y) :
    k ▷ Z ≫ projFst Y Z = projFst X Z ≫ k := by
  rw [projFst, projFst, ← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For an object `Z` and a deterministic `k : X ⟶ Y` in a copy-discard category,
`k ▷ Z ≫ projSnd Y Z = projSnd X Z`. -/
theorem whiskerRight_comp_projSnd (Z : C) {X Y : C} (k : X ⟶ Y) [Deterministic k] :
    k ▷ Z ≫ projSnd Y Z = projSnd X Z := by
  rw [projSnd, projSnd, ← comp_whiskerRight_assoc, Deterministic.discard_natural]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For objects `X`, `Y`, `Z` of a copy-discard category,
`(α_ X Y Z).inv ≫ projFst (X ⊗ Y) Z = X ◁ projFst Y Z`. -/
theorem associator_inv_comp_projFst (X Y Z : C) :
    (α_ X Y Z).inv ≫ projFst (X ⊗ Y) Z = X ◁ projFst Y Z := by
  unfold projFst
  monoidal

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For objects `X`, `Y`, `Z` of a copy-discard category,
`(α_ X Y Z).inv ≫ projSnd (X ⊗ Y) Z = projSnd X (Y ⊗ Z) ≫ projSnd Y Z`. -/
theorem associator_inv_comp_projSnd (X Y Z : C) :
    (α_ X Y Z).inv ≫ projSnd (X ⊗ Y) Z = projSnd X (Y ⊗ Z) ≫ projSnd Y Z := by
  unfold projSnd
  rw [discard_tensor, tensorHom_def]
  monoidal

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For `g : V ⟶ X`, `x : V ⟶ P` and `y : V ⊗ X ⟶ Q` in a copy-discard category,
`copyPair (𝟙 V) g ≫ copyPair (projFst V X ≫ x) y = copyPair x (copyPair (𝟙 V) g ≫ y)`. -/
theorem copyPair_id_comp_copyPair_projFst {V X P Q : C} (g : V ⟶ X) (x : V ⟶ P)
    (y : V ⊗ X ⟶ Q) :
    copyPair (𝟙 V) g ≫ copyPair (projFst V X ≫ x) y = copyPair x (copyPair (𝟙 V) g ≫ y) :=
  comp_copyPair_of_peel (copyPair_id_comp_copy_comp_fst g) x y

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For `g : V ⟶ X`, `x : V ⟶ P` and `y : V ⊗ X ⟶ Q` in a copy-discard category,
`copyPair (𝟙 V) g ≫ copyPair y (projFst V X ≫ x) = copyPair (copyPair (𝟙 V) g ≫ y) x`. -/
theorem copyPair_id_comp_copyPair_projFst' {V X P Q : C} (g : V ⟶ X) (x : V ⟶ P)
    (y : V ⊗ X ⟶ Q) :
    copyPair (𝟙 V) g ≫ copyPair y (projFst V X ≫ x) = copyPair (copyPair (𝟙 V) g ≫ y) x :=
  comp_copyPair_of_peel' (copyPair_id_comp_copy_comp_fst g) x y

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For `x : S ⟶ X`, `y : S ⟶ Y` and `z : S ⟶ Z` in a copy-discard category,
`copyPair (copyPair x y) z` followed by the exchange of the last two factors of `(X ⊗ Y) ⊗ Z`,
written as a pairing of projections, is `copyPair (copyPair x z) y`. -/
theorem copyPair_copyPair_comp_swap {S X Y Z : C} (x : S ⟶ X) (y : S ⟶ Y) (z : S ⟶ Z) :
    copyPair (copyPair x y) z ≫ copyPair
        (copyPair (projFst (X ⊗ Y) Z ≫ projFst X Y) (projSnd (X ⊗ Y) Z))
        (projFst (X ⊗ Y) Z ≫ projSnd X Y) =
      copyPair (copyPair x z) y := by
  have e : copyPair (copyPair (projFst (X ⊗ Y) Z ≫ projFst X Y) (projSnd (X ⊗ Y) Z))
      (projFst (X ⊗ Y) Z ≫ projSnd X Y) =
      (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv := by
    rw [← Category.id_comp ((α_ X Y Z).hom ≫ _), ← copyPair_projFst_projSnd (X ⊗ Y) Z,
      ← Category.comp_id (projFst (X ⊗ Y) Z), ← copyPair_projFst_projSnd X Y, comp_copyPair,
      copyPair_assoc_assoc, copyPair_comp_whiskerLeft_assoc, copyPair_comp_braiding,
      copyPair_assoc_inv, ← comp_copyPair, copyPair_projFst_projSnd, Category.comp_id]
  rw [e, copyPair_assoc_assoc, copyPair_comp_whiskerLeft_assoc, copyPair_comp_braiding,
    copyPair_assoc_inv]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a deterministic `f : X ⟶ Y` in a copy-discard category and an equality `h : Y = Z` of
objects, `f ≫ eqToHom h` is deterministic. -/
theorem deterministic_comp_eqToHom {X Y Z : C} (f : X ⟶ Y) [hf : Deterministic f] (h : Y = Z) :
    Deterministic (f ≫ eqToHom h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact hf

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_right; witnessed through it)
/-- For `x : V ⟶ P` and `y : V ⊗ X ⟶ Q` in a copy-discard category,
`copyPair (projFst V X ≫ x) y = Δ[V] ▷ X ≫ (α_ V V X).hom ≫ (x ⊗ₘ y)`. -/
theorem copyPair_projFst_comp {V X P Q : C} (x : V ⟶ P) (y : V ⊗ X ⟶ Q) :
    copyPair (projFst V X ≫ x) y = Δ[V] ▷ X ≫ (α_ V V X).hom ≫ (x ⊗ₘ y) := by
  have e : (projFst V X ≫ x) ⊗ₘ y = (projFst V X) ▷ (V ⊗ X) ≫ (x ⊗ₘ y) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  unfold copyPair
  rw [e]
  unfold projFst
  rw [reassoc_of% copy_comp_fst_whiskerRight]

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_left; witnessed through it)
/-- For objects `X`, `Y` of a copy-discard category, the braiding `(β_ X Y).hom` is the pairing of
`projSnd X Y` and `projFst X Y`. -/
theorem braiding_hom_eq_copyPair (X Y : C) :
    (β_ X Y).hom = copyPair (projSnd X Y) (projFst X Y) := by
  rw [← copyPair_comp_braiding, copyPair_projFst_projSnd, Category.id_comp]

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_left; witnessed through it)
/-- For objects `X`, `Y` of a copy-discard category,
`(β_ X Y).hom ≫ projFst Y X = projSnd X Y`. -/
theorem braiding_hom_comp_projFst (X Y : C) : (β_ X Y).hom ≫ projFst Y X = projSnd X Y := by
  rw [braiding_hom_eq_copyPair, copyPair_comp_projFst]

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_left; witnessed through it)
/-- For objects `X`, `Y` of a copy-discard category,
`(β_ X Y).hom ≫ projSnd Y X = projFst X Y`. -/
theorem braiding_hom_comp_projSnd (X Y : C) : (β_ X Y).hom ≫ projSnd Y X = projFst X Y := by
  rw [braiding_hom_eq_copyPair, copyPair_comp_projSnd]

-- WITNESS: none (step of displaysCondIndepAsym_boxStep_sel3W_left; witnessed through it)
/-- For `g : V ⟶ X`, `x : V ⟶ P` and `y : X ⊗ V ⟶ Q` in a copy-discard category,
`copyPair g (𝟙 V) ≫ copyPair y (projSnd X V ≫ x) = copyPair (copyPair g (𝟙 V) ≫ y) x`. -/
theorem copyPair_id_right_comp_copyPair_projSnd {V X P Q : C} (g : V ⟶ X) (x : V ⟶ P)
    (y : X ⊗ V ⟶ Q) :
    copyPair g (𝟙 V) ≫ copyPair y (projSnd X V ≫ x) = copyPair (copyPair g (𝟙 V) ≫ y) x := by
  rw [← copyPair_comp_braiding (𝟙 V) g, Category.assoc, comp_copyPair (β_ V X).hom,
    reassoc_of% braiding_hom_comp_projSnd, copyPair_id_comp_copyPair_projFst']
  simp only [Category.assoc]

-- WITNESS: none (step of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- For `f : V ⟶ U`, `u : U ⟶ P` and `v : U ⟶ Q` in a copy-discard category,
`copyPair (𝟙 V) f ≫ copyPair (projSnd V U ≫ u) (copyPair (projFst V U) (projSnd V U ≫ v))` equals
`copyPair (𝟙 V) (f ≫ copyPair u v) ≫ (tensorLeftComm V P Q).hom`. -/
@[reassoc]
theorem copyPair_id_comp_copyPair_projSnd_projFst {V U P Q : C} (f : V ⟶ U) (u : U ⟶ P)
    (v : U ⟶ Q) :
    copyPair (𝟙 V) f ≫ copyPair (projSnd V U ≫ u) (copyPair (projFst V U) (projSnd V U ≫ v)) =
      copyPair (𝟙 V) (f ≫ copyPair u v) ≫ (tensorLeftComm V P Q).hom := by
  have h := copyPair_id_comp_copyPair_projFst f (𝟙 V) (projSnd V U ≫ copyPair u v)
  rw [Category.comp_id, ← Category.assoc (copyPair (𝟙 V) f) (projSnd V U), copyPair_comp_projSnd,
    comp_copyPair (projSnd V U) u v] at h
  rw [← h, Category.assoc, copyPair_comp_tensorLeftComm]

-- WITNESS: none (step of displaysCondIndepAsym_interp_oneBox_iff; witnessed through it)
/-- For an isomorphism `w : T ≅ V ⊗ U` with `w.hom` deterministic, `f : V ⟶ U`, `u : U ⟶ P`,
`v : U ⟶ Q` and `k : V ⊗ Q ⟶ R` in a copy-discard category, `copyPair (𝟙 V) f ≫ w.inv` followed
by the pairing of `w.hom ≫ projSnd V U ≫ u` with the pairing of
`copyPair (w.hom ≫ projFst V U) (w.hom ≫ projSnd V U ≫ v) ≫ k` and `ε[T]` equals
`copyPair (𝟙 V) (f ≫ copyPair u v) ≫ (tensorLeftComm V P Q).hom ≫ P ◁ (k ≫ (ρ_ R).inv)`. -/
theorem copyPair_id_comp_inv_comp_copyPair {V U T P Q R : C} (w : T ≅ V ⊗ U)
    [Deterministic w.hom] (f : V ⟶ U) (u : U ⟶ P) (v : U ⟶ Q) (k : V ⊗ Q ⟶ R) :
    (copyPair (𝟙 V) f ≫ w.inv) ≫ copyPair (w.hom ≫ projSnd V U ≫ u)
        (copyPair (copyPair (w.hom ≫ projFst V U) (w.hom ≫ projSnd V U ≫ v) ≫ k) ε[T]) =
      copyPair (𝟙 V) (f ≫ copyPair u v) ≫ (tensorLeftComm V P Q).hom ≫
        P ◁ (k ≫ (ρ_ R).inv) := by
  rw [copyPair_discard, Category.assoc (copyPair _ _) k,
    ← copyPair_comp_whiskerLeft _ _ (k ≫ (ρ_ R).inv), ← comp_copyPair w.hom (projFst V U),
    ← comp_copyPair w.hom (projSnd V U ≫ u)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [copyPair_id_comp_copyPair_projSnd_projFst_assoc]

/-! ### The selection at a list of positions of a list of wires -/

section Wires

variable {W : Type*} (ob : W → C)

/-- For a list `ws` of wires with objects in a copy-discard category and a position `i` of `ws`
that holds the wire `w`, the projection `wireTensor ob ws ⟶ ob w` that discards every factor
other than the one at `i`. -/
def projAt {ws : List W} (i : Fin ws.length) {w : W} (h : ws.get i = w) :
    wireTensor ob ws ⟶ ob w :=
  tensorListProj (ws.map ob) (i.cast (List.length_map ob).symm) ≫ eqToHom (by simp [← h])

/-- For a list `ws` of wires with objects in a copy-discard category and a list `idx` of positions
of `ws` that hold the wires `vs`, the marginal `select` of `wireTensor ob ws` at `idx`, as a
morphism to `wireTensor ob vs`. -/
def selectAt {ws vs : List W} (idx : List (Fin ws.length)) (h : idx.map ws.get = vs) :
    wireTensor ob ws ⟶ wireTensor ob vs :=
  select (ws.map ob) (idx.map (Fin.cast (List.length_map ob).symm)) ≫
    eqToHom (congrArg tensorList (by simp [← h]))

/-- For a position `i` of a list of wires with objects in a copy-discard category, `projAt ob i h`
is deterministic. -/
instance deterministic_projAt {ws : List W} (i : Fin ws.length) {w : W} (h : ws.get i = w) :
    Deterministic (projAt ob i h) :=
  have := deterministic_tensorListProj (ws.map ob) (i.cast (List.length_map ob).symm)
  deterministic_comp_eqToHom _ _

/-- For a list `idx` of positions of a list of wires with objects in a copy-discard category,
`selectAt ob idx h` is deterministic. -/
instance deterministic_selectAt {ws vs : List W} (idx : List (Fin ws.length))
    (h : idx.map ws.get = vs) : Deterministic (selectAt ob idx h) :=
  have := deterministic_select (ws.map ob) (idx.map (Fin.cast (List.length_map ob).symm))
  deterministic_comp_eqToHom _ _

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a list `ws` of wires with objects in a copy-discard category, the selection at no position
is the discard of `wireTensor ob ws`. -/
theorem selectAt_nil {ws : List W} (h : ([] : List (Fin ws.length)).map ws.get = []) :
    selectAt ob [] h = ε[wireTensor ob ws] :=
  Category.comp_id _

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a list `ws` of wires with objects in a copy-discard category, the selection at the
positions `i :: idx` is the pairing of the projection at `i` and the selection at `idx`. -/
theorem selectAt_cons {ws vs : List W} {w : W} (i : Fin ws.length) (idx : List (Fin ws.length))
    (h : (i :: idx).map ws.get = w :: vs) :
    selectAt ob (i :: idx) h =
      copyPair (projAt ob i (List.cons.inj h).1) (selectAt ob idx (List.cons.inj h).2) := by
  unfold selectAt projAt copyPair
  rw [← tensorHom_comp_tensorHom, eqToHom_tensorHom_eqToHom, ← Category.assoc]
  rfl

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a wire `w` and a list `ws` of wires with objects in a copy-discard category, the projection
of `w :: ws` at position `0` is `projFst (ob w) (wireTensor ob ws)`. -/
theorem projAt_zero {w : W} {ws : List W} (h : (w :: ws).get ⟨0, Nat.succ_pos _⟩ = w) :
    projAt ob _ h = projFst (ob w) (wireTensor ob ws) :=
  Category.comp_id _

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a wire `w` and a list `ws` of wires with objects in a copy-discard category, the projection
of `w :: ws` at position `i + 1` is `projSnd (ob w) (wireTensor ob ws)` followed by the projection
of `ws` at position `i`. -/
theorem projAt_succ {w w' : W} {ws : List W} (i : ℕ) (hi : i + 1 < (w :: ws).length)
    (h : (w :: ws).get ⟨i + 1, hi⟩ = w') :
    projAt ob _ h = projSnd (ob w) (wireTensor ob ws) ≫
      projAt ob (ws := ws) ⟨i, Nat.lt_of_succ_lt_succ hi⟩ h := by
  unfold projAt projSnd
  simp only [Category.assoc]
  change (_ ≫ _ ≫ _) ≫ _ = _
  simp only [Category.assoc]
  rfl

/-- For lists `ws` and `us` of wires with objects in a copy-discard category,
`(wireAppend ob ws us).hom` is deterministic. -/
instance deterministic_wireAppend_hom : (ws us : List W) →
    Deterministic (wireAppend ob ws us).hom
  | [], us => (inferInstance : Deterministic (λ_ (wireTensor ob us)).inv)
  | w :: ws, us => by
    have := deterministic_wireAppend_hom ws us
    have key {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [Deterministic f] [Deterministic g] :
        Deterministic (f ≫ g) := inferInstance
    exact key (ob w ◁ (wireAppend ob ws us).hom)
      (α_ (ob w) (wireTensor ob ws) (wireTensor ob us)).inv

/-- For lists `ws` and `us` of wires with objects in a copy-discard category,
`(wireAppend ob ws us).inv` is deterministic. -/
instance deterministic_wireAppend_inv : (ws us : List W) →
    Deterministic (wireAppend ob ws us).inv
  | [], us => (inferInstance : Deterministic (λ_ (wireTensor ob us)).hom)
  | w :: ws, us => by
    have := deterministic_wireAppend_inv ws us
    have key {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [Deterministic f] [Deterministic g] :
        Deterministic (f ≫ g) := inferInstance
    exact key (α_ (ob w) (wireTensor ob ws) (wireTensor ob us)).hom
      (ob w ◁ (wireAppend ob ws us).inv)

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For lists `ws` and `us` of wires with objects in a copy-discard category and a position `i` of
`ws`, the projection of `ws ++ us` at `i` is the projection of `wireTensor ob ws` at `i` on the
first factor of `wireAppend`. -/
theorem projAt_append_left : (ws us : List W) → (i : Fin ws.length) →
    (i' : Fin (ws ++ us).length) → (i'.val = i.val) → {w : W} → (h : ws.get i = w) →
    (h' : (ws ++ us).get i' = w) →
    projAt ob i' h' = ((wireAppend ob ws us).hom ≫ projFst _ _) ≫ projAt ob i h
  | [], _, i, _, _, _, _, _ => i.elim0
  | w :: ws, us, ⟨0, _⟩, ⟨0, _⟩, _, _, h, h' => by
    subst h
    change projAt ob (ws := w :: (ws ++ us)) (w := w) ⟨0, _⟩ rfl =
      ((ob w ◁ (wireAppend ob ws us).hom ≫ (α_ _ _ _).inv) ≫ projFst _ _) ≫
        projAt ob (ws := w :: ws) (w := w) ⟨0, _⟩ rfl
    rw [projAt_zero, projAt_zero, Category.assoc, Category.assoc,
      reassoc_of% associator_inv_comp_projFst, whiskerLeft_comp_projFst, whiskerLeft_comp_projFst]
  | w :: ws, us, ⟨i + 1, hi⟩, ⟨i' + 1, hi'⟩, e, _, h, h' => by
    change projAt ob (ws := w :: (ws ++ us)) ⟨i' + 1, _⟩ h' =
      ((ob w ◁ (wireAppend ob ws us).hom ≫ (α_ _ _ _).inv) ≫ projFst _ _) ≫ _
    rw [projAt_succ, projAt_succ, Category.assoc, Category.assoc,
      reassoc_of% associator_inv_comp_projFst, reassoc_of% whiskerLeft_comp_projSnd,
      reassoc_of% whiskerLeft_comp_projSnd,
      projAt_append_left ws us ⟨i, Nat.lt_of_succ_lt_succ hi⟩ _ (Nat.succ.inj e) h h',
      Category.assoc]
    rfl

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For lists `ws` and `us` of wires with objects in a copy-discard category and a position `i` of
`us`, the projection of `ws ++ us` at `ws.length + i` is the projection of `wireTensor ob us` at
`i` on the second factor of `wireAppend`. -/
theorem projAt_append_right : (ws us : List W) → (i : Fin us.length) →
    (i' : Fin (ws ++ us).length) → (i'.val = ws.length + i.val) → {w : W} → (h : us.get i = w) →
    (h' : (ws ++ us).get i' = w) →
    projAt ob i' h' = ((wireAppend ob ws us).hom ≫ projSnd _ _) ≫ projAt ob i h
  | [], us, i, i', e, _, h, h' => by
    obtain rfl : i' = i := Fin.ext (by simpa using e)
    change _ = ((λ_ _).inv ≫ projSnd _ _) ≫ _
    rw [projSnd, discard_unit, id_whiskerRight, Category.id_comp, Iso.inv_hom_id, Category.id_comp]
  | w :: ws, us, i, ⟨0, _⟩, e, _, _, _ => by simp at e; omega
  | w :: ws, us, i, ⟨i' + 1, hi'⟩, e, _, h, h' => by
    change projAt ob (ws := w :: (ws ++ us)) ⟨i' + 1, _⟩ h' =
      ((ob w ◁ (wireAppend ob ws us).hom ≫ (α_ _ _ _).inv) ≫ projSnd _ _) ≫ _
    rw [projAt_succ, Category.assoc, Category.assoc,
      reassoc_of% associator_inv_comp_projSnd, reassoc_of% whiskerLeft_comp_projSnd,
      projAt_append_right ws us i _ (by simp at e ⊢; omega) h h', Category.assoc]
    rfl

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For lists `ws` and `ws'` of wires with objects in a copy-discard category and a deterministic
`p : wireTensor ob ws ⟶ wireTensor ob ws'` such that `p` followed by the projection at any
position of `ws'` is the projection at each position of `ws` that holds the same wire, `p`
followed by a selection from `ws'` is each selection of the same wires from `ws`. -/
theorem selectAt_eq_comp {ws ws' : List W} (p : wireTensor ob ws ⟶ wireTensor ob ws')
    [Deterministic p]
    (hp : ∀ (i : Fin ws.length) (i' : Fin ws'.length) (w : W) (h : ws.get i = w)
      (h' : ws'.get i' = w), projAt ob i h = p ≫ projAt ob i' h') :
    (vs : List W) → (idx : List (Fin ws.length)) → (idx' : List (Fin ws'.length)) →
    (h : idx.map ws.get = vs) → (h' : idx'.map ws'.get = vs) →
    selectAt ob idx h = p ≫ selectAt ob idx' h'
  | [], [], [], h, h' => by
    rw [selectAt_nil, selectAt_nil, Deterministic.discard_natural]
  | v :: vs, i :: idx, i' :: idx', h, h' => by
    rw [selectAt_cons, selectAt_cons, comp_copyPair,
      hp i i' v (List.cons.inj h).1 (List.cons.inj h').1,
      selectAt_eq_comp p hp vs idx idx' (List.cons.inj h).2 (List.cons.inj h').2]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a list of wires with no repeats, with objects in a copy-discard category, the projections
at two positions that hold one wire are equal. -/
theorem projAt_congr {ws : List W} (hn : ws.Nodup) {i i' : Fin ws.length} {w : W}
    (h : ws.get i = w) (h' : ws.get i' = w) : projAt ob i h = projAt ob i' h' := by
  obtain rfl := List.nodup_iff_injective_get.1 hn (h.trans h'.symm)
  rfl

-- WITNESS: none (step of displaysCondIndepAt_interp_twoBox; witnessed through it)
/-- For a list of wires with no repeats, with objects in a copy-discard category, the selections
at two lists of positions that hold the same wires are equal. -/
theorem selectAt_congr {ws vs : List W} (hn : ws.Nodup) {idx idx' : List (Fin ws.length)}
    (h : idx.map ws.get = vs) (h' : idx'.map ws.get = vs) :
    selectAt ob idx h = selectAt ob idx' h' := by
  obtain rfl := List.map_injective_iff.2 (List.nodup_iff_injective_get.1 hn) (h.trans h'.symm)
  rfl

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a list `ws` of wires with no repeats, with objects in a copy-discard category, a selection
of the wires `vs` followed by the projection at a position of `vs` is the projection of `ws` at
each position that holds the same wire. -/
theorem selectAt_comp_projAt {ws : List W} (hn : ws.Nodup) : (vs : List W) →
    (idx : List (Fin ws.length)) → (h : idx.map ws.get = vs) → (i : Fin ws.length) →
    (j : Fin vs.length) → (w : W) → (hi : ws.get i = w) → (hj : vs.get j = w) →
    projAt ob i hi = selectAt ob idx h ≫ projAt ob j hj
  | [], _, _, _, j, _, _, _ => j.elim0
  | v :: vs, k :: idx, h, i, ⟨0, _⟩, w, hi, hj => by
    obtain rfl : v = w := hj
    rw [projAt_zero, selectAt_cons, copyPair_comp_projFst]
    exact projAt_congr ob hn _ _
  | v :: vs, k :: idx, h, i, ⟨j + 1, hj'⟩, w, hi, hj => by
    rw [projAt_succ, selectAt_cons, ← Category.assoc, copyPair_comp_projSnd]
    exact selectAt_comp_projAt hn vs idx _ i _ w hi hj

/-! ### The step that appends new wires -/

/-- For lists `ws` and `us` of wires with objects in a copy-discard category and
`f : wireTensor ob ws ⟶ wireTensor ob us`, the morphism
`wireTensor ob ws ⟶ wireTensor ob (ws ++ us)` that copies `wireTensor ob ws` and applies `f` to
the second copy. -/
def boxStep {ws us : List W} (f : wireTensor ob ws ⟶ wireTensor ob us) :
    wireTensor ob ws ⟶ wireTensor ob (ws ++ us) :=
  copyPair (𝟙 _) f ≫ (wireAppend ob ws us).inv

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For `f : wireTensor ob ws ⟶ wireTensor ob us` and `x : wireTensor ob ws ⟶ P` in a copy-discard
category, and `y` out of `wireTensor ob (ws ++ us)`, the step of `f` followed by the pairing of
`x` on the wires `ws` with `y` is `copyPair x (boxStep ob f ≫ y)`. -/
theorem boxStep_comp_copyPair {ws us : List W} {P Q : C}
    (f : wireTensor ob ws ⟶ wireTensor ob us) (x : wireTensor ob ws ⟶ P)
    (y : wireTensor ob (ws ++ us) ⟶ Q) :
    boxStep ob f ≫ copyPair ((wireAppend ob ws us).hom ≫ projFst _ _ ≫ x) y =
      copyPair x (boxStep ob f ≫ y) := by
  rw [boxStep, Category.assoc, comp_copyPair, Iso.inv_hom_id_assoc,
    copyPair_id_comp_copyPair_projFst, Category.assoc]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For `f : wireTensor ob ws ⟶ wireTensor ob us` and `x : wireTensor ob ws ⟶ P` in a copy-discard
category, and `y` out of `wireTensor ob (ws ++ us)`, the step of `f` followed by the pairing of
`y` with `x` on the wires `ws` is `copyPair (boxStep ob f ≫ y) x`. -/
theorem boxStep_comp_copyPair' {ws us : List W} {P Q : C}
    (f : wireTensor ob ws ⟶ wireTensor ob us) (x : wireTensor ob ws ⟶ P)
    (y : wireTensor ob (ws ++ us) ⟶ Q) :
    boxStep ob f ≫ copyPair y ((wireAppend ob ws us).hom ≫ projFst _ _ ≫ x) =
      copyPair (boxStep ob f ≫ y) x := by
  rw [boxStep, Category.assoc, comp_copyPair, Iso.inv_hom_id_assoc,
    copyPair_id_comp_copyPair_projFst', Category.assoc]

/-! ### The selection of given wires -/

variable [DecidableEq W]

/-- For lists `ws` and `vs` of wires with every wire of `vs` in `ws`, the positions in `ws` of the
first occurrences of the wires of `vs`, in the order of `vs`. -/
def wirePos (ws vs : List W) (h : ∀ v ∈ vs, v ∈ ws) : List (Fin ws.length) :=
  vs.pmap (fun v hv => ⟨ws.idxOf v, List.idxOf_lt_length_iff.2 hv⟩) h

-- WITNESS: none (step of the definition of `posSel`; a list identity)
/-- For lists `ws` and `vs` of wires with every wire of `vs` in `ws`, the entries of `ws` at the
positions `wirePos ws vs h` are `vs`. -/
theorem map_get_wirePos {ws vs : List W} (h : ∀ v ∈ vs, v ∈ ws) :
    (wirePos ws vs h).map ws.get = vs := by
  simp [wirePos, List.map_pmap]

/-- For lists `ws` and `vs` of wires with objects in a copy-discard category, with every wire of
`vs` in `ws`, the marginal `wireTensor ob ws ⟶ wireTensor ob vs` at the first occurrences in `ws`
of the wires of `vs`, in the order of `vs`, with repeats. -/
abbrev posSel {ws vs : List W} (h : ∀ v ∈ vs, v ∈ ws) : wireTensor ob ws ⟶ wireTensor ob vs :=
  selectAt ob (wirePos ws vs h) (map_get_wirePos h)

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a list `ws` of wires with no repeats, with objects in a copy-discard category, the
selection of wires `vs` of `ws` followed by the selection of wires `us` of `vs` is the selection
of `us` from `ws`. -/
theorem posSel_comp_posSel {ws vs us : List W} (hn : ws.Nodup) (h : ∀ v ∈ vs, v ∈ ws)
    (h' : ∀ v ∈ us, v ∈ vs) (h'' : ∀ v ∈ us, v ∈ ws) :
    posSel ob h ≫ posSel ob h' = posSel ob h'' :=
  (selectAt_eq_comp ob (posSel ob h)
    (fun i j w hi hj => selectAt_comp_projAt ob hn vs _ _ i j w hi hj) us _ _ _ _).symm

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a list `ws ++ us` of wires with no repeats, with objects in a copy-discard category, the
selection of wires `vs` of `ws` from `ws ++ us` is their selection from `ws` on the first factor
of `wireAppend`. -/
theorem posSel_append_left {ws us vs : List W} (hn : (ws ++ us).Nodup) (h : ∀ v ∈ vs, v ∈ ws)
    (h' : ∀ v ∈ vs, v ∈ ws ++ us) :
    posSel ob h' = (wireAppend ob ws us).hom ≫ projFst _ _ ≫ posSel ob h := by
  rw [← Category.assoc]
  refine selectAt_eq_comp ob _ (fun i i' w hi hi' => ?_) vs _ _ _ _
  have e : (ws ++ us).get ⟨i'.val, by simp; omega⟩ = w := by simpa using hi'
  rw [projAt_congr ob hn hi e]
  exact projAt_append_left ob ws us i' _ rfl hi' e

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a list `ws ++ us` of wires with no repeats, with objects in a copy-discard category, the
selection of wires `vs` of `us` from `ws ++ us` is their selection from `us` on the second factor
of `wireAppend`. -/
theorem posSel_append_right {ws us vs : List W} (hn : (ws ++ us).Nodup) (h : ∀ v ∈ vs, v ∈ us)
    (h' : ∀ v ∈ vs, v ∈ ws ++ us) :
    posSel ob h' = (wireAppend ob ws us).hom ≫ projSnd _ _ ≫ posSel ob h := by
  rw [← Category.assoc]
  refine selectAt_eq_comp ob _ (fun i i' w hi hi' => ?_) vs _ _ _ _
  have e : (ws ++ us).get ⟨ws.length + i'.val, by simp⟩ = w := by simpa using hi'
  rw [projAt_congr ob hn hi e]
  exact projAt_append_right ob ws us i' _ rfl hi' e

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For a list `ws` of wires with no repeats, with objects in a copy-discard category, the
selection of all of `ws` from `ws` is the identity. -/
theorem posSel_self : (ws : List W) → (hn : ws.Nodup) → (h : ∀ v ∈ ws, v ∈ ws) →
    posSel ob h = 𝟙 (wireTensor ob ws)
  | [], _, _ => (selectAt_nil ob _).trans discard_unit
  | w :: ws, hn, h => by
    have h₂ : ∀ v ∈ ws, v ∈ w :: ws := fun v hv => List.mem_cons_of_mem w hv
    have e₁ : posSel ob h =
        copyPair (projAt ob (ws := w :: ws) ⟨0, Nat.succ_pos _⟩ rfl) (posSel ob h₂) := by
      refine (selectAt_cons ob _ _ _).trans ?_
      congr 1
      exact projAt_congr ob hn _ _
    have e₂ : posSel ob h₂ = projSnd (ob w) (wireTensor ob ws) ≫ posSel ob (fun _ => id) := by
      refine selectAt_eq_comp ob _ (fun i i' w' hi hi' => ?_) ws _ _ _ _
      rw [projAt_congr ob hn hi (i' := ⟨i'.val + 1, by simp⟩) hi', projAt_succ]
    rw [e₁, e₂, projAt_zero, posSel_self ws hn.of_cons, Category.comp_id]
    exact copyPair_projFst_projSnd _ _

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For lists `ws` and `vs ++ us` of wires with no repeats, with objects in a copy-discard category
and `vs ++ us` in `ws`, the selection of `vs ++ us` is the pairing of the selections of `vs` and
of `us`, followed by the inverse of `wireAppend`. -/
theorem posSel_append {ws vs us : List W} (hn : ws.Nodup) (hn' : (vs ++ us).Nodup)
    (h : ∀ v ∈ vs, v ∈ ws) (h' : ∀ v ∈ us, v ∈ ws) (h'' : ∀ v ∈ vs ++ us, v ∈ ws) :
    posSel ob h'' = copyPair (posSel ob h) (posSel ob h') ≫ (wireAppend ob vs us).inv := by
  have hl : ∀ v ∈ vs, v ∈ vs ++ us := fun v hv => List.mem_append_left _ hv
  have hr : ∀ v ∈ us, v ∈ vs ++ us := fun v hv => List.mem_append_right _ hv
  have e : (wireAppend ob vs us).hom = copyPair (posSel ob hl) (posSel ob hr) := by
    rw [posSel_append_left ob hn' (fun _ => id) hl, posSel_append_right ob hn' (fun _ => id) hr,
      posSel_self ob vs hn'.of_append_left, posSel_self ob us hn'.of_append_right,
      Category.comp_id, Category.comp_id, ← comp_copyPair, copyPair_projFst_projSnd,
      Category.comp_id]
  rw [← posSel_comp_posSel ob hn h'' hl h, ← posSel_comp_posSel ob hn h'' hr h',
    ← comp_copyPair, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For wires `ws'` of `ws` and new wires `us`, with objects in a copy-discard category and with no
repeats in `ws ++ us` and in `ws' ++ us`, the selection of `ws'` followed by the step of
`f : wireTensor ob ws' ⟶ wireTensor ob us` is the step from `ws` that reads `ws'`, followed by the
selection of `ws' ++ us`. -/
theorem posSel_comp_boxStep {ws ws' us : List W} (hn : (ws ++ us).Nodup)
    (hn' : (ws' ++ us).Nodup) (h : ∀ v ∈ ws', v ∈ ws) (h' : ∀ v ∈ ws' ++ us, v ∈ ws ++ us)
    (f : wireTensor ob ws' ⟶ wireTensor ob us) :
    posSel ob h ≫ boxStep ob f = boxStep ob (posSel ob h ≫ f) ≫ posSel ob h' := by
  rw [posSel_append ob hn hn' (fun v hv => List.mem_append_left _ (h v hv))
      (fun v hv => List.mem_append_right _ hv) h', posSel_append_left ob hn h,
    posSel_append_right ob hn (fun _ => id), reassoc_of% boxStep_comp_copyPair,
    posSel_self ob us hn.of_append_right, Category.comp_id, boxStep, boxStep,
    reassoc_of% comp_copyPair, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc,
    copyPair_comp_projSnd]

-- WITNESS: none (step of interpOrder_eq; witnessed through it)
/-- For wires `vs₁` and `vs₂` of `ws` and new wires `us₁` and `us₂`, with objects in a copy-discard
category and with no repeats in `(ws ++ us₁) ++ us₂` and in `(ws ++ us₂) ++ us₁`, the step of `f₁`
that reads `vs₁` followed by the step of `f₂` that reads `vs₂` is the step of `f₂` followed by the
step of `f₁` and the selection of `(ws ++ us₁) ++ us₂`. -/
theorem boxStep_comp_boxStep {ws us₁ us₂ vs₁ vs₂ : List W} (hn : ((ws ++ us₁) ++ us₂).Nodup)
    (hn' : ((ws ++ us₂) ++ us₁).Nodup) (h₁ : ∀ v ∈ vs₁, v ∈ ws) (h₂ : ∀ v ∈ vs₂, v ∈ ws)
    (h₁' : ∀ v ∈ vs₁, v ∈ ws ++ us₂) (h₂' : ∀ v ∈ vs₂, v ∈ ws ++ us₁)
    (h : ∀ v ∈ (ws ++ us₁) ++ us₂, v ∈ (ws ++ us₂) ++ us₁)
    (f₁ : wireTensor ob vs₁ ⟶ wireTensor ob us₁) (f₂ : wireTensor ob vs₂ ⟶ wireTensor ob us₂) :
    boxStep ob (posSel ob h₁ ≫ f₁) ≫ boxStep ob (posSel ob h₂' ≫ f₂) =
      boxStep ob (posSel ob h₂ ≫ f₂) ≫ boxStep ob (posSel ob h₁' ≫ f₁) ≫ posSel ob h := by
  have key {us₁ us₂ vs₂ : List W} (hn : (ws ++ us₁).Nodup) (h₂ : ∀ v ∈ vs₂, v ∈ ws)
      (h₂' : ∀ v ∈ vs₂, v ∈ ws ++ us₁) (g : wireTensor ob ws ⟶ wireTensor ob us₁)
      (f₂ : wireTensor ob vs₂ ⟶ wireTensor ob us₂) :
      boxStep ob g ≫ boxStep ob (posSel ob h₂' ≫ f₂) =
        copyPair (copyPair (𝟙 _) g) (posSel ob h₂ ≫ f₂) ≫ (wireAppend ob ws us₁).inv ▷ _ ≫
          (wireAppend ob (ws ++ us₁) us₂).inv := by
    rw [boxStep.eq_1 ob (posSel ob h₂' ≫ f₂), posSel_append_left ob hn h₂ h₂', Category.assoc,
      Category.assoc, reassoc_of% boxStep_comp_copyPair', Category.comp_id, boxStep,
      copyPair_comp_whiskerRight_assoc]
  have hl : ∀ v ∈ ws ++ us₁, v ∈ (ws ++ us₂) ++ us₁ := fun v hv =>
    h v (List.mem_append_left _ hv)
  have hr : ∀ v ∈ us₂, v ∈ (ws ++ us₂) ++ us₁ := fun v hv => h v (List.mem_append_right _ hv)
  have hs : posSel ob h = (wireAppend ob (ws ++ us₂) us₁).hom ≫
      (wireAppend ob ws us₂).hom ▷ _ ≫ copyPair
        (copyPair (projFst _ _ ≫ projFst _ _) (projSnd _ _)) (projFst _ _ ≫ projSnd _ _) ≫
      (wireAppend ob ws us₁).inv ▷ _ ≫ (wireAppend ob (ws ++ us₁) us₂).inv := by
    have hw : ∀ v ∈ ws, v ∈ ws ++ us₂ := fun v hv => List.mem_append_left _ hv
    have hw' : ∀ v ∈ us₂, v ∈ ws ++ us₂ := fun v hv => List.mem_append_right _ hv
    rw [posSel_append ob hn' hn hl hr, posSel_append ob hn' hn.of_append_left
        (fun v hv => List.mem_append_left _ (hw v hv)) (fun v hv => List.mem_append_right _ hv) hl,
      posSel_append_left ob hn' hw, posSel_append_left ob hn' hw',
      posSel_append_left ob hn'.of_append_left (fun _ => id) hw,
      posSel_append_right ob hn'.of_append_left (fun _ => id) hw',
      posSel_append_right ob hn' (fun _ => id), posSel_self ob ws hn'.of_append_left.of_append_left,
      posSel_self ob us₁ hn'.of_append_right, posSel_self ob us₂ hn'.of_append_left.of_append_right]
    have hp : (wireAppend ob (ws ++ us₂) us₁).hom ≫ (wireAppend ob ws us₂).hom ▷ _ ≫ copyPair
        (copyPair (projFst _ _ ≫ projFst _ _) (projSnd _ _)) (projFst _ _ ≫ projSnd _ _) =
        copyPair (copyPair ((wireAppend ob (ws ++ us₂) us₁).hom ≫ projFst _ _ ≫
          (wireAppend ob ws us₂).hom ≫ projFst _ _)
          ((wireAppend ob (ws ++ us₂) us₁).hom ≫ projSnd _ _))
          ((wireAppend ob (ws ++ us₂) us₁).hom ≫ projFst _ _ ≫
            (wireAppend ob ws us₂).hom ≫ projSnd _ _) := by
      simp only [comp_copyPair, reassoc_of% whiskerRight_comp_projFst, whiskerRight_comp_projSnd]
    rw [reassoc_of% hp, copyPair_comp_whiskerRight_assoc]
    simp only [Category.comp_id]
  rw [← Category.assoc (boxStep ob (posSel ob h₂ ≫ f₂)), key hn.of_append_left h₂,
    key hn'.of_append_left h₁, hs]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
  rw [reassoc_of% copyPair_copyPair_comp_swap]

-- WITNESS: none (step of displaysCondIndepAt_interp_twoBox; witnessed through it)
/-- For a list `ws` of wires with no repeats, with objects in a copy-discard category, the pairing
of the selections at any positions that hold the wires `xs`, `zs` and `ys` is the pairing of
`posSel` at `xs`, `zs` and `ys`. -/
theorem copyPair_selectAt_congr {ws xs zs ys : List W} (hn : ws.Nodup) (hx : ∀ v ∈ xs, v ∈ ws)
    (hz : ∀ v ∈ zs, v ∈ ws) (hy : ∀ v ∈ ys, v ∈ ws) (ix iz iy : List (Fin ws.length))
    (ex : ix.map ws.get = xs) (ez : iz.map ws.get = zs) (ey : iy.map ws.get = ys) :
    copyPair (selectAt ob ix ex) (copyPair (selectAt ob iz ez) (selectAt ob iy ey)) =
      copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy)) := by
  rw [selectAt_congr ob hn ex (map_get_wirePos hx), selectAt_congr ob hn ez (map_get_wirePos hz),
    selectAt_congr ob hn ey (map_get_wirePos hy)]

/-! ### The selection after a step, and selections with repeats -/

-- WITNESS: none (step of interp_restrict; witnessed through it)
/-- For wires `vs` of `ws` and new wires `us`, with objects in a copy-discard category and no
repeats in `ws ++ us`, and `g : wireTensor ob ws ⟶ wireTensor ob us` that commutes with discard, the
step of `g` followed by the selection of `vs` is the selection of `vs` from `ws`. -/
theorem boxStep_comp_posSel_of_discard {ws us vs : List W} (hn : (ws ++ us).Nodup)
    (g : wireTensor ob ws ⟶ wireTensor ob us) (hg : g ≫ ε[wireTensor ob us] = ε[wireTensor ob ws])
    (h : ∀ v ∈ vs, v ∈ ws) (h' : ∀ v ∈ vs, v ∈ ws ++ us) :
    boxStep ob g ≫ posSel ob h' = posSel ob h := by
  rw [posSel_append_left ob hn h h', boxStep, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, copyPair_comp_projFst_of_discard _ _ hg, Category.id_comp]

-- WITNESS: none (step of exists_dSeparates_not_displaysCondIndepAsym_interp; witnessed through it)
/-- For lists `ws` and `us` of wires with no repeats in `ws ++ us`, with objects in a copy-discard
category, the step of `f : wireTensor ob ws ⟶ wireTensor ob us` followed by the selection of `us` is
`f`. -/
theorem boxStep_comp_posSel_right {ws us : List W} (hn : (ws ++ us).Nodup)
    (f : wireTensor ob ws ⟶ wireTensor ob us) (h : ∀ v ∈ us, v ∈ ws ++ us) :
    boxStep ob f ≫ posSel ob h = f := by
  rw [posSel_append_right ob hn (fun _ => id), posSel_self ob us hn.of_append_right,
    Category.comp_id, boxStep, Category.assoc, Iso.inv_hom_id_assoc, copyPair_comp_projSnd]

-- WITNESS: none (step of IsCausalModel.displaysCondIndepAsym_interp; witnessed through it)
/-- For lists `ws` and `vs` of wires with objects in a copy-discard category, with `vs` in `ws`,
the selection of `vs` followed by the projection at the first occurrence in `vs` of a wire is the
projection at its first occurrence in `ws`. -/
theorem posSel_comp_projAt {ws : List W} {u : W} (i : Fin ws.length) (hi : i.val = ws.idxOf u)
    (ei : ws.get i = u) : (vs : List W) → (h : ∀ v ∈ vs, v ∈ ws) → (j : Fin vs.length) →
    (j.val = vs.idxOf u) → (ej : vs.get j = u) →
    projAt ob i ei = posSel ob h ≫ projAt ob j ej
  | [], _, j, _, _ => j.elim0
  | v :: vs, h, ⟨0, _⟩, _, ej => by
    obtain rfl : v = u := ej
    have e := selectAt_cons ob ⟨ws.idxOf v, List.idxOf_lt_length_iff.2 (h v List.mem_cons_self)⟩
      (wirePos ws vs fun w hw => h w (List.mem_cons_of_mem _ hw)) (map_get_wirePos h)
    obtain rfl : i = ⟨ws.idxOf v, List.idxOf_lt_length_iff.2 (h v List.mem_cons_self)⟩ := Fin.ext hi
    refine Eq.trans ?_ (congrArg (· ≫ _) e.symm)
    rw [projAt_zero, copyPair_comp_projFst]
  | v :: vs, h, ⟨j + 1, hj'⟩, hj, ej => by
    have hne : v ≠ u := by
      rintro rfl
      simp at hj
    have e := selectAt_cons ob ⟨ws.idxOf v, List.idxOf_lt_length_iff.2 (h v List.mem_cons_self)⟩
      (wirePos ws vs fun w hw => h w (List.mem_cons_of_mem _ hw)) (map_get_wirePos h)
    refine Eq.trans ?_ (congrArg (· ≫ _) e.symm)
    rw [projAt_succ, ← Category.assoc, copyPair_comp_projSnd]
    exact posSel_comp_projAt i hi ei vs _ _ (by simpa [List.idxOf_cons_ne _ hne] using hj) _

-- WITNESS: none (step of IsCausalModel.displaysCondIndepAsym_interp; witnessed through it)
/-- For lists `ws`, `vs` and `us` of wires with objects in a copy-discard category, with `vs` in
`ws` and `us` in `vs`, repeats allowed, the selection of `vs` followed by the selection of `us` is
the selection of `us` from `ws`. -/
theorem posSel_comp_posSel_of_mem {ws vs : List W} (h : ∀ v ∈ vs, v ∈ ws) : (us : List W) →
    (h' : ∀ v ∈ us, v ∈ vs) → (h'' : ∀ v ∈ us, v ∈ ws) →
    posSel ob h ≫ posSel ob h' = posSel ob h''
  | [], h', h'' => by
    have e : ∀ {l : List W} (hl : ∀ v ∈ ([] : List W), v ∈ l), posSel ob hl = ε[wireTensor ob l] :=
      fun _ => selectAt_nil ob _
    rw [e, e, Deterministic.discard_natural]
  | u :: us, h', h'' => by
    have e : ∀ {l : List W} (hl : ∀ v ∈ u :: us, v ∈ l), posSel ob hl =
        copyPair (projAt ob ⟨l.idxOf u, List.idxOf_lt_length_iff.2 (hl u List.mem_cons_self)⟩
          (by simp)) (posSel ob fun w hw => hl w (List.mem_cons_of_mem _ hw)) :=
      fun _ => selectAt_cons ob _ _ _
    have p := posSel_comp_projAt ob
      ⟨ws.idxOf u, List.idxOf_lt_length_iff.2 (h'' u List.mem_cons_self)⟩ rfl (by simp) vs h
      ⟨vs.idxOf u, List.idxOf_lt_length_iff.2 (h' u List.mem_cons_self)⟩ rfl (by simp)
    rw [e h', e h'', comp_copyPair, ← p, posSel_comp_posSel_of_mem h us]

end Wires

end CopyDiscardCategory

end CategoryTheory
