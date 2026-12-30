/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Peluang.Monoidal.WireList
import PeluangLint

/-!
# Tests for `Peluang.Monoidal.WireList`

`wireTensor`, `wireAppend`, `projFst`, `projSnd`, `projAt`, `selectAt`, `wirePos`, `posSel` and
`boxStep` unfold to their definitions by `rfl`, and `wirePos` at a list with a repeated wire gives
the first position. `Deterministic` of `projFst`, `projSnd`, `projAt`, `selectAt`, `posSel` and
both directions of `wireAppend` by instance search, at variables and at nested tensor objects, and
the failure of instance search at the composite `ob w ◁ (wireAppend ob ws us).hom ≫ (α_ _ _ _).inv`.
Each theorem of the file applied at variables.
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory ComonObj CopyDiscardCategory

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] {W : Type*} (ob : W → C)

example (ws : List W) : wireTensor ob ws = tensorList (ws.map ob) := rfl

example : wireTensor ob [] = 𝟙_ C := rfl

example (w : W) (ws : List W) : wireTensor ob (w :: ws) = ob w ⊗ wireTensor ob ws := rfl

example (us : List W) : wireAppend ob [] us = (λ_ (wireTensor ob us)).symm := rfl

example (w : W) (ws us : List W) :
    wireAppend ob (w :: ws) us = whiskerLeftIso (ob w) (wireAppend ob ws us) ≪≫
      (α_ (ob w) (wireTensor ob ws) (wireTensor ob us)).symm :=
  rfl

example (ws us : List W) :
    (wireAppend ob ws us).hom = eqToHom (congrArg tensorList List.map_append) ≫
      (tensorListAppend (ws.map ob) (us.map ob)).hom :=
  wireAppend_hom_eq ob ws us

example {S : Type*} (obj : S → C) (tw : W → S) (ws : List W) (l : List S) (h : ws.map tw = l) :
    wireTensor (obj ∘ tw) ws = wireTensor obj l :=
  wireTensor_comp obj tw ws l h

end Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

/-! ### The projections -/

example (X Y : C) : projFst X Y = X ◁ ε[Y] ≫ (ρ_ X).hom := rfl

example (X Y : C) : projSnd X Y = ε[X] ▷ Y ≫ (λ_ Y).hom := rfl

example (X Y : C) : Deterministic (projFst X Y) := inferInstance

example (X Y : C) : Deterministic (projSnd X Y) := inferInstance

example (X Y Z T : C) : Deterministic (projFst ((X ⊗ Y) ⊗ Z) T) := inferInstance

example (X Y Z T : C) : Deterministic (projFst T ((X ⊗ Y) ⊗ Z)) := inferInstance

example (X Y Z T : C) : Deterministic (projSnd ((X ⊗ Y) ⊗ Z) T) := inferInstance

example (X Y Z T : C) : Deterministic (projSnd T ((X ⊗ Y) ⊗ Z)) := inferInstance

example (X Y : C) : copyPair (projFst X Y) (projSnd X Y) = 𝟙 (X ⊗ Y) :=
  copyPair_projFst_projSnd X Y

example {Z P Q : C} (x : Z ⟶ P) (y : Z ⟶ Q) [Deterministic y] :
    copyPair x y ≫ projFst P Q = x :=
  copyPair_comp_projFst x y

example {Z P Q : C} (x : Z ⟶ P) (y : Z ⟶ Q) (hy : y ≫ ε[Q] = ε[Z]) :
    copyPair x y ≫ projFst P Q = x :=
  copyPair_comp_projFst_of_discard x y hy

example {Z P Q : C} (x : Z ⟶ P) (y : Z ⟶ Q) [Deterministic x] :
    copyPair x y ≫ projSnd P Q = y :=
  copyPair_comp_projSnd x y

example (X : C) {Y Z : C} (k : Y ⟶ Z) : X ◁ k ≫ projSnd X Z = projSnd X Y ≫ k :=
  whiskerLeft_comp_projSnd X k

example (X : C) {Y Z : C} (k : Y ⟶ Z) [Deterministic k] : X ◁ k ≫ projFst X Z = projFst X Y :=
  whiskerLeft_comp_projFst X k

example (Z : C) {X Y : C} (k : X ⟶ Y) : k ▷ Z ≫ projFst Y Z = projFst X Z ≫ k :=
  whiskerRight_comp_projFst Z k

example (Z : C) {X Y : C} (k : X ⟶ Y) [Deterministic k] : k ▷ Z ≫ projSnd Y Z = projSnd X Z :=
  whiskerRight_comp_projSnd Z k

example (X Y Z : C) : (α_ X Y Z).inv ≫ projFst (X ⊗ Y) Z = X ◁ projFst Y Z :=
  associator_inv_comp_projFst X Y Z

example (X Y Z : C) :
    (α_ X Y Z).inv ≫ projSnd (X ⊗ Y) Z = projSnd X (Y ⊗ Z) ≫ projSnd Y Z :=
  associator_inv_comp_projSnd X Y Z

example {V X P Q : C} (g : V ⟶ X) (x : V ⟶ P) (y : V ⊗ X ⟶ Q) :
    copyPair (𝟙 V) g ≫ copyPair (projFst V X ≫ x) y = copyPair x (copyPair (𝟙 V) g ≫ y) :=
  copyPair_id_comp_copyPair_projFst g x y

example {V X P Q : C} (g : V ⟶ X) (x : V ⟶ P) (y : V ⊗ X ⟶ Q) :
    copyPair (𝟙 V) g ≫ copyPair y (projFst V X ≫ x) = copyPair (copyPair (𝟙 V) g ≫ y) x :=
  copyPair_id_comp_copyPair_projFst' g x y

example {S X Y Z : C} (x : S ⟶ X) (y : S ⟶ Y) (z : S ⟶ Z) :
    copyPair (copyPair x y) z ≫ copyPair
        (copyPair (projFst (X ⊗ Y) Z ≫ projFst X Y) (projSnd (X ⊗ Y) Z))
        (projFst (X ⊗ Y) Z ≫ projSnd X Y) =
      copyPair (copyPair x z) y :=
  copyPair_copyPair_comp_swap x y z

example {X Y Z : C} (f : X ⟶ Y) [Deterministic f] (h : Y = Z) : Deterministic (f ≫ eqToHom h) :=
  deterministic_comp_eqToHom f h

/-! ### The selection at positions -/

section Wires

variable {W : Type*} (ob : W → C)

example {ws : List W} (i : Fin ws.length) {w : W} (h : ws.get i = w) :
    projAt ob i h =
      tensorListProj (ws.map ob) (i.cast (List.length_map ob).symm) ≫ eqToHom (by simp [← h]) :=
  rfl

example {ws vs : List W} (idx : List (Fin ws.length)) (h : idx.map ws.get = vs) :
    selectAt ob idx h =
      select (ws.map ob) (idx.map (Fin.cast (List.length_map ob).symm)) ≫
        eqToHom (congrArg tensorList (by simp [← h])) :=
  rfl

example {ws : List W} (i : Fin ws.length) {w : W} (h : ws.get i = w) :
    Deterministic (projAt ob i h) :=
  inferInstance

example {ws vs : List W} (idx : List (Fin ws.length)) (h : idx.map ws.get = vs) :
    Deterministic (selectAt ob idx h) :=
  inferInstance

example (ws us : List W) : Deterministic (wireAppend ob ws us).hom := inferInstance

example (ws us : List W) : Deterministic (wireAppend ob ws us).inv := inferInstance

example (X Y Z : C) {ws vs : List W} (idx : List (Fin ws.length)) (h : idx.map ws.get = vs) :
    Deterministic (selectAt (fun _ => (X ⊗ Y) ⊗ Z) idx h) :=
  inferInstance

example (X Y Z : C) (ws us : List W) :
    Deterministic (wireAppend (fun _ => (X ⊗ Y) ⊗ Z) ws us).hom :=
  inferInstance

example (X Y Z : C) (ws us : List W) :
    Deterministic (wireAppend (fun _ => (X ⊗ Y) ⊗ Z) ws us).inv :=
  inferInstance

example (X Y Z : C) :
    Deterministic (wireAppend ![(X ⊗ Y) ⊗ Z, X] [0, 1] [1]).hom :=
  inferInstance

example : True := by
  fail_if_success
    have (w : W) (ws us : List W) : Deterministic (ob w ◁ (wireAppend ob ws us).hom ≫
        (α_ (ob w) (wireTensor ob ws) (wireTensor ob us)).inv) :=
      inferInstance
  trivial

example {ws : List W} (h : ([] : List (Fin ws.length)).map ws.get = []) :
    selectAt ob [] h = ε[wireTensor ob ws] :=
  selectAt_nil ob h

example {ws vs : List W} {w : W} (i : Fin ws.length) (idx : List (Fin ws.length))
    (h : (i :: idx).map ws.get = w :: vs) :
    selectAt ob (i :: idx) h =
      copyPair (projAt ob i (List.cons.inj h).1) (selectAt ob idx (List.cons.inj h).2) :=
  selectAt_cons ob i idx h

example {w : W} {ws : List W} (h : (w :: ws).get ⟨0, Nat.succ_pos _⟩ = w) :
    projAt ob _ h = projFst (ob w) (wireTensor ob ws) :=
  projAt_zero ob h

example {w w' : W} {ws : List W} (i : ℕ) (hi : i + 1 < (w :: ws).length)
    (h : (w :: ws).get ⟨i + 1, hi⟩ = w') :
    projAt ob _ h = projSnd (ob w) (wireTensor ob ws) ≫
      projAt ob (ws := ws) ⟨i, Nat.lt_of_succ_lt_succ hi⟩ h :=
  projAt_succ ob i hi h

example (ws us : List W) (i : Fin ws.length) (i' : Fin (ws ++ us).length) (e : i'.val = i.val)
    {w : W} (h : ws.get i = w) (h' : (ws ++ us).get i' = w) :
    projAt ob i' h' = ((wireAppend ob ws us).hom ≫ projFst _ _) ≫ projAt ob i h :=
  projAt_append_left ob ws us i i' e h h'

example (ws us : List W) (i : Fin us.length) (i' : Fin (ws ++ us).length)
    (e : i'.val = ws.length + i.val) {w : W} (h : us.get i = w) (h' : (ws ++ us).get i' = w) :
    projAt ob i' h' = ((wireAppend ob ws us).hom ≫ projSnd _ _) ≫ projAt ob i h :=
  projAt_append_right ob ws us i i' e h h'

example {ws ws' vs : List W} (p : wireTensor ob ws ⟶ wireTensor ob ws') [Deterministic p]
    (hp : ∀ (i : Fin ws.length) (i' : Fin ws'.length) (w : W) (h : ws.get i = w)
      (h' : ws'.get i' = w), projAt ob i h = p ≫ projAt ob i' h')
    (idx : List (Fin ws.length)) (idx' : List (Fin ws'.length))
    (h : idx.map ws.get = vs) (h' : idx'.map ws'.get = vs) :
    selectAt ob idx h = p ≫ selectAt ob idx' h' :=
  selectAt_eq_comp ob p hp vs idx idx' h h'

example {ws : List W} (hn : ws.Nodup) {i i' : Fin ws.length} {w : W} (h : ws.get i = w)
    (h' : ws.get i' = w) : projAt ob i h = projAt ob i' h' :=
  projAt_congr ob hn h h'

example {ws vs : List W} (hn : ws.Nodup) {idx idx' : List (Fin ws.length)}
    (h : idx.map ws.get = vs) (h' : idx'.map ws.get = vs) :
    selectAt ob idx h = selectAt ob idx' h' :=
  selectAt_congr ob hn h h'

example {ws : List W} (hn : ws.Nodup) (vs : List W) (idx : List (Fin ws.length))
    (h : idx.map ws.get = vs) (i : Fin ws.length) (j : Fin vs.length) (w : W)
    (hi : ws.get i = w) (hj : vs.get j = w) :
    projAt ob i hi = selectAt ob idx h ≫ projAt ob j hj :=
  selectAt_comp_projAt ob hn vs idx h i j w hi hj

/-! ### The step -/

example {ws us : List W} (f : wireTensor ob ws ⟶ wireTensor ob us) :
    boxStep ob f = copyPair (𝟙 _) f ≫ (wireAppend ob ws us).inv :=
  rfl

example {ws us : List W} {P Q : C} (f : wireTensor ob ws ⟶ wireTensor ob us)
    (x : wireTensor ob ws ⟶ P) (y : wireTensor ob (ws ++ us) ⟶ Q) :
    boxStep ob f ≫ copyPair ((wireAppend ob ws us).hom ≫ projFst _ _ ≫ x) y =
      copyPair x (boxStep ob f ≫ y) :=
  boxStep_comp_copyPair ob f x y

example {ws us : List W} {P Q : C} (f : wireTensor ob ws ⟶ wireTensor ob us)
    (x : wireTensor ob ws ⟶ P) (y : wireTensor ob (ws ++ us) ⟶ Q) :
    boxStep ob f ≫ copyPair y ((wireAppend ob ws us).hom ≫ projFst _ _ ≫ x) =
      copyPair (boxStep ob f ≫ y) x :=
  boxStep_comp_copyPair' ob f x y

/-! ### The selection of given wires -/

variable [DecidableEq W]

example (ws vs : List W) (h : ∀ v ∈ vs, v ∈ ws) :
    wirePos ws vs h = vs.pmap (fun v hv => ⟨ws.idxOf v, List.idxOf_lt_length_iff.2 hv⟩) h :=
  rfl

example : wirePos [5, 7, 5] [7, 5, 5] (by decide) = [1, 0, 0] := by
  decide

example {ws vs : List W} (h : ∀ v ∈ vs, v ∈ ws) : (wirePos ws vs h).map ws.get = vs :=
  map_get_wirePos h

example {ws vs : List W} (h : ∀ v ∈ vs, v ∈ ws) :
    posSel ob h = selectAt ob (wirePos ws vs h) (map_get_wirePos h) :=
  rfl

example {ws vs : List W} (h : ∀ v ∈ vs, v ∈ ws) : Deterministic (posSel ob h) := inferInstance

example {ws vs us : List W} (hn : ws.Nodup) (h : ∀ v ∈ vs, v ∈ ws) (h' : ∀ v ∈ us, v ∈ vs)
    (h'' : ∀ v ∈ us, v ∈ ws) : posSel ob h ≫ posSel ob h' = posSel ob h'' :=
  posSel_comp_posSel ob hn h h' h''

example {ws us vs : List W} (hn : (ws ++ us).Nodup) (h : ∀ v ∈ vs, v ∈ ws)
    (h' : ∀ v ∈ vs, v ∈ ws ++ us) :
    posSel ob h' = (wireAppend ob ws us).hom ≫ projFst _ _ ≫ posSel ob h :=
  posSel_append_left ob hn h h'

example {ws us vs : List W} (hn : (ws ++ us).Nodup) (h : ∀ v ∈ vs, v ∈ us)
    (h' : ∀ v ∈ vs, v ∈ ws ++ us) :
    posSel ob h' = (wireAppend ob ws us).hom ≫ projSnd _ _ ≫ posSel ob h :=
  posSel_append_right ob hn h h'

example (ws : List W) (hn : ws.Nodup) (h : ∀ v ∈ ws, v ∈ ws) :
    posSel ob h = 𝟙 (wireTensor ob ws) :=
  posSel_self ob ws hn h

example {ws vs us : List W} (hn : ws.Nodup) (hn' : (vs ++ us).Nodup) (h : ∀ v ∈ vs, v ∈ ws)
    (h' : ∀ v ∈ us, v ∈ ws) (h'' : ∀ v ∈ vs ++ us, v ∈ ws) :
    posSel ob h'' = copyPair (posSel ob h) (posSel ob h') ≫ (wireAppend ob vs us).inv :=
  posSel_append ob hn hn' h h' h''

example {ws ws' us : List W} (hn : (ws ++ us).Nodup) (hn' : (ws' ++ us).Nodup)
    (h : ∀ v ∈ ws', v ∈ ws) (h' : ∀ v ∈ ws' ++ us, v ∈ ws ++ us)
    (f : wireTensor ob ws' ⟶ wireTensor ob us) :
    posSel ob h ≫ boxStep ob f = boxStep ob (posSel ob h ≫ f) ≫ posSel ob h' :=
  posSel_comp_boxStep ob hn hn' h h' f

example {ws us₁ us₂ vs₁ vs₂ : List W} (hn : ((ws ++ us₁) ++ us₂).Nodup)
    (hn' : ((ws ++ us₂) ++ us₁).Nodup) (h₁ : ∀ v ∈ vs₁, v ∈ ws) (h₂ : ∀ v ∈ vs₂, v ∈ ws)
    (h₁' : ∀ v ∈ vs₁, v ∈ ws ++ us₂) (h₂' : ∀ v ∈ vs₂, v ∈ ws ++ us₁)
    (h : ∀ v ∈ (ws ++ us₁) ++ us₂, v ∈ (ws ++ us₂) ++ us₁)
    (f₁ : wireTensor ob vs₁ ⟶ wireTensor ob us₁) (f₂ : wireTensor ob vs₂ ⟶ wireTensor ob us₂) :
    boxStep ob (posSel ob h₁ ≫ f₁) ≫ boxStep ob (posSel ob h₂' ≫ f₂) =
      boxStep ob (posSel ob h₂ ≫ f₂) ≫ boxStep ob (posSel ob h₁' ≫ f₁) ≫ posSel ob h :=
  boxStep_comp_boxStep ob hn hn' h₁ h₂ h₁' h₂' h f₁ f₂

example {ws xs zs ys : List W} (hn : ws.Nodup) (hx : ∀ v ∈ xs, v ∈ ws) (hz : ∀ v ∈ zs, v ∈ ws)
    (hy : ∀ v ∈ ys, v ∈ ws) (ix iz iy : List (Fin ws.length)) (ex : ix.map ws.get = xs)
    (ez : iz.map ws.get = zs) (ey : iy.map ws.get = ys) :
    copyPair (selectAt ob ix ex) (copyPair (selectAt ob iz ez) (selectAt ob iy ey)) =
      copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy)) :=
  copyPair_selectAt_congr ob hn hx hz hy ix iz iy ex ez ey

/-! ### The selection after a step, and selections with repeats -/

example {ws us vs : List W} (hn : (ws ++ us).Nodup) (g : wireTensor ob ws ⟶ wireTensor ob us)
    (hg : g ≫ ε[wireTensor ob us] = ε[wireTensor ob ws]) (h : ∀ v ∈ vs, v ∈ ws)
    (h' : ∀ v ∈ vs, v ∈ ws ++ us) : boxStep ob g ≫ posSel ob h' = posSel ob h :=
  boxStep_comp_posSel_of_discard ob hn g hg h h'

example {ws us : List W} (hn : (ws ++ us).Nodup) (f : wireTensor ob ws ⟶ wireTensor ob us)
    (h : ∀ v ∈ us, v ∈ ws ++ us) : boxStep ob f ≫ posSel ob h = f :=
  boxStep_comp_posSel_right ob hn f h

example {ws vs : List W} {u : W} (i : Fin ws.length) (hi : i.val = ws.idxOf u)
    (ei : ws.get i = u) (h : ∀ v ∈ vs, v ∈ ws) (j : Fin vs.length) (hj : j.val = vs.idxOf u)
    (ej : vs.get j = u) : projAt ob i ei = posSel ob h ≫ projAt ob j ej :=
  posSel_comp_projAt ob i hi ei vs h j hj ej

example {ws vs us : List W} (h : ∀ v ∈ vs, v ∈ ws) (h' : ∀ v ∈ us, v ∈ vs)
    (h'' : ∀ v ∈ us, v ∈ ws) : posSel ob h ≫ posSel ob h' = posSel ob h'' :=
  posSel_comp_posSel_of_mem ob h us h' h''

end Wires

end CategoryTheory
