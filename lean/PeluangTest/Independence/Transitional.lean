/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Independence.Transitional
import PeluangLint

/-!
# Tests for `Peluang.Independence.Transitional`

`DisplaysCondIndepAsym f`, `sel3 L xs zs ys` and `DisplaysCondIndepAt f xs zs ys` unfold to their
definitions. Each of `condIndepForm_discard_left`, `displaysCondIndepAsym_condIndepForm`,
`displaysCondIndepAsym_iff_exists`, `DisplaysCondIndepAsym.displaysCondIndep`,
`DisplaysCondIndepState.displaysCondIndepAsym`, `displaysCondIndepAsym_iff_state`,
`DisplaysCondIndepAsym.comp_tensorHom`, `DisplaysCondIndepAsym.marginal`,
`DisplaysCondIndepAsym.comp_whiskerLeft_iso`, `sel3_map_reidx`, `DisplaysCondIndepAt.reidx` and
`displaysCondIndepAsym_boxStep` applied at variables. `DisplaysCondIndepAsym.comp_whiskerLeft_iso`
at the associator of a nested tensor object, whose `Deterministic` instance is found by instance
search. `displaysCondIndepAsym_boxStep` at the wires `[0, 1, 2]` and a step that reads `[1]` and
makes `[3]`.
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory ComonObj CopyDiscardCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

example {A X Z Y : C} (f : A ⟶ X ⊗ (Z ⊗ Y)) :
    DisplaysCondIndepAsym f ↔
      ∃ (b : A ⟶ Z ⊗ Y) (h : Z ⟶ X), f = b ≫ (Δ[Z] ▷ Y) ≫ (α_ Z Z Y).hom ≫ (h ▷ (Z ⊗ Y)) :=
  Iff.rfl

example (L : List C) (xs zs ys : List (Fin L.length)) :
    sel3 L xs zs ys =
      Δ[tensorList L] ≫ (select L xs ⊗ₘ (Δ[tensorList L] ≫ (select L zs ⊗ₘ select L ys))) :=
  rfl

example {A : C} {L : List C} (f : A ⟶ tensorList L) (xs zs ys : List (Fin L.length)) :
    DisplaysCondIndepAt f xs zs ys ↔ DisplaysCondIndepAsym (f ≫ sel3 L xs zs ys) :=
  Iff.rfl

example {A X Z Y : C} (m : A ⟶ Z) (h : Z ⟶ X) (k : Z ⊗ A ⟶ Y) :
    condIndepForm m ((ε[A] ▷ Z) ≫ (λ_ Z).hom ≫ h) k =
      (Δ[A] ≫ (m ▷ A) ≫ (Δ[Z] ▷ A) ≫ (α_ Z Z A).hom ≫ (Z ◁ k)) ≫
        (Δ[Z] ▷ Y) ≫ (α_ Z Z Y).hom ≫ (h ▷ (Z ⊗ Y)) :=
  condIndepForm_discard_left m h k

example {A X Z Y : C} (m : A ⟶ Z) (h : Z ⟶ X) (k : Z ⊗ A ⟶ Y) :
    DisplaysCondIndepAsym (condIndepForm m ((ε[A] ▷ Z) ≫ (λ_ Z).hom ≫ h) k) :=
  displaysCondIndepAsym_condIndepForm m h k

example [HasConditionals C] {A X Z Y : C} (f : A ⟶ X ⊗ (Z ⊗ Y)) :
    DisplaysCondIndepAsym f ↔ ∃ (m : A ⟶ Z) (h : Z ⟶ X) (k : Z ⊗ A ⟶ Y),
      f = condIndepForm m ((ε[A] ▷ Z) ≫ (λ_ Z).hom ≫ h) k :=
  displaysCondIndepAsym_iff_exists f

example [HasConditionals C] {A X Z Y : C} {f : A ⟶ X ⊗ (Z ⊗ Y)}
    (hf : DisplaysCondIndepAsym f) : DisplaysCondIndep f :=
  hf.displaysCondIndep

example {X Z Y : C} {ψ : 𝟙_ C ⟶ X ⊗ (Z ⊗ Y)} (hψ : DisplaysCondIndepState ψ) :
    DisplaysCondIndepAsym ψ :=
  hψ.displaysCondIndepAsym

example [HasConditionals C] {X Z Y : C} (ψ : 𝟙_ C ⟶ X ⊗ (Z ⊗ Y)) :
    DisplaysCondIndepAsym ψ ↔ DisplaysCondIndepState ψ :=
  displaysCondIndepAsym_iff_state ψ

example {A X Z Y X' Y' : C} {f : A ⟶ X ⊗ (Z ⊗ Y)} (hf : DisplaysCondIndepAsym f)
    (p : X ⟶ X') (q : Y ⟶ Y') : DisplaysCondIndepAsym (f ≫ (p ⊗ₘ (Z ◁ q))) :=
  hf.comp_tensorHom p q

example {A X₁ X₂ Z Y₁ Y₂ : C} {f : A ⟶ (X₁ ⊗ X₂) ⊗ (Z ⊗ (Y₁ ⊗ Y₂))}
    (hf : DisplaysCondIndepAsym f) :
    DisplaysCondIndepAsym
      (f ≫ ((X₁ ◁ ε[X₂] ≫ (ρ_ X₁).hom) ⊗ₘ (Z ◁ (Y₁ ◁ ε[Y₂] ≫ (ρ_ Y₁).hom)))) :=
  hf.marginal

example {A X Z Z' Y : C} {f : A ⟶ X ⊗ (Z ⊗ Y)} (hf : DisplaysCondIndepAsym f) (r : Z ≅ Z')
    [Deterministic r.hom] : DisplaysCondIndepAsym (f ≫ X ◁ (r.hom ▷ Y)) :=
  hf.comp_whiskerLeft_iso r

example (P Q R : C) : Deterministic (α_ P Q R).hom := inferInstance

example {A X P Q R Y : C} {f : A ⟶ X ⊗ (((P ⊗ Q) ⊗ R) ⊗ Y)} (hf : DisplaysCondIndepAsym f) :
    DisplaysCondIndepAsym (f ≫ X ◁ ((α_ P Q R).hom ▷ Y)) :=
  hf.comp_whiskerLeft_iso (α_ P Q R)

example (L : List C) (xs zs ys : List (Fin L.length)) (jx : List (Fin (xs.map L.get).length))
    (jy : List (Fin (ys.map L.get).length)) :
    sel3 L (jx.map (reidx xs)) zs (jy.map (reidx ys)) =
      sel3 L xs zs ys ≫
        ((select (xs.map L.get) jx ≫ eqToHom (congrArg tensorList (map_reidx_map_get xs jx).symm))
          ⊗ₘ (tensorList (zs.map L.get) ◁ (select (ys.map L.get) jy ≫
            eqToHom (congrArg tensorList (map_reidx_map_get ys jy).symm)))) :=
  sel3_map_reidx L xs zs ys jx jy

example {A : C} {L : List C} {f : A ⟶ tensorList L} {xs zs ys : List (Fin L.length)}
    (hf : DisplaysCondIndepAt f xs zs ys) (jx : List (Fin (xs.map L.get).length))
    (jy : List (Fin (ys.map L.get).length)) :
    DisplaysCondIndepAt f (jx.map (reidx xs)) zs (jy.map (reidx ys)) :=
  hf.reidx jx jy

example {W : Type*} [DecidableEq W] (ob : W → C) {A : C} {ws us zs ys : List W}
    (hn : (ws ++ us).Nodup) (g : A ⟶ wireTensor ob ws) (m : wireTensor ob zs ⟶ wireTensor ob us)
    (hz : ∀ v ∈ zs, v ∈ ws) (hy : ∀ v ∈ ys, v ∈ ws) (hu' : ∀ v ∈ us, v ∈ ws ++ us)
    (hz' : ∀ v ∈ zs, v ∈ ws ++ us) (hy' : ∀ v ∈ ys, v ∈ ws ++ us) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hz ≫ m)) ≫
      copyPair (posSel ob hu') (copyPair (posSel ob hz') (posSel ob hy'))) :=
  displaysCondIndepAsym_boxStep ob hn g m hz hy hu' hz' hy'

example (ob : Fin 4 → C) {A : C} (g : A ⟶ wireTensor ob [0, 1, 2])
    (m : wireTensor ob [1] ⟶ wireTensor ob [3]) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob (by decide) ≫ m)) ≫
      copyPair (posSel ob (vs := [3]) (by decide))
        (copyPair (posSel ob (vs := [1]) (by decide)) (posSel ob (vs := [0, 2]) (by decide)))) :=
  displaysCondIndepAsym_boxStep ob (by decide) g m _ (by decide) _ _ _

end CategoryTheory
