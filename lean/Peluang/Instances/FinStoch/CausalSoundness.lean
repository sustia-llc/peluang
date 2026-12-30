/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Diagram.CausalSoundness
public import Peluang.Instances.FinStoch.Conditional
public import Peluang.Instances.FinStoch.Independence

/-!
# A causal model in `FinStoch` with a conditioning wire that is not a global output

`forkPair` is the diagram `fork` with the global outputs `[X, Y]`. In it `{Z}` d-separates `X` and
`Y`, and `Z` is not a global output. In `FinStoch`, with the fair coin for the box that makes `Z`
and identities for the other two boxes, the interpretation of `forkPair` followed by the selection
of the global outputs in `{X}`, in `{Z}` and in `{Y}` does not display `X ⊥ Y | Z`.

## Main definitions

* `CategoryTheory.GsDiagram.forkPair` - the diagram.
* `CategoryTheory.GsDiagram.forkPairMor` - the morphism of each of its boxes, for a state `p`.

## Main results

* `CategoryTheory.GsDiagram.forkPair_dSeparates` - `forkPair` is a generalized causal model, and
  `{Z}` d-separates `X` and `Y` in it.
* `FinStoch.not_displaysCondIndepAsym_forkPair` - the failure at `forkPair`.
* `FinStoch.exists_dSeparates_not_displaysCondIndepAsym_interp` - the hypotheses of
  `CategoryTheory.GsDiagram.IsCausalModel.displaysCondIndepAsym_interp` without `Z` in the global
  outputs do not give its conclusion.
-/

@[expose] public section

universe v u

namespace CategoryTheory

namespace CopyDiscardCategory

open MonoidalCategory ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

-- WITNESS: none (step of exists_dSeparates_not_displaysCondIndepAsym_interp; witnessed through it)
/-- For objects `ob` of the wires `0`, `1`, `2` in a copy-discard category, a morphism `f₀` from no
wire to `[1]` and deterministic morphisms `f₁` from `[1]` to `[0]` and `f₂` from `[1]` to `[2]`, the
steps of `f₀`, `f₁` and `f₂` followed by the selection of `[0, 2]` and the pairing of the selections
of `[0]`, of no wire and of `[2]` is `f₀` followed by the pairing of `f₁`, the discard and `f₂`. -/
theorem forkPair_steps [CopyDiscardCategory C] (ob : Fin 3 → C)
    (f₀ : wireTensor ob [] ⟶ wireTensor ob [1]) (f₁ : wireTensor ob [1] ⟶ wireTensor ob [0])
    (f₂ : wireTensor ob [1] ⟶ wireTensor ob [2]) [Deterministic f₁] [Deterministic f₂] :
    (boxStep ob (ws := []) (us := [1]) (posSel ob (fun _ => id) ≫ f₀) ≫
      boxStep ob (ws := [1]) (us := [0]) (posSel ob (fun _ => id) ≫ f₁) ≫
        boxStep ob (ws := [1] ++ [0]) (us := [2])
          (posSel ob (fun _ hv => List.mem_append_left _ hv) ≫ f₂) ≫
          posSel ob (ws := ([1] ++ [0]) ++ [2]) (vs := [0, 2]) (by decide)) ≫
      copyPair (posSel ob (vs := [0]) (by decide))
        (copyPair (posSel ob (vs := []) (by decide)) (posSel ob (vs := [2]) (by decide))) =
      f₀ ≫ copyPair f₁ (copyPair ε[_] f₂) := by
  have hdet : ∀ {ws us : List (Fin 3)} (f : wireTensor ob ws ⟶ wireTensor ob us) [Deterministic f],
      Deterministic (boxStep ob f) := fun f _ => by
    unfold boxStep
    infer_instance
  have hs : ∀ v ∈ ([1] : List (Fin 3)), v ∈ [1] ++ [0] := fun _ hv => List.mem_append_left _ hv
  have e₀ : boxStep ob (ws := []) (us := [1]) (posSel ob (fun _ => id) ≫ f₀) = f₀ := by
    rw [posSel_self ob [] List.nodup_nil, Category.id_comp]
    refine Eq.trans ?_ (boxStep_comp_posSel_right ob (ws := []) (us := [1]) (by decide) f₀
      fun _ => id)
    exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (posSel_self ob [1] (by decide) _).symm)
  have := hdet (posSel ob (ws := [1]) (vs := [1]) (fun _ => id) ≫ f₁)
  have := hdet (posSel ob hs ≫ f₂)
  let R : wireTensor ob [1] ⟶ wireTensor ob [0, 2] :=
    boxStep ob (ws := [1]) (us := [0]) (posSel ob (fun _ => id) ≫ f₁) ≫
      boxStep ob (ws := [1] ++ [0]) (us := [2]) (posSel ob hs ≫ f₂) ≫
        posSel ob (ws := ([1] ++ [0]) ++ [2]) (vs := [0, 2]) (by decide)
  have hR : Deterministic R := inferInstanceAs (Deterministic (_ ≫ _ ≫ _))
  have e₁ : R ≫ posSel ob (vs := [0]) (by decide) = f₁ := by
    simp only [R, Category.assoc]
    rw [posSel_comp_posSel_of_mem ob _ [0] _ (by decide),
      boxStep_comp_posSel_of_discard ob (by decide) _ (Deterministic.discard_natural _)
        (by decide), boxStep_comp_posSel_right ob (by decide), posSel_self ob [1] (by decide),
      Category.id_comp]
  have e₂ : R ≫ posSel ob (vs := [2]) (by decide) = f₂ := by
    simp only [R, Category.assoc]
    rw [posSel_comp_posSel_of_mem ob _ [2] _ (by decide), boxStep_comp_posSel_right ob (by decide),
      ← Category.assoc, boxStep_comp_posSel_of_discard ob (by decide) _
        (Deterministic.discard_natural _) (fun _ => id), posSel_self ob [1] (by decide),
      Category.id_comp]
  have e₃ : R ≫ posSel ob (vs := []) (by decide) = ε[_] :=
    (congrArg (R ≫ ·) (selectAt_nil ob _)).trans (Deterministic.discard_natural R)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) e₀ (?_ : R ≫ _ = _))
  rw [comp_copyPair R, comp_copyPair R, e₁, e₂, e₃]

end CopyDiscardCategory

namespace MarkovCategory

open MonoidalCategory ComonObj CopyDiscardCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

-- WITNESS: none (step of exists_dSeparates_not_displaysCondIndepAsym_interp; witnessed through it)
/-- For a state `p : 𝟙_ C ⟶ V` of a Markov category with conditionals and an isomorphism `r : T ≅ V`
with `r.hom` deterministic, if `p ≫ r.inv` copied, with the unit between the two copies, displays
`T ⊥ T | 𝟙_ C`, then `p` copied displays the independence of its two outputs. -/
theorem displaysIndep_copy_of_displaysCondIndepAsym [MarkovCategory C] [HasConditionals C] {V T : C}
    (r : T ≅ V) [Deterministic r.hom] (p : 𝟙_ C ⟶ V)
    (h : DisplaysCondIndepAsym ((p ≫ r.inv) ≫ copyPair (𝟙 T) (copyPair ε[T] (𝟙 T)))) :
    DisplaysIndep (p ≫ Δ[V]) := by
  obtain ⟨g, k, hgk⟩ := (MarkovCategory.displaysIndep_iff_exists _).1
    ((MarkovCategory.displaysCondIndep_unit_iff _).1 h.displaysCondIndep)
  refine (MarkovCategory.displaysIndep_iff_exists _).2 ⟨g ≫ r.hom, k ≫ r.hom, ?_⟩
  have e : copyPair ε[T] (𝟙 T) ≫ (λ_ T).hom = 𝟙 T := by
    rw [copyPair, tensorHom_id, Category.assoc, counit_comul_assoc, Iso.inv_hom_id]
  change _ = copyPair _ _
  rw [← copyPair_comp_tensorHom]
  refine Eq.trans ?_ (congrArg (· ≫ (r.hom ⊗ₘ r.hom)) hgk)
  rw [Category.assoc, Category.assoc, copyPair_comp_whiskerLeft_assoc, e,
    copyPair_comp_tensorHom, Category.id_comp, Category.assoc, ← Category.comp_id r.hom,
    ← comp_copyPair, Iso.inv_hom_id_assoc, copyPair, id_tensorHom_id, Category.comp_id]

end MarkovCategory

namespace GsDiagram

open MonoidalCategory CopyDiscardCategory ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]

/-- The diagram `fork` with the global outputs `[X, Y]`. -/
def forkPair : GsDiagram (Fin 3) (Fin 3) := { fork with outs := [0, 2] }

-- WITNESS: none (step of exists_dSeparates_not_displaysCondIndepAsym_interp; witnessed through it)
/-- `forkPair` is a generalized causal model with no global input, `{Z}` d-separates `X` and `Y` in
it, and no global output of it is in `{Z}`. -/
theorem forkPair_dSeparates : forkPair.IsCausalModel ∧ forkPair.ins = [] ∧
    forkPair.DSeparates {0} {2} {1} ∧ forkPair.outs.filter (· ∈ ({1} : Finset (Fin 3))) = [] := by
  decide

/-- For a state `p : 𝟙_ C ⟶ V` of a monoidal category, the morphism of each box of `forkPair` with
the object `V` at each wire: `p` for the box `0`, with the right unitor of `tensorList`, and the
identity for the boxes `1` and `2`. -/
def forkPairMor {V : C} (p : 𝟙_ C ⟶ V) : ∀ b ∈ forkPair.boxes,
    (wireTensor (fun _ => V) (forkPair.inp b) ⟶ wireTensor (fun _ => V) (forkPair.out b))
  | 0, _ => (p ≫ (ρ_ V).inv : 𝟙_ C ⟶ V ⊗ 𝟙_ C)
  | 1, _ => 𝟙 (V ⊗ 𝟙_ C)
  | 2, _ => 𝟙 (V ⊗ 𝟙_ C)

-- WITNESS: none (step of exists_dSeparates_not_displaysCondIndepAsym_interp; witnessed through it)
/-- For a state `p : 𝟙_ C ⟶ V` of a Markov category with conditionals, if the interpretation of
`forkPair` at `forkPairMor p` followed by the selection of the global outputs in `{0}`, in `{1}` and
in `{2}` displays `{0} ⊥ {2} | {1}`, then `p` copied displays the independence of its two
outputs. -/
theorem displaysIndep_copy_of_forkPair [MarkovCategory C] [HasConditionals C] {V : C}
    (p : 𝟙_ C ⟶ V) (h : DisplaysCondIndepAsym
      (forkPair.interp (fun _ => V) (forkPairMor p) forkPair_dSeparates.1.1 ≫
        sel3W (fun _ => V) forkPair.outs {0} {1} {2})) :
    DisplaysIndep (p ≫ Δ[V]) := by
  have hb : forkPair.IsBoxOrder [0, 1, 2] := by
    unfold IsBoxOrder
    decide
  let T : C := wireTensor (fun _ : Fin 3 => V) [1]
  have hid : ∀ U : C, Deterministic (𝟙 U) := fun _ => inferInstance
  have e₁ : sel3W (fun _ => V) forkPair.outs {0} {1} {2} =
      copyPair (posSel (fun _ => V) (ws := [0, 2]) (vs := [0]) (by decide))
        (copyPair (posSel (fun _ => V) (vs := []) (by decide))
          (posSel (fun _ => V) (vs := [2]) (by decide))) := rfl
  have e₂ : forkPair.interpOrder (fun _ => V) (forkPairMor p) forkPair_dSeparates.1.1 _ hb =
      boxStep (fun _ => V) (ws := []) (us := [1])
          (posSel (fun _ => V) (fun _ => id) ≫ (p ≫ (ρ_ V).inv : 𝟙_ C ⟶ V ⊗ 𝟙_ C)) ≫
        boxStep (fun _ => V) (ws := [1]) (us := [0]) (posSel (fun _ => V) (fun _ => id) ≫ 𝟙 T) ≫
          boxStep (fun _ => V) (ws := [1] ++ [0]) (us := [2])
            (posSel (fun _ => V) (fun _ hv => List.mem_append_left _ hv) ≫ 𝟙 T) ≫
            posSel (fun _ => V) (ws := ([1] ++ [0]) ++ [2]) (vs := [0, 2]) (by decide) := rfl
  have e := (congrArg₂ (· ≫ ·)
    ((interp_eq_interpOrder _ _ (forkPairMor p) forkPair_dSeparates.1.1 _ hb).trans e₂) e₁).trans
      (@forkPair_steps C _ _ _ (fun _ => V) (p ≫ (ρ_ V).inv) (𝟙 T) (𝟙 T) (hid T) (hid T))
  have hr : Deterministic (ρ_ V).hom := inferInstance
  exact @MarkovCategory.displaysIndep_copy_of_displaysCondIndepAsym C _ _ _ _ V T (ρ_ V) hr p
    ((congrArg DisplaysCondIndepAsym e).mp h)

end GsDiagram

end CategoryTheory

namespace FinStoch

open CategoryTheory MonoidalCategory CopyDiscardCategory GsDiagram

-- WITNESS: none (step of exists_dSeparates_not_displaysCondIndepAsym_interp; witnessed through it)
/-- In `FinStoch`, for `forkPair` with `boolObj` at each wire, the fair coin for the box `0` and
identities for the boxes `1` and `2`, the interpretation followed by the selection of the global
outputs in `{0}`, in `{1}` and in `{2}` does not display `{0} ⊥ {2} | {1}`. -/
theorem not_displaysCondIndepAsym_forkPair : ¬ DisplaysCondIndepAsym
    (forkPair.interp (fun _ => boolObj) (forkPairMor bernoulli) forkPair_dSeparates.1.1 ≫
      sel3W (fun _ => boolObj) forkPair.outs {0} {1} {2}) :=
  fun h => not_displaysIndep_coin_copy (displaysIndep_copy_of_forkPair bernoulli h)

/-- In `FinStoch`, there are a generalized causal model `φ`, an object for each wire, a morphism for
each box and pairwise disjoint `Finset`s `X`, `Z`, `Y` of wires, with `X ∪ Y` in the global outputs
of `φ`, the global inputs of `φ` in `Y ∪ Z` and `Z` d-separating `X` and `Y`, where the
interpretation of `φ` followed by the selection of the global outputs in `X`, in `Z` and in `Y` does
not display `X ⊥ Y | Z`. These are the hypotheses of
`GsDiagram.IsCausalModel.displaysCondIndepAsym_interp` without `Z` in the global outputs of `φ`. -/
theorem exists_dSeparates_not_displaysCondIndepAsym_interp :
    ∃ (φ : GsDiagram (Fin 3) (Fin 3)) (ob : Fin 3 → FinStoch)
      (mor : ∀ b ∈ φ.boxes, (wireTensor ob (φ.inp b) ⟶ wireTensor ob (φ.out b)))
      (hφ : φ.IsCausalModel) (X Z Y : Finset (Fin 3)), X ∪ Y ⊆ φ.outs.toFinset ∧ Disjoint X Y ∧
        Disjoint X Z ∧ Disjoint Y Z ∧ (∀ w ∈ φ.ins, w ∈ Y ∪ Z) ∧ φ.DSeparates X Y Z ∧
          ¬ DisplaysCondIndepAsym (φ.interp ob mor hφ.1 ≫ sel3W ob φ.outs X Z Y) :=
  ⟨forkPair, fun _ => boolObj, forkPairMor bernoulli, forkPair_dSeparates.1, {0}, {1}, {2},
    by decide, by decide, by decide, by decide, by decide, forkPair_dSeparates.2.2.1,
    not_displaysCondIndepAsym_forkPair⟩

end FinStoch
