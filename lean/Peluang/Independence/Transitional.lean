/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Independence
public import Peluang.Monoidal.TensorList
public import Peluang.Monoidal.WireList

/-!
# Conditional independence with inputs (Fritz–Klingler, Def. 20)

For `f : A ⟶ X ⊗ (Z ⊗ Y)` in a copy-discard category, `f` displays `X ⊥ Y | Z` in the sense of
Fritz–Klingler, Def. 20, when it is some `b : A ⟶ Z ⊗ Y` whose `Z` output is copied, with some
`h : Z ⟶ X` applied to the first copy. The factors of the codomain are in the order `X`, `Z`,
`Y`, that of the diagram of Def. 20. For `f : A ⟶ tensorList L`, `DisplaysCondIndepAt f xs zs ys`
is Def. 20 for the wires at the lists of positions `xs`, `zs` and `ys`.

## Main definitions

* `CopyDiscardCategory.DisplaysCondIndepAsym` - `f : A ⟶ X ⊗ (Z ⊗ Y)` displays `X ⊥ Y | Z`
  (Fritz–Klingler, Def. 20).
* `CopyDiscardCategory.sel3` - the marginals of `tensorList L` at three lists of positions,
  side by side.
* `CopyDiscardCategory.DisplaysCondIndepAt` - `f : A ⟶ tensorList L` displays `X ⊥ Y | Z` for
  the wires at three lists of positions (Fritz–Klingler, Def. 20 with the convention of
  Corollary 32).

## Main results

* `CopyDiscardCategory.displaysCondIndepAsym_iff_exists` - with conditionals, the form of
  Remark 21.
* `CopyDiscardCategory.DisplaysCondIndepAsym.displaysCondIndep` - with conditionals, Def. 20
  gives Fritz 2020, Def. 12.16.
* `CopyDiscardCategory.DisplaysCondIndepState.displaysCondIndepAsym` and
  `CopyDiscardCategory.displaysCondIndepAsym_iff_state` - at a trivial input, Fritz 2020,
  Def. 12.1 gives Def. 20, and with conditionals the two agree (Remark 21).
* `CopyDiscardCategory.DisplaysCondIndepAsym.comp_tensorHom`,
  `CopyDiscardCategory.DisplaysCondIndepAsym.marginal` - stability under a morphism on `X` and
  on `Y`, and under their marginals.
* `CopyDiscardCategory.DisplaysCondIndepAt.reidx` - stability under any lists of positions of
  `xs` and of `ys`.
* `CopyDiscardCategory.displaysCondIndepAsym_boxStep` - the new wires of a step are independent of
  the older wires given the wires that the step reads.

## References

* [Fritz, Klingler, *The d-separation criterion in categorical probability*][fritzklingler2022]
  (arXiv:2207.05740 v3), Def. 20, Remark 21, Corollary 32.
* [Fritz, *A synthetic approach to Markov kernels, conditional independence
  and theorems on sufficient statistics*][fritz2020], Def. 12.1, Def. 12.16.
-/

@[expose] public section

universe v u

namespace CategoryTheory

namespace CopyDiscardCategory

open MonoidalCategory ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

/-- For `f : A ⟶ X ⊗ (Z ⊗ Y)` in a copy-discard category, `f` displays `X ⊥ Y | Z`: `f` equals
`b ≫ (Δ[Z] ▷ Y) ≫ (α_ Z Z Y).hom ≫ (h ▷ (Z ⊗ Y))` for some `b : A ⟶ Z ⊗ Y` and
`h : Z ⟶ X`, that is `b` with its `Z` output copied and `h` applied to the first copy
(arXiv:2207.05740, Def. 20, with the factors in the order `X`, `Z`, `Y` of its diagram). -/
def DisplaysCondIndepAsym {A X Z Y : C} (f : A ⟶ X ⊗ (Z ⊗ Y)) : Prop :=
  ∃ (b : A ⟶ Z ⊗ Y) (h : Z ⟶ X), f = b ≫ (Δ[Z] ▷ Y) ≫ (α_ Z Z Y).hom ≫ (h ▷ (Z ⊗ Y))

-- WITNESS: none (step of displaysCondIndepAsym_iff_exists; witnessed through it)
/-- For `m : A ⟶ Z`, `h : Z ⟶ X` and `k : Z ⊗ A ⟶ Y` in a copy-discard category,
`condIndepForm m ((ε[A] ▷ Z) ≫ (λ_ Z).hom ≫ h) k : A ⟶ X ⊗ (Z ⊗ Y)` equals the conditional
form `Δ[A] ≫ (m ▷ A) ≫ (Δ[Z] ▷ A) ≫ (α_ Z Z A).hom ≫ (Z ◁ k) : A ⟶ Z ⊗ Y` with its `Z` output
copied and `h` applied to the first copy. -/
theorem condIndepForm_discard_left {A X Z Y : C} (m : A ⟶ Z) (h : Z ⟶ X) (k : Z ⊗ A ⟶ Y) :
    condIndepForm m ((ε[A] ▷ Z) ≫ (λ_ Z).hom ≫ h) k =
      (Δ[A] ≫ (m ▷ A) ≫ (Δ[Z] ▷ A) ≫ (α_ Z Z A).hom ≫ (Z ◁ k)) ≫
        (Δ[Z] ▷ Y) ≫ (α_ Z Z Y).hom ≫ (h ▷ (Z ⊗ Y)) := by
  set G : A ⟶ Z ⊗ (Z ⊗ Y) := Δ[A] ≫ (m ▷ A) ≫ ((Δ[Z] ≫ Δ[Z] ▷ Z ≫ (α_ Z Z Z).hom) ▷ A) ≫
    (α_ Z (Z ⊗ Z) A).hom ≫ Z ◁ (α_ Z Z A).hom ≫ Z ◁ Z ◁ k with hG
  have e1 : condIndepForm m ((ε[A] ▷ Z) ≫ (λ_ Z).hom ≫ h) k =
      Δ[A] ≫ A ◁ G ≫ ε[A] ▷ (Z ⊗ (Z ⊗ Y)) ≫ (λ_ _).hom ≫ h ▷ (Z ⊗ Y) := by
    unfold condIndepForm
    rw [hG, ← comul_assoc, tensorHom_def']
    monoidal
  have e2 : Δ[A] ≫ A ◁ G ≫ ε[A] ▷ (Z ⊗ (Z ⊗ Y)) ≫ (λ_ _).hom = G := by
    rw [whisker_exchange_assoc, counit_comul_assoc, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  rw [e1, reassoc_of% e2, hG]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc]
  monoidal

-- WITNESS: none (step of displaysCondIndepAsym_iff_exists; witnessed through it)
/-- For `m : A ⟶ Z`, `h : Z ⟶ X` and `k : Z ⊗ A ⟶ Y` in a copy-discard category,
`condIndepForm m ((ε[A] ▷ Z) ≫ (λ_ Z).hom ≫ h) k : A ⟶ X ⊗ (Z ⊗ Y)` displays `X ⊥ Y | Z`
(arXiv:2207.05740, Def. 20 and Remark 21). -/
theorem displaysCondIndepAsym_condIndepForm {A X Z Y : C} (m : A ⟶ Z) (h : Z ⟶ X)
    (k : Z ⊗ A ⟶ Y) :
    DisplaysCondIndepAsym (condIndepForm m ((ε[A] ▷ Z) ≫ (λ_ Z).hom ≫ h) k) :=
  ⟨_, h, condIndepForm_discard_left m h k⟩

/-- In a copy-discard category with conditionals, `f : A ⟶ X ⊗ (Z ⊗ Y)` displays `X ⊥ Y | Z`
if and only if `f = condIndepForm m ((ε[A] ▷ Z) ≫ (λ_ Z).hom ≫ h) k` for some `m : A ⟶ Z`,
`h : Z ⟶ X` and `k : Z ⊗ A ⟶ Y` (arXiv:2207.05740, Def. 20 and Remark 21). -/
theorem displaysCondIndepAsym_iff_exists [HasConditionals C] {A X Z Y : C}
    (f : A ⟶ X ⊗ (Z ⊗ Y)) :
    DisplaysCondIndepAsym f ↔ ∃ (m : A ⟶ Z) (h : Z ⟶ X) (k : Z ⊗ A ⟶ Y),
      f = condIndepForm m ((ε[A] ▷ Z) ≫ (λ_ Z).hom ≫ h) k := by
  constructor
  · rintro ⟨b, h, rfl⟩
    obtain ⟨k, hk⟩ := HasConditionals.exists_isConditional b
    unfold IsConditional at hk
    refine ⟨marginalFst b, h, k, ?_⟩
    rw [condIndepForm_discard_left, ← hk]
  · rintro ⟨m, h, k, rfl⟩
    exact displaysCondIndepAsym_condIndepForm m h k

/-- In a copy-discard category with conditionals, if `f : A ⟶ X ⊗ (Z ⊗ Y)` displays
`X ⊥ Y | Z` in the sense of arXiv:2207.05740, Def. 20, then it displays the conditional
independence of `X` and `Y` given `Z` and `A` in the sense of Fritz 2020, Def. 12.16. -/
theorem DisplaysCondIndepAsym.displaysCondIndep [HasConditionals C] {A X Z Y : C}
    {f : A ⟶ X ⊗ (Z ⊗ Y)} (hf : DisplaysCondIndepAsym f) : DisplaysCondIndep f := by
  obtain ⟨m, h, k, rfl⟩ := (displaysCondIndepAsym_iff_exists f).1 hf
  exact ⟨m, _, k, rfl⟩

/-- In a copy-discard category, if a state `ψ : 𝟙_ C ⟶ X ⊗ (Z ⊗ Y)` displays `X ⊥ Y | Z` in
the sense of Fritz 2020, Def. 12.1, then it does in the sense of arXiv:2207.05740, Def. 20
(arXiv:2207.05740, Remark 21, in one direction and with no conditionals). -/
theorem DisplaysCondIndepState.displaysCondIndepAsym {X Z Y : C} {ψ : 𝟙_ C ⟶ X ⊗ (Z ⊗ Y)}
    (hψ : DisplaysCondIndepState ψ) : DisplaysCondIndepAsym ψ := by
  obtain ⟨φ, f, g, rfl⟩ := hψ
  refine ⟨φ ≫ Δ[Z] ≫ Z ◁ g, f, ?_⟩
  rw [comul_assoc_assoc, tensorHom_def']
  simp only [Category.assoc]
  rw [whisker_exchange_assoc]
  monoidal

/-- In a copy-discard category with conditionals, a state `ψ : 𝟙_ C ⟶ X ⊗ (Z ⊗ Y)` displays
`X ⊥ Y | Z` in the sense of arXiv:2207.05740, Def. 20 if and only if it does in the sense of
Fritz 2020, Def. 12.1 (arXiv:2207.05740, Def. 20 and Remark 21). -/
theorem displaysCondIndepAsym_iff_state [HasConditionals C] {X Z Y : C}
    (ψ : 𝟙_ C ⟶ X ⊗ (Z ⊗ Y)) : DisplaysCondIndepAsym ψ ↔ DisplaysCondIndepState ψ :=
  ⟨fun h => (displaysCondIndep_iff_state ψ).1 h.displaysCondIndep,
    DisplaysCondIndepState.displaysCondIndepAsym⟩

/-- In a copy-discard category, for `f : A ⟶ X ⊗ (Z ⊗ Y)` that displays `X ⊥ Y | Z` and any
`p : X ⟶ X'` and `q : Y ⟶ Y'`, `f ≫ (p ⊗ₘ (Z ◁ q)) : A ⟶ X' ⊗ (Z ⊗ Y')` displays
`X' ⊥ Y' | Z` (arXiv:2207.05740, Def. 20). -/
theorem DisplaysCondIndepAsym.comp_tensorHom {A X Z Y X' Y' : C} {f : A ⟶ X ⊗ (Z ⊗ Y)}
    (hf : DisplaysCondIndepAsym f) (p : X ⟶ X') (q : Y ⟶ Y') :
    DisplaysCondIndepAsym (f ≫ (p ⊗ₘ (Z ◁ q))) := by
  obtain ⟨b, h, rfl⟩ := hf
  refine ⟨b ≫ Z ◁ q, h ≫ p, ?_⟩
  simp only [Category.assoc, comp_whiskerRight]
  rw [whisker_exchange_assoc, tensorHom_def', ← whisker_exchange_assoc]
  monoidal

/-- In a copy-discard category, for `f : A ⟶ (X₁ ⊗ X₂) ⊗ (Z ⊗ (Y₁ ⊗ Y₂))` that displays
`X₁ ⊗ X₂ ⊥ Y₁ ⊗ Y₂ | Z`, the marginal of `f` that discards `X₂` and `Y₂`,
`A ⟶ X₁ ⊗ (Z ⊗ Y₁)`, displays `X₁ ⊥ Y₁ | Z` (arXiv:2207.05740, proof of Corollary 32). -/
theorem DisplaysCondIndepAsym.marginal {A X₁ X₂ Z Y₁ Y₂ : C}
    {f : A ⟶ (X₁ ⊗ X₂) ⊗ (Z ⊗ (Y₁ ⊗ Y₂))} (hf : DisplaysCondIndepAsym f) :
    DisplaysCondIndepAsym
      (f ≫ ((X₁ ◁ ε[X₂] ≫ (ρ_ X₁).hom) ⊗ₘ (Z ◁ (Y₁ ◁ ε[Y₂] ≫ (ρ_ Y₁).hom)))) :=
  hf.comp_tensorHom _ _

-- WITNESS: none (stability of Def. 20 under a deterministic isomorphism on the middle factor)
/-- In a copy-discard category, for `f : A ⟶ X ⊗ (Z ⊗ Y)` that displays `X ⊥ Y | Z` and an
isomorphism `r : Z ≅ Z'` with `r.hom` deterministic, `f ≫ X ◁ (r.hom ▷ Y) : A ⟶ X ⊗ (Z' ⊗ Y)`
displays `X ⊥ Y | Z'` (arXiv:2207.05740, Def. 20). -/
theorem DisplaysCondIndepAsym.comp_whiskerLeft_iso {A X Z Z' Y : C} {f : A ⟶ X ⊗ (Z ⊗ Y)}
    (hf : DisplaysCondIndepAsym f) (r : Z ≅ Z') [Deterministic r.hom] :
    DisplaysCondIndepAsym (f ≫ X ◁ (r.hom ▷ Y)) := by
  obtain ⟨b, h, rfl⟩ := hf
  refine ⟨b ≫ r.hom ▷ Y, r.inv ≫ h, ?_⟩
  have hc : r.hom ≫ Δ[Z'] = Δ[Z] ≫ (r.hom ⊗ₘ r.hom) := Deterministic.copy_natural r.hom
  calc _ = b ≫ Δ[Z] ▷ Y ⊗≫ (h ▷ Z ≫ X ◁ r.hom) ▷ Y ⊗≫ 𝟙 (X ⊗ (Z' ⊗ Y)) := by monoidal
    _ = b ≫ Δ[Z] ▷ Y ⊗≫ (Z ◁ r.hom ≫ (r.hom ≫ r.inv ≫ h) ▷ Z') ▷ Y ⊗≫ 𝟙 (X ⊗ (Z' ⊗ Y)) := by
      rw [← whisker_exchange, Iso.hom_inv_id_assoc]
    _ = b ≫ (Δ[Z] ≫ Z ◁ r.hom ≫ r.hom ▷ Z') ▷ Y ⊗≫ ((r.inv ≫ h) ▷ Z') ▷ Y ⊗≫
          𝟙 (X ⊗ (Z' ⊗ Y)) := by monoidal
    _ = b ≫ (r.hom ≫ Δ[Z']) ▷ Y ⊗≫ ((r.inv ≫ h) ▷ Z') ▷ Y ⊗≫ 𝟙 (X ⊗ (Z' ⊗ Y)) := by
      rw [hc, tensorHom_def']
    _ = _ := by monoidal

/-- For a list `L` of objects of a copy-discard category and lists `xs`, `zs`, `ys` of
positions of `L`, the morphism
`tensorList L ⟶ tensorList (xs.map L.get) ⊗ (tensorList (zs.map L.get) ⊗ tensorList (ys.map L.get))`
that copies `tensorList L` three times and applies `select L xs`, `select L zs` and
`select L ys` to the three copies, in this order. -/
def sel3 (L : List C) (xs zs ys : List (Fin L.length)) :
    tensorList L ⟶
      tensorList (xs.map L.get) ⊗ (tensorList (zs.map L.get) ⊗ tensorList (ys.map L.get)) :=
  Δ[tensorList L] ≫ (select L xs ⊗ₘ (Δ[tensorList L] ≫ (select L zs ⊗ₘ select L ys)))

/-- For `f : A ⟶ tensorList L` in a copy-discard category and lists `xs`, `zs`, `ys` of
positions of `L`, `f` displays `X ⊥ Y | Z` for the wires at `xs`, at `ys` and at `zs`: the
marginal `f ≫ sel3 L xs zs ys` displays it in the sense of `DisplaysCondIndepAsym`
(arXiv:2207.05740, Def. 20 with the convention of Corollary 32; positions may repeat and come
in any order). -/
def DisplaysCondIndepAt {A : C} {L : List C} (f : A ⟶ tensorList L)
    (xs zs ys : List (Fin L.length)) : Prop :=
  DisplaysCondIndepAsym (f ≫ sel3 L xs zs ys)

-- WITNESS: none (step of DisplaysCondIndepAt.reidx; witnessed through it)
/-- For a list `L` of objects of a copy-discard category, lists `xs`, `zs`, `ys` of positions
of `L`, a list `jx` of positions of `xs.map L.get` and a list `jy` of positions of
`ys.map L.get`, `sel3 L (jx.map (reidx xs)) zs (jy.map (reidx ys))` is `sel3 L xs zs ys`
followed by `select (xs.map L.get) jx` on the first factor and `select (ys.map L.get) jy` on
the third, each up to `eqToHom` of the equality `map_reidx_map_get` of the object lists. -/
theorem sel3_map_reidx (L : List C) (xs zs ys : List (Fin L.length))
    (jx : List (Fin (xs.map L.get).length)) (jy : List (Fin (ys.map L.get).length)) :
    sel3 L (jx.map (reidx xs)) zs (jy.map (reidx ys)) =
      sel3 L xs zs ys ≫
        ((select (xs.map L.get) jx ≫ eqToHom (congrArg tensorList (map_reidx_map_get xs jx).symm))
          ⊗ₘ (tensorList (zs.map L.get) ◁ (select (ys.map L.get) jy ≫
            eqToHom (congrArg tensorList (map_reidx_map_get ys jy).symm)))) := by
  simp only [sel3, select_map_reidx, Category.assoc, tensorHom_comp_tensorHom, ← id_tensorHom,
    Category.comp_id]

/-- In a copy-discard category, for `f : A ⟶ tensorList L` that displays `X ⊥ Y | Z` at the
lists of positions `xs`, `zs`, `ys` of `L`, and any list `jx` of positions of `xs.map L.get`
and `jy` of positions of `ys.map L.get`, `f` displays it at `jx.map (reidx xs)`, `zs`,
`jy.map (reidx ys)` (arXiv:2207.05740, Corollary 32 and its proof; the lists `jx` and `jy`
may repeat and reorder positions). -/
theorem DisplaysCondIndepAt.reidx {A : C} {L : List C} {f : A ⟶ tensorList L}
    {xs zs ys : List (Fin L.length)} (hf : DisplaysCondIndepAt f xs zs ys)
    (jx : List (Fin (xs.map L.get).length)) (jy : List (Fin (ys.map L.get).length)) :
    DisplaysCondIndepAt f (jx.map (reidx xs)) zs (jy.map (reidx ys)) := by
  unfold DisplaysCondIndepAt at hf ⊢
  rw [sel3_map_reidx, ← Category.assoc]
  exact hf.comp_tensorHom _ _

/-- In a copy-discard category, for wires `zs` and `ys` of `ws` and new wires `us` with no repeats
in `ws ++ us`, any `g : A ⟶ wireTensor ob ws` followed by the step of
`m : wireTensor ob zs ⟶ wireTensor ob us` that reads `zs` displays `us ⊥ ys | zs`
(arXiv:2207.05740, the notion of Def. 20). -/
theorem displaysCondIndepAsym_boxStep {W : Type*} [DecidableEq W] (ob : W → C) {A : C}
    {ws us zs ys : List W} (hn : (ws ++ us).Nodup)
    (g : A ⟶ wireTensor ob ws) (m : wireTensor ob zs ⟶ wireTensor ob us)
    (hz : ∀ v ∈ zs, v ∈ ws) (hy : ∀ v ∈ ys, v ∈ ws) (hu' : ∀ v ∈ us, v ∈ ws ++ us)
    (hz' : ∀ v ∈ zs, v ∈ ws ++ us) (hy' : ∀ v ∈ ys, v ∈ ws ++ us) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hz ≫ m)) ≫
      copyPair (posSel ob hu') (copyPair (posSel ob hz') (posSel ob hy'))) := by
  refine ⟨g ≫ copyPair (posSel ob hz) (posSel ob hy), m, ?_⟩
  have e : copyPair (posSel ob hz) (posSel ob hy) ≫ Δ[wireTensor ob zs] ▷ wireTensor ob ys =
      copyPair (copyPair (posSel ob hz) (posSel ob hz)) (posSel ob hy) := by
    rw [copyPair_comp_whiskerRight, Deterministic.copy_natural]
    rfl
  have p : copyPair (posSel ob hz') (posSel ob hy') =
      (wireAppend ob ws us).hom ≫ projFst _ _ ≫ copyPair (posSel ob hz) (posSel ob hy) := by
    rw [comp_copyPair (projFst _ _), comp_copyPair, posSel_append_left ob hn hz,
      posSel_append_left ob hn hy]
  rw [p, posSel_append_right ob hn (fun _ => id), posSel_self ob us hn.of_append_right,
    Category.comp_id, Category.assoc, Category.assoc, reassoc_of% e, copyPair_assoc_assoc,
    copyPair_comp_whiskerRight, boxStep_comp_copyPair', boxStep, Category.assoc,
    Iso.inv_hom_id_assoc, copyPair_comp_projSnd]

end CopyDiscardCategory

end CategoryTheory
