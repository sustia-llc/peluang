/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Independence.WireSets
import PeluangLint

/-!
# Tests for `Peluang.Independence.WireSets`

`sel3W`, `filterPos`, `pairStep` and the two directions of `posSelIso` unfold to their definitions
by `rfl`, and `filterPos` at a list with a repeated wire gives the first position. `Deterministic`
of `copyPair` and of `(posSelIso ob hn hn' h h').hom` by instance search, at variables and at
nested tensor objects. Each theorem of the file applied at variables, and each theorem on
`copyPair`, the projections and the braiding that the file uses from `Peluang.Markov.CopyPair` and
`Peluang.Monoidal.WireList`.
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory ComonObj CopyDiscardCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory C]

/-! ### Pairings, projections and the braiding -/

example {S P Q : C} (x : S ⟶ P) (y : S ⟶ Q) [Deterministic x] [Deterministic y] :
    Deterministic (copyPair x y) :=
  inferInstance

example (X Y Z T : C) {S : C} (x : S ⟶ (X ⊗ Y) ⊗ Z) (y : S ⟶ T) [Deterministic x]
    [Deterministic y] : Deterministic (copyPair x y) :=
  inferInstance

example (X Y Z T : C) :
    Deterministic (copyPair (projSnd ((X ⊗ Y) ⊗ Z) T) (projFst ((X ⊗ Y) ⊗ Z) T)) :=
  inferInstance

example {S P : C} (x : S ⟶ P) : copyPair x ε[S] = x ≫ (ρ_ P).inv := copyPair_discard x

example {V Q P : C} (w : V ⟶ Q ⊗ P) :
    copyPair (𝟙 V) w ≫ (tensorLeftComm V Q P).hom =
      copyPair w (𝟙 V) ≫ (α_ Q P V).hom ≫ Q ◁ (β_ P V).hom :=
  copyPair_id_comp_tensorLeftComm w

example {V A R R' : C} (s : V ≅ A) [Deterministic s.hom] (n : A ⟶ R) (t : R ⟶ R') :
    copyPair ((s.hom ≫ n) ≫ t) (𝟙 V) = s.hom ≫ Δ[A] ≫ n ▷ A ≫ R ◁ s.inv ≫ t ▷ V :=
  copyPair_iso_hom_comp_id s n t

example {A R : C} (k : A ⟶ R) : Δ[A] ≫ k ▷ A ≫ R ◁ ε[A] ≫ (ρ_ R).hom = k :=
  copy_whiskerRight_comp_fst k

example {V X P Q : C} (x : V ⟶ P) (y : V ⊗ X ⟶ Q) :
    copyPair (projFst V X ≫ x) y = Δ[V] ▷ X ≫ (α_ V V X).hom ≫ (x ⊗ₘ y) :=
  copyPair_projFst_comp x y

example (X Y : C) : (β_ X Y).hom = copyPair (projSnd X Y) (projFst X Y) :=
  braiding_hom_eq_copyPair X Y

example (X Y : C) : (β_ X Y).hom ≫ projFst Y X = projSnd X Y := braiding_hom_comp_projFst X Y

example (X Y : C) : (β_ X Y).hom ≫ projSnd Y X = projFst X Y := braiding_hom_comp_projSnd X Y

example {V X P Q : C} (g : V ⟶ X) (x : V ⟶ P) (y : X ⊗ V ⟶ Q) :
    copyPair g (𝟙 V) ≫ copyPair y (projSnd X V ≫ x) = copyPair (copyPair g (𝟙 V) ≫ y) x :=
  copyPair_id_right_comp_copyPair_projSnd g x y

example {V U P Q : C} (f : V ⟶ U) (u : U ⟶ P) (v : U ⟶ Q) :
    copyPair (𝟙 V) f ≫ copyPair (projSnd V U ≫ u) (copyPair (projFst V U) (projSnd V U ≫ v)) =
      copyPair (𝟙 V) (f ≫ copyPair u v) ≫ (tensorLeftComm V P Q).hom :=
  copyPair_id_comp_copyPair_projSnd_projFst f u v

example {V U T P Q R : C} (w : T ≅ V ⊗ U) [Deterministic w.hom] (f : V ⟶ U) (u : U ⟶ P)
    (v : U ⟶ Q) (k : V ⊗ Q ⟶ R) :
    (copyPair (𝟙 V) f ≫ w.inv) ≫ copyPair (w.hom ≫ projSnd V U ≫ u)
        (copyPair (copyPair (w.hom ≫ projFst V U) (w.hom ≫ projSnd V U ≫ v) ≫ k) ε[T]) =
      copyPair (𝟙 V) (f ≫ copyPair u v) ≫ (tensorLeftComm V P Q).hom ≫
        P ◁ (k ≫ (ρ_ R).inv) :=
  copyPair_id_comp_inv_comp_copyPair w f u v k

/-! ### `DisplaysCondIndepAsym` in the form of a pairing -/

example {A X Z Y : C} (f : A ⟶ X ⊗ (Z ⊗ Y)) :
    DisplaysCondIndepAsym f ↔
      ∃ (b : A ⟶ Z ⊗ Y) (h : Z ⟶ X), f = b ≫ copyPair (projFst Z Y ≫ h) (𝟙 (Z ⊗ Y)) :=
  displaysCondIndepAsym_iff_copyPair f

example {A S X Z Y : C} (g : A ⟶ S) (z : S ⟶ Z) [Deterministic z] (y : S ⟶ Y) (h : Z ⟶ X) :
    DisplaysCondIndepAsym (g ≫ copyPair (z ≫ h) (copyPair z y)) :=
  displaysCondIndepAsym_comp_copyPair g z y h

example {A A' X Z Y : C} {f : A ⟶ X ⊗ (Z ⊗ Y)} (hf : DisplaysCondIndepAsym f) (k : A' ⟶ A) :
    DisplaysCondIndepAsym (k ≫ f) :=
  hf.precomp k

example {A A' X Z Y X' Z' Y' : C} {f : A ⟶ X ⊗ (Z ⊗ Y)} (hf : DisplaysCondIndepAsym f)
    (k : A' ⟶ A) (p : X ⟶ X') (r : Z ≅ Z') [Deterministic r.hom] (q : Y ⟶ Y') :
    DisplaysCondIndepAsym (k ≫ f ≫ (p ⊗ₘ (r.hom ⊗ₘ q))) :=
  hf.comp_tensorHom_iso k p r q

example {A A' X Z Y X' Z' Y' : C} (k : A' ≅ A) (p : X ≅ X') (r : Z ≅ Z') [Deterministic r.hom]
    (q : Y ≅ Y') (f : A ⟶ X ⊗ (Z ⊗ Y)) :
    DisplaysCondIndepAsym (k.hom ≫ f ≫ (p.hom ⊗ₘ (r.hom ⊗ₘ q.hom))) ↔ DisplaysCondIndepAsym f :=
  displaysCondIndepAsym_iso_comp_iff k p r q f

example {A X Z Y X' Z' Y' : C} {f : A ⟶ X ⊗ (Z ⊗ Y)} (hf : DisplaysCondIndepAsym f)
    (hX : X = X') (hZ : Z = Z') (hY : Y = Y') :
    DisplaysCondIndepAsym (f ≫ (eqToHom hX ⊗ₘ (eqToHom hZ ⊗ₘ eqToHom hY))) :=
  hf.comp_eqToHom hX hZ hY

example {A X Z Y Z' Y' : C} {f : A ⟶ X ⊗ (Z ⊗ Y)} (hf : DisplaysCondIndepAsym f)
    (j : Z ⊗ Y ⟶ Z' ⊗ Y') (q : Z' ⟶ Z)
    (hj : j ≫ copyPair (projFst Z' Y' ≫ q) (𝟙 (Z' ⊗ Y')) = copyPair (projFst Z Y) j) :
    DisplaysCondIndepAsym (f ≫ X ◁ j) :=
  hf.comp_whiskerLeft_of_peel j q hj

example {A X Z Y X' Z' : C} {f : A ⟶ X ⊗ (Z ⊗ Y)} (hf : DisplaysCondIndepAsym f)
    (n : X ⊗ Z ⟶ X' ⊗ Z')
    (hn : ∀ h : Z ⟶ X, ∃ (l : Z ⟶ Z') (r : Z' ⟶ X'),
      copyPair h (𝟙 Z) ≫ n = l ≫ copyPair r (𝟙 Z')) :
    DisplaysCondIndepAsym (f ≫ (α_ X Z Y).inv ≫ n ▷ Y ≫ (α_ X' Z' Y).hom) :=
  hf.comp_whiskerRight_of_factor n hn

example {X Z X' : C} (n : X ⊗ Z ⟶ X' ⊗ Z)
    (hn : n ≫ copyPair (projSnd X' Z) (𝟙 (X' ⊗ Z)) = copyPair (projSnd X Z) n) (h : Z ⟶ X) :
    ∃ (l : Z ⟶ Z) (r : Z ⟶ X'), copyPair h (𝟙 Z) ≫ n = l ≫ copyPair r (𝟙 Z) :=
  exists_comp_copyPair_of_snd n hn h

example [HasConditionals C] {X Z X' Z' : C} (n : X ⊗ Z ⟶ X' ⊗ Z') (q : Z' ⟶ Z)
    (hn : n ≫ copyPair (projSnd X' Z' ≫ q) (𝟙 (X' ⊗ Z')) = copyPair (projSnd X Z) n)
    (h : Z ⟶ X) :
    ∃ (l : Z ⟶ Z') (r : Z' ⟶ X'), copyPair h (𝟙 Z) ≫ n = l ≫ copyPair r (𝟙 Z') :=
  exists_comp_copyPair_of_hasConditionals n q hn h

section Wires

variable {W : Type*} [DecidableEq W] (ob : W → C)

/-! ### The selection of the wires in three sets -/

example (ws : List W) (X Z Y : Finset W) :
    sel3W ob ws X Z Y =
      copyPair (posSel ob fun _ h => List.mem_of_mem_filter h)
        (copyPair (posSel ob fun _ h => List.mem_of_mem_filter h)
          (posSel ob fun _ h => List.mem_of_mem_filter h)) :=
  rfl

example (ws : List W) (S : Finset W) {n : ℕ} (h : n = ws.length) :
    filterPos ws S h =
      (wirePos ws (ws.filter (· ∈ S)) fun _ hv => List.mem_of_mem_filter hv).map
        (Fin.cast h.symm) :=
  rfl

example : filterPos ([5, 7, 5, 8] : List ℕ) {5, 8} (n := 4) rfl = [0, 0, 3] := by
  decide

example {ws us : List W} {P Q : Finset W} (hn : (ws ++ us).Nodup) (hPQ : Disjoint P Q) :
    ((ws.filter (· ∈ P) ++ ws.filter (· ∈ Q)) ++ us).Nodup :=
  nodup_filter_append_filter_append hn hPQ

example {ws : List W} {P Q : Finset W} {v : W} (hv : v ∈ ws) (h : v ∈ P ∪ Q) :
    v ∈ ws.filter (· ∈ P) ++ ws.filter (· ∈ Q) :=
  mem_filter_append_filter hv h

example {ws us : List W} {P : Finset W} (Q : Finset W) {v : W}
    (hv : v ∈ (ws ++ us).filter (· ∈ P)) : v ∈ (ws.filter (· ∈ P) ++ ws.filter (· ∈ Q)) ++ us :=
  mem_append_of_mem_filter_left Q hv

example {ws us : List W} (P : Finset W) {Q : Finset W} {v : W}
    (hv : v ∈ (ws ++ us).filter (· ∈ Q)) : v ∈ (ws.filter (· ∈ P) ++ ws.filter (· ∈ Q)) ++ us :=
  mem_append_of_mem_filter_right P hv

example {us : List W} {P Q R : Finset W} (hu : ∀ v ∈ us, v ∈ P ∪ Q) (hP : Disjoint R P)
    (hQ : Disjoint R Q) : us.filter (· ∈ R) = [] :=
  filter_eq_nil_of_disjoint hu hP hQ

/-! ### The step of a box on a pair of selections -/

example {ps qs rs us ps' qs' : List W} (m : wireTensor ob rs ⟶ wireTensor ob us)
    (hr : ∀ v ∈ rs, v ∈ ps ++ qs) (hp' : ∀ v ∈ ps', v ∈ (ps ++ qs) ++ us)
    (hq' : ∀ v ∈ qs', v ∈ (ps ++ qs) ++ us) :
    pairStep ob m hr hp' hq' =
      (wireAppend ob ps qs).inv ≫ boxStep ob (posSel ob hr ≫ m) ≫
        copyPair (posSel ob hp') (posSel ob hq') :=
  rfl

example {ws ps qs rs us ps' qs' : List W} (hn : (ws ++ us).Nodup)
    (hn' : ((ps ++ qs) ++ us).Nodup) (m : wireTensor ob rs ⟶ wireTensor ob us)
    (hrs : ∀ v ∈ rs, v ∈ ws) (hr : ∀ v ∈ rs, v ∈ ps ++ qs) (hp : ∀ v ∈ ps, v ∈ ws)
    (hq : ∀ v ∈ qs, v ∈ ws) (hp' : ∀ v ∈ ps', v ∈ (ps ++ qs) ++ us)
    (hq' : ∀ v ∈ qs', v ∈ (ps ++ qs) ++ us) (hp'' : ∀ v ∈ ps', v ∈ ws ++ us)
    (hq'' : ∀ v ∈ qs', v ∈ ws ++ us) :
    boxStep ob (posSel ob hrs ≫ m) ≫ copyPair (posSel ob hp'') (posSel ob hq'') =
      copyPair (posSel ob hp) (posSel ob hq) ≫ pairStep ob m hr hp' hq' :=
  boxStep_comp_copyPair_posSel ob hn hn' m hrs hr hp hq hp' hq' hp'' hq''

example {ps qs rs us ps' qs' vs : List W} (hn' : ((ps ++ qs) ++ us).Nodup)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hr : ∀ v ∈ rs, v ∈ ps ++ qs)
    (hp' : ∀ v ∈ ps', v ∈ (ps ++ qs) ++ us) (hq' : ∀ v ∈ qs', v ∈ (ps ++ qs) ++ us)
    (hv : ∀ v ∈ vs, v ∈ ps ++ qs) (hv' : ∀ v ∈ vs, v ∈ (ps ++ qs) ++ us)
    (t : wireTensor ob ps' ⊗ wireTensor ob qs' ⟶ wireTensor ob vs)
    (ht : copyPair (posSel ob hp') (posSel ob hq') ≫ t = posSel ob hv') :
    pairStep ob m hr hp' hq' ≫ copyPair t (𝟙 _) =
      copyPair ((wireAppend ob ps qs).inv ≫ posSel ob hv) (pairStep ob m hr hp' hq') :=
  pairStep_comp_copyPair ob hn' m hr hp' hq' hv hv' t ht

example {ps qs rs us ps' qs' : List W} (hn' : ((ps ++ qs) ++ us).Nodup)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hr : ∀ v ∈ rs, v ∈ ps ++ qs)
    (hp' : ∀ v ∈ ps', v ∈ (ps ++ qs) ++ us) (hq' : ∀ v ∈ qs', v ∈ (ps ++ qs) ++ us)
    (hpp : ∀ v ∈ ps, v ∈ ps') :
    pairStep ob m hr hp' hq' ≫ copyPair (projFst _ _ ≫ posSel ob hpp) (𝟙 _) =
      copyPair (projFst _ _) (pairStep ob m hr hp' hq') :=
  pairStep_comp_copyPair_projFst ob hn' m hr hp' hq' hpp

example {ps qs rs us ps' qs' : List W} (hn' : ((ps ++ qs) ++ us).Nodup)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hr : ∀ v ∈ rs, v ∈ ps ++ qs)
    (hp' : ∀ v ∈ ps', v ∈ (ps ++ qs) ++ us) (hq' : ∀ v ∈ qs', v ∈ (ps ++ qs) ++ us)
    (hqq : ∀ v ∈ qs, v ∈ qs') :
    pairStep ob m hr hp' hq' ≫ copyPair (projSnd _ _ ≫ posSel ob hqq) (𝟙 _) =
      copyPair (projSnd _ _) (pairStep ob m hr hp' hq') :=
  pairStep_comp_copyPair_projSnd ob hn' m hr hp' hq' hqq

example {ws zs xs : List W} (hn : (ws ++ (zs ++ xs)).Nodup)
    (f : wireTensor ob ws ⟶ wireTensor ob (zs ++ xs)) (hx' : ∀ v ∈ xs, v ∈ ws ++ (zs ++ xs))
    (hz' : ∀ v ∈ ws ++ zs, v ∈ ws ++ (zs ++ xs))
    (hy' : ∀ v ∈ ([] : List W), v ∈ ws ++ (zs ++ xs)) :
    boxStep ob f ≫ copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy')) =
      copyPair (𝟙 _) (f ≫ (wireAppend ob zs xs).hom ≫ (β_ _ _).hom) ≫
        (tensorLeftComm _ _ _).hom ≫ _ ◁ ((wireAppend ob ws zs).inv ≫ (ρ_ _).inv) :=
  boxStep_comp_copyPair_posSel_nil ob hn f hx' hz' hy'

/-! ### The start and the two steps -/

example {ws : List W} {X Z Y : Finset W} (hws : ∀ w ∈ ws, w ∈ Y ∪ Z) (hXY : Disjoint X Y)
    (hXZ : Disjoint X Z) : DisplaysCondIndepAsym (sel3W ob ws X Z Y) :=
  displaysCondIndepAsym_sel3W ob hws hXY hXZ

example {A : C} {ws us rs xs zs ys xs' zs' ys' : List W} (hn : (ws ++ us).Nodup)
    (hn' : ((zs ++ ys) ++ us).Nodup) (g : A ⟶ wireTensor ob ws)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hrs : ∀ v ∈ rs, v ∈ ws)
    (hr : ∀ v ∈ rs, v ∈ zs ++ ys) (hx : ∀ v ∈ xs, v ∈ ws) (hz : ∀ v ∈ zs, v ∈ ws)
    (hy : ∀ v ∈ ys, v ∈ ws) (ex : xs' = xs) (hzz : ∀ v ∈ zs, v ∈ zs')
    (hz'' : ∀ v ∈ zs', v ∈ (zs ++ ys) ++ us) (hy'' : ∀ v ∈ ys', v ∈ (zs ++ ys) ++ us)
    (hx' : ∀ v ∈ xs', v ∈ ws ++ us) (hz' : ∀ v ∈ zs', v ∈ ws ++ us)
    (hy' : ∀ v ∈ ys', v ∈ ws ++ us)
    (hg : DisplaysCondIndepAsym
      (g ≫ copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy)))) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫
      copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy'))) :=
  displaysCondIndepAsym_boxStep_of_right ob hn hn' g m hrs hr hx hz hy ex hzz hz'' hy'' hx' hz'
    hy' hg

example {A : C} {ws us rs : List W} {X Z Y : Finset W} (hn : (ws ++ us).Nodup)
    (g : A ⟶ wireTensor ob ws) (m : wireTensor ob rs ⟶ wireTensor ob us)
    (hrs : ∀ v ∈ rs, v ∈ ws) (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hr : ∀ v ∈ rs, v ∈ Y ∪ Z) (hu : ∀ v ∈ us, v ∈ Y ∪ Z)
    (hg : DisplaysCondIndepAsym (g ≫ sel3W ob ws X Z Y)) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫ sel3W ob (ws ++ us) X Z Y) :=
  displaysCondIndepAsym_boxStep_sel3W_right ob hn g m hrs hXY hXZ hYZ hr hu hg

example {A : C} {ws us rs xs zs ys xs' zs' ys' : List W} (hn : (ws ++ us).Nodup)
    (hn' : ((xs ++ zs) ++ us).Nodup) (g : A ⟶ wireTensor ob ws)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hrs : ∀ v ∈ rs, v ∈ ws)
    (hr : ∀ v ∈ rs, v ∈ xs ++ zs) (hx : ∀ v ∈ xs, v ∈ ws) (hz : ∀ v ∈ zs, v ∈ ws)
    (hy : ∀ v ∈ ys, v ∈ ws) (ey : ys' = ys) (hx'' : ∀ v ∈ xs', v ∈ (xs ++ zs) ++ us)
    (hz'' : ∀ v ∈ zs', v ∈ (xs ++ zs) ++ us) (hx' : ∀ v ∈ xs', v ∈ ws ++ us)
    (hz' : ∀ v ∈ zs', v ∈ ws ++ us) (hy' : ∀ v ∈ ys', v ∈ ws ++ us)
    (hfac : ∀ h : wireTensor ob zs ⟶ wireTensor ob xs,
      ∃ (l : wireTensor ob zs ⟶ wireTensor ob zs') (r : wireTensor ob zs' ⟶ wireTensor ob xs'),
        copyPair h (𝟙 _) ≫ pairStep ob m hr hx'' hz'' = l ≫ copyPair r (𝟙 _))
    (hg : DisplaysCondIndepAsym
      (g ≫ copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy)))) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫
      copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy'))) :=
  displaysCondIndepAsym_boxStep_of_left_of_factor ob hn hn' g m hrs hr hx hz hy ey hx'' hz'' hx'
    hz' hy' hfac hg

example [HasConditionals C] {A : C} {ws us rs xs zs ys xs' zs' ys' : List W}
    (hn : (ws ++ us).Nodup) (hn' : ((xs ++ zs) ++ us).Nodup) (g : A ⟶ wireTensor ob ws)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hrs : ∀ v ∈ rs, v ∈ ws)
    (hr : ∀ v ∈ rs, v ∈ xs ++ zs) (hx : ∀ v ∈ xs, v ∈ ws) (hz : ∀ v ∈ zs, v ∈ ws)
    (hy : ∀ v ∈ ys, v ∈ ws) (ey : ys' = ys) (hzz : ∀ v ∈ zs, v ∈ zs')
    (hx'' : ∀ v ∈ xs', v ∈ (xs ++ zs) ++ us) (hz'' : ∀ v ∈ zs', v ∈ (xs ++ zs) ++ us)
    (hx' : ∀ v ∈ xs', v ∈ ws ++ us) (hz' : ∀ v ∈ zs', v ∈ ws ++ us)
    (hy' : ∀ v ∈ ys', v ∈ ws ++ us)
    (hg : DisplaysCondIndepAsym
      (g ≫ copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy)))) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫
      copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy'))) :=
  displaysCondIndepAsym_boxStep_of_left ob hn hn' g m hrs hr hx hz hy ey hzz hx'' hz'' hx' hz'
    hy' hg

example {A : C} {ws us rs xs zs ys xs' zs' ys' : List W} (hn : (ws ++ us).Nodup)
    (hn' : ((xs ++ zs) ++ us).Nodup) (g : A ⟶ wireTensor ob ws)
    (m : wireTensor ob rs ⟶ wireTensor ob us) (hrs : ∀ v ∈ rs, v ∈ ws)
    (hr : ∀ v ∈ rs, v ∈ xs ++ zs) (hx : ∀ v ∈ xs, v ∈ ws) (hz : ∀ v ∈ zs, v ∈ ws)
    (hy : ∀ v ∈ ys, v ∈ ws) (ey : ys' = ys) (ez : zs' = zs)
    (hx'' : ∀ v ∈ xs', v ∈ (xs ++ zs) ++ us) (hx' : ∀ v ∈ xs', v ∈ ws ++ us)
    (hz' : ∀ v ∈ zs', v ∈ ws ++ us) (hy' : ∀ v ∈ ys', v ∈ ws ++ us)
    (hg : DisplaysCondIndepAsym
      (g ≫ copyPair (posSel ob hx) (copyPair (posSel ob hz) (posSel ob hy)))) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫
      copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy'))) :=
  displaysCondIndepAsym_boxStep_of_left_of_eq ob hn hn' g m hrs hr hx hz hy ey ez hx'' hx' hz'
    hy' hg

example [HasConditionals C] {A : C} {ws us rs : List W} {X Z Y : Finset W}
    (hn : (ws ++ us).Nodup) (g : A ⟶ wireTensor ob ws) (m : wireTensor ob rs ⟶ wireTensor ob us)
    (hrs : ∀ v ∈ rs, v ∈ ws) (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    (hr : ∀ v ∈ rs, v ∈ X ∪ Z) (hu : ∀ v ∈ us, v ∈ X ∪ Z)
    (hg : DisplaysCondIndepAsym (g ≫ sel3W ob ws X Z Y)) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫ sel3W ob (ws ++ us) X Z Y) :=
  displaysCondIndepAsym_boxStep_sel3W_left ob hn g m hrs hXY hXZ hYZ hr hu hg

example {A : C} {ws us rs : List W} {X Z Y : Finset W} (hn : (ws ++ us).Nodup)
    (g : A ⟶ wireTensor ob ws) (m : wireTensor ob rs ⟶ wireTensor ob us)
    (hrs : ∀ v ∈ rs, v ∈ ws) (hXY : Disjoint X Y) (hXZ : Disjoint X Z)
    (hr : ∀ v ∈ rs, v ∈ X ∪ Z) (hu : ∀ v ∈ us, v ∈ X)
    (hg : DisplaysCondIndepAsym (g ≫ sel3W ob ws X Z Y)) :
    DisplaysCondIndepAsym ((g ≫ boxStep ob (posSel ob hrs ≫ m)) ≫ sel3W ob (ws ++ us) X Z Y) :=
  displaysCondIndepAsym_boxStep_sel3W_left_of_forall_mem ob hn g m hrs hXY hXZ hr hu hg

/-! ### A reordering of the list of wires -/

example {ws vs : List W} (hn : ws.Nodup) (hn' : vs.Nodup) (h : ∀ v ∈ vs, v ∈ ws)
    (h' : ∀ v ∈ ws, v ∈ vs) :
    (posSelIso ob hn hn' h h').hom = posSel ob h ∧ (posSelIso ob hn hn' h h').inv = posSel ob h' :=
  ⟨rfl, rfl⟩

example {ws vs : List W} (hn : ws.Nodup) (hn' : vs.Nodup) (h : ∀ v ∈ vs, v ∈ ws)
    (h' : ∀ v ∈ ws, v ∈ vs) : Deterministic (posSelIso ob hn hn' h h').hom :=
  inferInstance

example (X Y Z : C) {ws vs : List W} (hn : ws.Nodup) (hn' : vs.Nodup) (h : ∀ v ∈ vs, v ∈ ws)
    (h' : ∀ v ∈ ws, v ∈ vs) :
    Deterministic (posSelIso (fun _ => (X ⊗ Y) ⊗ Z) hn hn' h h').hom :=
  inferInstance

example {A : C} {ws vs : List W} {X Z Y : Finset W} (hn : ws.Nodup) (hn' : vs.Nodup)
    (h : ∀ v ∈ vs, v ∈ ws) (h' : ∀ v ∈ ws, v ∈ vs) {f : A ⟶ wireTensor ob ws}
    (hf : DisplaysCondIndepAsym (f ≫ sel3W ob ws X Z Y)) :
    DisplaysCondIndepAsym ((f ≫ posSel ob h) ≫ sel3W ob vs X Z Y) :=
  hf.comp_posSel ob hn hn' h h'

/-! ### A selection of some of the wires -/

example {A : C} {l lx lz ly xs zs ys : List W} (hn : l.Nodup) (hnx : (lx ++ lz).Nodup)
    (hny : (lz ++ ly).Nodup) (hlx : ∀ v ∈ lx, v ∈ l) (hlz : ∀ v ∈ lz, v ∈ l)
    (hly : ∀ v ∈ ly, v ∈ l) (hx : ∀ v ∈ xs, v ∈ lx ++ lz) (hz : ∀ v ∈ zs, v ∈ lz)
    (hzz : ∀ v ∈ lz, v ∈ zs) (hy : ∀ v ∈ ys, v ∈ lz ++ ly) (hx' : ∀ v ∈ xs, v ∈ l)
    (hz' : ∀ v ∈ zs, v ∈ l) (hy' : ∀ v ∈ ys, v ∈ l) {g : A ⟶ wireTensor ob l}
    (hg : DisplaysCondIndepAsym
      (g ≫ copyPair (posSel ob hlx) (copyPair (posSel ob hlz) (posSel ob hly)))) :
    DisplaysCondIndepAsym
      (g ≫ copyPair (posSel ob hx') (copyPair (posSel ob hz') (posSel ob hy'))) :=
  hg.comp_copyPair_posSel ob hn hnx hny hlx hlz hly hx hz hzz hy hx' hz' hy'

/-! ### The positions of the wires in three sets -/

example {ws vs : List W} (idx : List (Fin ws.length)) (h : idx.map ws.get = vs) :
    (idx.map (Fin.cast (List.length_map ob).symm)).map (ws.map ob).get = vs.map ob :=
  map_cast_map_get ob idx h

example (ws : List W) (S : Finset W) :
    (filterPos ws S (List.length_map ob)).map (ws.map ob).get = (ws.filter (· ∈ S)).map ob :=
  map_get_filterPos ob ws S

example (ws : List W) (X Z Y : Finset W) :
    sel3W ob ws X Z Y =
      sel3 (ws.map ob) (filterPos ws X (List.length_map ob)) (filterPos ws Z (List.length_map ob))
          (filterPos ws Y (List.length_map ob)) ≫
        (eqToHom (congrArg tensorList (map_get_filterPos ob ws X)) ⊗ₘ
          (eqToHom (congrArg tensorList (map_get_filterPos ob ws Z)) ⊗ₘ
            eqToHom (congrArg tensorList (map_get_filterPos ob ws Y)))) :=
  sel3W_eq_sel3 ob ws X Z Y

example {A : C} {ws : List W} {X Z Y : Finset W} {f : A ⟶ wireTensor ob ws}
    (hf : DisplaysCondIndepAsym (f ≫ sel3W ob ws X Z Y)) :
    DisplaysCondIndepAt (L := ws.map ob) f (filterPos ws X (List.length_map ob))
      (filterPos ws Z (List.length_map ob)) (filterPos ws Y (List.length_map ob)) :=
  hf.displaysCondIndepAt ob

end Wires

end CategoryTheory
