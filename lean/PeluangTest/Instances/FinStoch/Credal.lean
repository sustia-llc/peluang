/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.FinStoch.Credal
meta import Peluang.Instances.FinStoch.Credal
import PeluangLint

/-!
# Tests for `Peluang.Instances.FinStoch.Credal`

Each definition unfolded by `rfl`, each theorem applied at variables, `Decision.worst` and
`Decision.best` of `credalTable E u` as `lowerExpect` and `upperExpect` by `rfl`, instance search
for `Nonempty` on the carriers of `FinStoch.mk Bool`, of `J ⊗ P` and of `(J ⊗ P) ⊗ S`, the two
bounds at the index objects `J ⊗ P` and `(J ⊗ P) ⊗ S`, and the values of
`lowerExpect credalExample` and `upperExpect credalExample` at one function by `#guard`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped NNRat

namespace FinStoch

variable {J K O P S : FinStoch}

example [Nonempty J.carrier] (E : J ⟶ K) : Nonempty K.carrier :=
  nonempty_carrier_of_hom E

example [Nonempty J.carrier] (E : J ⟶ K) (g : K.carrier → ℚ) :
    lowerExpect E g = Finset.univ.inf' Finset.univ_nonempty (expectAt E g) :=
  rfl

example [Nonempty J.carrier] (E : J ⟶ K) (g : K.carrier → ℚ) :
    upperExpect E g = Finset.univ.sup' Finset.univ_nonempty (expectAt E g) :=
  rfl

example [Nonempty J.carrier] (E : J ⟶ K) (g : K.carrier → ℚ) :
    IsLeast (Set.range fun w : 𝟙_ FinStoch ⟶ J => expect (w ≫ E) g) (lowerExpect E g) :=
  isLeast_expect_comp_lowerExpect E g

example [Nonempty J.carrier] (E : J ⟶ K) (g : K.carrier → ℚ) :
    IsGreatest (Set.range fun w : 𝟙_ FinStoch ⟶ J => expect (w ≫ E) g) (upperExpect E g) :=
  isGreatest_expect_comp_upperExpect E g

example [Nonempty J.carrier] (E : J ⟶ K) (g : K.carrier → ℚ) :
    Finset.univ.inf' (Finset.univ_nonempty_iff.2 (nonempty_carrier_of_hom E)) g ≤
      lowerExpect E g :=
  inf'_le_lowerExpect E g

example [Nonempty J.carrier] (E : J ⟶ K) (g : K.carrier → ℚ) :
    upperExpect E g ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 (nonempty_carrier_of_hom E)) g :=
  upperExpect_le_sup' E g

example [Nonempty K.carrier] (g : K.carrier → ℚ) :
    lowerExpect (𝟙 K) g = Finset.univ.inf' Finset.univ_nonempty g :=
  lowerExpect_id g

example : Nonempty (FinStoch.mk Bool).carrier := inferInstance

example (g : Bool → ℚ) :
    expectAt credalExample g true = 7 / 25 * g true + 18 / 25 * g false :=
  expectAt_credalExample_true g

example (g : Bool → ℚ) :
    expectAt credalExample g false = 7 / 10 * g true + 3 / 10 * g false :=
  expectAt_credalExample_false g

example :
    Finset.univ.inf' Finset.univ_nonempty (fun b : Bool => if b then (4 : ℚ) else 0) <
      lowerExpect credalExample (fun b : Bool => if b then (4 : ℚ) else 0) :=
  inf'_lt_lowerExpect_credalExample

example [Nonempty J.carrier] (E : J ⟶ K) {g h : K.carrier → ℚ} (hgh : g ≤ h) :
    upperExpect E g ≤ upperExpect E h :=
  upperExpect_mono E hgh

example [Nonempty J.carrier] (E : J ⟶ K) (a : ℚ) : upperExpect E (fun _ => a) = a :=
  upperExpect_const E a

example [Nonempty J.carrier] (E : J ⟶ K) (g h : K.carrier → ℚ) :
    upperExpect E (g + h) ≤ upperExpect E g + upperExpect E h :=
  upperExpect_add_le E g h

example [Nonempty J.carrier] (E : J ⟶ K) {t : ℚ} (ht : 0 ≤ t) (g : K.carrier → ℚ) :
    upperExpect E (t • g) = t * upperExpect E g :=
  upperExpect_smul E ht g

example [Nonempty J.carrier] (E : J ⟶ K) (g : K.carrier → ℚ) :
    lowerExpect E g = -upperExpect E (-g) :=
  lowerExpect_eq_neg_upperExpect_neg E g

example :
    ∃ g h : Bool → ℚ, upperExpect credalExample (g + h) <
      upperExpect credalExample g + upperExpect credalExample h :=
  exists_upperExpect_add_lt

section CredalTable

variable {A : Type*}

example (E : J ⟶ K) (u : K.carrier → A → ℚ) :
    credalTable E u = fun j a => expectAt E (fun k => u k a) j :=
  rfl

example [Nonempty J.carrier] (E : J ⟶ K) (u : K.carrier → A → ℚ) (a : A) :
    Decision.worst (credalTable E u) a = lowerExpect E (fun k => u k a) :=
  rfl

example [Nonempty J.carrier] (E : J ⟶ K) (u : K.carrier → A → ℚ) (a : A) :
    Decision.best (credalTable E u) a = upperExpect E (fun k => u k a) :=
  rfl

example [Nonempty J.carrier] (E : J ⟶ K) (u : K.carrier → A → ℚ) (a : A) :
    IsLeast (Set.range fun w : 𝟙_ FinStoch ⟶ J => expect (w ≫ E) fun k => u k a)
      (Decision.worst (credalTable E u) a) :=
  isLeast_expect_comp_worst E u a

example [Nonempty J.carrier] (E : J ⟶ K) (u : K.carrier → A → ℚ) (a : A) :
    IsGreatest (Set.range fun w : 𝟙_ FinStoch ⟶ J => expect (w ≫ E) fun k => u k a)
      (Decision.best (credalTable E u) a) :=
  isGreatest_expect_comp_best E u a

example (E : J ⟶ K) (T : K ⊗ P ⟶ O) (c : O.carrier → ℚ) (j : J.carrier) (π : P.carrier) :
    credalTable E (fun k π' => expectAt T c (k, π')) j π =
      expectAt ((E ⊗ₘ 𝟙 P) ≫ T) c (j, π) :=
  credalTable_expectAt E T c j π

example [Fintype A] [Nonempty A] [Nonempty J.carrier] (E : J ⟶ K) (u : K.carrier → A → ℚ)
    (a : A) :
    IsGreatest (Set.range fun w : 𝟙_ FinStoch ⟶ J =>
        Finset.univ.sup' Finset.univ_nonempty (fun a' => expect (w ≫ E) fun k => u k a') -
          expect (w ≫ E) fun k => u k a)
      (Decision.maxRegret (credalTable E u) a) :=
  isGreatest_regret_expect_comp E u a

end CredalTable

example [Nonempty J.carrier] [Nonempty P.carrier] : Nonempty (J ⊗ P).carrier := inferInstance

example [Nonempty J.carrier] [Nonempty P.carrier] [Nonempty S.carrier] :
    Nonempty ((J ⊗ P) ⊗ S).carrier :=
  inferInstance

example [Nonempty J.carrier] [Nonempty P.carrier] (E : J ⊗ P ⟶ K) (g : K.carrier → ℚ) :
    IsLeast (Set.range fun w : 𝟙_ FinStoch ⟶ J ⊗ P => expect (w ≫ E) g) (lowerExpect E g) :=
  isLeast_expect_comp_lowerExpect E g

example [Nonempty J.carrier] [Nonempty P.carrier] [Nonempty S.carrier] (E : (J ⊗ P) ⊗ S ⟶ K)
    (g : K.carrier → ℚ) :
    IsGreatest (Set.range fun w : 𝟙_ FinStoch ⟶ (J ⊗ P) ⊗ S => expect (w ≫ E) g)
      (upperExpect E g) :=
  isGreatest_expect_comp_upperExpect E g

set_option linter.hashCommand false in
#guard lowerExpect credalExample (fun b : Bool => if b then (4 : ℚ) else 0) = 28 / 25

set_option linter.hashCommand false in
#guard upperExpect credalExample (fun b : Bool => if b then (4 : ℚ) else 0) = 14 / 5

end FinStoch
