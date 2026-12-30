/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.Category.Stoch
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Peluang.Conditional

/-!
# Conditionals in `Stoch`

## Main definitions

* `Stoch.ker`, `Stoch.ker₂` - the kernel of a morphism of `Stoch`.
* `Stoch.of`, `Stoch.ofKernel`, `Stoch.ofMeasure` - the object of a measurable space, the morphism
  of a Markov kernel and the state of a probability measure.
* `Stoch.cond` - the conditional of `f : A ⟶ X ⊗ Y` given by `Kernel.condKernel`.

## Main results

* `Stoch.isConditional_iff` - conditionals in `Stoch` as an equation of kernels.
* `Stoch.isConditional_cond`, `Stoch.exists_isConditional` - they exist for a standard Borel `Y`
  and `A`, `X` with `CountableOrCountablyGenerated A X`.
* `Stoch.isConditional_ofMeasure_iff`, `Stoch.isConditional_ofMeasure_iff_setLIntegral`,
  `Stoch.isConditional_of_hasCondDistrib` - the conditionals of a state.

## References

* [Fritz, *A synthetic approach to Markov kernels, conditional independence
  and theorems on sufficient statistics*][fritz2020], Example 11.3, Def. 11.5, Example 11.7.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ComonObj CopyDiscardCategory MeasureTheory ProbabilityTheory
open scoped SFinKer

universe u

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ}

-- WITNESS: none (a step of the proof of Stoch.isConditional_iff)
/-- For Markov kernels `m` from `α` to `β` and `η` from `β × α` to `γ`, copying the input, applying
`m` to one copy, copying its output and applying `η` is the composition-product of `m` and `η` with
its inputs swapped. -/
theorem conditional_form_eq_compProd (m : Kernel α β) [IsMarkovKernel m]
    (η : Kernel (β × α) γ) [IsMarkovKernel η] :
    ((((Kernel.id ∥ₖ η) ∘ₖ deterministic MeasurableEquiv.prodAssoc (by fun_prop)) ∘ₖ
      (copy β ∥ₖ Kernel.id)) ∘ₖ (m ∥ₖ Kernel.id)) ∘ₖ copy α = m ⊗ₖ η.swapLeft := by
  ext a s hs
  have h0 : copy β ∥ₖ (Kernel.id : Kernel α α) =
      deterministic (Prod.map (fun b => (b, b)) id) (by fun_prop) :=
    deterministic_parallelComp_deterministic (by fun_prop) measurable_id
  have h1 : ((Kernel.id : Kernel β β) ∥ₖ η) ∘ₖ
      deterministic MeasurableEquiv.prodAssoc (by fun_prop) ∘ₖ (copy β ∥ₖ Kernel.id) =
      ((Kernel.id : Kernel β β) ∥ₖ η).comap (fun p : β × α => (p.1, p.1, p.2))
        (by fun_prop) := by
    rw [h0, comp_assoc, deterministic_comp_deterministic, comp_deterministic_eq_comap]
    rfl
  rw [h1, copy, comp_deterministic_eq_comap, comap_apply, comp_apply' _ _ _ hs,
    lintegral_parallelComp _ (by exact Kernel.measurable_coe _ hs), compProd_apply hs]
  refine lintegral_congr fun b => ?_
  rw [Kernel.id_apply, lintegral_dirac' _ (by
    exact (Kernel.measurable_coe _ hs).comp (by fun_prop)), comap_apply, parallelComp_apply' hs,
    Kernel.id_apply, lintegral_dirac' _ (measurable_measure_prodMk_left hs), swapLeft_apply]
  rfl

-- WITNESS: none (a step of the proof of Stoch.isConditional_iff)
/-- For a kernel `κ` from `α` to `β × γ`, discarding the second output and removing the unit is
`fst κ`. -/
theorem marginal_form_eq_fst (κ : Kernel α (β × γ)) :
    (Kernel.id.map (Prod.fst : β × PUnit.{u + 1} → β) ∘ₖ
      (Kernel.id ∥ₖ discard γ)) ∘ₖ κ = fst κ := by
  have h : Kernel.id.map (Prod.fst : β × PUnit.{u + 1} → β) ∘ₖ (Kernel.id ∥ₖ discard γ) =
      deterministic Prod.fst measurable_fst := by
    have h0 : (Kernel.id : Kernel β β) ∥ₖ (discard γ : Kernel γ PUnit.{u + 1}) =
        deterministic (Prod.map id fun _ => PUnit.unit) (by fun_prop) :=
      deterministic_parallelComp_deterministic measurable_id (by fun_prop)
    rw [h0, id_map measurable_fst, deterministic_comp_deterministic]
    rfl
  rw [h, deterministic_comp_eq_map, fst_eq]

end ProbabilityTheory.Kernel

namespace Stoch

variable {A X Y : Stoch.{u}}

/-- The kernel of a morphism of `Stoch`. -/
abbrev ker (f : X ⟶ Y) : Kernel X.obj Y.obj := f.hom.hom

/-- The kernel of a morphism of `Stoch` into a tensor product, as a kernel into the product. -/
abbrev ker₂ (f : A ⟶ X ⊗ Y) : Kernel A.obj (X.obj × Y.obj) := f.hom.hom

/-- The object of `Stoch` on a measurable space. -/
abbrev of (X : Type u) [MeasurableSpace X] : Stoch.{u} := ⟨SFinKer.of X⟩

/-- The morphism of `Stoch` of a Markov kernel. -/
noncomputable def ofKernel (κ : Kernel X.obj Y.obj) [IsMarkovKernel κ] : X ⟶ Y :=
  ⟨⟨κ, inferInstance⟩, ‹_›⟩

/-- The state of `Stoch` of a probability measure. -/
noncomputable def ofMeasure (μ : Measure X.obj) [IsProbabilityMeasure μ] : 𝟙_ Stoch.{u} ⟶ X :=
  ofKernel (X := 𝟙_ Stoch.{u}) (Kernel.const PUnit.{u + 1} μ)

-- WITNESS: none (about kernels; the finite form is FinStoch.conditional_form_mass)
/-- For `f : A ⟶ X ⊗ Y` and `g : X ⊗ A ⟶ Y` in `Stoch`, `g` is a conditional of `f` on `X` iff the
kernel of `f` is the composition-product of its first marginal and the kernel of `g` with its inputs
swapped (Fritz 2020, Def. 11.5 (p. 42), whose equation is of morphisms of any Markov category). -/
theorem isConditional_iff (f : A ⟶ X ⊗ Y) (g : X ⊗ A ⟶ Y) :
    IsConditional f g ↔ ker₂ f = Kernel.fst (ker₂ f) ⊗ₖ (ker g).swapLeft := by
  have : IsMarkovKernel (ker₂ f) := f.property
  have : IsMarkovKernel (α := X.obj × A.obj) (ker g) := g.property
  rw [← Kernel.conditional_form_eq_compProd, ← Kernel.marginal_form_eq_fst.{u}]
  exact ⟨fun h => congrArg (fun k => ker k) h,
    fun h => WideSubcategory.hom_ext _ (SFinKer.hom_ext h)⟩

/-- For `f : A ⟶ X ⊗ Y` in `Stoch` with `Y` standard Borel and nonempty, and `A` countable or `X`
countably generated, the morphism `X ⊗ A ⟶ Y` of `Kernel.condKernel` with its inputs swapped. -/
noncomputable def cond [StandardBorelSpace Y.obj] [Nonempty Y.obj]
    [MeasurableSpace.CountableOrCountablyGenerated A.obj X.obj] (f : A ⟶ X ⊗ Y) : X ⊗ A ⟶ Y :=
  have : IsMarkovKernel (ker₂ f) := f.property
  ⟨⟨(Kernel.condKernel (ker₂ f)).comap Prod.swap measurable_swap, inferInstance⟩,
    Kernel.IsMarkovKernel.comap _ measurable_swap⟩

-- WITNESS: none (about measures; the finite form is FinStoch.isConditional_cond)
/-- For `f : A ⟶ X ⊗ Y` in `Stoch` with `Y` standard Borel and nonempty, and `A` countable or `X`
countably generated, `cond f` is a conditional of `f` on `X` (Fritz 2020, Def. 11.5 (p. 42)). -/
theorem isConditional_cond [StandardBorelSpace Y.obj] [Nonempty Y.obj]
    [MeasurableSpace.CountableOrCountablyGenerated A.obj X.obj] (f : A ⟶ X ⊗ Y) :
    IsConditional f (cond f) := by
  have : IsMarkovKernel (ker₂ f) := f.property
  rw [isConditional_iff]
  exact ((ker₂ f).disintegrate (ker₂ f).condKernel).symm

-- WITNESS: none (about measures; the finite form is FinStoch.isConditional_cond)
/-- For `f : A ⟶ X ⊗ Y` in `Stoch` with `Y` standard Borel, and `A` countable or `X` countably
generated, `f` has a conditional on `X`, also for an empty `Y`. Fritz 2020, Example 11.7 (p. 43)
states it for `A`, `X` and `Y` standard Borel. -/
theorem exists_isConditional [StandardBorelSpace Y.obj]
    [MeasurableSpace.CountableOrCountablyGenerated A.obj X.obj] (f : A ⟶ X ⊗ Y) :
    ∃ g, IsConditional f g := by
  rcases isEmpty_or_nonempty Y.obj with hY | hY
  · have hA : IsEmpty A.obj := ⟨fun a => by
      have : IsMarkovKernel (ker₂ f) := f.property
      exact (isEmptyElim (ker₂ f a).nonempty_of_neZero.some.2 : False)⟩
    have : IsEmpty (X.obj × A.obj) := inferInstance
    have h0 : IsMarkovKernel (0 : Kernel (X.obj × A.obj) Y.obj) := ⟨fun a => isEmptyElim a⟩
    refine ⟨⟨⟨(0 : Kernel (X.obj × A.obj) Y.obj), inferInstance⟩, h0⟩, ?_⟩
    rw [isConditional_iff]
    ext a
    exact isEmptyElim a
  · exact ⟨cond f, isConditional_cond f⟩

-- WITNESS: none (about measures; no engine meaning)
/-- For a probability measure `μ` on `X × Y` and a Markov kernel `κ` from `X` to `Y`,
`(ρ_ X).hom ≫ ofKernel κ` is a conditional of the state of `μ` iff `μ` is the composition-product of
its first marginal and `κ`. -/
theorem isConditional_ofMeasure_iff (μ : Measure (X.obj × Y.obj)) [IsProbabilityMeasure μ]
    (κ : Kernel X.obj Y.obj) [IsMarkovKernel κ] :
    IsConditional (ofMeasure (X := X ⊗ Y) μ) ((ρ_ X).hom ≫ ofKernel κ) ↔ μ = μ.fst ⊗ₘ κ := by
  have hρ : ker ((ρ_ X).hom ≫ ofKernel κ) =
      (κ.comap Prod.fst measurable_fst : Kernel (X.obj × PUnit.{u + 1}) Y.obj) := by
    change κ ∘ₖ (Kernel.id : Kernel (X.obj × PUnit.{u + 1}) _).map Prod.fst = _
    rw [Kernel.id_map measurable_fst, Kernel.comp_deterministic_eq_comap]
  have h : (Kernel.const PUnit.{u + 1} μ).fst ⊗ₖ
      (κ.comap Prod.fst measurable_fst : Kernel (X.obj × PUnit.{u + 1}) Y.obj).swapLeft =
      Kernel.const PUnit.{u + 1} (μ.fst ⊗ₘ κ) := by
    ext a s hs
    rw [Kernel.compProd_apply hs, Kernel.const_apply, Measure.compProd_apply hs,
      Kernel.fst_apply, Kernel.const_apply]
    rfl
  rw [isConditional_iff, hρ]
  change Kernel.const PUnit.{u + 1} μ = (Kernel.const PUnit.{u + 1} μ).fst ⊗ₖ _ ↔ _
  rw [h]
  refine ⟨fun e ↦ ?_, fun e ↦ by rw [← e]⟩
  simpa using DFunLike.congr_fun e PUnit.unit

-- WITNESS: none (about integrals; the finite form is FinStoch.conditional_form_mass)
/-- For a probability measure `μ` on `X × Y` and a Markov kernel `κ` from `X` to `Y`,
`(ρ_ X).hom ≫ ofKernel κ` is a conditional of the state of `μ` iff
`μ (S ×ˢ T) = ∫⁻ x in S, κ x T ∂μ.fst` for all measurable `S` and `T` (Fritz 2020, Example 11.3,
eq. (11.3) (p. 40), where a conditional distribution is a morphism `X ⟶ Y`, with no unit in its
domain). -/
theorem isConditional_ofMeasure_iff_setLIntegral (μ : Measure (X.obj × Y.obj))
    [IsProbabilityMeasure μ] (κ : Kernel X.obj Y.obj) [IsMarkovKernel κ] :
    IsConditional (ofMeasure (X := X ⊗ Y) μ) ((ρ_ X).hom ≫ ofKernel κ) ↔
      ∀ S T, MeasurableSet S → MeasurableSet T → μ (S ×ˢ T) = ∫⁻ x in S, κ x T ∂μ.fst := by
  rw [isConditional_ofMeasure_iff]
  exact ⟨fun h S T hS hT ↦ (congrArg (· (S ×ˢ T)) h).trans (Measure.compProd_apply_prod hS hT),
    fun h ↦ Measure.ext_prod fun hS hT ↦
      (h _ _ hS hT).trans (Measure.compProd_apply_prod hS hT).symm⟩

-- WITNESS: none (about measures; no engine meaning)
/-- If the Markov kernel `κ` is the conditional law of `V` given `U` under `P`, then
`(ρ_ X).hom ≫ ofKernel κ` is a conditional in `Stoch` of the state of the law of `(U, V)`. -/
theorem isConditional_of_hasCondDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → X.obj} {V : Ω → Y.obj} {κ : Kernel X.obj Y.obj} [IsMarkovKernel κ]
    [IsProbabilityMeasure (P.map fun ω ↦ (U ω, V ω))] (h : HasCondDistrib V U κ P) :
    IsConditional (ofMeasure (X := X ⊗ Y) (P.map fun ω ↦ (U ω, V ω)))
      ((ρ_ X).hom ≫ ofKernel κ) := by
  refine (isConditional_ofMeasure_iff _ κ).2 ?_
  rw [Measure.fst_map_prodMk₀ h.aemeasurable_fst h.aemeasurable_snd]
  exact h.map_eq

end Stoch
