# peluang

Categorical probability with proofs: a Lean 4 library over Mathlib's
`MarkovCategory` and a Rust crate that computes the same structures on finite
stochastic kernels. `THEOREM_MAP.md` is the bridge: each Lean theorem has a Rust
witness test or a stated opt-out.

Anchor of record: T. Fritz, *A synthetic approach to Markov kernels,
conditional independence and theorems on sufficient statistics*,
arXiv:1908.07021. Citations use definition and theorem numbers. A row of
`THEOREM_MAP.md` that cites no paper has the anchor `no paper anchor`.

## Results

Release `v0.5.21` proves these statements under `lean/Peluang/`. The proofs have
no `sorry`, and they use only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

- `instance : MarkovCategory FinStoch`: finite sets and stochastic matrices with
  entries in `ℚ≥0` form a Markov category (Fritz 2020 Example 2.5).
- The deterministic morphisms of FinStoch are the functions (Example 10.3). The
  fair Bernoulli state is not deterministic.
- In a Markov category, the deterministic morphisms form a wide subcategory that
  is again a Markov category (Remark 10.13). This instance has no
  `THEOREM_MAP.md` row.
- In a copy-discard category, almost-sure equality with respect to `p : A ⟶ X`
  is an equivalence relation on `X ⟶ Y`, kept by postcomposition (Def. 13.1,
  Lemma 13.4). Two pairs of almost surely equal morphisms give equal composites
  after copying `X` into three outputs (Lemma 13.5). In FinStoch, almost-sure
  equality is equality of the rows that `p` reaches (Example 13.2).
- `instance : HasConditionals FinStoch`: the computable `FinStoch.cond` is a
  conditional of every morphism into a tensor product, with the uniform
  distribution on rows of zero mass (Def. 11.5, Example 11.6). Conditionals in
  FinStoch are not unique: one morphism has two distinct conditionals
  (Prop. 11.15).
- In a copy-discard category, two conditionals of `f : A ⟶ X ⊗ Y` are almost
  surely equal with respect to `Δ[A] ≫ (marginalFst f ▷ A)`. At `A = I`, two
  conditionals `X ⟶ Y` of `ψ : I ⟶ X ⊗ Y` are almost surely equal with respect
  to the marginal of `ψ` (Prop. 13.7).
- The rewrite rules of conditionals: nesting (Lemma 11.11) and pre-composition
  by a deterministic morphism (the Café post's third rule, Def. 10.1) in a
  copy-discard category, and post-composition (Lemma 11.12) in a Markov
  category. In FinStoch, pre-composition by the fair coin does not preserve a
  conditional.
- Independence `X ⊥ Y ‖ A` (Def. 12.12), conditional independence
  `X ⊥ Y | W ‖ A` (Def. 12.16) and its output form (Def. 12.1), in a
  copy-discard category. In a Markov category, `f` displays independence iff
  `f = Δ[A] ≫ (g ⊗ₘ h)` for some `g`, `h` (Lemma 12.11), and Def. 12.16 at
  `W = I` is Def. 12.12. In a copy-discard category, independence is the Café
  post's conditional form D19, and Def. 12.16 at `A = I` is Def. 12.1. In
  FinStoch, the copied fair coin does not display independence.
- In a copy-discard category, `g : Y ⟶ X` is a Bayesian inverse of `f : X ⟶ Y`
  with respect to `p : A ⟶ X` when
  `p ≫ Δ[X] ≫ (X ◁ f) = (p ≫ f) ≫ Δ[Y] ≫ (g ▷ Y)` (Remark 13.10, equation
  (13.2); Cho–Jacobs, arXiv:1709.00322, equation (5)). Two Bayesian inverses
  are almost surely equal with respect to `p ≫ f`. The predicate holds for
  identities. Composition, tensor products and almost-sure equality keep it.
  For a state `p`, it is equivalent to a conditional of `p ≫ Δ[X] ≫ (f ▷ X)`.
  A category with conditionals then has a Bayesian inverse of every `f`. In a
  Markov category, `p ≫ f ≫ g = p`, and `f` is a Bayesian inverse of `g` with
  respect to `p ≫ f`.
- `FinStoch.bayesInv p f` is a Bayesian inverse of `f` with respect to a state
  `p` (Cho–Jacobs Example 3.8). Bayesian inverses in FinStoch are not unique:
  one morphism has two distinct Bayesian inverses.
- In a copy-discard category, `f : X ⟶ Y` is `p`-almost surely deterministic
  when `f ≫ Δ[Y]` and `Δ[X] ≫ (f ⊗ₘ f)` are `p`-almost surely equal
  (Def. 13.11). A deterministic morphism has this property. Almost-sure
  equality (Lemma 13.12) and postcomposition with a deterministic morphism
  keep it. In FinStoch, it holds iff each row of `f` that `p` reaches has only
  the entries `0` and `1`. One such morphism is not deterministic.
- `CausalCategory` is a Markov category with the causality axiom (Def. 11.31).
  In it, `(f ≫ g)`-almost surely equal `h₁` and `h₂` give `f`-almost surely
  equal `g ≫ h₁` and `g ≫ h₂`. A `p`-almost surely deterministic `f` and a
  `(p ≫ f)`-almost surely deterministic `g` have a `p`-almost surely
  deterministic composite (Remark 13.14). A Markov category with conditionals
  is causal (Prop. 11.34).
- `RelativelyPositiveCategory` is a Markov category with the almost-sure form
  of the positivity axiom (Def. 13.16; arXiv:2211.02507, equation (78)). Every
  causal Markov category is relatively positive (arXiv:2211.02507,
  Corollary 2.28). Every relatively positive Markov category is a Mathlib
  `PositiveCategory` (Remark 2.27 of that paper; Def. 11.22). In a relatively
  positive Markov category, a `p`-almost surely deterministic `f ≫ g` has a
  `(p ≫ f)`-almost surely deterministic `g` (Remark 13.17 (b)).
- A Markov category in which every morphism is deterministic is cartesian
  monoidal (Heunen–Vicary, *Categories for Quantum Theory*, Theorem 4.28). The
  deterministic morphisms of a Markov category form such a category
  (Remark 10.13). These two definitions have no `THEOREM_MAP.md` row.
- `instance : CausalCategory FinStoch`. Instance search then gives
  `RelativelyPositiveCategory FinStoch` and `PositiveCategory FinStoch`. In
  FinStoch, one deterministic composite has a first factor that is not
  deterministic. The hypothesis of causality holds there for two distinct
  morphisms `h₁` and `h₂`.
- In a copy-discard category, the tensor product of a `p`-almost surely equal
  pair and a `q`-almost surely equal pair is `(p ⊗ₘ q)`-almost surely equal
  (the sentence after Lemma 13.5).
- For a monoidal category `C`, the category `Under (𝟙_ C)` of states is
  monoidal, with `(X, ψ) ⊗ (Y, φ) = (X ⊗ Y, (λ_ (𝟙_ C)).inv ≫ (ψ ⊗ₘ φ))`. It is
  braided or symmetric when `C` is. A quotient of a monoidal category by a
  relation that is stable under whiskering is monoidal, and braided or
  symmetric when the category is. These instances have no `THEOREM_MAP.md` row.
- `ProbStoch C` is the quotient of `Under (𝟙_ C)` by almost-sure equality with
  respect to the state of the domain, for a causal Markov category `C`
  (Def. 13.8). The relation is a congruence, and two morphisms of states have
  one image iff they are almost surely equal. Instance search gives the
  symmetric monoidal structure of `ProbStoch C`, and the quotient functor
  keeps `⊗ₘ` (Prop. 13.9 (a)).
- In a causal Markov category with conditionals, `ProbStoch.dagger` sends the
  class of `f` to the class of each Bayesian inverse of `f` (Remark 13.10). It
  keeps identities, reverses composition and is an involution (footnote 28).
  `ProbStoch.homEquivCoupling` is a bijection from the morphisms
  `(X, ψ) ⟶ (Y, φ)` of `ProbStoch C` to the morphisms `𝟙_ C ⟶ X ⊗ Y` with
  marginals `ψ` and `φ`. It sends the class of `f` to `ψ ≫ Δ[X] ≫ (X ◁ f)`
  (Prop. 13.9 (b), first step of the proof). The category of couplings of
  Remark 12.10 is not stated.
- In FinStoch, two distinct morphisms of states have one image in
  `ProbStoch FinStoch`, and two morphisms of states have distinct images.
- Eight named isomorphisms reorder the factors of a tensor product: one in a
  monoidal category and seven in a braided monoidal category. Each has a
  theorem that gives its `hom` as a composite of associators, braidings and
  their whiskerings; the one of the monoidal category has no braiding.
  `tensorRev₃ X W Y : X ⊗ (W ⊗ Y) ≅ Y ⊗ (W ⊗ X)` is natural in `X`, `W` and
  `Y`. `tensorTripleInterchange X₁ W₁ Y₁ X₂ W₂ Y₂` is natural in its six
  objects.
- In a copy-discard category, `IsConditionalSnd f g` says that
  `g : Y ⊗ A ⟶ X` is a conditional of `f : A ⟶ X ⊗ Y` on `Y` (Def. 11.5). It
  holds iff `f` equals
  `Δ[A] ≫ (A ◁ (marginalSnd f ≫ Δ[Y])) ≫ (α_ A Y Y).inv ≫ ((β_ A Y).hom ▷ Y) ≫ (g ▷ Y)`.
  A category with conditionals has such a `g` for every `f`.
- In a copy-discard category, `DisplaysIndep` has symmetry and decomposition
  (Lemma 12.13): it is stable under the braiding of the two outputs, and
  under the marginal that drops `X₂` from `f : A ⟶ (X₁ ⊗ X₂) ⊗ Y`.
- `DisplaysCondIndepState` has the four semigraphoid properties (Lemma 12.5).
  Symmetry and decomposition hold in a copy-discard category. Weak union
  holds in a copy-discard category with conditionals. Contraction holds in a
  Markov category.
- `DisplaysCondIndep` has the four semigraphoid properties (Prop. 12.17), for
  a morphism `f` with an input `A`. Symmetry and decomposition hold in a
  copy-discard category. Decomposition drops `X₂` from
  `f : A ⟶ (X₁ ⊗ X₂) ⊗ (W ⊗ Y)`. Weak union holds in a copy-discard category
  with conditionals. Contraction holds in a Markov category.
- `DisplaysCondIndep` has the composition properties of Prop. 12.18. In a
  copy-discard category, it holds for the tensor product of two morphisms
  that display it, after `tensorTripleInterchange` (a). It holds for
  `f ≫ X₁ ◁ ((Δ[V] ≫ V ◁ g) ▷ Y₁)` after `tensorCompReorder`, for
  `f : A ⟶ X₁ ⊗ (V ⊗ Y₁)` and `g : V ⟶ X₂ ⊗ (W ⊗ Y₂)` that display it (b). For
  `f : A ⟶ X₁ ⊗ (W ⊗ Y₁)` that displays it, and for each `u : A ⊗ X₁ ⟶ X₂` and
  `v : Y₁ ⊗ A ⟶ Y₂`, it holds for
  `Δ[A] ≫ A ◁ Δ[A] ≫ A ◁ (f ▷ A) ≫ (tensorCompAssoc A X₁ W Y₁ A).hom ≫ (u ⊗ₘ W ◁ v)`
  (c). In a Markov category
  with conditionals, for `f : A ⟶ X ⊗ ((V ⊗ W) ⊗ Y)` that displays it,
  `f ≫ (tensorCondReorder X V W Y).hom` has a conditional on `V` that displays
  it (d). In a Markov category, each conditional `g'` of `g : A ⟶ V ⊗ W` on
  `V` gives a conditional of
  `condIndepForm g h k ≫ (tensorCondReorder X V W Y).hom` on `V`: a
  `condIndepForm` with first factor `g'`.
- In a category, `rollout s fs` is the composite of `s : I ⟶ X` with the
  endomorphisms of the list `fs`, in the order of the list, and
  `trajectory s fs` is the list of the rollouts of the prefixes of `fs`. The
  rollout of `fs ++ gs` is the rollout of `gs` from the rollout of `fs`, the
  rollout from `t ≫ s` is `t` followed by the rollout from `s`, and for
  `i ≤ fs.length` entry `i` of the trajectory is the rollout of the first `i`
  endomorphisms. In a monoidal category, for a list of pairs of
  endomorphisms, the rollout of their tensors from `s ⊗ₘ s'` is the tensor of
  the two rollouts.
- In FinStoch, `Hom.ofStates col : K ⟶ O` is the morphism whose column at `k`
  is the state `col k`, and `point k` is the state with mass 1 at `k`.
  `Hom.ofStates` and the family of columns `fun k => point k ≫ f` are inverse
  to each other. `table s₀ B A pol : M ⊗ P ⟶ O` has at `(k, π)` the column
  that is the rollout from `s₀ k` of the transitions `B k u` for the actions
  `u` of `pol π`, followed by `A k`. The table of the policies cut to their
  first `t` actions has the rollout of the first `t` transitions there.
  `point k` is deterministic, by an instance. `Hom.ofFamily B : U ⊗ S ⟶ S`
  has at `(u, s)` the column of `B u` at `s`, and `family K u : S ⟶ S` is
  `K` at the action `u`; the two are inverse to each other. `rolloutParam`
  and `tableParam` are the rollout and the table over a kernel
  `U ⊗ S ⟶ S`, and equal the rollout and the table of its family.
- One step of the Bayes filter of arXiv:2401.14669v3, with the observations
  before the step as one object `H`. In a Markov category, for a conditional
  `k` of `ψ : A ⟶ H ⊗ Z` on `H` and a conditional `u` of
  `k ≫ f ≫ Δ[X] ≫ (g ▷ X)` on `Y`, every conditional of the joint at the
  next step on `H ⊗ Y` is almost surely equal to `u` with its inputs
  reordered (Prop. 4.2, eq. (4.3)); at `t = 0`, every conditional of the
  joint is `f₀ ≫ g`-almost surely equal to it (eq. (4.4)). In a
  copy-discard category, a conditional of the joint at `t = 0` gives a
  Bayesian inverse of `g` with respect to `f₀`, and the step precomposed
  with a deterministic point of `H` is a conditional of the joint at that
  point (Prop. 4.7, eq. (4.5)). In a braided category, the reordered `u`
  evaluated at `(h, y)` is `u` evaluated at `y` and `h` (Def. 4.6). In
  FinStoch, for every conditional `c` of `q ≫ f ≫ Δ[X] ≫ (g ▷ X)` on `Y`
  and a `y` where the sum `Σ_x g(y|x)·(q ≫ f)(x)` is not 0,
  `point y ≫ (ρ_ Y).inv ≫ c` has the entries of eq. (4.8) and equals
  `filterStep q f g y := point y ≫ bayesInv (q ≫ f) g`; where the sum is 0,
  `filterStep` is the uniform state.
- In FinStoch, `expectAt f c x` is the sum over `y` of `f.mass x y * c y`, for
  `c : Y.carrier → ℚ`, and `expect p c` is that sum for a state `p`. The
  expectation under `f ≫ g` is the expectation under `f` of the expectations
  under `g`, and under `Hom.ofFun f` it is `c (f x)`. The expectation under a
  mixture `w ≫ T` is the sum of the expectations under the columns of `T`
  with the weights of `w`. For a nonempty `K` and `T : K ⟶ O`, the least and
  the greatest expectation under `w ≫ T`, over all states `w` of `K`, are the
  least and the greatest expectation under a column of `T`. The expectation
  under a column of `f` is additive in `c`, commutes with the multiplication
  by `t : ℚ`, is monotone in `c`, and is `a` on the constant `a`.
- In FinStoch, a morphism `E : J ⟶ K` from a nonempty `J` gives the set of
  the states `w ≫ E` of `K`, the mixtures of its columns. `lowerExpect E g`
  and `upperExpect E g` are the least and the greatest expectation of
  `g : K.carrier → ℚ` under a column of `E`, and they are the least and the
  greatest expectation over that set (the lower and upper expected utility
  of Troffaes, arXiv:1807.03705 v1, p. 4, for a set given by finitely many
  states and not by constraints). They lie between the least and the
  greatest value of `g`. `lowerExpect (𝟙 K) g` is the least value of `g`,
  and on the two-state set of Troffaes's example the lower expectation of
  one `g` is greater than its least value. `upperExpect E` is monotone,
  preserves constants, is sub-additive and commutes with the multiplication
  by `t ≥ 0` (the four properties of Peng, arXiv:1002.4546 v1, Def. 1.1,
  for this one functional); on the example it is not additive.
  `lowerExpect E g` is `-upperExpect E (-g)`.
- `Decision.worst`, `best`, `hurwicz α`, `regret` and `maxRegret` are values
  of an alternative on a table `v : N → A → ℚ` by state and alternative, and
  `maximisers s` and `minimisers s` are the `Finset`s of the alternatives
  with the greatest and with the least value of `s`. `worst`, `hurwicz α`
  and `maxRegret` are the values of the Wald, Hurwicz and Savage criteria of
  Milnor, "Games against Nature", §1, and `regret` is that of Radner and
  Marschak, "Note on Some Proposed Decision Criteria", eq. (3); no
  statement is about a mixture of alternatives. `hurwicz 0` is `worst` and
  `hurwicz 1` is `best`; `worst v a ≤ hurwicz α v a` for `0 ≤ α`, and
  `hurwicz α v a ≤ best v a` for `α ≤ 1`. A regret is at least 0, and at
  each state it is 0 for some alternative. `maxRegret` is the value of
  Milnor's Savage criterion with the sign changed. The sets `maximisers s`
  and `minimisers s` are nonempty on a nonempty `A`. On the table of
  Milnor's example, the maximisers of `worst` are `{1}`, those of
  `hurwicz α` are `{2}` for `1 / 4 < α` and `{1, 2}` at `α = 1 / 4`, and the
  minimisers of `maxRegret` are `{3}`.
- In FinStoch, `credalTable E u` is the table of the expectations of
  `u : K.carrier → A → ℚ` under the columns of `E : J ⟶ K`. `worst`, `best`
  and `maxRegret` of an alternative on it are the least and the greatest
  expectation of the alternative, and its greatest regret, over the states
  `w ≫ E` (for `worst` and `best`: the values of Γ-maximin and Γ-maximax of
  Troffaes, eq. (6) and §3.1, for each alternative, with no admissibility
  filter). For `u` the expectations under `T : K ⊗ P ⟶ O`, it is the table
  of the expectations under `(E ⊗ₘ 𝟙 P) ≫ T`.
- In FinStoch, the entry of `f ≫ Hom.ofFun g` at `x` and `z` is the sum of
  `f.mass x y` over the `y` with `g y = z`. The entry of `cond f` at the row
  `(x, a)` is `f.mass a (x, y) / ∑ y', f.mass a (x, y')` when that sum is not
  0, and `1 / |Y|` when it is 0 (Example 11.6).
- In a monoidal category, `tensorList L` is the right-nested tensor of a list
  of objects. In a copy-discard category, `select L idx` is its marginal at a
  list of positions, in their order, with repeats, and selecting twice is
  selecting once.
- In a copy-discard category, `f : A ⟶ X ⊗ (Z ⊗ Y)` displays
  `X ⊥ Y | Z` in the sense of Fritz–Klingler (arXiv:2207.05740v3, Def. 20)
  when `f` is some `b : A ⟶ Z ⊗ Y` with its `Z` output copied and some
  `h : Z ⟶ X` on one copy. With conditionals, this is the form of Remark 21,
  and Def. 12.16 follows; at `A = I` it is Def. 17 of that paper, and without
  conditionals Def. 17 gives it. It is kept by a morphism on `X` and on `Y`,
  and so by their marginals (the proof of Corollary 32), also at three lists
  of positions of a tensor of a list (the convention of Corollary 32). In
  FinStoch, Def. 12.16 does not give it, and it is not symmetric (Remark 21).
- `GsDiagram W B` is a gs-monoidal string diagram with ordered port lists
  (arXiv:2207.05740v3, Def. 4), on concrete wires and boxes, with no labels.
  `normalize` removes eliminable boxes until none is left, and fixes a
  normalized diagram (Def. 7). The marginal at a set of outputs normalizes
  after dropping the others, and keeps gs-monoidal string diagrams and
  generalized causal models (Def. 9). `DSeparates φ X Y Z` says that in the
  cut at `Z` of the marginal at `X ∪ Y ∪ Z`, no wire of `X` has an
  undirected path to a wire of `Y` (Def. 24); it is symmetric in `X` and
  `Y`, and it decides the fork, chain, collider and fork with an input of
  Example 25 as the paper does.
- `ClassicalDSeparates φ X Y Z` is Pearl's d-separation (arXiv:2207.05740v3,
  Def. 26): every path with no repeated wire from `X` to `Y`, along arrows
  in either direction, has a chain or fork wire in `Z` or a collider with
  no descendant in `Z`. It agrees with the same over walks on acyclic,
  well-formed diagrams. On an acyclic diagram, a box survives the marginal
  at a set of wires exactly when one of its outputs is an ancestor of a
  global output in that set (Lemma 27). On a DAG model (Remark 11), with
  `X`, `Y` and `Z` among the outputs and `Z` disjoint from `X` and `Y`,
  `DSeparates` and `ClassicalDSeparates` agree (Prop. 28), and both give
  the answers of Example 25 on the fork, chain and collider.
- A box order of a diagram lists its boxes once each, each after the boxes
  that make its input wires. A gs-monoidal string diagram has one, and the
  global inputs with the outputs of a prefix of it are closed under
  ancestors (arXiv:2207.05740v3, proof of Lemma 30). In a pure bloom, the
  global inputs with the outputs of all the boxes are the global outputs,
  and each prefix, with the global inputs and its own outputs as global
  outputs, is a pure bloom (the same proof). A pure bloom with a box has a
  final box, whose outputs no box reads (footnote 8).
- `interp φ ob mor hφ` is the morphism of a gs-monoidal string diagram `φ`
  in a copy-discard category, at an object for each wire and a morphism for
  each box. It is the same along every box order, it unfolds at the last
  box, and it splits at each point of the order: for a pure bloom, into the
  interpretation of the prefix and that of the other boxes. `Compatible`
  says that a morphism is the interpretation of a labeled diagram at some
  assignment of its signature (Def. 14, for any gs-monoidal string diagram
  and any copy-discard category). The outputs of a step are independent of
  the older wires given the wires that the step reads, in the sense of
  Def. 20.
- In a pure bloom whose wires are in `X ∪ Y ∪ Z`, if `Z` d-separates `X` and
  `Y`, each box has all its input and output wires in `X ∪ Z` or all of
  them in `Y ∪ Z` (arXiv:2207.05740v3, Lemma 29). If also `Z` is disjoint
  from `X` and from `Y` and the global inputs are in `Y ∪ Z`, then in a
  copy-discard category with conditionals the interpretation of the pure
  bloom displays `X ⊥ Y | Z` in the sense of Def. 20, with the factors in
  the order `X`, `Z`, `Y`, and so does each morphism that is `Compatible`
  with it (Lemma 30). In any diagram with `X` and `Y` disjoint, if each box
  has all its input and output wires in `X ∪ Z` or all of them in `Y ∪ Z`,
  then `Z` d-separates `X` and `Y`. On `oneBox`, the diagram with one box
  from `[A]` to `[Z, X]`, in a Markov category, the interpretation displays
  `X ⊥ ∅ | A, Z` if and only if the morphism of the box has a conditional
  on `Z`.

At `v0.5.22`, `THEOREM_MAP.md` has 229 rows that pair a Lean id with a Rust test.
The crate has 500 tests with all features on.

[![Mathlib classes and the main peluang declarations](docs/diagrams/lean-1-classes.svg)](docs/diagrams/lean-1-classes.svg)

[![A Lean theorem, its row, its witness](docs/diagrams/lean-4-bridge.svg)](docs/diagrams/lean-4-bridge.svg)

## A model of the Rust source

`model/lean/` is a second Lake project. Its library `PeluangModelGen` holds
the Lean definitions that [Aeneas](https://github.com/AeneasVerif/aeneas)
generates from `prob::sum`, `Kernel::from_fn`, `Kernel::identity`,
`Kernel::copy`, `Kernel::del` and `Kernel::swap`, and its library
`PeluangModel` holds theorems about those definitions. A theorem is about a
carrier `P : Type` with a `Prob P` and a map `toQ : P → ℚ≥0`. It is not a
statement about `Exact`: the generated files hold the two number types of
`Exact` as types with no content. A theorem with the hypothesis `hreserve`
is about the runs in which `Vec::try_reserve_exact` returns `Ok`: the
hypothesis says that it does so for each vector and each capacity, and the
Rust function returns `Err` on a capacity overflow and when the allocator
fails.

Four hypotheses recur. `hzero` and `hone`: `toQ` reads the value of `zero`
as `0` and the value of `one` as `1`. `hclone`: `toQ` reads the clone of
the value of `zero` as it reads that value. `hreserve`: as above.
`Usize.max` is the bound of the Aeneas library.

- `PeluangModel.from_fn_spec`: under the four, for a closure that computes
  `g : Fin dom.card → Fin cod.card` and for `dom.card * cod.card ≤
  Usize.max`, `from_fn` returns `Ok` of a kernel on `dom` and `cod` whose
  entries, row-major, `toQ` reads as those of `FinStoch.Hom.ofFun g`.
- `PeluangModel.from_fn_too_large_spec`: for `Usize.max < dom.card *
  cod.card`, `from_fn` returns `Err (TooLarge dom.card cod.card none)`.
- `PeluangModel.from_fn_not_a_function_spec`: under the four and for
  `dom.card * cod.card ≤ Usize.max`, for a closure that computes `g` on the
  inputs below `dom.card`, with `x` the least such input with `cod.card ≤
  g x`, `from_fn` returns `Err (NotAFunction x (g x))`.
- `PeluangModel.identity_spec`: under the four and for `x.card * x.card ≤
  Usize.max`, `identity x` returns `Ok` of a kernel that holds `𝟙` of the
  object `X` of `FinStoch` with carrier `Fin x.card`.
- `PeluangModel.del_spec_discard`: under the four, `del x` returns `Ok` of
  a kernel that holds `ε[X]`, followed by the numbering `finOneEquiv.symm`
  of the carrier of the unit.
- `PeluangModel.copy_spec_copy`: under the four, for `x.card * (x.card *
  x.card) ≤ Usize.max` and twice the factor-list length of `x` at most
  `Usize.max`, `copy x` returns `Ok` of a kernel that holds `Δ[X]`,
  followed by the numbering `finProdFinEquiv` of the product carrier.
- `PeluangModel.swap_spec_braiding`: under the four, for `x.card * y.card *
  (y.card * x.card) ≤ Usize.max` and the two factor-list lengths summing to
  at most `Usize.max`, `swap x y` returns `Ok` of a kernel that holds
  `(β_ X Y).hom` between the numberings `finProdFinEquiv` of the two
  product carriers.
- `PeluangModel.sum_spec`: when `toQ` reads the value of `zero` as `0` and
  `add` as `+`, `sum` returns a value that `toQ` reads as the sum of the
  `toQ` of the terms.
- `PeluangModel.hreserve_model`: a function of the type of
  `try_reserve_exact` satisfies the statement of `hreserve`.
  `PeluangModel.carrier_model`: a `Prob ℚ≥0` satisfies `hzero`, `hone`,
  `hclone` and the hypothesis of `sum_spec` at `toQ := id`.
- `PeluangModel.from_fn_no_result_of_clone_fail`: a `Prob ℚ≥0` satisfies
  `hzero` and `hone` at `toQ := id`, and on it, under `hreserve` and for
  `dom.card * cod.card ≤ Usize.max`, `from_fn` has no result.

`model/MODEL_MAP.md` has one row per model theorem: the Rust item, the
generated definition, the hand-written external entries on its path, its
hypotheses with their model theorems, and a row of `THEOREM_MAP.md` whose
theorem its proof uses.

## Architecture

- `src/`:
  - `prob.rs`: the `Prob` carrier trait and `sum`. Exact rationals are the
    default, and `f64` is behind the `f64-prob` feature.
  - `finset.rs`: finite objects, with `tensor` as concatenation of factors.
  - `kernel.rs`: `Kernel<P>`, a stochastic matrix. `Kernel::new` tests its input.
    `Kernel::from_states` joins a list of states into one kernel.
  - `markov.rs`: `Compose`, `Tensor`, the structure maps, the marginals and
    `Kernel::select`, the marginal at a list of positions in their order.
  - `deterministic.rs`: `is_deterministic` and `is_as_deterministic`.
  - `almost_sure.rs`: `as_equal`.
  - `conditional.rs`: `conditional` and `conditional_snd`.
  - `bayes.rs`: `bayesian_inverse` and `is_bayesian_inverse`.
  - `filter.rs`: `step`, one prediction and update step of the Bayes
    filter.
  - `independence.rs`: `is_independent`, `cond_indep_form`,
    `is_cond_independent_state`, `cond_indep_asym_form` and
    `is_cond_independent_asym`.
  - `information_flow.rs`: `copy_then`, `copy_comp_natural` and
    `copy_comp_natural_as`.
  - `prob_space.rs`: `is_state_preserving` and `coupling`.
  - `rollout.rs`: `trajectory`, `table` and the alias `ModelRefs`.
  - `expectation.rs`: `expectation`.
  - `decision.rs`: `ValueTable`, a table of `Exact` values by scenario and
    alternative, with `worst`, `best`, `hurwicz`, `regret`, `max_regret`,
    and `maximisers` and `minimisers`, the indices of the greatest and of
    the least score.
  - `credal.rs`: `CredalSet`, a nonempty list of states on `Exact` weights,
    with `lower` and `upper`, the least and the greatest expectation over
    the listed states, and `table`, the table of the expectations of each
    alternative under each listed state.
  - `diagram.rs`: `GsDiagram`, with `validate`, `normalize`, `marginal`,
    `cut`, `u_path`, `d_separates`, `is_dag_model`, `ancestors`,
    `descendants`, `classical_d_separates`, `bayes_ball_d_separates`,
    `box_order`, and `interp` and `interp_in_order`, the joint kernel of a
    diagram from an object for each wire and a kernel for each box.
  - `exec.rs` (behind `async`) and `error.rs`.
- `lean/`: the Lake project (`Peluang`), pinned by `lean/lean-toolchain`,
  `lean/lakefile.lean` and `lean/lake-manifest.json`; `lean/Peluang.lean` is
  the library root and imports every file under `lean/Peluang/`.
- `model/`: the model root.
  - `model/lean/`: the Lake project (`PeluangModel`), pinned by
    `model/lean/lean-toolchain`, `model/lean/lakefile.lean` and
    `model/lean/lake-manifest.json`. It requires Mathlib, Aeneas and
    `Peluang` from `../../lean`.
  - `model/lean/PeluangModelGen/Types.lean` and `Funs.lean`: the files that
    Aeneas generates. `TypesExternal.lean` and `FunsExternal.lean`: the
    types and functions that Aeneas leaves to the user, written by hand.
    `alloc.vec.Vec.try_reserve_exact` has no body there, and the five
    other functions have one.
  - `model/lean/PeluangModel/`: `Spec.lean`, the statements about
    `from_fn`, the four maps and `sum`; `Maps.lean`, the statements that
    name `Δ`, `ε` and `β`; `Model.lean`, the models of the hypotheses;
    `Resize.lean`, `List.resize` of the Aeneas library on the empty list,
    with `import all` of its module.
  - `model/lean/PeluangModelTest/`: each theorem of `PeluangModel` applied
    at variables, with the linter, the audit and the plants of the plugin.
  - `model/MODEL_MAP.md`: one row per model theorem.
  - `model/generated.sha256`: the sha256 hash of the two generated files
    and of the five Rust files that their docstrings name.
  - `model/model.toml`: the commit of Aeneas, the commit of Charon, and the
    preset, the opaque item and the start items of the Charon command.
- `scripts/regenerate_model.py`: with the paths of a `charon` and an
  `aeneas` binary at the commits of `model/model.toml`, it writes the two
  generated files and `model/generated.sha256`; with `--check` it prints
  the paths that such a write changes.
- `scripts/check_model.py`: `model/generated.sha256` against its seven
  files; `model/MODEL_MAP.md` against the theorems of `PeluangModel`; and
  the constants of `FunsExternal.lean` with no body against the marks `(c)`
  of the rows. A theorem with no row, which no row names as a model
  theorem, has a `-- MODEL_MAP: none` opt-out.
- `scripts/model_selftest.py`: `check_model.py` against a planted module of
  five constants with no body, four of them of one type.
- `tests/formalization_lean/`: witness tests tagged `/// THEOREM_MAP: <id>`.
- `tests/laws.rs`: law tests on `proptest` kernels and on each cardinality
  from 0 to 4.
- `tests/oracle_pragmatic.rs`: the engine against
  `tests/fixtures/aif-v0.16.0-policy.tsv`, reference values of the crate
  `aif` 0.16.0 ([`sustia-llc/tira`](https://github.com/sustia-llc/tira), tag
  `aif-v0.16.0`) for 240 models.
- `tests/oracle_filter.rs`: `filter::step` against
  `tests/fixtures/aif-v0.16.0-filter.tsv`, 690 beliefs of the same crate
  after one step of its state update, within `1/10^12`.
- `tests/table_composite.rs`: `rollout::table` against a composite of
  structure maps at one size.
- `THEOREM_MAP.md`: Lean theorem → Rust test → anchor.
- `scripts/*.py`: copies of the gate scripts of the plugin `lean-bridge`.
  `scripts/lean-bridge.sha256` lists each one with its sha256 hash, and its
  first line holds the plugin version. The plugin also writes
  `lean/PeluangLint.lean`, `Audit.lean`, `Lint.lean` and `Plant/*.lean`
  under `lean/PeluangTest/`, the same six files under `model/lean/` with
  the name `PeluangModel`, and the workflow files
  `.github/workflows/lean.yml`, `.github/workflows/theorem-map.yml` and
  `.github/workflows/lean-model.yml`. The list holds these files too.
- `scripts/check_copies.py`: each file that `scripts/lean-bridge.sha256`
  lists has the hash of its line.
- `scripts/lakefile_names.py`: the module that reads the library names
  `Peluang`, `PeluangLint` and `PeluangTest` from `lean/lakefile.lean` for
  the other scripts.
- `scripts/check_theorem_map.py`: every theorem of the library has a
  `THEOREM_MAP.md` row with an existing witness, or a `-- WITNESS: none`
  opt-out.
- `lean-bridge.toml`: the forbidden witness text `f64-prob`, which
  `scripts/check_theorem_map.py` reads, and the model root `model`.
- `scripts/print_axioms.py`: the axioms of every constant defined in the
  `Peluang` library, allowlist `{propext, Classical.choice, Quot.sound}`,
  and the Lean id of each `THEOREM_MAP.md` row without the `mathlib:`
  prefix, which must name a constant of the library. The Lean id of a row
  with the `mathlib:` prefix must name a constant of the environment of its
  probe, which imports `Peluang` and `PeluangLint`. It also fails on a
  constant of a `Peluang` / `Peluang.*` module that has a declaration range
  and is opaque, unsafe or partial, or has the attribute `implemented_by`
  or `extern`.
- `scripts/probe_selftest.py`: `print_axioms.py` against a planted module
  of `sorry` and `native_decide` constants and of `opaque`, `partial`,
  `unsafe`, `implemented_by` and `extern` declarations.
- `scripts/check_lean_source.py`: `sorry`, `admit`, `native_decide` and
  `sorryAx` terms, the words `native`, `opaque`, `unsafe`, `partial`,
  `implemented_by` and `extern`, and `axiom` declarations in `lean/`
  sources, outside comments and literals. `sorryAx` is allowed under
  `lean/PeluangTest/Plant/`, and `partial` in `lean/PeluangLint.lean`.
- `scripts/check_lake_log.py`: `warning:` lines, `error:` lines and the
  count of audit lines in a `lake build` log, with the library names from
  `lean/lakefile.lean`; a log in which the audit module was replayed
  counts no audit line.
- `THEOREM_MAP.lock`: one line per statement of the closure of the
  `THEOREM_MAP.md` rows, with its id, its kind, a hash of the statement and
  its print, under a header with the Lean and Mathlib pin.
- `scripts/check_fingerprints.py`: the lines of the closure, computed from
  the built library, against `THEOREM_MAP.lock`. A difference is one
  failure line in the state `no tracked line`, `changed`, `stale`,
  `no statement` or `malformed`. `--init`, `--accept <id>[,<id>…]` and
  `--refresh` write the file; `--show <id>[,<id>…]` prints a statement. It
  also fails when the Mathlib tag of `lean/lakefile.lean` is not the
  `inputRev` of `mathlib` in `lean/lake-manifest.json`.
  Its hash functions are from CausalSmith, under Apache-2.0
  (`THIRD-PARTY.md`).
- `scripts/fingerprint_selftest.py`: `check_fingerprints.py` against a
  planted module whose hypothesis, binder kind and definition value are
  changed, each a `changed` line, and whose binder name is changed, no
  line.
- `lean/PeluangLint.lean`: build-time linter for `lean/PeluangTest`. In a
  `PeluangTest` module that imports it, an example with an axiom outside
  the allowlist is a build error. A command that adds a constant is also
  a build error. A hidden
  constant without an `_example` name component, such as the auxiliary
  definition of `#eval`, is also a build error.
  `lean/PeluangTest/Audit.lean` runs `#peluang_test_audit`. It reports a
  test file that is not imported or does not import the linter. It also
  reports a test module with a constant or with entries outside four
  allowed environment extensions. It reports an audit file that does not
  import `PeluangTest.Lint`, and a `lean/PeluangTest/Lint.lean` that is
  missing or does not hold exactly one `#lint checkType in Peluang`. The plants under
  `lean/PeluangTest/Plant/` hold errors of the linter under `#guard_msgs`.
  `Axiom.lean` holds the error for an axiom outside the allowlist and the
  error for a hidden constant without an `_example` name component.
  `ModuleTheorem.lean` and `PlainTheorem.lean` hold the error for a command
  that adds a constant. The audit allows the constants and entries of the
  plants.

## Features

All off by default.

- `f64-prob` — `Prob` for `f64` with a declared tolerance. Witness tests use
  `Exact` weights and also run in this lane.
- `parallel` — `prob::sum` runs on rayon (via `rayon-cond`) at or above
  `prob::PAR_THRESHOLD` terms. On a target with threads, it uses the rayon
  pool of the calling thread: the `exec::Executor` pool inside
  `Executor::run`, the global pool on a thread outside any rayon pool. On
  such a thread, the caller blocks until the workers finish and then runs the
  last combining `add`. `compose`, `marginal_fst`, `marginal_snd` and
  `marginal` compute each weight through `prob::sum`.
- `async` — implies `parallel`; `exec::Executor` owns a rayon pool and
  `Executor::run` awaits a closure on it (`tokio-rayon`). The crate creates
  no async runtime.

## WebAssembly

WASI first: `wasm32-wasip1-threads` with `parallel`/`async`,
`wasm32-wasip1` without them; `wasm32-unknown-unknown` builds the library
with default features. Browsers are out of scope. CI checks these with
`cargo check --lib`.

## Requirements

- Rust per `rust-toolchain.toml`; `cargo-nextest` recommended.
- Lean 4 via `elan`; the toolchain is read from `lean/lean-toolchain`, and
  from `model/lean/lean-toolchain` for the model.
- Python 3.12+ for the scripts.

## Test

```sh
# Rust
cargo nextest run
cargo nextest run --features f64-prob
cargo nextest run --features parallel
cargo nextest run --features async
cargo nextest run --all-features
# scripts and bridge (no Lean needed)
python3 -I scripts/check_copies.py
sha256sum --check --strict scripts/lean-bridge.sha256
python3 -I scripts/test_lakefile_names.py
python3 -I scripts/test_check_copies.py
python3 -I scripts/test_check_theorem_map.py
python3 -I scripts/test_print_axioms.py
python3 -I scripts/test_check_lean_source.py
python3 -I scripts/test_probe_selftest.py
python3 -I scripts/test_check_lake_log.py
python3 -I scripts/test_check_fingerprints.py
python3 -I scripts/test_fingerprint_selftest.py
python3 -I scripts/test_model_files.py
python3 -I scripts/test_regenerate_model.py
python3 -I scripts/test_check_model.py
python3 -I scripts/test_model_selftest.py
python3 -I scripts/check_lean_source.py
python3 -I scripts/check_theorem_map.py
# Lean (every lake command runs with lean/ as the working directory)
env -C lean lake exe cache get
env -C lean lake build --no-build Mathlib
rm -f lean/.lake/build/lib/lean/PeluangTest/Audit.trace
env -C lean lake build > /tmp/lake-build.log 2>&1
python3 -I scripts/check_lake_log.py /tmp/lake-build.log   # must exit 0
python3 -I scripts/print_axioms.py
python3 -I scripts/probe_selftest.py
python3 -I scripts/check_fingerprints.py
python3 -I scripts/fingerprint_selftest.py
# the model (every lake command runs with model/lean/ as the working directory)
env -C model/lean lake exe cache get
env -C model/lean lake build --no-build Mathlib
env -C model/lean lake build Aeneas
rm -f model/lean/.lake/build/lib/lean/PeluangModelTest/Audit.trace
env -C model/lean lake build > /tmp/lake-model-build.log 2>&1
python3 -I scripts/check_lake_log.py /tmp/lake-model-build.log model   # must exit 0
python3 -I scripts/check_lean_source.py model
python3 -I scripts/print_axioms.py model
python3 -I scripts/probe_selftest.py model
python3 -I scripts/check_model.py model
python3 -I scripts/model_selftest.py model
env -C model sha256sum --check --strict generated.sha256
# with a charon and an aeneas binary at the commits of model/model.toml
python3 -I scripts/regenerate_model.py --check <charon> <aeneas> model
```

## Examples

`examples/weather_sprinkler.rs` builds the running example on `Exact`
weights through the public API: the temperature state `psi_t : I → T`, the
weather kernel `c : T → W` and the sprinkler kernel `s : W → S`. It prints
the weather state, the sprinkler state, the joint state on `W ⊗ S` and its
two marginals. It returns an error when a marginal differs from its
composite. CI runs it.

```sh
cargo run --example weather_sprinkler
```

`examples/u1_model_choice.rs` takes six tables of 12 models, 6 policies
and 4 outcomes, built with `rollout::table` from the models with 4
outcomes of `tests/fixtures/aif-v0.16.0-policy.tsv`. A request names a
policy and returns one outcome of one fixed model. For each of seven rules
that pick the next request, it computes on `Exact` the probability that
the model of greatest weight after 0 to 8 requests is that model, with the
weights updated through `conditional::conditional`. Three of the rules
read the information gain about the model, which the example computes on
`f64`. It prints these probabilities, three comparisons of them between
rules, and the counts of its passed assertions. It returns an error when
an assertion fails. CI builds it and does not run it.

```sh
cargo run --release --example u1_model_choice
```

## Documentation

`cargo doc --no-deps --open`. The Lean library's statements are the
specification; `THEOREM_MAP.md` says which test pins which theorem.

## Users

[`sustia-llc/tendrel`](https://github.com/sustia-llc/tendrel), a
message-passing inference engine with a Lean 4 library, takes peluang at the
tag `v0.5.8`, for Lake and for Cargo, at its release `v0.4.1`.

## Acknowledgments

Trait shapes adapted from [`sustia-llc/catgraph`](https://github.com/sustia-llc/catgraph)
(MIT); see `THIRD-PARTY.md`. The generated files of `model/lean/` are the
output of [Aeneas](https://github.com/AeneasVerif/aeneas) (Apache-2.0).
Mathlib's `CopyDiscardCategory`,
`MarkovCategory`, `PositiveCategory` and `Stoch` are the foundation the Lean
library builds on.

## License

MIT — see `LICENSE`.
