# Results

The results of release `v0.5.26`. [`README.md`](README.md) describes the
repository and names the anchor of record.

## The Lean library

Release `v0.5.26` proves these statements under `lean/Peluang/`. The proofs have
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
- Let `φ` be a gs-monoidal string diagram with an object for each wire and a
  morphism for each box. In a Markov category, for a gs-monoidal string
  diagram with some of the boxes and some of the global outputs of `φ`, and
  its ports and global inputs, the interpretation is that of `φ` followed by
  the selection of those outputs. In a copy-discard category, for a list of
  wires of `φ` that holds its global outputs, the interpretation of `φ` with
  that list as global outputs, followed by the selection of the global outputs
  of `φ`, is the interpretation of `φ` (arXiv:2207.05740v3, Corollary 32,
  proof).
- Let `φ` be a generalized causal model whose set of global outputs is
  `X ∪ Y ∪ Z`, with `Z` disjoint from `X` and from `Y`, and `l` a list whose
  members are the wires of `φ`. If `Z` d-separates `X` and `Y`, then there are
  `X' ⊇ X` and `Y' ⊇ Y` such that `X'`, `Y'` and `Z` are pairwise disjoint,
  their union is the set of the wires, and `Z` d-separates `X'` and `Y'` in `φ`
  with the global outputs `l` (arXiv:2207.05740v3, Lemma 31).
- Let `φ` be a generalized causal model, with objects and morphisms in a Markov
  category with conditionals, and `X`, `Y`, `Z` pairwise disjoint sets of its
  global outputs, with the global inputs in `Y ∪ Z`. If `Z` d-separates `X` and
  `Y`, then the interpretation of `φ`, followed by the selection of the outputs
  in the three sets, displays `X ⊥ Y | Z` in the sense of Def. 20, with the
  factors in the order `X`, `Z`, `Y`. Each morphism that is `Compatible` with
  `φ` displays it at the positions of those outputs (arXiv:2207.05740v3,
  Corollary 32). For a DAG model over a finite type of wires and sets `X`, `Y`,
  `Z` of its global outputs, with `Z` disjoint from `X` and from `Y`, in a
  Markov category with conditionals: if `ClassicalDSeparates φ X Y Z`, then the
  interpretation displays `X ⊥ Y | Z` in the sense of Fritz 2020, Def. 12.1
  (the text after Corollary 32). In FinStoch, Corollary 32 without the
  hypothesis that `Z` is in the global outputs is false: `forkPair` with a fair
  coin is a countermodel.
- `ProbabilityTheory.Gaussian.condMean μ S s x` and `condCov S s` are the
  vector with the entries `μ i + S i s * (S s s)⁻¹ * (x - μ s)` and the matrix
  with the entries `S i j - S i s * (S s s)⁻¹ * S s j`, over a field, with
  `0⁻¹ = 0`. For a finite index type, a mean `μ`, a positive semidefinite real
  matrix `S` and a coordinate `s`, the law of a Gaussian vector with the mean
  `μ` and the covariance `S`, given its coordinate `s`, is Gaussian with the
  mean `condMean μ S s x` at the value `x` and the covariance `condCov S s`
  (`hasCondDistrib_multivariateGaussian`; Example 11.8). Let `P` be a
  probability measure on the vectors and `X` a function of the vector whose
  values are in a measurable space. If the law of the vector given `X` under
  `P` is Gaussian with a mean `m X`, for a measurable `m`, and a constant
  positive semidefinite covariance `C`, then its law given `X` and the
  coordinate `s` is Gaussian with the mean `condMean (m X) C s y` at the value
  `y` of the coordinate and the covariance `condCov C s`
  (`hasCondDistrib_read`; Example 11.8). For a positive semidefinite `S` with
  `0 < S s s`, the law of the coordinate `s` has the density
  `exp (-(1/2) * ((x - μ s)² / S s s + log (S s s) + log (2π)))` with respect
  to the Lebesgue measure
  (`map_eval_multivariateGaussian_eq_withDensity`; Section 6). The three
  condition on, or are about, one scalar coordinate. The first two give the
  law of the whole vector, with the coordinate that is read in it. The matrix
  `S` of the third can be singular. They are statements about measures: none
  defines a category of Gaussian maps.
- A full monoidal subcategory of a copy-discard category is a copy-discard
  category, and one of a Markov category is a Markov category. Conditionals,
  almost-sure equality and Bayesian inverses in it are those of the ambient
  category. No theorem of this item or of the next five has a
  `THEOREM_MAP.md` row: each has an opt-out in place of a Rust witness.
- In Mathlib's `Stoch`, the category of measurable spaces and Markov kernels,
  `g : X ⊗ A ⟶ Y` is a conditional of `f : A ⟶ X ⊗ Y` iff the kernel of `f` is
  the composition-product of its first marginal and the kernel of `g` with its
  inputs swapped (`Stoch.isConditional_iff`; Def. 11.5). For a standard Borel
  `Y`, with `A` countable or `X` countably generated, each `f` has a
  conditional (`Stoch.exists_isConditional`). For a probability measure `μ` on
  `X × Y` and a Markov kernel `κ` from `X` to `Y`, `(ρ_ X).hom ≫ κ` is a
  conditional of the state of `μ` iff `μ (S ×ˢ T)` is the integral over `S` of
  `κ x T` with respect to the first marginal, for all measurable `S` and `T`
  (`Stoch.isConditional_ofMeasure_iff_setLIntegral`; Example 11.3, where the
  conditional has the domain `X`).
- In `Stoch`, `f` and `g` are almost surely equal with respect to `p : A ⟶ X`
  iff the integrals over `S` of `f x T` and of `g x T` with respect to `p a` are
  equal for each `a` and all measurable `S` and `T`
  (`Stoch.almostSurelyEq_iff_setLIntegral`; Example 13.3), and iff
  `f x T = g x T` for `p a`-almost every `x`, for each `a` and each measurable
  `T`. If `X` is countable or `Y` is countably generated, this holds iff the
  measures `f x` and `g x` are equal for `p a`-almost every `x`, for each `a`
  (`Stoch.almostSurelyEq_iff`).
- In `Stoch`, Mathlib's posterior kernel of a morphism `f : X ⟶ Y` and a state
  on a nonempty standard Borel `X` is a Bayesian inverse of `f`
  (`Stoch.isBayesianInverse_posterior`).
- `BorelStoch` is the full subcategory of `Stoch` on the standard Borel spaces,
  the empty space included. `instance : HasConditionals BorelStoch`
  (Example 11.7) and `instance : CausalCategory BorelStoch`. Almost-sure
  equality in it is almost-everywhere equality of the kernels.
- Let `S` be a positive semidefinite real matrix over a finite index type, and
  `s` a coordinate. In `Stoch`, the kernel `condKernel μ S s` gives a
  conditional of the state of the pair of the coordinate `s` and the vector,
  under the Gaussian law with the mean `μ` and the covariance `S`
  (`ProbabilityTheory.Gaussian.isConditional_condKernel`), and its image under
  the restriction gives one for the pair of `s` and the other coordinates. For
  a measurable `m` on a measurable space `A` and a positive semidefinite `C`,
  the morphism from `A` that takes `a` to the law of that pair under the
  Gaussian law with the mean `m a` and the covariance `C` has the conditional
  that takes `(y, a)` to the Gaussian law with the mean `condMean (m a) C s y`
  and the covariance `condCov C s` (`isConditional_gaussianKernel`; Example
  11.8, which has an affine mean and conditions on an output of any finite
  dimension). None defines a category of Gaussian maps.

## The model of the Rust source

Release `v0.5.26` proves these statements under `model/lean/PeluangModel/`,
with no `sorry` and with the same three axioms. The library
`PeluangModelGen` holds the Lean definitions that
[Aeneas](https://github.com/AeneasVerif/aeneas) generates from `prob::sum`,
`Kernel::from_fn`, `Kernel::identity`, `Kernel::copy`, `Kernel::del`,
`Kernel::swap` and `Kernel::compose`, from the crate with no Cargo feature
on, and the statements are about those definitions. With the feature
`parallel`, `prob::sum` has another body, which the model does not hold,
and `Kernel::compose` calls `prob::sum`: no statement below is about `sum`
or `compose` of such a build.

Each of the first eleven statements below is over a carrier `P : Type` with
a `Prob P`, and each of them but `from_fn_too_large_spec`,
`compose_not_composable_spec` and `compose_too_large_spec` reads the values
of `P` through a map `toQ : P → ℚ≥0`. No statement below is about `Exact`:
the hand-written file `TypesExternal.lean` holds the two number types of
`Exact` as structures with no field. A statement with the hypothesis
`hreserve` is about the runs in which `Vec::try_reserve_exact` returns
`Ok`: the hypothesis says that, for each vector and each capacity, it
returns `Ok` and the same vector, and the Rust function returns `Err` on a
capacity overflow and when the allocator fails.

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
- `PeluangModel.compose_spec`: when `toQ` reads the value of `zero` as `0`,
  `add` as `+` and `mul` as `*`, under `hreserve`, for kernels `k1` and
  `k2` whose entries, row-major, `toQ` reads as those of morphisms
  `f : Fin n ⟶ Fin m` and `g : Fin m ⟶ Fin l` of `FinStoch`, with
  `k1.cod = k2.dom` and `n * l ≤ Usize.max`, `compose k1 k2` returns `Ok`
  of a kernel on `k1.dom` and `k2.cod` whose entries `toQ` reads as those
  of `f ≫ g`.
  - `PeluangModel.carrier_model` gives a `Prob ℚ≥0` with such a reading.
    No statement of this section gives one for `Exact` or for `f64`.
  - Each row of `f` and of `g` sums to 1. The Rust function tests
    `self.cod() == other.dom()` and no row sum.
  - `k1.cod = k2.dom` is the equality of the two objects: their factor
    lists, labels included, and their cardinalities.
  - The generated `from_parts` holds the `debug_assert_eq!` of the Rust
    function, which a build without `debug_assertions` does not run: it
    has no result when the length of the data is not `dom.card *
    cod.card`.
- `PeluangModel.compose_not_composable_spec`: for `k1.cod ≠ k2.dom`,
  `compose k1 k2` returns `Err (NotComposable k1.cod k2.dom)`.
- `PeluangModel.compose_too_large_spec`: for `k1.cod = k2.dom` and
  `Usize.max < k1.dom.card * k2.cod.card`, `compose k1 k2` returns
  `Err (TooLarge k1.dom.card k2.cod.card none)`.
- `PeluangModel.hreserve_model`: a function of the type of
  `try_reserve_exact` satisfies the statement of `hreserve`.
  `PeluangModel.carrier_model`: a `Prob ℚ≥0` satisfies `hzero`, `hone`,
  `hclone`, the hypothesis of `sum_spec` and the reading of `mul` as `*`
  at `toQ := id`. `PeluangModel.rel_pair_model`: for morphisms
  `f : Fin n ⟶ Fin m` and `g : Fin m ⟶ Fin l` of `FinStoch` with `n`, `m`,
  `l`, `n * m` and `m * l` at most `Usize.max`, two kernels over `ℚ≥0` have
  the entries of `f` and of `g` at `toQ := id`, and the codomain of the
  first is the domain of the second.
- `PeluangModel.from_fn_no_result_of_clone_fail`: a `Prob ℚ≥0` satisfies
  `hzero` and `hone` at `toQ := id`, and on it, under `hreserve` and for
  `dom.card * cod.card ≤ Usize.max`, `from_fn` has no result.

`model/MODEL_MAP.md` has a row for each of the first eleven statements: the
Rust item, the generated definition, the constants of the two external
files on its path, its hypotheses with their model theorems, and, for the
four maps, the row of `THEOREM_MAP.md` whose theorem its proof uses. The
row of `compose_spec` names the row `FinStoch.comp_mass` of
`THEOREM_MAP.md`, whose theorem states the entries of `f ≫ g`.
