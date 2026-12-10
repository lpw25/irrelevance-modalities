# Uniformity: SepTT-equal MLTT terms are propositionally equal

Stage II of the conservativity proof (`conservative-model.md` §25). This
is pure MLTT metatheory: SepTT enters only through the characterisation
CONV of its conversion on MLTT terms (§2).

**Status (8 Dec 2026): Theorem U below is false.** Its third example
(§4) is a counterexample: SepTT equates two transports along
proposition-indexed loops that the groupoid model separates
(`conservative-model.md` §26, mechanised as `trP_eq_trQ`). The design
below is kept for the record. Over a base with full UIP, the same
translation goes through more simply: identity relations are
propositions, so §3.5–3.6 trivialise.

**Update (9 Dec 2026, ghost-free SepTT; WP2 of
`conservative-model.md` §30).** The counterexample above came from the
ghost extension, which is gone (§27). In SepTT, Prop-Collapse is a type
equality only (`tyeq_prop_collapse`), and codes, propositions included,
are compared as terms without collapse. So:

- **Leaves occur only in type positions.** Two N-terms are SepTT-equal
  iff their N-normal forms agree after erasing proofs and replacing each
  proposition *type* in a type position of an annotation by a
  placeholder. A type position is one reached from the annotation's root
  through type formers. Propositions passed as *terms* (arguments of
  neutral codes, Id endpoints) are compared exactly.
  - So §24's example, which has `‖y‖` against `‖x‖` as arguments of
    `K`, is not an equation of SepTT.
  - Phase-c normal forms (`CNf.v`) confirm this shape:
    - binder-domain and Σ/sum annotations are erased (`tstar`);
    - motives are kept as *shapes* (`nfT`), where every proposition
      type is `tstar` (`nfT_prop`);
    - neutral types keep the normal form of their code as a term
      (`nfT_ne`), with no collapse;
    - proofs are erased.
  - This is CONV for SepTT. It is still to be derived from the decision
    procedure (`CDecide.v`): type equality under `¶` there is
    Prop-Collapse plus the congruences plus shape transparency and
    Param-Irr, and on N-types only the first two apply.
- **No conditional relations.** §3.4's conditions existed for leaves in
  term position. Without them every relation in §3 is unconditional:
  - total (`⊤`) at proposition pairs in type position;
  - structural on type formers;
  - `Id_U` at codes in term position. Such codes can still differ
    inside their own nested annotations, and their path is `ap` of the
    translation.
- **Identity extension** is by induction on terms:
  - at the diagonal, `⟦T⟧(u, v) ≃ Id_T(u, v)`, with funext at Π;
  - `t^r` at the diagonal is Id-equal to `refl`, by J at `J`.

  Because there are no conditions, §3.4's open point (a heterogeneous Id
  at a relevant subterm of a non-set type inside a neutral code) does
  not arise. The nested case `El(G(J_{M₁} …))` against
  `El(G(J_{M₂} …))` has the type relation "transport along
  `ap_G(J^r)`". `J^r` is a term relation, and at the diagonal it is
  `refl` by identity extension one level down.
- **What the readback needs beyond the theorem.** The translation must
  commute with substitution (it is compositional, so it does) and must
  also be usable for *type* pairs. Coe-Irr on loops in a concrete
  shape-constant family `T` needs `apd` of `T^r` along the loop
  (`readback.md` §7).

So Theorem U, restated for SepTT's conversion, is expected to hold. The
proof is the translation of §3 without §3.4's conditions.

## 1. The base theory and erasure

**N** is MLTT with cumulative Russell universes `U_i`, Π (η), Σ (η), the
relevant unit `𝟏` (η), binary sums, identity types with J (motive over
both endpoints and the path), and the sort SProp of strict propositions,
also as a type `Ω` (not a code in any `U_i`; in SepTT, `ℙ : 𝔾₀`). Its
propositions: `⊤`, `⊥` (eliminating into every type), Π into SProp, Σ in
SProp, `‖A‖` (eliminating into SProp). Two axioms (constants with no
computation rules):
- `fe`: function extensionality, taken as an equivalence (happly has an
  inverse); naive funext gives this (Voevodsky);
- `uip`: `Π(P Q : Ω)(p q : Id_Ω(P, Q)). Id(p, q)`.

**Annotations.** The annotation arguments of term formers are: the domain
of `λ`, the motive of J, of `case` and of the eliminator of `‖−‖`, and the
type of `exfalso`. A subterm is *in annotation* if it lies inside an
annotation argument (at any depth).

**Leaves and proofs.** A *proof* is a subterm whose type is a
proposition. A *leaf* is a maximal subterm of type `Ω` that lies in
annotation.

**Erasure.** `|t|` replaces every proof and every leaf by `•`. Terms are
*skeleton-equal*, `t₁ ≍ t₂`, if `|t₁|` and `|t₂|` are α-equal. Outside
annotations, a term of type `Ω` (a proposition used as data, e.g. the
argument of `F : Ω → U`) is not a leaf and is kept, up to the erasure of
its own proofs and annotations.

Properties (by induction on terms):
- ≍ is preserved by substitution of skeleton-equal terms: a substituted
  term that lands in annotation has its Ω-subterms turned into leaves,
  which erasure ignores.
- **Lockstep reduction.** If `t₁ ≍ t₂` and `t₁` has a β, J-, case- or
  projection redex at a position outside proofs and leaves, then `t₂`
  has a redex of the same kind there, and contracting both gives
  skeleton-equal terms. Redexes inside proofs or leaves are invisible.
  η-expansion is type-directed and the types of skeleton-equal terms
  have the same skeleton, so η-long forms agree. Hence, by
  normalisation and confluence of N (with `fe`, `uip` neutral):
  `t₁ ≍ t₂ ⇒ nf(t₁) ≍ nf(t₂)`.

## 2. CONV and the theorem

**CONV.** For N-terms `a, b : T` in an N-context, `SepTT ⊢ a ≡ b` iff
`nf(a) ≍ nf(b)`. (Proof: `notes/conservative-model.md` §26.)

**Theorem (uniformity).** If `Γ ⊢_N a, b : T` and `nf(a) ≍ nf(b)`, then
`Γ ⊢_N Id_T(a, b)` is inhabited.

**Corollary.** SepTT ⊢ a ≡ b for N-terms implies N ⊢ Id(a, b).

The examples it must cover:
- (§21b) `fst(J_{Σ(z:Bool). P y q}(d, p))` vs the same with `Q y q`, for
  arbitrary proposition families P, Q in a *type* position of the motive.
  N proves the equation by J (the first components do not depend on the
  motive's proposition). The relation at `Σ Bool (P y q)` vs
  `Σ Bool (Q y q)` must be structural: total on the propositions, with no
  hypothesis `P = Q`.
- (§24) `J_{Id(K x, K y)}(refl, X, X, p)` vs `J_{Id(K x, K x)}(…)`, with
  the propositions `‖y‖`, `‖x‖` in a *term* position inside the motive
  (an Id endpoint). N proves the equation only with UIP for Ω. The
  relation here must be conditional: transport along a path between the
  codes, which exists given a path between the leaves.

So the relation is structural on type formers and conditional at codes
that occur as terms.

## 3. The translation

Binary parametricity for pairs of skeleton-equal terms, with paths at
the universe (identity extension without univalence), structural
relations on type formers, and conditions at leaves.

### 3.1 Pair contexts

For skeleton-equal contexts `Γ₁ ≍ Γ₂`, the pair context
`Θ = Γ₁ ⋈ Γ₂` lists `x₁ : A₁, x₂ : A₂, x^r : ⟦A⟧(x₁, x₂)` for each
variable, and, for variables of code type, also `x^c` (below). A
*diagonal instance* substitutes `(γ, γ, ρ(γ))`.

### 3.2 Two kinds of translation

Each skeleton-equal pair is translated in one of two *modes*.
- **Term mode** (positions outside annotation): the leaves agree, and the
  translation produces a relation proof together with a proof of its
  *condition*.
- **Annotation mode** (positions in annotation): leaves may differ; the
  translation produces a proposition `H` and, under `H`, a term-mode
  translation.

Codes play two roles, and are translated accordingly.
- A code in a **type position** (the type of a binder, a motive, the
  components of a type former written as a type) gets a *type relation*
  `⟦A⟧ : A₁ → A₂ → Type`, defined by structural recursion on the code
  (below).
- A code in a **term position** (an argument of a function, an Id
  endpoint, the value of a code variable) gets a *term relation* at the
  type `U_i`, which is a path `Id_{U_i}(X₁, X₂)`. At a neutral code used
  as a type (`El n` for `n` neutral), the type relation is transport
  along that path.

### 3.3 Type relations

`⟦A⟧(a₁, a₂)` for a pair of codes in type position, by recursion on the
common skeleton:
- **Proposition** `P₁ ~ P₂` (including leaves): `⊤`.
- **Π**: `⟦Π(x:A).B⟧(f₁, f₂) := Π x₁ x₂ (x^r : ⟦A⟧ x₁ x₂). ⟦B⟧(f₁ x₁, f₂ x₂)`.
- **Σ**: componentwise, the second component over the first.
- **𝟏, sums**: as usual (sums: componentwise on matching injections, `⊥`
  on mismatched ones).
- **Id** `Id_A(a, b)`: with term relations `a^r : ⟦A⟧(a₁,a₂)` and
  `b^r : ⟦A⟧(b₁,b₂)` of the endpoints,
  `⟦Id_A(a,b)⟧(e₁, e₂) := Id_{⟦A⟧(b₁,b₂)}(tr_{e₁,e₂}(a^r), b^r)`.
- **Universe** `U_i`: `⟦U_i⟧(X₁, X₂) := Id_{U_i}(X₁, X₂)`.
- **Ω** (as a type): `⟦Ω⟧(P₁, P₂) := Id_Ω(P₁, P₂)`.
- **Neutral code** `n` (including code variables): with its term
  relation `n^r` (a path, possibly conditional),
  `⟦n⟧(x₁, x₂) := Π(h : H_n). Id_{n₂}(tr_{n^r h}(x₁), x₂)` where `H_n` is
  the condition of `n^r` (§3.4); in term mode `H_n` holds.

### 3.4 Term relations and conditions

For a term-mode pair `t₁ ≍ t₂` with types `T₁ ≍ T₂`, the translation
gives `t^r : ⟦T⟧(t₁, t₂)`. For an annotation-mode pair it gives a
*condition* `H_t : Ω` and `k_t : H_t → ⟦T⟧(t₁, t₂)`. Conditions are
built compositionally: a leaf pair `P₁, P₂` has `H := Id_Ω(P₁, P₂)` and
`k := id`; every other former takes the conjunction of its
subterms' conditions (Π-closed over bound variables, using
impredicativity of SProp), and `k` is the term-mode translation run
under those hypotheses. Term mode is the case where every condition is
inhabited, since there all leaf pairs are syntactically equal and
`refl : Id_Ω(P, P)` discharges them.

Cases of the term translation (term mode; annotation mode is the same
under `k`):
- variables: from the pair context;
- λ, application, pairs, projections, injections, case: as in ordinary
  parametricity;
- `refl a ↦ refl` (`tr` along `refl, refl` is the identity);
- J: the parametricity of J, `J^r`, is proved internally by J on `e₁`,
  `e₂` and the relation path `e^r` (generalising the endpoints). It only
  uses the relation family `⟦B(y, q)⟧` as a family, so conditional
  relations need no special treatment;
- `exfalso_C(π)`: from `π : ⊥`, `exfalso` inhabits any relation;
- proofs: `⊤`;
- codes in term position: their paths, by `ap` of the code formers
  applied to the component paths (funext for the codomain families of
  Π- and Σ-codes; `Id_Ω` paths at proposition components);
- `fe`: its relation proof says that `fe` commutes with transport, which
  follows from `fe` being an inverse of happly, by J;
- `uip`: its relation lives in iterated identity types of `Id_Ω(P, Q)`,
  which are propositions by `uip` itself.

### 3.5 Presentations: structural vs transport

The same code can be presented structurally (as a type) or by
transport (as a term-position code substituted into `El x`), for example
`El x [Σ Bool P / x]`. The two relations differ syntactically. In term
mode they are *equivalent*:

**Lemma (presentation).** For a term-mode pair of codes `X₁ ≍ X₂` with
path `X^r`, `⟦X⟧(x₁, x₂) ≃ Id(tr_{X^r} x₁, x₂)`, naturally in the
context. By induction on the code; at propositions both sides are
contractible (definitional irrelevance); at Π and Σ by funext and the
characterisation of transport in Π- and Σ-types; at Id by the J lemma
for paths-over; at `U_i` by definition; at Ω by definition; at neutral
codes the left side is `Π(h : H). Id(tr…)` with `H` inhabited, and `H`
is a proposition.

The presentation equivalences are used where the J case and
substitution produce one presentation and the goal is stated in the
other. They are equivalences (not just logical equivalences), so
relation proofs inside identity-type relations transfer along them.

This is why the universe relation is `Id_{U_i}` and not a type of
relations: identity extension at `U_i` then holds by definition, and
the structural relations are recovered, up to equivalence, by the
presentation lemma. Annotation-mode code pairs are never used as the
relation for terms of type `U_i`: a code in term position inside an
annotation is an annotation-mode *term*, whose relation is a
conditional path.

### 3.6 Reflexivity and identity extension

On the diagonal pair `(A, A)` (term mode, all conditions discharged by
`refl`):
- **Paths are trivial.** The path of a diagonal code is `refl`, up to a
  path: by induction, using funext's computation on pointwise `refl`
  (fe is an equivalence) and, at leaf components, **`uip`**: the
  condition proof chosen for a leaf `Id_Ω(P, P)` is `refl`, and any other
  element of `Id_Ω(P, P)` equals it. This is the one place UIP for Ω is
  essential: diagonal pairs reached by substitution, as in §24, carry
  leaf conditions inhabited by arbitrary loops `h : Id_Ω(P, P)`.
- **Reflexivity** `ρ_A(x) : ⟦A⟧(x, x)`: the presentation equivalence
  applied to `refl`.
- **Projection** `π_A : ⟦A⟧(x, y) → Id_A(x, y)`: the inverse direction,
  with the trivial path.

### 3.7 Fundamental lemma

**Lemma.** For a term-mode pair `Γ₁ ⊢ t₁ : T₁`, `Γ₂ ⊢ t₂ : T₂` with
`t₁ ≍ t₂`, in the pair context, `t^r : ⟦T⟧(t₁, t₂)`; for an
annotation-mode pair, `H_t` and `k_t` as above.

By induction on the common skeleton of the normal forms (no β-redexes,
so no compatibility with β is needed; the J case and the instance types
are reconciled with the presentation lemma). Types of skeleton-equal
normal forms are skeleton-equal, by bidirectional typing of normal
forms: inferred types come from variables and from motives of
eliminators instantiated at skeleton-equal arguments.

### 3.8 Proof of the theorem

Given `a, b : T` with `nf(a) ≍ nf(b)`: the pair is in term mode. Take the
diagonal instance of the pair context (`ρ` for every variable). The
fundamental lemma gives `⟦T⟧(a, b)` on the diagonal `(T, T)` (both
normal forms have type `T`; choose `nf(T)` on both sides), and `π_T`
turns it into `Id_T(a, b)`.

## 4. The examples

- §21b: the motives' propositions are in type position (Σ's second
  component), so the relation at the motive is structural and total on
  them. J^r relates the two J's without any hypothesis on P, Q, and the
  first projections are related by `Id_Bool`.
- §24: the leaves `‖y₁‖`, `‖x₂‖` are in term position inside the motive
  (the Id endpoint `K y`), so the motive's relation is conditional on
  `Id_Ω(‖y₁‖, ‖x₂‖)`. J^r relates the two J's under that condition; at
  the instance `y := X` the condition is `Id_Ω(‖X‖, ‖X‖)`, discharged by
  `refl`, and `uip` identifies the resulting transport with the
  identity.
- `λ(w : El(z P)). w` vs `λ(w : El(z Q)). w` as J branches over a loop
  `p : Id(Ω → U, λ_.X, λ_.X)`, with motives `El(x P) → El(y P)` and
  `El(x Q) → El(y Q)`. The motive relation is conditional on
  `Id_Ω(P, Q)`, which is uninhabited for `P := ⊤, Q := ⊥`, so the two J
  terms are unrelated. They are not provably equal in N: this is the
  counterexample of `conservative-model.md` §26.

## 5. Delicate points (to check when writing the proof in full)

1. **The J case with presentations.** J^r produces the relation in the
   presentation `⟦B⟧[a, b, e]` (substitution into the motive's relation),
   whereas the goal is `⟦nf(B[a, b, e])⟧`. The presentation lemma
   identifies them in term mode. In annotation mode, the comparison is
   made under the condition, so the same lemma applies.
2. **Equivalence vs logical equivalence.** The Id case of the
   presentation lemma needs genuine equivalences (it maps paths between
   relation proofs); logical equivalence is not enough. Hence the
   universe relation must be `Id_{U_i}`, not a type of relations with a
   logical equivalence to transport (that variant fails the Id case at
   `U_i`).
3. **Bidirectional typing of normal forms in N** with SProp and the two
   axioms as neutrals, and its compatibility with skeleton-equality.
4. **Funext computation.** The diagonal paths are `refl` only up to a
   path (fe applied to pointwise `refl`); identity extension tolerates
   this because π is natural.

## 6. Naturality of presentations, (Nat) (10 Dec 2026)

This is needed both here (§5 item 1) and for the coherence of the
conservativity readback (`conservativity-plan.md` item 5,
`two-step.md` E22–E27).

**Setting.** A pair context `Θ^⋈` contains:
- a code variable `X : U` in term position, with `X₁, X₂` and
  `X^r : X₁ = X₂`;
- later variables, possibly of types built from `El X`. A variable
  `y : El X` has `y^r : tr_{X^r} y₁ = y₂`, the transport presentation,
  because `X` is neutral.

Let `σ := [X := c]` with `c` a canonical code. Its pair substitution
is `σ^⋈ := [X₁ := c₁, X₂ := c₂, X^r := c^r]`, where `c^r` is `ap` of the
code former along the component paths. In `(Θ[σ])^⋈` the variable
`y : El c` instead has the *structural* relation `⟦c⟧(y₁, y₂)`.

**Presentation equivalences.** `E_c : ⟦c⟧(x₁,x₂) ≃ Id(tr_{c^r} x₁, x₂)`,
for *arbitrary* component paths. These are mechanised at Π, Σ and Id
(`coq/theories/PresentationPi.v`: `E`, `ES`, `EI`; funext as an
equivalence is the only axiom). The proof generalises the component
paths with their endpoints and uses `J`. At `U` and at neutral codes
`E` is the identity.

**Induced equivalences.** By induction on a type `T` of `Θ`, define
`Ẽ_T : ⟦T⟧[σ^⋈][κ] ≃ ⟦T[σ]⟧`:
- at `El X`: `E_c⁻¹`;
- at Π: pointwise, `Ẽ(r) := λ z₁ z₂ z^r. Ẽ_F(r z₁ z₂ (Ẽ_D⁻¹ z^r))`;
- at Σ: componentwise;
- at `Id_T(a, b)`: `ap Ẽ_T`, composed with the commutation of `Ẽ_T`
  with the transports `tr_{e₁,e₂}` of relation proofs. That
  commutation is proved by `J` on `e₁`, `e₂`, which is uniform in them;
- at `U` and at other neutral codes: the identity.

Here `κ : (Θ[σ])^⋈ → Θ^⋈[σ^⋈]` is the context morphism defined by
induction on the telescope: it sends each `z^r` to `Ẽ_D⁻¹(z^r)`, where
`D` is `z`'s type. This handles later variables whose types depend on
`El X` (E26's telescope caveat). Nothing needs to be abstracted.

**(Nat).** For every term `t : T` of `Θ`, there is a path
`(t[σ])^r = Ẽ_T(t^r[σ^⋈][κ])`.

*Proof.* By induction on `t`:
- **Variables.**
  - `y : El X`: `Ẽ_{El X}(E_c(y^r)) = y^r` by the homotopy `eg ∘ ef = id`.
  - Other variables: by the definition of `κ` and the same homotopy.
- **λ and application.** By the induction hypothesis and the homotopy
  `Ẽ_D ∘ Ẽ_D⁻¹ = id` at the domain (mechanised form: `apply_nat`).
- **Codes in term position.** The relation is `Id_U` and `Ẽ_U` is the
  identity.
  - For `X` itself, both sides are `c^r`.
  - For a former applied to codes mentioning `X`, both sides are `ap`
    of the former along the components' paths, which agree by the
    induction hypothesis. Funext's computation rule is used at Π- and
    Σ-code families.
- **`J`.** `J^r` is built by `J` on the pair of paths and on the
  relation path. `Ẽ` at `Id` commutes with it, by `J`.
- **`fe`.** Its relation proof says that `fe` commutes with transport.
  `Ẽ` at Π preserves this, since `fe` is an equivalence.
- **Proofs.** The relations are `⊤`.

No case uses a coherence between homotopies: each case composes
equivalences and uses their two homotopies once. ∎

**Consequence for the readback.** Coercion paths are `π_T` applied to
relation proofs (§3.6). Two routes to the same coercion give paths
equal by `ap π_T` of a (Nat) path. Each remaining type mismatch is then
repaired by one transport along `ap` of the family over that 2-cell,
and nothing depends on it further.

**What this does not cover.** Conditional relations (§3.4). The
ghost-free system has none, per this note's status update. In the
ghost system the condition proofs would enter `Ẽ`, and the diagonal
argument of §3.6 needed UIP for `Ω` exactly there.

## 7. Extension to phase-0 SepTT normal forms (10 Dec 2026)

WP3 (`phase0-normalisation.md`) gives phase-0 normal forms that are
unique only modulo the erasure `ε` of layer C. So the readback needs
this statement for `ε`-equal SepTT normal forms `v₁, v₂ : A`, and not
only for MLTT terms:
```
readback(v₁) = readback(v₂)        (a path in ⟦A⟧)
```
The binary translation of §3 extends over the common skeleton. At the
modal formers the relation is easy, because `ε`-equal terms are
`¶`-equal, and the shadow model is strict.

| former | relation on readbacks | why |
|---|---|---|
| `♭A` | packs `(G(ε v₁), d₁)` and `(G(ε v₂), d₂)` | the glue is computed on the erasure, and `ε v₁ = ε v₂`, so the glues agree judgementally; `d₁`, `d₂` are `SProp` proofs. So the packs are judgementally *equal* (`crisp-readback.md` §4) |
| `○A` | `𝟏` | trivial |
| `♯A` | `Box ‖⟦A⟧‖` | SProp, total |
| `∀`, `∃` | pushed into propositions (§28.4) | SProp |
| `Param(I)` | `⟦I⟧ → U`, structurally | as Π into `U` |
| `flet u = n in M` | the relation of `M` under the pack of `n` | the pack is a variable or the readback of a neutral |

**Modal bookkeeping.** `ε` also erases these:
- the placement of `flet`, which commutes with the readback up to
  paths, since a `flet` over a neutral reads as a `Σ`-elimination;
- η at `♭`, which holds up to the contractibility of packs;
- `sel` and `♯`-introductions, which read into SProp.

So the extension adds base cases to §3.7 and no new
identity-extension argument: every modal relation is either a
proposition or determined by the shadow.

**The one non-trivial interaction is H.** Two `ε`-equal normal forms
may apply H to `ε`-equal paths. The pack-level path is `ap_β⁻¹` of the
path in `⟦♭○A⟧`, since `β` is an embedding (`crisp-readback.md` §4,
§8). So the relation at H's result is `ap` of the relation at the
motive along the related input paths. The motive is read at packs, and
(Nat♭) gives the comparison (`crisp-readback.md` §9).

## 8. The ghost-free proof, without `uip` and without conditions (10 Dec 2026)

This collects the §0 update, and §3 minus §3.4's conditions, into the
version the conservativity proof uses. The base is MLTT + SProp + `fe`,
with **no `uip` axiom**.

**CONV.** On N-terms, SepTT equality is equality of N-normal forms after
two erasures:
- proofs are erased;
- every proposition *type* in a type position of an annotation becomes
  a placeholder.

Propositions in term position, and codes in term position, are kept.
This is to be derived from `CDecide.v`: on N-types, `¶`-type equality
is Prop-Collapse plus the congruences. Write `≍` for this
skeleton-equality.

**Relations.** By recursion on the common skeleton:
- **proposition types in type position:** `⊤`;
- **Π, Σ, 𝟏, sums:** structural (§3.3);
- **`Id_A(a, b)`:** `Id_{⟦A⟧(b₁,b₂)}(tr_{e₁,e₂} a^r, b^r)`;
- **`U_i`:** `Id_{U_i}`;
- **neutral codes:** transport along the code's path. There is no
  condition, since codes in term position are compared exactly up to
  their own nested annotations.

**Presentation lemma** (§3.5). It is mechanised for arbitrary component
paths at Π, Σ and Id (`PresentationPi.v`). At propositions both sides
are contractible. For a proposition type `P`, `Id_P(x, y)` is a
proposition by Hedberg's theorem, since `P` has decidable equality
(all its elements are definitionally equal). So **no `uip` is needed**.

**Identity extension** (§3.6). It needs three facts:
- diagonal code paths are `refl` up to a path, by induction, using
  funext's computation rule;
- `ρ_A` is the presentation equivalence applied to `refl`;
- `π_A` is its inverse.

The only former use of `uip` was the leaf conditions, and those are
gone.

**Fundamental lemma** (§3.7). On normal forms, by induction on the
common skeleton. The J case is reconciled with the instance types by
the presentation lemma and its naturality (Nat) (§6).

**Theorem.** If `nf(a) ≍ nf(b)`, then `Id_T(a, b)` is inhabited in
MLTT + SProp + funext. The proof is §3.8 with term mode only.

**Extensions used by the readback:**
- type pairs (§0);
- `ε`-equal phase-0 SepTT normal forms (§7).

**CONV from the mechanisation.** CONV needs no separate proof. It
follows from three facts:
- **(a)** `eq_contracted_adm`: phase-0 equality of well-typed terms is
  equality under `¶`;
- **(b)** `conv_iff_nf_c`: equality under `¶` is equality of `nfC`;
- **(c)** Lemma E of `phase0-normalisation.md`: `nfC(t) = ε(nf₀ t)`.
  For an MLTT term, `nf₀` is its N-normal form, and `ε` erases exactly:
  - proofs;
  - binder-domain annotations, harmlessly, since both sides have one
    type;
  - propositions inside motives, which `nfT` maps to `⋆`.

So `≍` can be *defined* as "same `nfC`". This is one statement for MLTT
terms (CONV) and for phase-0 SepTT normal forms (§7). Lemma E is then
the single bridge between the mechanised decision procedure and the
uniformity proof.

**Still to write in full:** Lemma E (sketched in
`phase0-normalisation.md` §1).

The J case is written out in §9, and bidirectional typing in §10.

## 9. The J case of the fundamental lemma, in full (11 Dec 2026)

This settles §5 item 1.

**Setting.** A term-mode pair
```
J₁ := J_{B₁}(d₁, a₁, b₁, e₁)   ≍   J₂ := J_{B₂}(d₂, a₂, b₂, e₂)
```
in a pair context `Θ`. Here `A₁ ≍ A₂` is the type of the endpoints,
and `B_i(y, q)` is the motive over `y : A_i` and `q : Id_{A_i}(a_i, y)`.
The induction hypothesis gives:
- `a^r : ⟦A⟧(a₁, a₂)`, `b^r : ⟦A⟧(b₁, b₂)`;
- `e^r : ⟦Id_A(a, b)⟧(e₁, e₂) = Id(tr_{e₁,e₂}(a^r), b^r)`, where `tr`
  transports a relation proof along the two paths;
- the motive's relation `⟦B⟧`, in the extended pair context
  `Θ, y₁, y₂, y^r, q₁, q₂, q^r`;
- `d^r : ⟦B⟧[a^⋈, refl^⋈](d₁, d₂)`. Here `a^⋈ := (a₁, a₂, a^r)` and
  `refl^⋈ := (refl, refl, refl)`. The last component is well typed
  because `tr_{refl,refl}(a^r) ≡ a^r`.

**Goal.** `⟦nf(B[b, e])⟧(J₁, J₂)`: the relation of the *normal form* of
the instantiated motive, which is how the fundamental lemma states it.

**Step 1: the generalised statement, by three `J`s.** For all
`y₁ y₂ y^r q₁ q₂` and `q^r : Id(tr_{q₁,q₂}(a^r), y^r)`:
```
⟦B⟧[(y₁, y₂, y^r), (q₁, q₂, q^r)]( J_{B₁}(d₁, a₁, y₁, q₁), J_{B₂}(d₂, a₂, y₂, q₂) )
```
- `J` on `q₁` with `y₁` free: it suffices to take `y₁ := a₁` and
  `q₁ := refl`.
- `J` on `q₂` with `y₂` free: likewise `y₂ := a₂` and `q₂ := refl`.
- Now `q^r : Id(a^r, y^r)`, since `tr_{refl,refl}` is the identity.
  `J` on `q^r` with `y^r` free: it suffices to take `y^r := a^r` and
  `q^r := refl`.
- The goal is then `⟦B⟧[a^⋈, refl^⋈](J(d₁, …, refl), J(d₂, …,
  refl))`. By `J`-β twice this is `⟦B⟧[a^⋈, refl^⋈](d₁, d₂)`, which is
  inhabited by `d^r`.

Each `J` generalises its endpoint and uses only `⟦B⟧` as a family. No
property of the relations is needed, so the step is uniform in `B`.

**Step 2: instantiate** at `b^⋈ := (b₁, b₂, b^r)` and
`e^⋈ := (e₁, e₂, e^r)`. This gives `⟦B⟧[b^⋈, e^⋈](J₁, J₂)`: the
relation in the *presentation* obtained by substituting into the
motive's relation.

**Step 3: change presentation.** `nf(B[b, e])` is computed by
hereditary substitution. The translation is compositional, so it
commutes with each step of hereditary substitution *judgementally*,
with one exception:
- `λ`-β: the translation of a redex is
  `(λx₁ x₂ x^r. t^r) u₁ u₂ u^r`, which β-reduces to the translation of
  the contractum;
- projections and `case` on constructors: likewise;
- `J`-β on `refl`: Step 1's construction computes to `d^r` on
  `refl^⋈`, by `J`-β three times;
- code formers: `ap` of the former, compositional;
- **the exception, codes.** When a code variable `X` in `El X` is
  replaced by a canonical code `c`, the relation changes from the
  transport presentation `Id(tr_{c^r} x₁, x₂)` to the structural one
  `⟦c⟧(x₁, x₂)`. The presentation equivalence `E_c` relates them.

So by (Nat) (§6), applied to the substitution `[y := b, q := e]`, there
is an equivalence
```
Ẽ_B : ⟦B⟧[b^⋈, e^⋈] ≃ ⟦nf(B[b, e])⟧,
```
built from the `E_c` at each code that hereditary substitution makes
canonical, and from the identity elsewhere. Applying `Ẽ_B` to Step 2
gives the goal.

**Annotation differences.** `B₁` and `B₂` may differ in erased
positions: proposition types in type positions, binder annotations and
proofs. These positions have the total relation `⊤`, or carry no
relation, so nothing above depends on them. The three `J`s of Step 1
are taken in `B₁` and `B₂` separately, and only the relation `⟦B⟧` is
shared.

**Why no coherence is needed.** Step 1 is a term of the relation
family, with no equation imposed. Step 3 uses `Ẽ_B` once. When `J₁, J₂`
are later substituted again, the comparison of the two routes is (Nat)
itself, whose proof composes each equivalence with its two homotopies
once (§6).

**Check against §4's examples.** In §21b the motive's propositions are
in type position (Σ's second component), so the relation there is `⊤`,
and Step 1 relates the two `J`s with no hypothesis. §24's example is no
longer an equation of SepTT (§0).

## 10. Bidirectional typing of normal forms (11 Dec 2026)

This settles §5 item 3. It is what the fundamental lemma (§3.7) uses to
know that skeleton-equal normal forms have skeleton-equal types.

**Judgements.** For `N`-normal forms in a context `Γ`:
- `Γ ⊢ n ⇒ A` (neutrals infer);
- `Γ ⊢ v ⇐ A` (normal forms check).

`fe` is a constant of `N`, typed in the empty context, so `fe a b h` is
a neutral whose head is a constant.

**Rules.**
- `x ⇒ Γ(x)`;
- `fe ⇒ T_fe`, its declared type;
- `n v ⇒ nf(B[v/x])` if `n ⇒ Π(x:A).B` and `v ⇐ A`;
- `fst n ⇒ A` and `snd n ⇒ nf(B[fst n/x])` if `n ⇒ Σ(x:A).B`;
- `case_C(l, r, n) ⇒ nf(C[n/z])`;
- `J_B(d, a, b, n) ⇒ nf(B[b/y, n/q])`;
- `absurd_C(p) ⇒ C` for a proof `p` of `⊥`. Its argument is a proof,
  which is any well-typed term;
- for every type, `n ⇐ A` if `n ⇒ A'` and `nf(A') = nf(A)`;
- introductions check against their types' weak-head normal forms, as
  usual.

Inferred types are normal, because `nf` is applied by hereditary
substitution.

**Lemma (ε-compatibility).** Let `Γ₁ ≍ Γ₂` be skeleton-equal contexts.
If `n₁ ≍ n₂` with `Γᵢ ⊢ nᵢ ⇒ Aᵢ`, then `A₁ ≍ A₂`.

*Proof.* By induction on `n₁ ≍ n₂`. Skeleton-equal neutrals have the
same head and the same eliminators, so the cases match.
- **Variable.** `Γ₁(x) ≍ Γ₂(x)` by assumption.
- **`fe`.** It is the same constant.
- **Application.** By the induction hypothesis the functions infer
  `Π(x:A₁).B₁ ≍ Π(x:A₂).B₂`. Then `nf(B₁[v₁/x]) ≍ nf(B₂[v₂/x])`, by
  the lemma below, since `v₁ ≍ v₂`.
- **Projections, `case`, `J`.** Likewise, with the motive, which is
  part of the skeleton, and the substituted arguments.
- **`absurd_C(p)`.** `C₁ ≍ C₂` is part of the skeleton, and `p` is
  erased.

**Lemma (substitution).** `ε` commutes with hereditary substitution.
If `T₁ ≍ T₂` and `v₁ ≍ v₂`, then `nf(T₁[v₁/x]) ≍ nf(T₂[v₂/x])`.

*Proof.* Hereditary substitution only contracts β-redexes whose head is
an introduction: `λ`, pairs, injections and `refl`. `ε` keeps every
introduction and erases only proofs, binder annotations and the
proposition types in type positions. So:
- a redex in `T₁[v₁/x]` is a redex in `T₂[v₂/x]`, and the
  contractions correspond;
- proofs are never the head of a redex, since `N` eliminates proofs
  only through `absurd`, which is neutral;
- an erased annotation never decides a contraction.

The induction is the one that defines hereditary substitution, on the
type of `x`.

**Consequence.** In the fundamental lemma (§3.7), every mode switch
`n ⇐ A` compares an inferred type with the expected one. For
skeleton-equal pairs, both sides of each switch are skeleton-equal, so
the relation is defined at a skeleton-equal pair of types. That is all
§3.7 needs.
