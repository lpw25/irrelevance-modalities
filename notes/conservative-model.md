# A conservative model of SepTT over MLTT+SProp

*Current target (8 Dec 2026, §27): SepTT + funext, with parameterised
types and without ghosts, conservative over MLTT + SProp + funext with
no UIP at all. §24–§26 explain why the ghost extension had to go.*

Status: paper design, rule by rule, with the open points marked. Nothing
is mechanised yet. The companion notes are in
`observational-equality.md`.

**Naming.** This note was written for the system then called IGTT♭
(later IGTT), now **Separated Type Theory (SepTT)**; see
`separated-type-theory.md`. Notation in this note is the old one: `¶_c`, `○_c`, `●_c`, `H_c` are now written `¶`, `○`, `●`, `H`; the erased `¶_e`, `○_e`, `●_e`, `H_e` are unchanged. The current
rule set (Eq-Structural and Eq-Contracted♯ in place of Eq-Contracted,
structural premises for ∀ and inS) is in `flat-sharp.md` §2(f). The
corrections below (§5, §14) record mistakes in earlier sections.

## The template

This follows Annenkov, Capriotti, Kraus and Sattler, *Two-level type
theory and applications* (arXiv:1705.03307), Section 2.6:

- **Prop. 2.13:** presheaves over a model C of MLTT form a two-level
  model whose inner level is C, embedded by Yoneda, which "acts
  bijectively on types and terms".
- **Prop. 2.18:** 2LTT is conservative over the inner theory, in the
  weak sense of Def. 2.17: it *reflects inhabitation*.

Take C = N, the syntax (initial model) of MLTT+SProp. A closed SepTT
term of an MLTT type T is then a global element of `y(T)`, which is a
closed N-term of T.

Our situation differs from 2LTT in three places:

1. **Eq-Contracted.** It forces every type to be separated with respect
   to the contracted phase. For MLTT types, that is a property of N's
   syntax (§3). 2LTT needs nothing similar.
2. **J into every motive.** SepTT's J, along N's Id, must eliminate into
   *every* motive, including ∀-, extension and ○-types. In 2LTT, inner J
   only targets inner types. So the SepTT-specific types must carry
   transport along inner paths (§5).
3. **Universes.** MLTT's `U_i` is read as SepTT's `T_i`, which also
   contains SepTT-specific types. So "the inner universe is `y(U_i)`"
   fails (§7).

## 1. Base category and phases

- **C:** contexts and substitutions of N.
- **Base:** `B := C × {0 < 1}`, with stages `(Γ, i)`.
- **Contracted phase:** `φ_c(Γ, i) := 1` if Γ is inconsistent (some
  `Γ ⊢ e : ⊥`), and `∅` otherwise.
  - This is a subterminal presheaf, since substitution preserves
    inconsistency.
- **Erased phase:** `φ_e(Γ, i) := φ_c(Γ, i) ∧ (i = 0)`.
  - So `φ_e ≤ φ_c` strictly. Equality would be unsound: Eq-Contracted
    would then collapse all ghosts, and with them the prop codes 𝟏 and 𝟎.

**Reading.** The contracted phase *is* reasoning in an inconsistent
context. Error points are just `absurd` terms there: `⋆ : 𝟎` under ¶_c
is a proof of ⊥ that the stage has. No error constants and no
exceptional translation are needed.

## 2. Types in the model

A type over a model context consists of:
- a dependent presheaf, i.e. its elements at every stage;
- a sort (T, G or P);
- an **Id-structure** (§5);
- **transport along inner paths** (§5).

It must satisfy three conditions:

- **Separated:** the unit `A → (φ_c → A)` is mono. This is
  Eq-Contracted.
- **Sorted:**
  - a P-type is subterminal, and terminal on φ_c-stages;
  - a G-type is terminal on φ_e-stages;
  - a T-type has no extra condition.
- **Realigned:** on φ_c-stages, all P-types are *equal* to 1. On
  φ_e-stages, all G-types are equal to 1, and a type's φ_c-restriction
  depends only on its code's φ_e-restriction (Decode-Erased).
  - This uses strictification ("realignment") of universes in presheaf
    toposes, as in Gratzer–Shulman–Sterling.
  - The equalities hold up to isomorphism before realignment.

## 3. MLTT types, and the one lemma about N

An MLTT type T is interpreted as `y(T)` (pulled back along
`B → C`), with N's own Π, Σ, Id, ⊤, ⊥, sums and truncation:
- Π and Σ agree with the presheaf ones on representables, up to
  isomorphism (local representability, as in 2LTT);
- `Id` is `y(Id_N)`, with J as N's J.

The model takes N's stance on funext and quotients. So over N+funext,
or N+quotients, it is a model of SepTT plus those.

**Sorting.** SProps of N are subterminal. On inconsistent stages they
have a proof (`absurd`), so they are terminal ✓.

**Separation is the only obligation on N.** For `y(T)`, being separated
is exactly:

> **Lemma (⊥-strengthening).** If `Γ, k:⊥ ⊢ a ≡ b : T` and `k` occurs in
> neither a nor b, then `Γ ⊢ a ≡ b : T`.

Here is why. Two elements agree after restriction to every
inconsistent extension; in particular they agree at `Γ.k:⊥`.

Notes on the lemma:
- It is standard for MLTT+SProp, and follows from normalisation (Abel
  et al.; Gilbert et al. 2019).
- It is much weaker than the "contraction is injective" lemma from the
  earlier design, which this model no longer needs.
- In a mechanisation it is the single metatheoretic assumption, in the
  way GTT assumes Π-injectivity. A later normalisation proof would
  discharge it.

## 4. The SepTT-specific formers

- **Open modality:** `○_π A := φ_π → A`, the internal exponential.
  - It is separated, since `(φ → A) → (φ → φ → A)` is an iso.
  - Intro, elim, β and η are the usual ones.
- **Closed modality:** `●_c A` is the propositional truncation, sorted
  P. `●_e A` is the closed modality of φ_e, sorted G. Both are joins
  with φ.
- **Extension type:** `{A | ¶_π ↪ a} := {x : A | η x = a}`.
  - It is a subobject, and subterminal because η is mono, so it is
    sorted P (for ¶_e: G).
  - In / out / β / η are immediate, and Ext-Irr is the defining
    equation.
- **Irrelevant functions:**
  `∀(x:A).B := {f : Π(x:A).B | φ_c ⊢ ∀x y. f x = f y}`.
  - The condition typechecks because on φ_c-stages B does not depend on
    the ghost x (realignment, Decode-Erased). This makes ∀ a *derived*
    former.
  - ∀-Irr holds under the phase by definition, and outside it by
    separation.
- **Prop-Irr and Ghost-Irr** follow from sorting. **Dummy** is the unique
  element on φ_e-stages.
- **H_c / H_e** (at ♭, §6): separation, i.e. η is mono.

## 5. Id-structures and transport

Every type carries an Id-structure: a family `Id_A`, `refl`, and J with
strict β.

- **For `y(T)`:** N's Id and J.
- **For SepTT-specific types** (∀, extension types, ○, ●, ♭, and Π/Σ with
  a non-N component), `Id_A` is the topos's equality. J is then
  trivial, so β holds strictly.
  - This makes funext *hold* for those types in this model. That is
    fine: they are not MLTT types, and the theory does not prove it.
  - **Correction (later).** This was inconsistent with funext from the
    start, for any `○_c`. In every model `○_c A ≅ 𝟎 → A`
    (`flat-sharp.md` §2(d)), so if funext holds at `𝟎 → A` (an MLTT
    type, with N's Id) the topos equality on `○_c A` cannot be the
    identity type without contradiction. Concretely: with funext,
    transporting `refl` along `λ_.true = λ_.false : 𝟎 → Bool` in the
    motive `h ↦ Id(○_c Bool, box_c true, box_c (h ⋆))` gives
    `Id(○_c Bool, box_c true, box_c false)`. With `Id` the topos
    equality, this says `box_c true = box_c false`, which is false
    (`box_c` is mono). Put differently: J into `Id(○_c Bool, …)` along an
    N-path cannot be defined, because the motive is not constant along
    the path but the topos equality admits no non-trivial transport.
    Only types whose `Id` is *structural by design*, namely `♭`-types,
    may use the topos equality. `○_c A` must carry an observational
    (trivial) Id, and `H` is then stated at `♭`-types.

SepTT's J along `Id_A` must work for every motive C. When `Id_A` is the
topos equality, transport is trivial. When `A = y(T)`, transport along
an N-path p — possibly a neutral term, or an axiom such as funext — is
defined by recursion on the type former of the motive:

- **N-types:** N's J (the term stays neutral if p is neutral).
- **Π, Σ:** componentwise. Π needs inverse transport (symmetry of
  N's Id).
- **∀:** transport the underlying function componentwise. The ∀
  condition is preserved because, on φ_c-stages, B does not depend on
  ghost arguments, so the transported values stay constant.
- **○_π:** transport under φ_π.
- **●:** functorial action.
- **Extension types and ♭-types:** these are constant in non-crisp
  variables, so transport is trivial. **This is exactly where the ♭
  discipline is used:** a boundary or ♭-introduction depending on a
  non-crisp variable would need transport between different
  subobjects, and none exists (the funext counterexample `T(h)`).
- **El of a code:** by recursion on the code. This needs an inductive
  universe of codes (§7).

## 6. ♭ and crisp contexts

- **♭A** has the same presheaf as A, with Id-structure the topos
  equality. So `Id(♭A, a, b)` is structural, and `¬Id(♭(𝟎→ℙ), f, g)`
  holds, since f and g are distinct elements.
- **Counit** `♭A → A` is the identity on elements.
- **The lock.** A crisp context forgets the N-transport structure of
  its variables: every variable is treated as having topos-equality
  paths. ♭-introduction is only sound in such a context, because a
  family over ♭A need not transport along A's N-paths.

## 7. Universes (open)

SepTT's `T_i` must contain codes for ∀-, ○- and ♭-types, and El must
support transport (§5). The plan:

- **An inductive (inductive–recursive) universe of codes** in the topos.
  - The leaves are N-codes, i.e. elements of `y(U_i)`.
  - The nodes are the SepTT formers.
  - El and transport are defined by recursion, and the result is
    realigned for Decode-Erased.
  - Ghost universes `G_i` and `ℙ` are built the same way, sorted G.
- **Conservativity for statements that mention U is unclear.** The
  embedding `y(U_i) ↪ T_i` is not a bijection, so the Yoneda argument
  only covers MLTT types T *without* U. Two possible fixes:
  - **(a)** A retraction `T_i → y(U_i)` that sends each SepTT code to an
    N-code logically equivalent on elements (e.g. ∀ ↦ Π). But that is
    only an injection of elements, not an equivalence.
  - **(b)** Restrict the claim to the universe-free fragment, or to
    MLTT types where U occurs only positively.

## 8. Rule checklist

| Rules | Status |
|---|---|
| MLTT fragment (Π, Σ, Id/J, sums, unit, ⊤, ⊥, truncation) on N-types | ✓ Yoneda |
| Eq-Contracted | ✓ by separation; ⊥-strengthening for N-types |
| Prop-Irr, Ghost-Irr, Dummy, Decode-Erased | ✓ by sorting and realignment |
| ○, ●, Ext, ∀ (Form/Intro/Elim/β/η/Irr) | ✓ §4 |
| J into SepTT-specific motives | ✓ §5, using the ♭ discipline |
| ♭, structural Id, H_c / H_e | ✓ §6 |
| Universes, cumulativity, codes for SepTT formers | open (§7) |
| Conservativity, types without U | ✓ Yoneda + ⊥-strengthening |
| Conservativity, types with U | open (§7) |

## 9. Mechanisation route

1. **Presheaves over the deep target syntax** (`TTyping.v`), with
   setoid-valued presheaves to handle conversion. This is the heavy
   part.
2. **⊥-strengthening as a hypothesis** (a `Section` variable), to be
   discharged by normalisation later.
3. **The universe-free fragment first:** ○, ●, Ext, ∀, ♭, Id/J and
   conservativity for universe-free MLTT types.
4. **Universes** after that.

## 10. Strength of conservativity

**Target.** The aim is that MLTT types keep their meaning: the embedding
should be *fully faithful on terms*. For an MLTT context Γ and MLTT type
T:

- **(F1) Full:** every SepTT term `t : T` is SepTT-equal to an MLTT term.
- **(F2) Faithful:** if two MLTT terms are SepTT-equal, they are
  MLTT-equal.

Inhabitation (Def. 2.17 of the 2LTT paper) follows from F1, so it is
not enough on its own.

**F2 follows from the presheaf model.** Equal interpretations in `y(T)`
are equal N-terms. That needs ⊥-strengthening for Eq-Contracted.

**F1 needs more.** The model shows that t's interpretation is that of
some MLTT term t', but not that `t ≡ t'` in SepTT. The standard route
is gluing the model with SepTT's own syntax (Kaposi–Huber–Sattler,
"Gluing for type theory"):
- at an MLTT type, the glued predicate on an SepTT term t is
  "`t ≡ ι(t')` for the MLTT term t' that the model assigns";
- the fundamental lemma then gives F1.

The alternative is normalisation of SepTT.

## 11. A term (non-presheaf) model using the ⊥ view

Interpret the contracted phase as extending the context with `k : ⊥`.
The contracted layer of an MLTT type T is a type `⟦T⟧_c` in context
`Γ, k:⊥`, with propositions collapsed to unit.

Encoding and decoding are internal functions, in context `k:⊥`:
- `enc_T : T → ⟦T⟧_c`
- `dec_T : ⟦T⟧_c → T`

The point is that `k` now supplies the missing proofs.

| Type | enc | dec | `dec(enc x) ≡ x`? |
|---|---|---|---|
| prop P | `!` | `absurd_P(k)` | ✓ by SProp irrelevance |
| `A → B` | `λr. enc_B(f (dec_A r))` | `λa. dec_B(g (enc_A a))` | ✓ by induction and η |
| `P → B` (P a prop) | `λ_. enc_B(f (absurd k))` | `λp. dec_B(g tt)` | ✓, since `p ≡ absurd k` |
| Σ, unit | componentwise | componentwise | ✓ |
| ℕ and prop-free types | identity | identity | ✓ |

The previous obstruction (encoding `¬X → ℕ`) is gone.

**Eq-Contracted for negative types.** A definitional retraction makes
`enc` injective, so this needs no metatheory at all.

**Positive types with propositions or ghosts inside** (sums, Id, and
later inductive types) still fail:
- `enc` goes through `case`/J, so `dec(enc s)` is stuck on a neutral s.
- Their layer cannot be left uncollapsed either: ¶_c-congruence
  (`Id_{Σn.𝟏} ≡ Id_{Σn.𝟎}`) forces collapse inside.

So the term model needs a lemma for those types: injectivity of neutral
`case`/J. That is the same kind of fact as ⊥-strengthening. The
presheaf model avoids it by realignment.

## 12. Erasure as a hypothesis?

The idea: ¶_e is a context with a proof that all propositions equal ⊥.
This does not work as a hypothesis.

- **Erasure is not more provable.** Under ¶_c we already have `k : ⊥`,
  which proves *every* proposition, including "all propositions equal
  ⊥". So any hypothesis-defined ¶_e coincides with ¶_c *propositionally*.
- **It must not coincide.** ¶_e = ¶_c is unsound: it collapses the codes
  𝟏 and 𝟎 by Eq-Contracted.
- **What actually differs is definitional.** Under ¶_e, ghost terms are
  definitionally equal (Ghost-Irr). Under ¶_c they are merely provably
  equal. MLTT cannot make a hypothesis trigger definitional equalities.
  - The presheaf model handles this with the extra base dimension `i`.
  - A term model needs a separate erased layer, as the current model
    has.

## 13. Gluing versus normalisation of SepTT

**Gluing (recommended now).** At MLTT types, the glued predicate is
"SepTT-equal to some MLTT term". MLTT formers preserve it trivially.

- It is canonicity-like: no normal or neutral forms, no decidability,
  and no injectivity of type formers.
- The work is in the SepTT-specific formers.
- F2 also needs ⊥-strengthening for MLTT+SProp, which is a known
  consequence of its normalisation.

**Normalisation (later).** It is strictly harder, because it combines
several research-level problems:
- normalisation of MLTT+SProp;
- conversion that depends on the phase (Eq-Contracted);
- extension types and open/closed modalities, as in STC-based
  normalisation for cubical type theory;
- ♭, as in normalisation for MTT;
- ghosts and ∀-irrelevance.

F1 would also need an analysis of normal forms: `out`, ∀-instantiation
and J with SepTT-typed motives can leave neutral non-MLTT terms at MLTT
types. F2 still requires the comparison under the phase to agree with
MLTT conversion, which is the ⊥-strengthening fact again.

It would also give decidability, and its logical relation over SepTT
syntax would share much of the gluing proof.

## 14. Correction: the term model fails at extension types, and both models need two lemmas

**The term model fails for variables of extension type.** The type
`{A | ¶_c ↪ a}` imposes a *definitional* equation on its elements: the
contraction of the element must be `a`. In a term model, each SepTT
variable becomes an MLTT variable `m : A_M`. A variable cannot satisfy
`enc(m) ≡ a`, and no MLTT type has exactly the elements satisfying a
definitional equation.

∀ inherits the problem: a ∀-typed variable would need an MLTT type
whose application is definitionally constant.

**Correction (later).** The original text said "∀ is derivable from Π
and extension types". That holds only for the earlier system (without ♭ and ♯), whose
extension types allowed arbitrary boundaries:
`∀(x:A).B := Σ(r : ○_c B[err/x]). Π(x:A). {B | ¶c ↪ unbox r}`. With
crisp extension types the boundary `unbox r` mentions the cohesive `r`,
so the encoding is unavailable, and ∀ is primitive in SepTT. The point
about variables stands for ∀ either way. The current (non-conservative) model avoids
this because its elements *are* raw data: the raw part of an extension
element is literally the boundary.

**Why the presheaf (Kripke) model escapes.** Its stages are MLTT
contexts, so SepTT-typed variables never become MLTT variables.
Elements of an extension type at a stage are MLTT terms that do satisfy
the equation. This is the actual reason for presheaves. ∀ is not
special.

**Both models need two facts about MLTT+SProp.** Both follow from its
normalisation.

- **(H1) ⊥-strengthening.** Restriction to inconsistent stages is mono.
- **(H2) Injectivity of the collapse map `enc` on MLTT terms in
  inconsistent contexts.**
  - For Π, Σ, unit and propositions it follows from a definitional
    retraction `dec ∘ enc ≡ id`.
  - For sums and Id it is injectivity of `case`/J on neutral
    scrutinees.

§3's claim that realignment avoids H2 is wrong. Realignment needs an
isomorphism, and for sums of types containing propositions the
restriction map is only mono, and only if H2 holds.

## 15. Scope decision

Include **♯** from the start, alongside ♭:
- `♯A` is A's elements with the total relation, and its Id-structure is
  trivial (everything is equal);
- ♯-introduction is unrestricted;
- ♯-elimination is only into ♯-modal types, or in crisp contexts
  (♭ ⊣ ♯).

## 16. F2 (faithfulness of judgemental equality) is false for SepTT as designed

### Counterexample

Work in an MLTT context with `p : Id_{𝟏}(⋆, ⋆)` (relevant unit), and
let `Bool := 𝟏 + 𝟏`. Define two J motives and two refl-branches:

- `B₁ := Σ(z:Bool). ⊤` with `d₁ := (true, tt)`;
- `B₂ := Σ(z:Bool). (⊤ ∧ ⊤)` with `d₂ := (true, (tt, tt))`.

Let `a := fst(J_{B₁}(d₁, p))` and `b := fst(J_{B₂}(d₂, p))`. Both are
MLTT terms of type Bool.

SepTT derives `a ≡ b`:
1. Under ¶_e, the codes `⊤` and `⊤ ∧ ⊤` are equal: ℙ is ghost
   (Ghost-Irr).
2. So `B₁ ≡ B₂` *as types* under ¶_c (`tyeq_decode_erased`).
3. `d₁ ≡ d₂` under ¶_c, by Prop-Irr on the second components.
4. `cong_J` takes the motive up to *type* equality, so
   `¶_c ⊢ J_{B₁}(d₁,p) ≡ J_{B₂}(d₂,p)`, hence `¶_c ⊢ a ≡ b : Bool`.
5. Eq-Contracted gives `a ≡ b : Bool`.

In MLTT+SProp, `a` and `b` are distinct neutral terms: their motives
mention the non-convertible SProp types `⊤` and `⊤ ∧ ⊤`.

### Diagnosis

The culprit is the ¶_c-collapse of propositions in *type annotations*
(J/case motives, `exfalso`'s type, λ domains), combined with
Eq-Contracted. SepTT identifies MLTT terms that differ only in which
propositions occur in annotations. This is deliberate: it is what makes
annotations that mention ghosts irrelevant, which ∀ needs. The current
model validates it because the translations erase propositions.

The failure needs *open* terms. With `p = refl`, J computes and
`a ≡ b` holds in MLTT too.

### Options

- **(1) Change the base.** Claim faithfulness over **MLTT_ε**: MLTT+SProp
  whose conversion ignores propositions, both proof terms and
  propositions appearing in annotations. That is arguably the natural
  notion. Separately ask whether MLTT_ε is conservative over MLTT+SProp
  for inhabitation (plausible).
- **(2) Change SepTT.** Compare annotations as *codes* (`≡_tm`) rather
  than as types. This blocks the counterexample, but weakens ∀: a ∀
  body containing a J whose motive mentions the ghost argument would no
  longer pass the ¶_c premise.
- **(3) Fall back to inhabitation (F0) only.** Whether it survives is
  unclear. Pointwise, the gap is MLTT-provable by J, but under binders
  it may need funext.

## 17. Closed terms, and inhabitation

### Closed terms of function type: still fails

Abstract over p:

- `f := λp. fst(J_{B₁}((true, tt), p))`
- `g := λp. fst(J_{B₂}((true, (tt, tt)), p))`

Both are closed, of type `Id_𝟏(⋆,⋆) → Bool`. SepTT proves `f ≡ g`, by
congruence under λ. In MLTT they are distinct normal forms: their
bodies are stuck J terms with different motives.

### Inhabitation: also fails

- SepTT inhabits the closed MLTT type `Id_{Id_𝟏(⋆,⋆) → Bool}(f, g)` by
  `refl`.
- MLTT+SProp does not. By canonicity, a closed proof would reduce to
  `refl`, forcing `f ≡ g`.

So SepTT proves an instance of funext that MLTT doesn't, even without ♭.
This is the familiar phenomenon that adding a definitional equality
(unit-η, proof irrelevance, and here irrelevance of propositions in
annotations) is never conservative for `Id` at function types.

### Closed terms of first-order data types: fine

For closed `a, b : Bool` (likewise ℕ, sums, Σ of data):
1. MLTT canonicity reduces a and b to constructors.
2. SepTT's model separates constructors.
3. So `SepTT ⊢ a ≡ b` implies MLTT already has `a ≡ b`, and the same
   holds for inhabitation of closed Id types over such data.

This is the "conservative for positive types" intuition.

### Revised target

- **(i)** Full and faithful conservativity over **MLTT_ε**: MLTT+SProp
  whose conversion ignores propositions, both proofs and propositions in
  annotations. This is the definitional theory SepTT actually extends.
- **(ii)** Conservativity over plain MLTT+SProp for closed terms of
  first-order data types, as a corollary of (i) plus canonicity.

## 18. Id-free types, remapping Id, and doing better than first order

### Id-free statements still fail, given universes

Take f, g from §17, of type `X → Bool` with `X := Id_𝟏(⋆,⋆)`, and
consider Leibniz equality:

    T := Π(F : (X → Bool) → U). F f → F g

SepTT proves it with `λF x. x`, because `f ≡ g`. MLTT does not:
instantiating `F := λh. Id(f, h)` would give `Id(f, g)`, which is
refuted by canonicity as in §17.

`Id` appears only in the domain X and in the *instantiation*. A version
with sums instead of Id is fully Id-free: J becomes `case` on
`s : Bool`, with motives `Bool × ⊤` and `Bool × (⊤∧⊤)`. So the problem
is not Id. SepTT identifies MLTT terms that MLTT keeps apart, and with a
universe any type can observe that.

### Remapping MLTT's Id does not help

Every SepTT type former respects SepTT's definitional equality. So
whatever MLTT's Id is sent to, it is inhabited at `(f, g)` by refl, and
Leibniz needs no Id at all. The only escape would be an embedding that
is not the identity on terms. For example, MLTT's SProp could go to
something whose codes do not collapse under ¶_e. But then MLTT's
definitional proof irrelevance would be lost.

### Doing better than first order

**(a) Restrict what statements can observe.** Allow no universes, and
Id only at function-free types. Observations are then pointwise, and
the extra SepTT equalities hold pointwise in MLTT: eliminate the stuck
variable by J or case. Conservativity is plausible there, but the
fragment is weak.

**(b) Strengthen the base (more useful).** Claim conservativity for
inhabitation, for *all* types, over **MLTT+SProp+funext** (perhaps
also UIP, as in Hofmann's conservativity of extensional over
intensional type theory).

The extra definitional equalities, i.e. annotation collapse, ghost
irrelevance, ∀ and Eq-Contracted, should all be propositionally
provable there: pointwise by J or case on the stuck variable, then
funext under binders. That kills both §17 counterexamples. SepTT is
consistent with funext, so this is not vacuous.

**Route for (b):**
1. The planned model gives F1/F2 over MLTT_ε (§17).
2. Then show MLTT_ε is conservative over MLTT+SProp+funext(+UIP) for
   inhabitation. This is a Hofmann-style translation, but only for the
   small extension "propositions in annotations are irrelevant".

## 19. Why two steps; funext; using extensional type theory

### SepTT does not validate funext

The structural model, with ♭ interpreted as the identity, is still a
model of SepTT, and it refutes funext. What SepTT adds is:
- new definitional equalities, i.e. propositions in annotations are
  irrelevant;
- hence new inhabitants of some Id types, such as `refl : Id(f, g)`
  for the f and g of §17. These are particular funext *instances*, not
  the principle;
- new types.

### Why the argument splits in two

Phases need *strict* equality in the base.

- **A Hofmann-style interpretation fails.** It would interpret
  definitional equality by propositional equality. But under ¶_c
  (`k : ⊥`) every propositional equality holds, so Eq-Contracted would
  then identify everything.
- **So the base must validate SepTT's extra equalities strictly.**
  MLTT_ε is the minimal such base. The model over it is step 1.
- **The rest is MLTT-only (step 2).** Strip the strict extras down to
  propositional ones.

### Extensional type theory handles step 2

ETT is conservative over ITT+UIP+funext (Hofmann; Oury; and
Winterhalter–Sozeau–Tabareau, "Eliminating reflection from type
theory", CPP 2019, mechanised).

- **MLTT_ε embeds in ETT(+SProp).** Each MLTT_ε conversion is
  propositionally provable in MLTT+funext+UIP: pointwise by J or case,
  then funext. Equality reflection makes it definitional.
- **So MLTT_ε is conservative over ITT+SProp+UIP+funext.** Step 2 is a
  citation plus this observation.

### Why ETT cannot replace MLTT_ε in step 1

In ETT, inconsistent contexts are degenerate: `k : ⊥` proves
`Id(a, b)`, and reflection makes `a ≡ b`.

- **The inconsistency model of ¶_c fails.** ⊥-strengthening is false in
  ETT.
- **So do the layered alternatives.** The meaning–raw link again needs
  encoding at proposition-domain functions.

### Result

SepTT is conservative, for inhabitation of all types, over
ITT+SProp+UIP+funext. It is also full and faithful over MLTT_ε.

## 20. No UIP, and what the base theory actually is

### No ETT

Hofmann-style elimination of reflection needs UIP, so we drop step 2.
Whether the base below is conservative over plain MLTT+SProp+funext,
without UIP, stays open.

### "MLTT_ε" as first described is not a sensible typed theory

"Ignore propositions in annotations" cannot be a rule about *types*:
- **Type conversion can't collapse propositions.** `⊤ ≡ ⊥` as types
  would retype `tt : ⊥`. In SepTT this collapse is only safe under ¶_c.
- **The congruence would be heterogeneous.** For J, `d₁ : B₁[..]` and
  `d₂ : B₂[..]` have different types, so J's congruence rule would have
  to compare terms at different types.

### The definable version: conversion modulo erasure

This is in the style of ICC* (Barras–Bernardo, which defines conversion
on extracted terms) and EPTS (Mishra-Linger–Sheard).

    MLTT_⌊⌋:  Γ ⊢ a : A    Γ ⊢ b : A    ⌊Γ⌋ ⊢ ⌊a⌋ ≡ ⌊b⌋   (raw theory)
              ─────────────────────────────────────────────
                            Γ ⊢ a ≡ b : A

- **⌊−⌋ is the contraction translation.** It erases propositions and
  proofs to unit/tt and sends `absurd` to error points. It is
  type-directed, using SepTT's sort annotations.
- **The raw theory** is the typed contracted target we already have.
- **This is SepTT's Eq-Contracted restricted to MLTT terms**, so the base
  is exactly SepTT's MLTT fragment, and it is consistent by the existing
  model.

### Bonus: both model hypotheses become easy

- **H1 (⊥-strengthening).** In the raw theory, `k : ⊥` becomes
  `k : unit`. By unit-η and substitution of tt for k, which is the
  target's own substitution rule, a k-free conversion holds without k.
  No normalisation is needed.
- **H2 (injectivity of the collapse map).** Equality in MLTT_⌊⌋ *is*
  equality of contractions, so it holds by definition.

### Result

Step 1, F1/F2 over MLTT_⌊⌋, needs no metatheoretic assumptions. The
statement reads: the modal and irrelevance machinery (∀, extension
types, ○, ●, ♭, ♯, ghosts) adds nothing to MLTT types beyond
erasure-based conversion.

### Known facts relating MLTT_⌊⌋ to MLTT+SProp

- They agree on closed terms of first-order data types, by canonicity.
- They differ only by irrelevance of propositions in annotations.
- MLTT_⌊⌋ is consistent with funext and with ¬funext.

## 21. A direct approach to SepTT+funext conservative over MLTT+SProp+funext (no UIP)

Let N = MLTT+SProp+funext. The target is conservativity for
inhabitation, plus faithfulness up to Id: SepTT-equal MLTT terms are
N-propositionally equal.

### Idea

Glue SepTT's own syntax with N's syntax, using SepTT's *propositional*
equality as the link rather than N's judgemental equality.

- **A Kripke logical relation over SepTT+funext terms.** Worlds are N
  contexts. At an MLTT type A, the predicate on an SepTT term t is

      R_A(t) := ∃ N-type A', N-term t'' : A'  with
                SepTT ⊢ A ≡ A'  and  SepTT ⊢ Id(t, t'')  (over A ≡ A')

- **Invariant under SepTT conversion of t and of A**, because it is
  stated via SepTT's own judgements. This absorbs Eq-Contracted,
  annotation collapse and ∀-irrelevance, with no strict model of them
  in N.
- **The phase needs no model.** Predicates in ¶_c-restricted contexts
  are trivial; boundaries and ⋆ are SepTT syntax and need no N
  witnesses. Realignment, ⊥-strengthening and enc-injectivity all
  disappear.
- **SepTT-specific types get Kripke predicates by structure.**
  - ∀: application preserves R.
  - Extension types: `R_A(out e)`.
  - ♭ and ♯: R of the underlying type.
  - ○_c: trivial outside, since it is only eliminated under the phase.
  - Id at a non-MLTT type: R of every MLTT-typed observation `ap o p`.
  - This needs care, but it is standard logical-relation engineering.
- **No coherence is needed.** R is a predicate; we only ever construct
  witnesses, never interpret derivations as functions. This is why UIP
  is not needed, unlike Hofmann's translation.

### The one MLTT-level lemma

> **L1.** If two MLTT types (or terms) are SepTT-equal, they are
> propositionally equal in N.

- **Proof route:**
  1. SepTT-equal implies equal contractions, by soundness of the existing
     model.
  2. Normalise in N: contraction commutes with reduction, provided the
     error points are opaque.
  3. The normal forms then differ only in annotations, proofs and
     `absurd` annotations.
  4. Build `Id` by induction on normal forms: J or case on the stuck
     variable (generalising it), and funext under binders.
- **Assumption:** normalisation of MLTT+SProp with a funext axiom,
  which is known. Funext is taken in equivalence form, derivable from
  naive funext.
- **No UIP:** the paths are built, never compared.

The final step uses L1 at T: a witness of type `T' ≡_SepTT T` is
transported to T in N.

### Corollaries

- SepTT+funext ⊢ t : T (T an MLTT type, MLTT context) gives
  N ⊢ t'' : T.
- SepTT ⊢ a ≡ b for MLTT terms gives N ⊢ Id(a, b), by applying the first
  corollary to `refl`.

### Risks

- The Kripke predicate for Id at SepTT-specific types.
- L1's dependence on normalisation of N, which we would assume rather
  than prove.

### 21a. Correction: L1 must use equivalences, not paths, at types

As stated, L1 is false at the level of types. Take the motives of the
§16 counterexample:

- `Σ(z:Bool).⊤` and `Σ(z:Bool).(⊤∧⊤)` are SepTT-equal MLTT types, via
  Decode-Eq-Erased.
- N proves no `Id_U` between them, since that needs propext or
  univalence.

What N does prove is that they are *equivalent*. Note that funext
*does* repair the term-level counterexample: `f p` and `g p` are each
propositionally `true` by based J (generalising p), so `Id(f,g)` by
funext.

**Corrected L1.** A heterogeneous, parametricity-style translation of
N's normal forms. Two SepTT-equal MLTT types A, A' are sent to an
N-equivalence `e : A ≃ A'` that is identity-like:

- Id at inductive types, built structurally for Π/Σ/Id.
- Uses funext for Π, and the fact that `ap` of an equivalence is an
  equivalence for Id. Neither needs UIP.
- SepTT-equal terms `a : A`, `a' : A'` give `Id_{A'}(e a, a')`.
- The J case is "transport commutes with fibrewise equivalences",
  provable by J.
- Needed side lemma: when A and A' are N-judgementally equal, `e` is
  homotopic to the identity. This gives the faithfulness corollary.

**Remaining question: terms of type U.** We need SepTT ⊢ X ≡ X' : U
(as *codes*, outside the phase) to give `Id_U(X, X')` in N, not just
`X ≃ X'`. Two cases:

- **Fine.** Codes that differ only in term-level annotations (e.g. J
  motives inside a code). Here the inner terms are Id-related and `ap`
  gives `Id_U`.
- **Would break faithfulness at U, not conservativity.** Ghost-Irr on
  prop codes followed by a rule that turns decoded-type equality back
  into *code* equality outside the phase. Then `⊤` and `⊤∧⊤` would be
  equal codes. Check: in the current rules, `tyeq_decode_erased` yields
  only `tyeq`, never `tmeq` at U, so this seems not to arise. It must
  be confirmed for SepTT.

### 21b. Retraction of 21a, and propext

**21a was wrong.** `Σ(z:Bool).⊤` and `Σ(z:Bool).(⊤∧⊤)` are SepTT-equal
only *under ¶_c* (§16 step 2), not outside. Checking the rules in
`Typing.v`:

- Collapse of types modulo propositions happens only through
  `tyeq_decode_erased`, which needs Pc in the context.
- Code-level congruences (`cong_pi`, `cong_sig`, `cong_id`, `cong_sum`)
  take `tmeq` premises, not `tyeq` premises.
- `ghost_irr` needs Pe, and Pe implies Pc but not conversely
  (`hp_erase`).

So prop codes are never identified under Pc alone. As a result,
`eq_contracted` cannot lift a ¶_c type collapse to a code equality
outside the phase.

Outside the phase, two MLTT types are SepTT-equal only through SepTT-equal
*terms* embedded in them, for example annotations of J-terms inside an
`Id` code. So L1 at types follows from L1 at terms by `ap`:

- `Id_U` paths, with no equivalences;
- no propext;
- no worry about faithfulness at U.

**Propext does not remove L1.** L1 at terms has to cover equalities
such as

    J_{λy q. Σ Bool (P y q)}(d, p)  vs  J_{λy q. Σ Bool (Q y q)}(d', p)

(after projection), where P and Q are *arbitrary* proposition families.
They agree at `(a, refl)`, where d and d' inhabit them, but are
unrelated at generic `(y, q)`.

- N proves the projections equal by *uniformity*: generalise p (and
  anything depending on it), then use based J.
- It does not prove them equal because `P = Q`, which is false.
- So what is needed is a parametricity-style metatheorem: N-terms that
  agree modulo propositions in annotation positions are Id-equal.
  Propext does not supply it.

**Why the bridge must be external.** Eq-Contracted imports equations
from ¶_c, which is an inconsistent phase. Any relation that is an
N-*type* becomes trivial under inconsistency, so the bridge has to be a
fact *about* N's syntax.

**Avoiding normalisation instead.** L1 might be proved by a binary,
parametricity-style syntactic translation of N, by induction on
derivations:

- total relation at SProp;
- Id-like relation at inductive types;
- J handled by the usual parametricity of J.

The sticking point is the universe. Relevant codes must be related by
`Id_U` (identity extension), but annotation motives can only be
related by relations, not paths.

### 21c. Gap found while planning the Coq development: universes

§21 defines the relation "by structure" at SepTT-specific types. With
universes and large elimination, a type in an N-context need not have a
canonical head. For example, `case x of {∀(y:G).B ; Bool}` with
`x : Bool` an N-variable is stuck.

**Option 1: define the relation by recursion on type formers.** This
needs canonical forms of SepTT types, i.e. weak-head normalisation of
SepTT, in the reducibility style of Abel–Öhman–Vezzosi.

**Option 2: a glued model.** Semantic codes then carry the chosen
predicate structure for their El. Eq-Contracted at U forces two codes
that are equal only under ¶_c to carry *equal* predicate structures, so
the predicate on `El X` must be determined canonically by X. Candidate
canonical predicates:
- "has an N-preimage up to Id": fails at ∀ over ghost domains, which
  have no N counterpart;
- structural predicates: not canonical across large elimination.

**Option 3: fragment first.** Without universes, outside the phase,
type equality is congruence plus term-level annotation differences
(§21b). So types have canonical formers and the relation is definable
by recursion on raw type syntax.

**Plan.**
1. Do the fragment without universes in Coq first; it exercises
   Eq-Contracted, ∀, extension types, ♭/♯, J and funext.
2. In parallel, settle universes on paper: either option 1, possibly
   simpler for a "normalisation up to the phase" statement, or a
   canonical glued predicate.

## 22. Plan: conservativity from normalisation of SepTT+funext

Supersedes the plan in §21c. No hypotheses and no fragments.

### Why a normalisation-strength theorem cannot be avoided

**F2 (§16) is a fact about N, not about SepTT.** SepTT identifies N-terms
that differ only in propositions in annotation positions. So any proof
of faithfulness must show that N+funext proves such terms Id-equal. This
holds by *uniformity* (generalise, then use based J; funext under
binders) and is a statement about all open N-terms.

**A strict model cannot supply it.**
- A model that interprets MLTT types faithfully up to ≡ cannot validate
  Eq-Contracted.
- Quotienting terms by Id breaks dependent types without UIP.
- A Kripke predicate over syntax needs canonical forms of types (§21c).
- Gluing over the paper's model needs predicates fixed by codes, which
  again needs canonical forms.

So some normalisation-strength theorem is part of any proof. The clean
choice is to prove it once, for SepTT+funext itself. That also settles
the paper's open problem, decidability of conversion.

### Theorem 1 — Normalisation of SepTT+funext

Funext is a neutral constant. The theorem gives:
- weak-head normalisation;
- injectivity of type formers;
- decidability of conversion, by comparing normal forms phase by phase.

**Method.** A Kripke logical relation in the style of Abel–Öhman–Vezzosi,
as mechanised in Coq by Adjedj et al.: reducibility defined by
weak-head reduction, universes by levels.

**Phase design.**
- Reducible *typing* carries the real annotations.
- Reducible *equality* is reducible equality in the contracted phase.
  This is exactly the paper's observation that a ≡ b iff ¶_c ⊢ a ≡ b,
  and it builds Eq-Contracted into the relation.
- Under ¶_c, type comparison goes through codes under ¶_e
  (Decode-Eq-Erased), with ghost/prop/∀-argument irrelevance.

The relation covers ∀, extension types, ○/●, ♭/♯, Id/J and H.

### Theorem 2 — Uniformity in annotations (about N; uses Theorem 1)

Consider N-terms in normal form whose ¶_c-normal forms coincide. They
are related in N+funext:
- heterogeneously at their types, which agree under ¶_c;
- by Id at types that are SepTT-equal outside the phase.

The proof is by induction on normal forms:
- J and case on a neutral: generalise, then based J. The motives are
  related by a *relation*, not a path: total at SProp, Id at inductive
  types.
- Funext under binders.

By §21b, outside the phase types differ only through embedded terms, so
the relation at U is Id. No UIP is used.

### Theorem 3 — Shadows (inhabitation; uses Theorems 1 and 2)

Every SepTT normal form of an MLTT type in an MLTT context maps to an
N-term of that type. The shadow is defined by recursion on normal forms:

- `∀(y:G).B ↦ Π(y:shadow G). shadow B`, using the map from relevant
  to ghost;
- `{A | P ↪ a} ↦ shadow A`;
- `♭A, ♯A ↦ shadow A`;
- `○_P A ↦ (unit-like)`;
- ghost codes go to their relevant counterparts.

Where an inferred type and a checked type agree only under ¶_c,
Theorem 2 supplies the transport.

### Corollary — Conservativity over MLTT+SProp+funext

- **Inhabitation.** Normalise, then apply Theorem 3.
- **Faithfulness.** Suppose SepTT ⊢ a ≡ b for N-terms.
  1. SepTT reduction of N-terms is N reduction, so a and b have N-normal
     forms.
  2. By Theorem 1's completeness these agree under ¶_c.
  3. By Theorem 2, N+funext ⊢ Id(a, b).
- **Consistency** of SepTT+funext follows.

### Order of work

1. A paper design of the phase-aware logical relation: the
   reducibility clauses for each former, and how Eq-Contracted and
   Decode-Eq-Erased enter.
2. Coq:
   - reduction and algorithmic conversion for SepTT;
   - the logical relation and fundamental lemma;
   - normalisation, injectivity and decidability.
3. Coq: Theorems 2 and 3, then the corollary.

### 22a. Funext lives only on the MLTT side

- **SepTT itself needs no funext.** Prove:
  - SepTT ⊢ t : T (T an MLTT type, MLTT context) ⇒ N+funext ⊢ t'' : T;
  - SepTT ⊢ a ≡ b ⇒ N+funext ⊢ Id(a, b).
- **N needs funext.** Theorem 2 uses it under binders. Without it, §17's
  `refl : Id(f, g)` is a counterexample.
- **SepTT+funext is a corollary, not a separate proof.** An axiom with no
  computation rules is a context variable. A derivation in SepTT+funext
  uses finitely many funext instances, one per universe-level pair.
  1. Put a variable `fe_ij : Funext_ij` in the (MLTT) context for each
     instance used.
  2. Apply the theorem.
  3. Substitute N's funext constants for the variables.
- **Consequence for Theorem 1.** Prove normalisation for SepTT in
  arbitrary contexts, without funext; open terms already cover it. In
  Theorems 2 and 3, `fe` applications are just neutrals.

## 23. Gap in §22: shadows cannot be defined by recursion on normal forms

Found while fixing what layers c and 0 must deliver for Theorems 2
and 3, before writing them in Coq. Layer e (Theorem 1 at ¶e) is
unaffected.

### Faithfulness is a corollary of inhabitation

If `SepTT ⊢ a ≡ b : T` with a, b, T in N, then `SepTT ⊢ refl a : Id_T(a, b)`,
and `Id_T(a, b)` is an N-type. So inhabitation alone gives
`N+funext ⊢ Id_T(a, b)`. Only inhabitation needs proving.

### Three terms with no compositional shadow

Each is a closed, phase-0 SepTT term. Each type below is what the §22
shadow map (∀ ↦ Π, `{A | P ↪ b} ↦ A`, `○_P A ↦ unit`, `outS ↦` its
argument) assigns, and each is empty in N.

1. **∀.** `λ (G : 𝔾₀) (g₁ g₂ : G) (f : ∀(y:G). 𝕋₀) (t : f • g₁). t`.
   - It has type `… → f • g₁ → f • g₂`: under ¶c, `f • g₁ ≡ f • g₂` by
     ∀-Irr, then Eq-Contracted.
   - Shadow type: `Π (G : 𝕋₀) (g₁ g₂ : G) (f : G → 𝕋₀). f g₁ → f g₂`.
2. **○_c with an extension type.**
   `λ (z : ○_c 𝕋₀) (x y : {𝕋₀ | c ↪ unbox z}) (t : outS x). t`.
   - It has type `… → outS x → outS y`: under ¶c both `outS`s equal
     `unbox z` (Ext-Irr), then Eq-Contracted.
   - Shadow type: `Π (z : 𝟏) (x y : 𝕋₀). x → y`.
3. **A junk boundary.** Under ¶c, `⋆ : ⊥`, so `j := exfalso_{𝕋₀} ⋆` is a
   ¶c-code.
   `λ (x y : {𝕋₀ | c ↪ j}) (t : outS x). t` has type `… → outS x → outS y`.
   - Shadow type: `Π (x y : 𝕋₀). x → y`.

**They occur inside normal forms of N-types in N-contexts.** Take
`p : Id_𝟏(⋆, ⋆)` and any such term d. Let the motive be
`B := Σ 𝟚 (λ_. type of d)`. Then `fst (J_B((true, d), p)) : 𝟚` is a
normal form. Theorem 3 recurses into the branch, so it must shadow d.

Inhabitation itself is not refuted. In each case the troublesome
binder can only be instantiated at arguments that make the two types
equal at phase 0. But the proof plan is.

### The mistake is translating exotic types at all

§22 mapped ∀ to Π, and ○_P and extension types to MLTT types. That
cannot be right in principle: ∀, ○_c and `{A | c ↪ b}` exist because
MLTT cannot express them. So the three terms above are not a surprise.
They show that the proof must never need an MLTT counterpart of an
exotic type.

Two consequences:
- **Only MLTT-typed parts get N-witnesses.** Exotic types are handled
  on the SepTT side only. Either they never reach a translated position
  (commuting conversions), or a gluing relation's clause at them is a
  predicate on SepTT terms, with N-content only where an MLTT type
  occurs. For example, the ∀ clause quantifies over SepTT ghost
  arguments.
- **Inhabitation needs only *some* N-term**, not one related to the
  SepTT term. That leaves freedom in how witnesses are chosen.

What remains genuinely constrained: SepTT identifies MLTT-typed data
across exotic binders (`f • g₁ ≡ f • g₂`, `outS x ≡ outS y`). The
N-witnesses produced under such a binder must then agree up to Id. For
∀ this is where its ¶c premise is used: one witness serves every ghost
argument.

### What the shadow has to know (if exotic types were translated)

The shadow of a variable must record what SepTT knows about it at ¶c.
- **∀.** `f` must be constant up to Id. For a dependent codomain this
  is a heterogeneous relation between `B(y₁)` and `B(y₂)`, total in
  the ghost variable: the relation of Theorem 2, internalised.
- **○_c and `{A | c ↪ b}`.** x and y must be equal because they agree
  with the same ¶c-value, which has no phase-0 shadow (cases 2–3).
  - A shadow that works for both: `○_c A ↦` subsingleton predicates
    on `A'`, and `{A | c ↪ b} ↦ Σ (a : A'). b'(a)`.
  - Junk (`exfalso ⋆`) is then the empty predicate.
  - This needs an N-interpretation of ¶c-terms *as predicates*,
    invariant under ¶c-equality, where types are compared at ¶e. That
    is a second translation, defined on ¶c-normal forms.
- **Alternative: choose motives lazily.** A spine `E[J_B(d, p)]` that
  ends at a phase-0 type is shadowed as a J whose motive is what E
  needs (a commuting conversion), so exotic motives are never shadowed.
  - For a spine whose arguments' types depend on p, the arguments must
    be transported or generalised as well.
  - Exotic binders can still occur outside motives (Π domains of
    J-branches), so this alone may not suffice.

### Status

- Theorem 1 at ¶e is proved (`NFundMain.v`).
- Layers c and 0 (normalisation and decidability of conversion at
  every phase) are independent of the gap. They are still needed by
  any route, and settle the paper's open problem on their own.
- Theorems 2 and 3 need a new formulation first. Both candidate fixes
  above are research. Each also needs N-derivations of transport and
  funext lemmas, built in the deep embedding.

## 24. SepTT proves UIP for Prop, so the base theory needs it (8 Dec 2026)

Found while restarting the conservativity proof. Let N = MLTT + SProp +
funext (the paper's base: cumulative universes `U_i : U_{i+1}`, Π, Id
with J, `⊤`, `⊥`, `‖A‖` into SProp; no code for SProp in any `U_i`).

### The statement

Let `K : U₀ → U₁`, `K Y := (‖Y‖ → U₀)` (any relevant code with a
proposition depending on Y will do; the Coq file uses `‖Y‖ → 𝟏`), and
`ap_K p := J_{x y q. Id(K x, K y)}(z. refl, X, X, p)`. Then

    S := Π(X : U₀)(p : Id_{U₀}(X, X)). Id_{Id_{U₁}(K X, K X)}(ap_K p, refl)

says that K sends every loop to `refl`. It is an N-type.

### SepTT proves S (mechanised: `GhostLoops.v`, `apK_eq_cK`)

Let `c_K p := J_{x y q. Id(K x, K x)}(z. refl, X, X, p)`, with a motive
that ignores y.
1. Under `¶`, the motives `Id(K x, K y)` and `Id(K x, K x)` are equal
   types: types under `¶` are compared as codes under `¶ₑ`
   (Decode-Eq-Erased), and there `‖x‖ ≡ ‖y‖ : ℙ` by Ghost-Irr (ℙ is a
   ghost universe), so `K x ≡ K y` by congruence.
2. `cong_J` takes the motive up to type equality, so
   `¶ ⊢ ap_K p ≡ c_K p`. Both have type `Id(K X, K X)` outside the
   phase, so Eq-Contracted gives `ap_K p ≡ c_K p`.
3. `c_K p = refl` by J (generalise the endpoints). Hence S.

The same argument with the motives `Id(ℙ, x, y)` and `Id(ℙ, x, x)`
(`jP_eq_cP`) shows that SepTT proves K for ℙ (every loop in ℙ is refl),
and in general K for every ghost type. Equivalently, coe along a loop
is judgementally the identity (Coe-Irr), and coe agrees with transport
by J, so transport along a loop in a family whose shape is constant is
the identity. The families `Y ↦ El(G(K Y))`, for an opaque
`G : U₁ → U₁`, are shape-constant because the shape of `K Y` ignores
the proposition.

### N does not prove S (model sketch)

A model of N with *labelled types*. Start from a univalent model of
MLTT + SProp + funext with cumulative universes (simplicial or cubical
sets; strict propositions as monic fibrations) and a type L in `U₀`
with a non-trivial loop (e.g. `L := U₀`, or the circle).
- A type over Γ is a base type A over Γ together with a label
  `λ : Γ → L`; terms ignore labels.
- Labels of formers: `λ(Π(A,B)) := λ(A)`, `λ(Σ(A,B)) := λ(A)`,
  `λ(Id_A(a,b)) := λ(A)`, `λ(‖A‖) := λ(A)`, constant `base` for
  `⊤`, `⊥` and universes. Each is stable under substitution.
- `U'_i := U_i × L`, `El(A, l) := (A, l)`; code formers compute labels
  as the type formers do, so Russell-style codes and types agree.
  `U'_i : U'_{i+1}` since `U_i × L` is small for `U_{i+1}`.
- Every rule of N holds: rules about terms are those of the base model,
  judgemental equality of types follows from that of their codes (labels
  are part of the semantic code), funext and SProp's definitional
  irrelevance are inherited.

Here `Id_{U'₀}((A, l), (A, l)) ≃ Aut(A) × Ω(L, l)`. For a loop
`p = (id, ω)` with `ω ≠ refl`, `K` acts on labels as the identity
(`λ(‖Y‖ → U₀) = λ(‖Y‖) = λ(Y)`), so `ap_K p = (id, ω) ≠ refl`, and S
fails. The model is a sketch; the points to check in a full proof are
SProp in the base model and the universe hierarchy with labels.

### What this means (revised after discussion, 8 Dec 2026)

- **The rules are right.** The behaviour is the design of coe: a family
  whose instances differ only in propositions is shape-constant, coe is
  the identity on structure along any path in it, so along a loop it is
  judgementally the identity (the coe-β derivation only needs both sides
  to have the same type), and by J it agrees with transport. A loop that
  is used only through a proposition cannot be detected. The J version
  (`apK_eq_cK`) is the same fact; `coeK_eq_refl` is the direct one.
- **What SepTT adds is UIP for Prop** (Prop is a set): `jP_eq_cP` plus
  the usual `p · q⁻¹` argument. Plain MLTT + SProp + funext has SProp as a
  type but does not prove it (labelled model above, which refutes both
  UIP for SProp and S).
- **UIP for Prop follows from propext** (Hedberg: for `p : Id(SProp,P,Q)`,
  `propext(transport_p, transport_{p⁻¹})` is a function of an element of
  a strict proposition, hence constant in p, and path-collapsible types
  are sets). It is strictly weaker: a set model with inert tags on
  propositions validates it but not propext. It holds in set models and
  in univalent models, so it does not conflict with higher dimensions.
- **Definitional UIP for ℙ is not derivable.** The trick equates two
  eliminator terms that both mention the loop; it never equates two
  variables `p, q : Id(ℙ, P, Q)` (a relevant type, so neither Prop-Irr
  nor Ghost-Irr applies). A rule putting `Id(ℙ, P, Q)` in ℙ would give
  it, but J out of it into relevant motives would then have to compute on
  irrelevant proofs, which is the Abel–Coquand non-normalisation setting
  (ℙ is impredicative); J only into propositions would be safe but less
  useful.
- **Revised conjecture** (paper): SepTT + funext is conservative over
  MLTT + SProp + funext + UIP for SProp. The gap of §23 is unaffected.

## 25. Conservativity, attempt 3: what the proof has to do (8 Dec 2026)

Target (paper, revised): SepTT + funext is conservative over
N := MLTT + SProp (also as a type) + funext + UIP for SProp.

### 25.1 Reductions that are safe

- **Funext as a variable (§22a).** A SepTT + funext derivation uses
  finitely many funext constants; put variables `fe : Funext_ij` (N-types)
  in the context. So it suffices to prove: SepTT ⊢ u : T with Γ, T in N
  ⇒ N ⊢ t : T. This only works for a *syntactic* argument (a relation
  over SepTT syntax with N-variables realising themselves); a model would
  have to interpret `fe`, and the structural model refutes funext.
- **Inhabitation suffices (§23).** Faithfulness (SepTT ⊢ a ≡ b ⇒
  N ⊢ Id(a, b)) is inhabitation at `Id(a, b)`.

### 25.2 Why the semantic routes are closed

- **Split interpretations cannot be faithful on 𝒰.** Every model of
  SepTT we have splits types into shape and validity (structural model:
  erased/contracted/validity; M_set: raw carrier + PER). An N-code X would
  be sent to (⌊X⌋, X_v), and `X ↦ Σ(x:⌊X⌋). X_v x` is an equivalence, not
  an identity, so Id_𝒰 is not preserved without univalence. Back-translation
  fails at Id_𝒰.
- **Raw round trips fail.** In the structural model, model elements related
  to the same N-element can differ at invalid inputs (functions on error
  points), and types depend on the erased layer, so fwd ∘ back is not the
  identity even up to Id (§11–14 again).
- **Yoneda over N-syntax is blocked by the phase.** Under ¶ N-types must be
  shapes (Prop-Collapse is a type equation), so ¶ cannot be a subterminal
  of Psh(Ctx_N) with N-types representable: ¶ = ∅ makes Eq-Contracted
  identify everything. A base category containing ¶-contexts is SepTT's
  own syntax restricted to N-types, which brings back the syntactic route.

So the proof is syntactic: normalisation-based or a Kripke relation over
SepTT syntax, as in §22.

### 25.3 Stage II: uniformity (SepTT-equal N-terms are N-equal)

**Claim.** For N-terms `a, b : T` in an N-context, SepTT ⊢ a ≡ b ⇒
N ⊢ Id_T(a, b).

**CONV (to prove from the decision procedure).** On N-terms, SepTT
conversion is N-conversion followed by erasure `|−|_c`: proofs are erased
everywhere, and every type annotation (λ domains, J/case motives,
exfalso types, and the type arguments of formers inside them) is erased
by `|−|_e`, which also erases every SProp-type subterm, including those
in term positions *inside* the annotation (Ghost-Irr under ¶ₑ reaches
through opaque functions: `El(F ⊤)` and `El(F ⊥)` are equal annotations).
SProp-type subterms in term positions outside annotations are kept
(prop codes are not identified under ¶ alone, §21b).

**Proof idea.** Heterogeneous binary parametricity on the common erased
skeleton of `nf(a)`, `nf(b)`, in a doubled context, with identity
extension at the end. Relations:
- at a proposition: total;
- at Π, Σ: the usual logical relations;
- at Id: the J-compatible relation (transport the endpoint relations);
- at 𝒰 *as a term*: Id_𝒰;
- at a type that is a code `n₁`, `n₂` in an annotation position, equal
  only under ¶ₑ: a *conditional* relation, `a₁ ~ a₂` iff transport along
  every admissible identification of `n₁` with `n₂` relates them.

Identity extension needs the admissible identifications of `n` with
itself to be contractible. If they are generated by paths between the
SProp subterms where `n₁` and `n₂` differ, UIP for SProp gives exactly
that. This is where UIP for SProp enters, and §24's example
(`J_{Id(Kx,Ky)}` vs `J_{Id(Kx,Kx)}`) is the basic case.

**Open point (refined).** Two ways to build the admissible
identifications, and what goes wrong with each:
- *Abstract the SProp leaves.* Write `n = N[P⃗, π⃗]`, abstracting the
  SProp leaves and every proof (proofs are needed as arguments, since
  their types mention the leaves; definitional irrelevance makes the
  proof component of the path trivial). Then `ŵ := ap_N`. The obstacle
  is ordinary generalisation: two occurrences of the same leaf may be
  required equal by the typing derivation (`λ(z : P). f z` with
  `f : P → B`), so occurrences cannot be abstracted independently, and
  abstracting by syntactic identity is not stable under substitution.
- *Define them by recursion on the common ¶ₑ-skeleton*, with Id_SProp at
  SProp leaves. At a relevant subterm of a non-set type inside a neutral
  code (a path `m : Id_𝒰(…)` under an opaque `G`), the recursion produces
  a heterogeneous Id, which is not contractible on the diagonal, so
  identity extension fails at that point. The example
  `El(G(ap_K p))` vs `El(G(c_K p))` shows such positions occur, although
  there the two paths are themselves related by Stage II (recursively),
  which suggests proving Stage II by induction on the nesting depth of
  annotations, using the term-level result for inner subterms.
This is the novel part of the MLTT metatheory: conservativity of
"propositions in annotations are irrelevant to conversion" over MLTT +
SProp + funext + UIP for SProp. Existing results on domain-free or
untyped conversion do not cover it (they still compare motives).

**Earlier draft of this point.** "Generated by SProp paths" needs the SProp positions of
`n` to be abstractable (`n = N[P⃗]` with `N[x⃗]` well typed for
`x⃗ : SProp`). That fails when `n` also contains proofs whose types are
built from the `Pⱼ` (abstracting `Pⱼ` loses them). Candidate fixes:
abstract over `(x : SProp, π : x)` pairs and use definitional proof
irrelevance to re-supply proofs; or define the admissible identifications
by induction on the skeleton (componentwise at canonical codes, Id_SProp
at SProp leaves, Id_𝒰 only at ¶_c-equal neutral leaves). The second looks
right and avoids abstraction: at an ¶ₑ-only-equal neutral pair the
relation is the product of the leaf conditions.

### 25.4 Stage I: exotic intermediates

What a SepTT term of an N-type in an N-context can contain, after
normalising: J/case/exfalso with exotic motives, λ-bound exotic
variables (∀, ∃, ♭, ♯, ○, ●, ghost universes), boxes of ¶-terms, H.

- **§23's examples are resolved by shape transparency.** Its first
  example (`λ f t. t : … → f•g₁ → f•g₂` with `f : ∀(y:G).𝕋₀`) has, under
  ¶ₑ, type `Π(G:𝔾₀)(g₁ g₂ : G)(f : 𝕋₀). El f → El f` (ST erases ∀ and
  instantiation), which is shadowed by an N-term. The other two used
  extension types, which are gone.
- **Types must be shadowed from their ¶ₑ normal forms** (shape), so that
  SepTT-equal annotations get equal shadows; but N-types are not shapes
  (§24: `Id(𝒰, K x, K y)` vs `Id(𝒰, K x, K x)`). So shadows of types
  cannot simply be ¶ₑ erasures; they must keep SProp data, and conversion
  points where SepTT used ¶ₑ-equality need the Stage II transports. This
  couples the two stages: the shadow of a term is defined together with
  transports between shadows of ¶ₑ-equal types.
- **Proof terms.** Phase-c normal forms erase proofs (Prop-Irr), and
  shadows need N-proofs. So normal forms must be taken at phase 0, where
  proofs are kept. **Phase-0 normalisation is not proved** (only phases c
  and e are, `CFund*`, `MFund*`; layer 0 of the earlier IGTT proof predates
  ∀/∃/coe/ST).
- **Boxes of ¶-terms.** `box_¶ a : ○A` at phase 0 has a ¶-term `a`
  (possibly `exfalso ⋆`); a shadow `⟨○A⟩ := ⟨A⟩` cannot shadow `a`, and
  `⟨○A⟩ := 𝟏` cannot shadow `H`, which turns `Id(♭○A, (box a)♭, (box b)♭)`
  into `Id(♭A, a♭, b♭)` for crisp phase-0 `a, b`. A shadow of `○A`
  remembering only the boxes of phase-0 terms, with `H` shadowed through
  them, is the candidate; this needs a lemma that `H`'s argument paths are
  always built from such boxes in normal form.

### 25.5 Status and next steps

No step above needs a change to SepTT or to the conjecture. The proof
needs, in order:
1. CONV (from the decision procedure and N-normalisation);
2. Stage II with skeleton-defined admissible identifications (paper);
3. phase-0 normalisation for the current SepTT (Coq, reusing the phase-c
   relation);
4. shadows on phase-0 normal forms, defined together with Stage II
   transports, with the ○/H treatment of §25.4.
Items 1–2 are MLTT metatheory and can be done first.

## 26. Proposition-indexed paths are constant, so the base theory needs more than UIP for Prop (8 Dec 2026)

Found while writing Stage II (`uniformity.md`): its third example is a
counterexample to Theorem U, and to the conjecture of §24/§25.

**The derivation** (mechanised: `trP_eq_trQ` in `coq/theories/GhostSeparation.v`).
Context `X : 𝕋₀, P Q : ℙ, p : Id(ℙ → 𝕋₀, λz. X, λz. X)`. Let

    tr_P := J_{x y q. El(x P) → El(y P)}(z. λ(w : El(z P)). w, λz.X, λz.X, p)
    tr_Q := J_{x y q. El(x Q) → El(y Q)}(z. λ(w : El(z Q)). w, λz.X, λz.X, p)

Both have type `El X → El X` (by β). Under `¶` the motives are equal
types: their codes agree under `¶ₑ`, where `P ≡ Q` by Ghost-Irr. The
branch domains `El(z P)`, `El(z Q)` are equal in the same way.
Congruence for J and λ takes these annotations up to type equality, so
`tr_P ≡ tr_Q` under `¶`, and Eq-Contracted removes the `¶`. Unlike §24,
the proposition enters as an argument of a relevant function
(`x : ℙ → 𝕋₀`), not through a code formed from the loop's endpoint.

**What SepTT + funext proves.** In MLTT, `tr_P` is transport along
`happly p P`. With funext every `h : ℙ → Id(𝕋₀, X, X)` is `happly p` for
some `p`. So SepTT + funext proves that `tr_{h P} = tr_{h Q}` for all
propositions `P`, `Q`. The same derivation with the motive
`Id(A, x P, x P) → Id(A, x P, y P)` (branch `λw. w`, applied to `refl`)
gives, for every type `A` and `a, b : A`:

    (SProp-separation)   Π(h : Ω → Id_A(a, b)) (P Q : Ω). Id(h P, h Q).

Every family of paths indexed by a proposition is constant. This is
what "ghosts are shape-irrelevant" means for relevant types: a path in
𝕋₀ is shape data, so it cannot depend on a ghost.

**MLTT + SProp + funext + UIP for SProp does not prove it.** Take the
groupoid model with a classical SProp: `Ω` is the discrete groupoid
`{⊤, ⊥}`, a proposition is a family of subsingleton sets, and `𝕋₀` is the
univalent universe of sets. It validates funext and UIP for `Ω` (`Ω` is
discrete). The section `h z := if z then refl else swap` at `X := Bool`
gives `p := funext h` with `tr_⊤ = id` and `tr_⊥ = not`. So
`Id(tr_P, tr_Q)` fails at `P := ⊤, Q := ⊥`.

**Consequences.**
- The conjecture of §24 (paper §"Conservativity") is false as stated.
- Theorem U of `uniformity.md` is false. In its translation, the
  relation of `El(x P)` against `El(x Q)` is conditional on
  `Id_Ω(P, Q)`, which is uninhabited, so the two J terms are unrelated.
  This is not a defect of the translation: the countermodel shows that
  no translation can relate them.
- SProp-separation is independent of UIP for SProp (the groupoid model
  has the latter, not the former). UIP for SProp does not appear to
  follow from separation: it concerns paths in `Ω`, not maps out of it.
  §24 and §26 are two faces of one fact: ghost data is invisible to
  shape, both in its own path spaces (§24) and as an index of relevant
  paths (§26).
- In a model with classical `Ω`, separation forces UIP for every type
  (choose `h ⊤ := u, h ⊥ := v`). In presheaf models over connected
  categories (e.g. cubical sets), maps from `Ω` (sieves) into discrete
  data are constant, so separation may hold there together with
  univalence. Not checked.

**Candidate base theories.**
1. MLTT + SProp + funext + UIP (for all types). This contains both
   principles, and the uniformity theorem becomes much simpler: relations
   at identity types are propositions, so the presentation and
   coherence issues of `uniformity.md` §3.5–3.6 disappear. It is a
   standard base (set-level type theory with strict propositions).
2. MLTT + SProp + funext + UIP for SProp + SProp-separation. This is
   closer to what SepTT proves, and possibly compatible with univalent
   models. But it is not clear that these two principles cover all
   leaf dependence. Leaves that mention the motive's variables (as in
   §24, `‖y‖` against `‖x‖`) combine both effects, and the general
   principle may be a form of separation for `X → Ω`-indexed families.
   Finding the exact base is a research question.

Option 1 is the one we can expect to prove. Option 2 is the sharper
statement.

## 27. Decision: drop the ghost extension, keep the base theory without UIP (8 Dec 2026)

Neither candidate base of §26 is adopted. §24 and §26 both come from the
ghost extension, which lets relevant codes depend on ghost data and
then compares types under `¶` through codes under `¶ₑ`. With `ℙ` made
relevant the leak survives, through relevant codes that mention ghost
data (`param-types.md` §1, the `W(z)` example). So the ghost extension
is removed from SepTT and replaced by parameterised types `Param(I)`
(`param-types.md`), which give shape-irrelevance for families of types
without identifying codes.

- **Conjecture.** SepTT + funext (core + `Param`) is conservative over
  MLTT + SProp + funext, with no UIP. The paper's conjecture is
  restated this way (paper §"Conservativity").
- **What carries over.** The larger system `SepTT_𝔾`, with ghosts, is
  kept as a technical device: SepTT embeds in it (`ParamTypes.v`), so
  its mechanised model, soundness and consistency cover SepTT. It is
  not conservative over the base: it proves §24 and §26.
- **To check.**
  - The core does not prove UIP for `ℙ`. The groupoid model
    (`groupoid-model.md`) cannot show this, since its `ℙ` is discrete;
    a labelled-style model of the core is needed.
  - `Param` adds nothing observable for MLTT terms. In the groupoid
    model its paths are uniform, and the forgetful map
    `Param(I) → (I → 𝕋)` has no inverse.
  - Stage II (`uniformity.md`) has to be redone for SepTT's conversion,
    which no longer goes through `¶ₑ`.

## 28. Attempt 4: structure, observation, and the universe condition (9 Dec 2026)

The proof is organised in three steps.

1. **Generic construction.** From a structure category S and an
   observational model T that is S "quotiented", build a model of SepTT.
2. **A syntactic S for any T.** Build S from syntax.
3. **T := MLTT⁺.** Read conservativity over MLTT⁺ off the T side of the
   model. MLTT⁺ → MLTT is then a separate, purely syntactic step.

T is a **model of MLTT + SProp + funext**, not necessarily a topos.
- An ordinary topos is the instance where UIP holds.
- An ∞-topos (or a type-theoretic model topos presenting one) is the
  instance where univalence holds.

The paper should mention both as examples. The proof uses neither: in
step 3, T is MLTT⁺ itself.

### 28.1 Step 1: the data

- **S**, a category with the type structure used below. Its morphisms
  are *structural* maps, and equality in S is structural equality.
- **U ↪ 1, the phase.** It satisfies:
  - **(P1)** U is a subterminal of S;
  - **(P2)** separation: for every Γ, the projection Γ × U → Γ is epi.
    This is Eq-Contracted;
  - **(P3)** q(U) ≅ 0 in T (so U is not 1 in S unless T is trivial).
  
  So U → 1 is mono and epi but not iso: S is not balanced. In the paper,
  U = (1, 0) in S = Sep(T^→).
- **q : S → T**, lex and preserving Π, Σ and the SProp structure.
- **Relations.** For each S-type A over Γ, a T-type family R_A over pairs
  of valid elements, with a reflexivity section r_A. R_A is
  proof-relevant: it is a T-type, not a subobject, so UIP is not forced.
  - "T is S quotiented" means that q(A) is the quotient of the valid part
    of A by R_A. In T's own terms, Id_{q A}(q a, q b) ≃ R_A(a, b).
- **Shapes with regular casts.** S has a universe of shapes 𝔖, and for
  σ, σ' : 𝔖 a structural map cast_{σ,σ'} with cast_{σ,σ} = id strictly
  (strict regularity, Lemma `strict-regularity` of the paper).

A type of the model is an S-object X (its raw carrier, of some shape)
together with:
- a validity subobject V ↪ X — this is a *proposition*, so that valid
  elements are determined by their structure;
- the relation R on V × V, with reflexivity;
- transport along R, given by cast on the raw part and by T's J on the
  relation part.

The interpretation of the formers:
- **Id_A(a, b) := R_A(a, b).** J's raw component is the cast, which is the
  identity when the shapes agree. Its relation component is T's J. J on
  refl computes because the cast is strictly regular and T's J has β.
- **♭A:** R := structural equality, i.e. q applied to the equaliser in S.
  This needs T to have a type for each S-equality of raw elements; see
  §28.4.
- **♯A:** R := total.
- **○A := A^U.** Its relation is total, by (P3).
- **●A:** a truncation, sort P.
- **∀ and ∃:** validity is the intersection or union of the validities of
  T(i) on the common shape. Relations are the intersection, or the
  equivalence closure of the union, as in M_set's table. Elements are
  shared, because the cast between equal shapes is the identity.
- **Param(I):** a shape code plus a family of validity structures. Its
  relation is uniform (paper, §Param "Semantics").

This is M_set with the set of relations replaced by T-types.

**Obligations of step 1.** The fundamental lemma of M_set, (L1)–(L4),
redone with proof-relevant relations: symmetry, transitivity, and
relatedness of casts become T-terms. Coherence between them is needed
only up to what J and coe use. Note that UIP-free versions of (L3) need
the composite of relations to be associative only up to R, not strictly.

### 28.2 Step 2: syntactic S for a model T

- **The syntax.** MLTT⁺_T is MLTT⁺ extended by T's internal language:
  constants for T's objects and maps, and identity-type axioms for T's
  equations. For a T built from syntax (step 3) there is nothing to add.
- **S_T** is the U-separated presheaves on the syntactic category of
  MLTT⁺_T, where U is the presheaf inhabited exactly at inconsistent
  contexts (`Γ ⊢ k : ⊥`).
- **(P1)** holds trivially. **(P2) is ⊥-strengthening** modulo erasure.
  **(P3) is automatic**: the interpretation of an inconsistent context is
  the initial object of T.
- **q** is interpretation into T, extended from representables.
- **R_A := Id_A** of MLTT⁺_T, which is proof-relevant. Completeness of
  the equation axioms makes q's kernel R_A.
- **Raw carriers** are terms in Γ, k:⊥ modulo erasure, which is
  realigned so that Prop-Collapse and shape transparency hold strictly
  at U-stages. **Shapes** are erased types at U-stages, and casts between
  equal shapes are the identity.

### 28.3 Step 3: T := MLTT⁺ and the universe condition

A SepTT term t of an MLTT⁺ type A gives q⟦t⟧ : q⟦A⟧. If q⟦A⟧ is A's own
term model, this is an MLTT⁺ term, up to Id.

For this to hold at every rank, q must send SepTT's universe to U⁺,
compatibly with El. Otherwise `Π(X:𝒯). B` means more than
`Π(X:U⁺). B`, and a hypothesis g : Π(X:U⁺).B cannot be interpreted. In
S-side terms: an MLTT⁺ variable g, instantiated at a SepTT code c,
produces MLTT⁺ terms of El(c), and these must all be valid elements of
the model's El⟦c⟧, with MLTT⁺'s Id on them being the model's relation.

> **Universe condition.** For every SepTT code former, there is an
> MLTT⁺ type former (the "copy") whose terms are exactly the valid
> elements of the SepTT type, and whose identity type is the SepTT
> type's relation. Under the phase, its raw carrier is realigned to the
> SepTT type's raw carrier.

MLTT⁺ → MLTT (collapse) then needs each copy to be *definable* in MLTT,
or at least conservative over it.

### 28.4 The universe condition, former by former

- **Π, Σ, Id, sums, ⊤, ⊥, the universe, SProp:** these are MLTT's own.
- **○A ↦ ⊥ → A.**
  - Terms of ⊥ → A in Γ are the terms of A in Γ, k:⊥, which are the
    raw elements of A. They are all valid in ○A.
  - With funext, Id on ⊥ → A is total, matching ○'s total relation.
  - Shape transparency at U-stages (○A ≅ A) is a realignment along the
    canonical iso (⊥ → A) ≅ A in a context containing k : ⊥.
- **●A ↦ ‖A‖ in SProp.**
- **∀ over a family T that is a concrete MLTT⁺ type expression,
  shape-constant in i:** push the index into the propositions, giving
  types that are definable in MLTT.
  - ∀(i:I). A, for A not depending on i ↦ ‖I‖ → A.
    - The intersection of a constant family is A if I is inhabited and
      1 if not, which is ‖I‖ → A with funext.
    - g•a := g |a|, so g•a ≡ g•b *judgementally*, by SProp irrelevance.
      That is ∀-Irr outright.
  - ∀(i:I). Σ(x:A). P(i,x) ↦ ‖I‖ → Σ(x:A). Π(i:I). P(i,x).
  - ∀(i:I). (P(i) → B) ↦ ‖Σ(i:I). P(i)‖ → B, with g•a := λp. g |a,p|.
  
  These are recursion on the (shape-normal) structure of T, with Π_i at
  positive proposition positions and ∃_i at negative ones, as in the
  hyperdoctrine. **To do:** verify that this is a strict iso of
  setoids in general (dead branches with error points are the doubtful
  case), and that it commutes with substitution.
- **∃:** dual, Σ_i at positive positions and Π_i at negative ones. Same
  to-do.
- **coe:** in a concrete family it is the identity on the pushed type,
  so nothing is needed.
- **♯A:** the copy needs terms = the terms of A and a total Id. An SProp
  truncation has only one term, so it is wrong: ♯A has as many valid
  elements as A, with distinct structures. The copy is the propositional
  truncation as a *relevant* type (a HIT). So MLTT⁺ needs propositional
  truncation, and collapse needs truncation to be conservative over
  MLTT + funext for truncation-free statements. Plausible, unchecked.
- **♭A: fails.** H forces the relation on ♭○A to be structural.
  - With an observational relation on ♭○A = Id on ○A (total), H would
    give Id(♭A, a♭, b♭), hence Id(A, a, b), for every crisp a and b, so
    true = false.
  - So the copy of ♭○Bool would need terms = the terms of Bool in
    Γ, k:⊥, with Id reflecting judgemental equality.
  - Every MLTT type family respects Id, and with funext Id on such terms
    (⊥ → Bool) is total. So no MLTT-definable type family can be
    inhabited at (box true, box true) and empty at (box true, box false).
  - The universe condition cannot hold for ♭ codes. MLTT⁺ would need a
    strict-equality type former (2LTT's outer equality), and collapse
    would then fail.
- **Param(I): fails as stated.**
  - Its copy needs terms = the shape-constant families, with uniform
    Id. Two candidate copies:
    - *I → U⁺:* has non-shape-constant terms. An MLTT⁺ hypothesis
      g : Π(X:U⁺). El X at X := Param(I) yields an arbitrary family,
      which is not a valid element.
    - *A shape code with validity predicates, Σ(S:U⁺). (I → El S → Prop):*
      breaks Param-β, (plam i.T)·a ≡ T[a]. The decoded type
      Σ(s : shape T). V(a,s) is not T[a]. It is not even isomorphic
      when T[a] is a function type with a proposition domain, since
      that needs a PER, not a subset.
  - Realignment would fix the iso, but T = MLTT⁺ is syntax and cannot be
    realigned.

### 28.5 Consequences

This route proves full-rank conservativity only for SepTT with *no codes*
for ♭ and Param(I) in its universes, and with ♯ codes only if
propositional truncation is added to the base. ♭A and Param(I) would
remain types, but not elements of 𝒯. This is two-level type theory's
answer: outer types are not in the inner universe.

The failures are specific:
- for ♭, it is **H** (structural identity must be visible in the
  universe);
- for Param, it is **Param-β with uniform paths** (a shape-constant
  family is not an MLTT family plus a property).

Both point to these formers being *structural* rather than
*observational*. That would also explain why their identity types are
not the ones MLTT can have.

Open questions:
1. Is full-rank conservativity false with ♭ codes? Look for an MLTT type
   with U in negative position, refutable in SepTT through
   ♭○Bool and H, and consistent in MLTT.
2. Does SepTT need ♭ and Param codes in universes? Check the paper's
   examples (vectors, cons/transport, Param-generic code) and the Coq
   rules (`tflat`, `tsharp`, `tparam` as codes).
3. The step-1 fundamental lemma with proof-relevant relations.
4. ∀/∃ pushing as a strict iso of setoids.

## 29. Correction to §28.3–§28.5: the universe condition is an artefact (9 Dec 2026)

§28 read conservativity off a model in which every SepTT value has an
MLTT⁺ meaning, compositionally. That is what forced every code to have a
faithful MLTT⁺ copy. The §28.4 failures are failures of that strategy,
not of SepTT or of conservativity.

**Why no compositional strategy can work.** A compositional translation
into MLTT-like syntax must translate H. H's premise is a path in
♭○A between `(box a)♭` and `(box b)♭`, and its conclusion a path in
♭A. If ○A is translated with its observational meaning (⊥ → A,
contractible under funext), there is nothing to translate H to. If it is
translated structurally, as `⊥ → A` with intensional paths, no MLTT type
has those paths. So the proof must be non-compositional.

**Conservativity only needs stand-ins where they are used.** A SepTT
term of an MLTT type in an MLTT context contains exotic material only
*inside* it. After normalisation, exotic codes and elements occur in
three places:
- as arguments to MLTT variables (the rank ≥ 2 case);
- as motives and intermediate types of eliminations;
- under the phase.

Each needs *some* well-typed MLTT stand-in, chosen on the normal form.
None needs to be faithful.

### 29.1 Strategy: normalisation, then readback by choice

1. **Normalise** at phase 0, i.e. outside ¶, keeping proofs, so that
   normal forms of MLTT types contain MLTT proof terms. This extends
   the existing layer-S/C relations to worlds that do not prove ¶.
2. **Read normal forms back into MLTT + SProp + funext** (written MLTT
   below) directly, by recursion on the normal form, with these choices
   for exotic material. Every stand-in is built from formers MLTT already
   has (Π, +, 1, ⊥, U, SProp squash), so the extended theory MLTT⁺ of
   §28 is not needed: it existed only to hold faithful copies.
   - **∀, ∃ over a family where i occurs only in propositions:** the
     pushed MLTT type (§28.4). Instantiation is then judgementally
     irrelevant by SProp proof irrelevance, so ∀-Irr needs no work.
   - **○A ↦ ⊥ → ⟨A⟩**, box a ↦ λk. ⟨a⟩.
   - **♭X ↦ the *raw* structure of X, with an error point.** For
     example ♭○A ↦ ⟨A⟩ + 1, with `(box a)♭` ↦ inl ⟨a⟩ when a is a valid
     (phase-0) term, and inr ★ otherwise. On normal forms it is
     decidable whether a ¶-term is a weakening of a valid one.
     - **H then becomes injectivity of inl**, which MLTT proves.
     - Inhabited-but-empty cases such as ♭○⊥ are covered by the error
       point.
   - **♯A ↦ ⟨A⟩**, a♯ ↦ ⟨a⟩, as in the structural model. §28 needed a
     relevant truncation (a HIT) here only to make the copy faithful.
   - **Param(I) ↦ I → U**, F·a ↦ F a. Param-β is Π's β. Param-Irr is
     only needed under ¶.
   - **Under ¶** readback happens in a context with k : ⊥. Any missing
     type equality (Prop-Collapse, Param-Irr, shape transparency) is
     bridged by an exfalso cast. Structure under ¶ does not matter for
     inhabitation.
   - **MLTT variables stay neutral.** g applied to an exotic code c reads
     back as g ⟨c⟩. Nothing has to be extended to the larger universe,
     so rank does not matter.
3. **Transport.** The readback of the normal form of an MLTT type A is
   an MLTT type A' that may differ from A, because SepTT's conversion on
   MLTT terms is coarser than MLTT's (Eq-Contracted). Uniformity gives
   Id(U, A, A') in MLTT + funext, so the readback of a term transports
   to an inhabitant of A. No collapse step remains.

### 29.2 Obligations, in order of risk

1. **Readback typing.** The readback of a normal form is well typed at
   the readback of its type. The danger is substitution: the choice for
   `(box M)♭` depends on whether M is a weakening of a valid term, which
   is not stable under substitution of variables in M (e.g.
   `M := f (exfalso k)` with `f := λ_. true`).
   - So readback must commute with the substitutions that occur in the
     types of normal forms, up to MLTT conversion.
   - In crisp positions only crisp variables occur, and in an MLTT
     context the crisp variables are bound by ♭-let on neutrals. Check
     that this is enough.
2. **Normalisation at phase 0 with proofs.** This is engineering on the
   existing Coq relations (task #48).
3. **Uniformity.** It is still needed, for MLTT terms that SepTT
   identifies through Eq-Contracted (the paper's f/g example).

### 29.3 What remains of §28

Steps 1–2 of §28 (S, T, q) give **models of SepTT over any model T of
MLTT + SProp + funext**, and so consistency of SepTT with T's internal
logic. That is a separate theorem, as intended, and it needs no
universe condition. Conservativity no longer goes through step 3.
Its syntactic S can be presheaves on plain MLTT + SProp + funext
extended by T's internal language: the ⁺ was only there for step 3.

## 30. Proof plan for §29 (9 Dec 2026)

**Statement.** Let Γ ⊢ A be MLTT. If SepTT + funext ⊢ t : A in Γ, then
MLTT + SProp + funext ⊢ t' : A in Γ for some t'. The funext constants
are context variables (§25.1), so neither side has to interpret them.

### 30.1 A problem found while planning: the validity test is not stable

§29's stand-in for ♭○A reads `(box M)♭` as `inl ⟨M⟩` if M is a phase-0
term and as `inr ★` otherwise. Substitution can turn a non-phase-0 term
into a phase-0 one.
- Take a crisp z : ○Bool, e.g. from `let z♭ := y` with y : ♭○Bool
  λ-bound. `M := not (unbox z)` is not phase-0, so
  `(box M)♭ ↦ inr ★`.
- After `z := box true`, `M ≡ false`, and `(box M)♭ ↦ inl false`.
- A stuck J along a neutral path `y = (box true)♭` instantiates its
  motive at both ends. The readback motive must agree with both
  readbacks, `Id(inr ★, …)` at one end and `Id(inl false, …)` at the
  other. No MLTT family does that, since MLTT cannot test whether z is
  a box.

(Boxes alone do not break validity: `box (exfalso k)` is a phase-0
term. Only k used outside a box, through unbox, exfalso or a ¶-only
type equality, makes a term non-phase-0.)

**Candidate fix: partial elements.** Read ○A as
`L A := Σ(d : SProp). d → A`, compositionally:
- box M ↦ the L-computation of M;
- k ↦ undefined, `(⊥, absurd)`;
- unbox ↦ bind; phase-0 terms ↦ `(⊤, λ_. a)`.

Then `not (unbox z) ↦ map not z'`, which commutes with `z := box true`.
- H is injectivity of `a ↦ (⊤, λ_. a)`. That needs no UIP for SProp:
  transport in `d ↦ (d → A)` along a loop at ⊤ is the identity, by
  proof irrelevance.
- **Sub-risk.** Readback under ¶ must respect ¶'s judgemental
  equalities up to Id: Prop-Collapse, ○A ≅ A, Param-Irr and
  ∀/∃-transparency. Partial coercions do this for one derivation. But
  Id in L A compares definedness propositions, and without propext two
  derivations can give different ones. This may need a normal-form-
  directed choice of definedness again, which reopens the stability
  question one level down.

**Fallback.** Define the readback inside the phase-0 logical relation,
with an MLTT witness in each pack, instead of by recursion on normal
forms. Substitution stability then comes from Kripke monotonicity and
the fundamental lemma. This merges WP3 and WP4.

### 30.2 Work packages

- **WP0 (sanity, paper).** A model of SepTT that refutes UIP for SProp:
  §28 step 1 with T the labelled model of paper §"Conservativity". The
  conjecture needs it, and it is cheap. If it fails, stop.
- **WP1 (gate, paper).** Fix the readback on a test suite:
  - the f/g example;
  - the z example above;
  - H on λ-bound crisp variables;
  - Param under ∀;
  - exfalso of a real ⊥-proof under a box;
  - Prop-Collapse casts inside boxes.
  
  Decide between partial elements and the fallback.
- **WP2 (paper, in parallel; pure MLTT).** CONV and uniformity. The
  ghost-free system should be simpler than §25.3: the §26
  counterexample used Ghost-Irr reaching through opaque functions, and
  Prop-Collapse is only a type equality. So the irrelevant leaves are
  proposition *types* in annotation positions, never arguments of
  neutral codes. Steps: derive CONV from the decision procedure, then
  redo the §25.3 parametricity argument with these leaves.
- **WP3 (Coq).** Phase-0 normalisation keeping proofs. Extend the
  layer-C relation (`CLR.v`, `CFund*.v`) to worlds that do not prove
  ¶. Normal forms keep proof terms.
- **WP4 (Coq).** Readback as a second translation into the existing
  target (`TSyntax.v`, `TTyping.v`), on phase-0 normal forms. Prove
  typing by induction on normal forms, reusing the translation's
  commutation lemmas. Funext enters as context constants, and
  uniformity as a hypothesis until WP2 is mechanised.
- **WP5.** Paper: conservativity as a theorem, and §28 steps 1–2 as the
  models-over-any-T theorem.

Order: WP0 and WP1 first, since either can kill or reshape the rest.
WP2 runs alongside. Then WP3, then WP4.
