# Lifting propositional equality at discrete types, and J on lifted paths

Status: analysis (7 Dec 2026). Evaluates the proposal to "push J down
from a discrete function type when it is operating on the injection of
a propositional equality", against Higher Observational Type Theory
(HOTT) and Narya's modal parametric discreteness. Builds on
`separated-type-theory.md` §16 (discrete types, J at discrete types),
`equality-reflection.md` and paper §4.6 (the setoid model `M_set`).

Notation: `‖B‖ := ●_c B` (strict truncation), `○ := ○_c`, `¶ := ¶_c`,
`⚿♯`, `⚿♭` locks, `ε : ♭X → X` the counit, `φ_x(f) := (box(f(unbox x)))♭`
for crisp `x : ○A` and crisp `f : A → B` (so `φ_x(f) : ♭○B`).

## 0. Verdicts

1. **HOTT/Narya analogy.** SepTT's two equalities are *strict versus
   fibrant* (Narya's `eq` versus `Id`), not *bridge versus
   identification*. SepTT's discreteness, `A ≅ ♭A` ("semantic equality
   is raw equality"), is exactly Narya's discreteness, "`Br A ≃ eq A`",
   and the setoid model's cohesive string `Π₀ ⊣ Δ ⊣ U ⊣ ∇` is the
   0-truncated counterpart of Narya's `colim ⊣ △ ⊣ □ ⊣ ∇`, with
   `♭ = ΔU` and `♯ = ∇U` in both. The analogy fails in three places
   (§3): SepTT's `Id` is inductive, not observational; SepTT has raw
   invalid points; and structural identity is available only at crisp
   terms.
2. **The author's intuition is Narya's rule for discrete function
   types.** Narya computes `Br ((x :△| A) → B x) f g` to
   `(x :△| A) → Br (B x) (f x) (g x)`: the domain bridge is not
   degenerated, and the point `x` stands where the bridge `x₂` would.
   This is "the equalities on the domain are all refl, at a type that
   depends ghostly on the input". In SepTT the counterpart is the
   structural identity of `♭(A→B)`, which decomposes over a single crisp
   *raw* point `x : ♭○A`, not a valid point (§4.2).
3. **The literal proposal fails.** A computation rule for J on
   `lift(p)` at `♭(A→B)` that pushes J down to J at the domain or the
   codomain *without inspecting the motive* cannot exist (§5.1). A
   further obstruction holds under every reduction strategy:
   once a consistent axiom with non-convertible endpoints is lifted,
   closed elements of relevant identity types need not be `refl`. For
   example `ap_ε(lift ax) : Id(ℕ→ℕ, λx.0+x, λx.x)` is closed and can
   never be canonical (§5.2). So canonicity can hold at data types
   such as ℕ, but never at identity types.
4. **What works is the HOTT pattern: transport computes on the
   motive.** Rules that push J *through the motive's type formers*
   (Π, Σ, +, ∀, and endpoint matching at first-order data) are sound in
   `M_set` pointwise on raw points and need no conversion test (§6.2).
   The author's "propositional equality suffices for the input side" is
   precisely right for the contravariant domain of a Π-motive when that
   domain is shape-constant: the domain transport is then `coe`, and
   `coe` along a *truncated* path is already derivable in SepTT, from
   the constancy-style `●`-eliminator and Coe-Irr (§6.1).
5. **Canonicity needs more than motive-directed rules.** Motives that
   are neutral in the endpoint variable (large elimination on the
   function's values) need an *instance-directed* cast between the two
   closed motive instances, i.e. OTT's cast (§6.3). With that cast,
   canonicity at ℕ for consistent lifted axioms is plausible (OTT
   precedent). The cost is large: an OTT-style cast with one clause per
   type former. The structural model (§4 of the paper) is lost, since
   it validates neither `lift` nor J computing on non-refl paths.
6. **Recommendation.** Keep §16 Option 1: scope the canonicity theorem
   to axioms valid in the canonicity model, with no lift of axioms
   whose endpoints are not convertible. Record the motive-directed rules
   of §6.2 as the M_set-sound form of the proposal, to adopt only
   together with OTT cast if canonicity with lifted axioms becomes a
   goal.

## 1. Sources

Read (downloaded, text extracted):

- Narya docs, https://narya.readthedocs.io/en/latest/ : pages
  `observational.html` (Id of records, codata, data, functions,
  universe, heterogeneous Id, `ap`, cubes), `parametricity.html` (Br,
  Gel, arity), `hott.html` (trr/liftr/trl/liftl, glue/isBisim, HOTT
  inside parametricity via `isFibrant`), `discrete.html` (modal
  parametric discreteness), `modal.html` (modal Π/data and their Id),
  `external.html` (modally guarded parametricity, semantics of discrete
  mode theories).
- nLab, https://ncatlab.org/nlab/show/higher+observational+type+theory
- Shulman, "Towards an Implementation of HOTT", running-HoTT 2024,
  https://home.sandiego.edu/~shulman/papers/running-hott.pdf
- Shulman, "Coinductive Universes and HOTT", Chapman 2026,
  https://home.sandiego.edu/~shulman/papers/chapman-spring2026.pdf
- Altenkirch, "Towards HOTT: from parametricity to identity types",
  TYPES 2025,
  https://msp.cis.strath.ac.uk/types2025/slides/TYPES2025-slides60.pdf

Not accessible: https://math.nmsu.edu/asl-2025/slides/asl-mike-2025.pdf
(blocked by the network proxy). Cavallo–Harper and Shulman's real
cohesion are from memory and flagged where used.

## 2. HOTT and Narya, precisely

### 2.1 Observational identity

Every type `A` has `Id A x y`, which *computes by the structure of A*
to another type of the same kind:

- `Id (A×B) u v` is a record `Prod⁽ᵉ⁾ (Id A) (Id B) u v` with fields
  `fst : Id A (u.fst)(v.fst)` and `snd : Id B ...`. It is
  *definitionally isomorphic* to the product of identity types, not
  definitionally equal. Shulman's slide: "Refrain from computing
  definitionally with any identity types."
- `Id (A→B) f g` is `{x₀ x₁ : A} (x₂ : Id A x₀ x₁) →⁽ᵉ⁾ Id B (f x₀) (g x₁)`.
  It is *not* `(x:A) → Id B (f x)(g x)`: the triple domain is what
  makes `ap` of an application compute,
  `ap_{x.M N}(a₂) = ap_{x.M}(a₂) N[a₀] N[a₁] ap_{x.N}(a₂)`.
  Dependent version: `Id B x₂ (f x₀)(g x₁)`, a heterogeneous identity
  "over" `x₂`, defined as an instantiation of `ap B x₂ : Id Type (B x₀)(B x₁)`.
- `Id Type A B`: each element `R` has *instantiations* `R a b : Type`
  (a correspondence). `refl A` instantiates to `Id A`. In parametric
  mode `Br Type A B ≃ (A → B → Type)`, realised by the higher record
  `Gel`; in HOTT mode elements come from `glue A B R (isBisim R)`, a
  bisimulation, and univalence follows.
- Datatypes: `Id (Sum A B)` is an indexed datatype with constructors
  `left. : Id A a₀ a₁ → Id (Sum) (left. a₀)(left. a₁)`, etc.; `Id ℕ` is
  the datatype with `zero.` and `suc.`. Codatatypes: bisimulations.

`refl`/`ap` compute on every introduction and elimination form, and
`ap` *is* `refl` of an abstraction. Implementation-wise `ap` is
*higher-dimensional substitution*: evaluating a term in an
n-dimensional environment, where each variable is bound to a cube
(`x ↦ (a₀, a₁, a₂)`), plus degeneracies acting on values (Shulman 2024,
"ap is higher evaluation"). There is also a symmetry `sym` on squares.

### 2.2 Transport is fibrancy, and J is derived

Bridges/identifications do not come with J. Transport is a *property
of the type family*: in HOTT mode every `A₂ : Id Type A₀ A₁` has higher
fields `trr : A₀ → A₁`, `liftr : (x₀ : A₀) → A₂ x₀ (trr x₀)`, `trl`,
`liftl`, plus the corecursive `id` saying the identity types are again
fibrant. Inside parametricity this is the higher coinductive predicate
`isFibrant`. Given `P : A → U` and `a₂ : Id A a₀ a₁`, substitution is
`(ap P a₂).trr`. These operations *compute by the type former of the
family* (implemented for Π, 0-dimensional records and codata, and glue).
For Π the computation is contravariant on the domain:
`trr_Π(f₀) = λx₁. trr_B(f₀ (trl_A x₁))` (Chapman slides). The
Martin-Löf eliminator J is a theorem, "with typal computation rule"
(Chapman: "Fibrant types admit the Martin-Löf eliminator J ... with a
propositional computation rule"). So in HOTT, **J never computes on the
path; transport computes on the motive**, and a variable motive gives a
neutral `(ap C e).trr d`.

Strictness: Altenkirch's POPL'24 programme (quoted on nLab) needs a
"strictification construction which turns the isomorphism for Π types
into a definitional equality"; Altenkirch's TYPES'25 slides note that
the Gel-η `Gel (a₀ a₁ ↦ A₂ a₀ a₁) = A₂` is "not supported by the
cubical semantics", which blocks proving that `Fib` is fibrant.

### 2.3 Narya's discreteness

- A type is (parametrically) **discrete** if its bridges are equalities:
  `Br A a₀ a₁ ≃ eq A a₀ a₁`, with `eq` the inductive identity
  generated by `rfl.`. Modalities (and modes) can be declared discrete,
  and their images are then discrete. This is enforced not by an axiom
  but by altered computation rules, "essentially building in the
  elimination rule for `eq` wherever there would be a `Br`".
- **Discrete function types.** For a discrete `△`,
  `Br ((x :△| A) → B x) f₀ f₁` reduces to
  `(x :△| A) →⁽ᵖ⁾ Br B x (f₀ x) (f₁ x)`. The domain is not
  degenerated, and `x` replaces the bridge `x₂`. This is well typed
  because the same principle gives `Br B : (x :△| A) → Br Type (B x)(B x)`.
- **Discrete datatypes.** `Br (△ A) u₀ u₁` is the datatype with the
  single constructor `circle. : (x :△| A) → Br (△A)(circle. x)(circle. x)`,
  i.e. literally the inductive identity type of `△A`. Matching on a
  bridge of a discrete type *is* `eq`-elimination.
- **Codiscrete.** Fields annotated by a discrete modality vanish from
  higher-dimensional versions, so `Br (♯A) ≃ ⊤`. A codiscrete modality
  cannot commute with parametricity, so `♯` (in `-discrete-spatial`)
  is *intangible*: it cannot appear in function types, datatypes or
  records.
- **Arity restriction.** A 2-cell from a non-discrete to a discrete
  modality (a unit `1 ⇒ △◇`) forces arity 1. In binary arity,
  computing `rel (x ↦ f x (a x))` would need "an element of `A`, but we
  have two of them: `a x₀` and `a x₁`, and no way to choose one
  consistently."
- **Discrete variables are not degenerated.** When the context is
  degenerated for a higher field, discretely annotated variables stay
  0-dimensional (the `√ (A :△□| Type)` example).
- **Semantics.** `Type` is (semi)cubical objects in a topos, `Disc` is
  the topos itself. `△` (constant diagram) ⊣ `□` (limit, which is
  evaluation at 0 for internal parametricity) ⊣ `∇`. `△` also has a
  colimit left adjoint (not a modality: it does not preserve finite
  limits), which makes `△` pellucid. `♭ = △□` is discrete and
  `♯ = ∇□` codiscrete.

**What discreteness buys, and lifting.** Bridges of discrete types are
`eq`, so `eq`-elimination (J) applies to them, by ordinary matching.
Pointwise bridges of functions out of a discrete domain need only one
point. There is **no construct that lifts a truncated or propositional
equality to `Br` or `eq`**: Narya has no truncated equality to lift
from, and every bridge is generated by constructors or computed
observationally (funext is definitional). A postulated
`ax : Br (△A) a b` with `a ≢ b` would make a match on it stuck, just
as in SepTT.

### 2.4 From memory (flagged)

- *Cavallo–Harper, internal parametricity for cubical type theory.* A
  type is *bridge-discrete* when the canonical map from paths to
  bridges is an equivalence. Bridge-discrete types include the usual
  data, are closed under Σ, Path and (I believe) Π, and the universe of
  bridge-discrete types is itself bridge-discrete ("relativity"); this
  is what transfers free theorems to paths. Inverting the
  path-to-bridge map is the closest published analogue of a `lift`,
  but it goes from bridges to paths, and it is a propositional
  equivalence with no computation rule for J.
- *Shulman, real-cohesive HoTT.* Discrete means `♭`-modal (the counit
  `♭A → A` is an equivalence). Under the real-cohesion axiom, for crisp
  types `♭`-modal coincides with `ʃ`-modal, and `ʃ`-modal types are
  closed under Π with an *arbitrary* domain, so `A → B` is discrete
  whenever `B` is. This fails in SepTT (§3 (iii)).

## 3. The analogy with SepTT

| Narya / HOTT | SepTT |
|---|---|
| `Br A` (parametric, observational, no transport) | none |
| `Id A` (HOTT: fibrant bridges, observational, `trr` by type) | `Id(A,a,b)`: inductive, MLTT J; read as `~` in `M_set`, never computed |
| `eq A` (inductive; strict equality in the presheaf model) | structural identity `Id(♭A, a♭, b♭)`: raw equality, crisp `a`, `b` only |
| discrete: `Br ≃ eq` | discrete: `~_A` is raw equality on `V_A`, `A ≅ ♭A` |
| `colim ⊣ △ ⊣ □ ⊣ ∇`, `Disc ⇄ Type` | `Π₀ ⊣ Δ ⊣ U_ℰ ⊣ ∇`, `𝒮 ⇄ ℰ` (paper §4.6) |
| `♭ = △□` discrete, `♯ = ∇□` codiscrete, intangible | `♭ = ΔU` discrete, `♯ = ∇U` codiscrete, formed only on ordinary types |
| `isFibrant` / `isBisim`: trr, liftr, trl, liftl, coinductive `id` | fibrancy = correspondence total and functional up to `~` (the `id` clause is trivial for setoids) |
| `Id Type` = correspondences (POTT) or bisimulations (HOTT) | `Id` at `U` structural on codes (OTT-like), not univalent |
| `Br ((x :△| A) → B)` over a single point `x` | `Id(♭(A→B))` over a single crisp *raw* point `x : ♭○A` (semantic only, §4.2) |
| `ap` = higher-dimensional substitution | `ap` derived from J |
| J derived, typal β; transport computes on the family | J primitive, definitional β, computes only on `refl`; `coe` is the raw identity in shape-constant families |

So **SepTT's two equalities are not Bridge versus Id.** Narya's Br/Id
distinction is about having transport. SepTT's distinction is between
a strict equality (raw, non-fibrant) and an observational fibrant one,
which is Narya's `eq` versus `Id`. In HOTT mode `eq` is an indexed
inductive type, which "requires fibrant replacement" (Narya HOTT docs),
i.e. strict equality is not fibrant. That is SepTT's reason for
allowing structural identity only at `♭`, where fibrancy is trivial.
**SepTT's discreteness is Narya's discreteness**: the two equalities
agree (`Br ≃ eq` there; `~ = raw` here), and `♭`-types are discrete
while `♯`-types are codiscrete in both (`Br (♯A) ≃ ⊤`; `Id(♯A,a,b)`
valid for all valid `a`, `b` in `M_set`).

Where the analogy breaks:

(i) **Inductive versus observational Id.** Narya *computes* `Br`/`Id`
by type, so pointwise facts (funext, `0+x = x` on numerals) are proved,
with computational content. SepTT's `Id` is MLTT's; its observational
meaning lives only in `M_set`, and such facts enter as axioms. HOTT has
no mechanism for opaque propositional inputs. It avoids them.

(ii) **Truncation level.** `M_set` is a setoid model: `Id` has carrier
`{refl, err}` and UIP holds semantically. The higher structure of HOTT
(`sym`, squares, the `id` field) is invisible, so SepTT corresponds to
the 0-truncated shadow of HOTT with a raw/valid split added.

(iii) **Raw invalid points.** Narya's discrete function rule ranges
over the domain `A`. SepTT's raw functions are defined at invalid
points, so the structural identity of `♭(A→B)` ranges over the raw
carrier `♭○A`. Over valid points it would be refuted (paper Thm
`thm:funext`: `λ_.⊤` and `λ_.⊥ : 𝟎 → ℙ`). For the same reason
`A → B` is not discrete in `M_set` even when `A` and `B` are, unlike
real cohesion (§2.4): `f ~ g` constrains only valid arguments. Discrete
types are `♭X`, `♭○X`, ℕ, Bool, propositions, `ℙ`, Id types, and Σ/+ of
discrete types. Not discrete: Π, `U`, W-types (ℕ-as-W has a non-raw
relation, paper §4.6), `○A`, `♯A`, and `∀` over an empty index.

(iv) **Availability of the strict equality.** Narya's `eq` exists at
every type; it is just not fibrant in HOTT mode. SepTT's structural
identity exists only at crisp terms. Unrestricted H, or cohesive
`♯`-formation, would make it observe non-crisp data and refute funext
(paper `sec:funext`).

(v) **Codiscreteness.** Narya makes `♯` intangible; SepTT keeps `♯`
as a type former but restricts its formation to ordinary types. Both
are ways of not letting a codiscrete modality interact with the
observational structure.

(vi) **The arity restriction is SepTT's endpoint problem.** Narya
cannot pick one of `a x₀`, `a x₁` for a discrete slot. Pushing J down
at `♭(A→B)` has the same problem: where HOTT would have a bridge
triple, the discrete rule wants a single point, and an argument term
`t(y)` that depends on the function `y` gives two candidates `t(f)` and
`t(g)`. Choosing one requires transporting between them, which in
SepTT is `coe` when the domain family is shape-constant (§6.1).
Otherwise it requires deciding raw equality, which is not available.

Pointer: the POTT paper plans "a bridge type which can be seen as an
indexed version of ∀" (nLab). SepTT's intersection `∀` over a
shape-constant family is a raw-identity, 0-truncated relative of this.
Not developed here.

## 4. Making `lift` precise

### 4.1 Truncated equality to identity, at discrete types

A judgement `Γ ⊢ A disc` (sort-like, generated by the list in §3
(iii)) with either:

- **(A) Disc-Prop.** `Γ ⊢ A disc` gives `Γ ⊢ Id(A,a,b) : ℙ`, with J into
  every motive. Then `lift : ‖Id(A,a,b)‖ → Id(A,a,b)` is `●`-Elim into a
  propositional motive, derivable, with no new rule.
- **(B) Primitive lift, relevant Id.**
  `Γ ⊢ A disc`, `Γ ⊢ s : ‖Id(A,a,b)‖` gives `Γ ⊢ lift(s) : Id(A,a,b)`,
  a new canonical form of `Id`.

Soundness in `M_set`: `‖Id(A,a,b)‖` is valid iff `a ~ b`, iff `a = b`
raw (A discrete), iff `refl` is valid in `Id(A,a,b)`. Interpret
`lift(s) ↦ refl` at every raw point. It respects `~` (Id types are
discrete). Under `¶` there are no valid points.

Structural model (MLTT+SProp target, `♭` read as identity): unsound
as it stands, since every type is read as discrete and the target would
need `Id` in SProp with J into relevant types (Coq's "Definitional
UIP"). That is consistent, but it does not normalise with an
impredicative SProp (Abel–Coquand, from memory), and SepTT's `ℙ` is
impredicative (paper l. 394).

**Conversion dependence is forced in (A).** With `Id(A,a,b)` a
proposition, any `e : Id(A,a,a)` is `≡ refl` by Prop-Irr, so congruence
of J and J-β give `J C d b e ≡ d` whenever `a ≡ b`. A conversion
checker must find this, which is a conversion-conditioned reduction, as
in Coq's Definitional UIP. Moreover **any rule stated for `J` on
`lift(s)` holds for every path at `A`**, variables included, since
`e ≡ lift(|e|)` by Prop-Irr. So in (A) "J on lifted paths" is J on all
discrete paths. (B) keeps the distinction, but identifying `lift(s)`
with `refl` (`lift(s) ≡ refl : Id(A,a,a)`, sound in `M_set`) is again a
type-directed, conversion-conditioned rule.

### 4.2 Pointwise propositional equality of `♭`-functions (Narya's rule)

The counterpart of Narya's discrete function rule is a *structural
funext over raw points*, stated as a definitional isomorphism, as Narya
does for `Prod⁽ᵉ⁾`:

    happly♭ : Id(♭(A→B), f♭, g♭) → Π(x : ♭○A). Id(♭○B, φ_x f, φ_x g)
    funext♭ : (Π(x : ♭○A). Id(♭○B, φ_x f, φ_x g)) → Id(♭(A→B), f♭, g♭)

for crisp `f`, `g`, with `happly♭` derivable (ap of evaluation at a
crisp raw point, by `♭`-Elim on `x`) and `funext♭` new, with mutual
inverse laws. The pointwise propositional version is
`funext♭(λx. lift(p x))` for `p : Π(x : ♭○A). ‖Id(♭○B, φ_x f, φ_x g)‖`.
No choice is needed, because the lift is pointwise.

- `M_set`: sound. `Id(♭(A→B))` is valid iff `f = g` raw, iff `f x = g x`
  at every raw `x`, which is funext in ZFC. `♭○A` has every raw point,
  `err` included.
- Structural model: needs funext in the target.
- With Disc-Prop the codomain family `x ↦ Id(♭○B, φ_x f, φ_x g)` has
  shape `𝟙`, so `happly♭` may land in `∀(x : ♭○A)`. This is Narya's
  single, undegenerated `x`. For propositions `∀ ≅ Π`, so this gains
  nothing yet.
- **Raw points are necessary.** Over valid points, `Π(x : ♭A)`, the
  premise for `λ_.⊤` and `λ_.⊥ : 𝟎 → ℙ` is vacuous, and `funext♭` would
  contradict Thm `thm:funext`. Over raw points the premise is false:
  `box ⋆ : ○𝟎` is a crisp closed raw point, and `φ` there gives
  `Id(♭○ℙ, (box ⊤)♭, (box ⊥)♭)`, which H and the counit turn into ⊥.

### 4.3 Consistency checks for (A)/(B) and `funext♭`

All are validated by `M_set`, hence consistent. Specifically:

- **H** concludes at a discrete type. In (A) H-β becomes Prop-Irr, and
  `H ∘ lift` is just structural identity at `♭○A ⇒ ♭A`.
- **Eq-Contracted♯ and lock weakening.** The rules are judgemental and
  stable under `⚿♯`. `lift` produces only `Id`, never `≡`, so the
  reflection derivation of `equality-reflection.md` does not start.
  Under `¶`, `lift(⋆)` inhabits every discrete `Id`, but so does
  `exfalso ⋆` already. Escaping `¶` needs judgemental equality (box or
  `♭`-Intro congruence), which `lift` does not give.
- **The `♭`-funext refutation** is respected (§4.2).
- **Equality reflection** stays inconsistent and is not implied.

## 5. J on `lift(p)`: the obstructions

### 5.1 No motive-independent push-down

Let `e := lift(s) : Id(♭(A→B), f♭, g♭)`, a motive `C(y, q)` with
`d : C(f♭, refl)`. A reduct of `J C d g♭ e` must have type
`C(g♭, e)`.

- `d` itself has the wrong type unless `C(f♭, refl) ≡ C(g♭, e)`. That
  holds when `f ≡ g`, or when the motive instances happen to be
  convertible (§6.2, J-Reg).
- `coe` needs `C` shape-constant.
- **Claim (informal).** A rule that applies to a *variable* motive
  `C : (y : ♭(A→B)) → Id(…) → U` cannot reduce. With `C` a variable,
  the normal elements of `El(C g♭ e)` are neutral: J, or `coe`, which is
  not available since `C` is not shape-constant. "Pushing J down" would
  mean rewriting to J at some `A'` with motive `C ∘ h` along a path `p'`
  with `h(a') ≡ f♭`, `h(b') ≡ g♭`. For the codomain that `h` is
  function update `f[x₀ ↦ v]`. It needs decidable equality on the raw
  points `♭○A`, which SepTT lacks (`○A` has no relevant eliminator), and
  a single update changes one point while `f` and `g` may differ at
  infinitely many. For the domain there is no candidate `h` at all.
- HOTT agrees: with a variable family, `(ap C e).trr d` is neutral.
  Transport computes only once the family's structure is known.

So the decomposition must go **through the motive**, not through the
path. This is the one structural difference between the author's
statement ("push J down from a discrete function type") and HOTT, where
it is the *family* whose type former determines the computation
(`trr_Π`, `trr_Σ`, ...).

### 5.2 Canonicity at identity types is impossible with lifted axioms

Let `ax : ‖Id(♭(ℕ→ℕ), (λx.0+x)♭, (λx.x)♭)‖` (with `+` recursive on its
second argument; use `x+0` otherwise). It is valid in `M_set` (`0+x = x`
raw by induction on raw numerals, `err` included) and in set models, so
it is consistent. Then

    ap_ε(lift ax) : Id(ℕ→ℕ, λx.0+x, λx.x)

is a closed term of a *relevant* identity type, since `ℕ→ℕ` is not
discrete. Canonicity there would make it `refl`, which needs
`λx.0+x ≡ λx.x`. That is false, because judgemental equality is
structural and `0+x` is stuck on a variable. **No reduction rule can fix
this.** A canonicity theorem with lifted axioms must therefore be stated
only at data types (ℕ, Bool), and must rely on J never inspecting
closed paths. Truncated axioms *without* `lift` never yield relevant
paths, which is why §16 Option 1 avoids the problem.

### 5.3 A closed ℕ that is stuck under current rules

Let `Fin` be defined by large elimination (`Fin 0 = 𝟎`,
`Fin (suc k) = 𝟏 + Fin k`), so families over it vary in shape. Let
`C(y, q) := Π(n:ℕ). Fin(suc(ε y n))` and `d := λn. inl ★`. Then

    toℕ((J C d (λx.x)♭ (lift ax)) 0) : ℕ

is closed and stuck: the endpoints are not convertible, and `C` is not
shape-constant. §6.2 unsticks it. A variant with a neutral motive
needs §6.3.

## 6. What works

### 6.1 Already available: `coe` along a propositional equality

For `s : ‖Id(T,a,b)‖`, a family `P` over `T` that is shape-constant, and
`v : P(a)`:

    coe‖‖_{k.P}(s, v) := letbox_c (y. P(b)) x ← s in coe_{k.P}(x, v) : P(b)

This is well typed by `●`-Elim (paper Fig. `fig:closed`). The constancy
premise is
`⚿♯(Γ, x, x'), ¶ ⊢ coe(x, v) ≡ coe(x', v)`, and both sides are `≡ v` by
Coe-Irr. Observations compute: if `P(a) ≡ P(b)` then
`coe‖‖(s, v) ≡ v` by Eq-Contracted, since both are typed at `P(b)` and
the `●`-eliminator under `¶` reduces to `coe(exfalso ⋆, v) ≡ v`. More
generally a projection to a shared component computes (e.g. `fst` for
the vectors of paper `sec:vec-example`). **This is the author's "propositional
equality is enough to transport for the input side"**, and it needs
neither `lift` nor discreteness, only shape-constancy, i.e. "ghost
dependence".

### 6.2 Motive-directed push-down rules (HOTT `trr`, 0-truncated)

Fix `e : Id(A,a,b)`, a motive `C(y,q)` over `y : A, q : Id(A,a,y)`, and
`d : C(a, refl)`. Write `J_C(d, e) := J C d b e`. The rules are stated
for any `e`. Restricted to `e = lift(s)` they are the author's
proposal, and under Disc-Prop the restriction is vacuous (§4.1).

- **J-Π.** If `C = Π(z : D(y,q)). E(y,q,z)` with `D` shape-constant in
  `(y,q)`:

      (J_C(d, e)) t  ≡  J_{(y,q). E(y,q, c_{y,q} t)}(d (c_{a,refl} t), e)

  where `c_{y,q} t := coe_{D}(π_{y,q}, t) : D(y,q)` along any path
  `π_{y,q}` in `Σ(y:A).Id(A,a,y)` from `(b,e)` to `(y,q)` (from
  contractibility), or `coe‖‖` along its truncation. By Coe-Irr and
  Eq-Contracted all such choices are `≡`, and `c_{b,e} t ≡ t`. So both
  sides have type `E(b,e,t)`. This is HOTT's
  `trr_Π f = λx₁. trr_E(f (trl_D x₁))`. Because `D` is shape-constant
  the input side is `coe`, which needs only propositional equality.
- **J-Σ.** `fst(J_{Σ(z:D).E}(d,e)) ≡ J_D(fst d, e)` and
  `snd(J_{Σ(z:D).E}(d,e)) ≡ J_{(y,q). E(y,q, J_D(fst d, q))}(snd d, e)`.
  The inner J has variable endpoint `y` and path `q`. At `(a, refl)`
  J-β gives `fst d`, and at `(b,e)` the `fst` rule matches. No constancy
  is needed, because Σ is covariant.
- **J-+.** `J_{D+E}(inl t, e) ≡ inl(J_D(t,e))`, and similarly for `inr`.
- **J-∀.** `J_{∀i.T}(d,e) @ i₀ ≡ J_{T[i₀/i]}(d @ i₀, e)` (the
  `∀`-cast is the cast of `T`).
- **J-Reg (optional, conversion-conditioned).** `J_C(d,e) ≡ d` whenever
  `C(a,refl) ≡ C(b,e)`. This is the leaf rule (constant motives `ℕ`,
  `𝟏`, closed instances that evaluate to the same type).
- **J at first-order discrete data, by endpoints (under Disc-Prop).**
  At ℕ: `J^ℕ C d 0 e ≡ d` when the start is `0`;
  `J^ℕ C d (suc b') e ≡ J^ℕ (C∘suc) d b' e'` when the start is
  `suc a'`; mixed constructors are absurd. Typing uses Prop-Irr
  (`e ≡ ap_suc e'`). It dispatches on canonical endpoints with no
  conversion test, as in Narya where `Id ℕ` is a datatype. It does not
  extend to `♭`-function types (a `λ` exposes nothing) or to infinitary
  data (the function components hit §5.1).

**Soundness in `M_set`, pointwise on raw points.** `J ↦
cast_{σC(a,refl), σC(b,e)}(d)` (paper §4.6), and cast is defined by
recursion on shapes with exactly these clauses. For J-Π: the domain
shape is one `X` at every raw point, so the contravariant cast is
`cast_{X,X} = id` (strict regularity), and both sides are
`cast_{σE(a,refl,t), σE(b,e,t)}(d t)`. J-Σ and J-+ are the Σ and ⊕
clauses. J-Reg is strict regularity. J^ℕ holds because Id at ℕ has
carrier `𝟙` under Disc-Prop.

**Why the Π-domain must be shape-constant.** If `D` varies in shape,
the backward transport built from J along `π` is a *composite* of casts.
`M_set` makes chains of casts coherent only up to `~` (Cor.
`cor:casts`(2)), not raw, so the equation fails at invalid raw points.
The dependent-domain clause is raw-sound only with a primitive
instance cast `cast(D(b,e), D(y,q), t)` (§6.3). So the precise form of
the author's remark is: the input side may be transported by
propositional equality exactly when the domain depends on the input
ghostly (shape-constantly). Otherwise it needs a shape-changing cast.

**Not sound in the structural model.** These are J-regularity-type
rules, which the paper rejects (`sec:forall`, Coercion paragraph) because J along a variable path is stuck
in the contracted layer of the MLTT target (`separated-type-theory.md`
§11). Restricting them to `lift(s)` does not help, since `lift` is
itself unsound there.

**Effect on §5.3.** J-Π (domain ℕ, constant) gives
`J_{Fin(suc(ε y 0))}(inl ★, e)`. The motive whnf's to `𝟏 + Fin(ε y 0)`
(head `+`). J-+ gives `inl(J_𝟏(★, e))`, and J-Reg gives `inl ★`, hence
`toℕ … ≡ 0`. The rules are lazy, as HOTT's `trr_Π` is: under a binder
`n` the leaf `J_{Fin(0+n)…}` waits for a closed argument.

### 6.3 Where motive-directed rules stop: neutral motives need OTT cast

Take `C(y) := rec_U(ε y 0, Π(n:ℕ). Fin(ε y n), λ_ _. 𝟏)`. Its head is
an eliminator stuck on the variable `y`, so no rule of §6.2 applies.
The instances evaluate to `Π n. Fin(0+n)` and `Π n. Fin n`, which are
not convertible, so J-Reg fails as well. HOTT would push `ap` *into*
`rec` (higher-dimensional evaluation with `y ↦ (f, g, e)`, the path
`ap_{ev₀}(e)` in ℕ being canonical). SepTT's path is opaque, so the
only option is to compare the two closed instances directly:

    J C d b (lift s)  ≡  cast(C(a,refl), C(b, lift s), w, d)

with `w : ‖Id(U, C(a,refl), C(b,lift s))‖` (from `ap_C`). The `cast`
has OTT clauses on the weak-head normal forms of both types:
`cast(ℕ,ℕ,w,n) ↦ n`, the Π clause with the contravariant domain cast,
the Σ and ⊕ clauses, inductive families by constructors, `U` the
identity, and stuck on neutral type pairs. Sub-witnesses come from
decomposition rules for `‖Id(U, Π…, Π…)‖`; these are valid in `M_set`
(the `Pi` clause of `~` on codes) but new to SepTT. Every clause is the
corresponding raw clause of `M_set`'s shape cast, so it is raw-sound,
and dispatch is on syntactic heads (no conversion test, no η).

- *Canonicity.* For closed terms the instances are closed, so their
  types are canonical. Validity of `w` in the canonicity model makes
  the heads match, and cast never inspects `w`. So consistent
  propositional axioms should not block canonicity at ℕ. This is the
  OTT / TT^obs argument (Altenkirch–McBride–Swierstra; Pujet–Tabareau;
  from memory), and it is a conjecture here.
- *Identity types.* `cast(Id(X,s,t), Id(X',s',t'), w, r)` produces a
  path that is not `refl` (§5.2). That is harmless, because the only
  eliminator of `Id` is J, which reduces to `cast` and never reads the
  path.
- *J-β* stays primitive on the syntactic `refl`. This avoids OTT's
  regularity problem (`cast(T,T,w,t) ≡ t`), although `M_set` would
  validate regularity too.

### 6.4 New versus already available

| motive class | mechanism | status |
|---|---|---|
| shape-constant | `coe`, also along `‖Id‖` (§6.1) | already in SepTT; canonical observations by Eq-Contracted |
| type-former head, shape-constant contravariant positions | J-Π/Σ/+/∀ (§6.2) | new; `M_set`-sound; conversion-free; breaks the structural model |
| first-order discrete path type (ℕ, Bool, lists) | J by endpoints (§6.2) | new under Disc-Prop; conversion-free |
| neutral head, or shape-varying contravariant positions | OTT cast between instances (§6.3) | new and large: one clause per former, `Id U` decomposition |
| relevant Id at non-discrete types | none | canonicity impossible (§5.2) |

## 7. Open questions

1. Normalisation and decidability with J-Π/Σ/+ as reductions on
   variable paths. They are oriented and push J toward the leaves, but
   need a model. The structural model cannot serve. Candidate: a
   glued model over an observational target (TT^obs plus strict
   regularity), or `M_set`-based logical relations.
2. Abel–Coquand under Disc-Prop with impredicative `ℙ`: `ℙ` is discrete
   in `M_set`. Exclude `ℙ` (and its Id) from the discrete sort, or make
   `ℙ` predicative for this fragment.
3. Is `funext♭` (§4.2) derivable from something weaker, e.g. a
   `♭`-induction principle on raw points of `○ℕ`? Currently SepTT
   cannot prove `0+x = x` structurally at raw points, which is why the
   example is an axiom at all.
4. Can a motive-directed `ap` through eliminators be done in SepTT
   without OTT cast? It would need paths at `♭`-function types to be
   canonical data (Narya's undegenerated function bridges), i.e.
   `funext♭` as the *definition* of `Id(♭(A→B))`, plus `Id` at
   first-order discrete types computed by constructors. That is HOTT's
   architecture at the discrete fragment only. Unclear whether it closes
   without the universe case.
5. Whether `♭ ⊣ ♯` plus the phase lets SepTT state Narya's
   "discrete variables are not degenerated" for its ghosts: a ghost
   variable in a motive should never contribute a contravariant cast.
   This is the semantic content of "ghost dependence" (§6.2).
