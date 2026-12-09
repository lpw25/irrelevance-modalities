# Separated Type Theory (SepTT): name, layering, Prop-Collapse, general ∀, type-level congruences, structure-sharing formers

**Status (8 Dec 2026): the ghost extension is no longer part of SepTT.**
Parameterised types `Param(I)` replace it (`param-types.md`). Ghost
sorts, `¶ₑ`, `○ₑ`/`●ₑ` and their rules survive only in the larger system
`SepTT_𝔾`, which the paper uses as a technical device for the model and
the mechanisation (paper §3.1, `coq/theories/ParamTypes.v`). §3 and §7
below describe the old layering and are superseded where they treat
ghosts as part of SepTT.

Status (6 Dec 2026): **extension types are dropped**; the core has
three structure-sharing formers ∀, ∃ and coe, presented as the
quantifiers and equality of a hyperdoctrine of validity over structure.
The decisions are recorded in §13, which supersedes §6, §10(iv)–§12 where
they conflict. The paper (`paper.tex`) is written to §13; Coq is being
updated in parallel, and the paper marks the pending mechanisation
claims with `\todo{Coq: …}` (∃ and coe; removal of extension types;
∃-Cong; the funext refutation via H; normalisation/decidability with ∃
and coe). Earlier status, kept for the record: design decisions taken by
the author; type-level congruences (§9), the guiding vector example
(§10) with a rejected alternative (§11), and closed-lock extension
types with H primitive (§12), all since revised by §13.

Supersedes: the ∀ of `flat-sharp.md` (ghost index only) and the naming
paragraphs of the older notes.

## 1. Name

The system formerly called **IGTT** (and **IGTT♭** in the older notes)
is now **Separated Type Theory, SepTT**. Avoid the acronym STT: it
clashes with Church's simple type theory.

Rationale:
- The key feature is that SepTT **separates structural equality from
  validity**. Structural equality is what is visible under the ♯-lock
  `Γ/♯` (judgemental equality there compares structure); validity is
  what is visible only outside the contracted phase `¶` (which forgets
  validity and keeps structure).
- Categorically, the contracted world is the category `S` of
  `glued-cohesive-model.md` §2, objects `(X, V ↪ X)`. `S` is the category
  of **○-separated** objects (open topology of `U = (1, 0)`):
  Eq-Contracted is exactly the separation condition, i.e. identity is
  ○-modal, `(¶ → a = b) → a = b`, as for L-separated types in HoTT
  (Christensen–Opie–Rijke–Scoccola, *Localization in Homotopy Type
  Theory*, arXiv:1807.04155).
- In SepTT the separation condition is imposed on *structural* equality
  only: judgementally (Eq-Structural + Eq-Contracted♯, so Eq-Contracted
  is admissible) and internally on structural identity types (rule H,
  `Id(♭○A, …) → Id(♭A, …)`). It is not imposed on `Id` itself; that is
  what keeps funext consistent.

## 2. Notation

The contracted phase and its modalities are primitive and lose their
subscript; the erased ones keep theirs.

| old          | new   |
|--------------|-------|
| `¶_c`, `¶c`  | `¶`   |
| `○_c`        | `○`   |
| `●_c`        | `●`   |
| `H_c`        | `H`   |
| `¶_e`, `○_e`, `●_e`, `H_e` | unchanged |

Locks stay as the padlock glyph (`Γ; 🔒♭`, `Γ; 🔒♯`), no parentheses.
∀ is now written `∀(i:I).T`, `Λi.u`, `g • a`.

Older notes keep the old notation; each has a pointer.

In `paper.tex`: `\contract` is never printed; the macros `\PP`,
`\openm`, `\closedm`, `\HH`, `\inext`, `\outext` drop the subscript
when their predicate argument is `\contract` (`\predsub`). `\erase`
keeps its glyph.

## 3. Layering: ghost-free core, ghosts as an extension

*Superseded (8 Dec 2026): ghosts are no longer an extension of SepTT;
SepTT is the core plus `Param(I)`, and the ghost rules live only in
`SepTT_𝔾` (`param-types.md`).*

**Core** (paper §2):
- MLTT with sorts `𝕋_i` and `ℙ` (SProp-style strict propositions),
  `ℙ : 𝕋₀`;
- the contracted phase `¶` with Prop-Irr and **Prop-Collapse** (§4);
- `○` / `●`;
- `♭` / `♯`, Eq-Structural, Eq-Contracted♯; Eq-Contracted admissible;
- closed-lock extension types `{A | ¶ ↪ a}` (§12); H at ♭-types, a
  primitive rule (derivable only with the earlier crisp extension
  types, `HDerivation`);
- the **general ∀** (§5).

Narrative order: base, contracted phase, ♭/♯, extension types, ∀,
then "two pullbacks of the unit" (§6) and the crispness/funext
discussion.

**Ghost extension** (paper §3, "Extension: ghosts and erasure"):
- ghost sorts `𝔾_i : 𝕋_{i+1}`, cumulative; **`ℙ : 𝔾₀`**
  (Prop-Form-Ghost), with the core's `ℙ : 𝕋₀` read as its embedded form
  (below);
- ghost sums eliminate only into ghosts and propositions;
- `¶_e` with Pred-Erase (`¶_e ⇒ ¶`), Ghost-Irr, Dummy;
- Decode-Erased, Decode-Eq-Erased;
- `○_e` / `●_e`, extension types for `¶_e`, H_e, Id-β-Erased,
  Ext-Irr-Id (§12.6);
- ∀ over a ghost index: the formation premise is derivable (§7).

**Sort of ℙ (decided).** The core keeps `ℙ : 𝕋₀`. In the ghost
extension `ℙ : 𝔾₀`, and the core's `ℙ` is the **embedded form**
`𝟏_𝕋 × ℙ = Σ(x:𝟏_𝕋).ℙ`: relevant, since a Σ with a relevant component
is relevant; a core code `P` is read as `(⋆, P)` and decoded via the
second projection, `El(π₂ P)`. So the extension contains the core up to
this embedding, and the core is interpreted through the extension's
model (the mechanised system is the full one). This replaces an earlier,
unchecked, claim that the core's ℙ could be read as a relevant type with
trivial erased carrier.

## 4. Prop-Collapse

```
 Γ ⊢ ¶    Γ ⊢ P type_ℙ    Γ ⊢ Q type_ℙ
────────────────────────────────────── Prop-Collapse
 Γ ⊢ P ≅ Q
```

Under the contracted phase all propositions collapse: the contracted
world makes every type inhabited (`⋆ : 𝟎` via `𝟏 ≅ 𝟎`, then
`exfalso_A ⋆ : A`) and all elements of a proposition equal.

- **Why a rule.** Previously this followed from the ghost material:
  `ℙ` is ghost, so `P ≡ Q : ℙ` under `¶_e` by Ghost-Irr, and
  Decode-Eq-Erased gives `P ≅ Q` under `¶`. Without ghosts nothing gives
  it, yet the core needs it: `⋆ : 𝟎` under `¶` is what makes
  `box(u ⋆) : ○ℙ` well typed (the ♭-funext refutation, §12.3), creates
  the error points of `○`, and shows `¶` is semantically false.
- **Type equality only.** The codes stay distinct: `¶ ⊬ 𝟏 ≡ 𝟎 : ℙ`.
  A code-level version `¶ ⊢ P ≡ Q : ℙ` would be **inconsistent**: it
  would hold in `Γ, 🔒♯, ¶`, then Eq-Contracted♯ gives
  `Γ, 🔒♯ ⊢ 𝟏 ≡ 𝟎 : ℙ` and Eq-Structural `Γ ⊢ 𝟏 ≡ 𝟎 : ℙ`, so
  `𝟏 ≅ 𝟎` and `⋆ : 𝟎` with no phase. Type equality has no
  Eq-Contracted♯/Eq-Structural, so it cannot escape the lock this way.
  The same holds for ∀'s formation premise (§5).
- **Reaching inside type formers (resolved, §9).** Earlier there were
  no type-level congruence rules, so Prop-Collapse did not propagate
  under Σ, Π, … and the core was weak: ∀'s formation premise held
  essentially only for `T` not mentioning `i` and for `T` a proposition,
  and the non-conservativity example needed ghosts. With the type-level
  congruences of §9: (a) in the core, ∀'s formation premise holds
  whenever `i` occurs in `T` only inside propositions (e.g. vectors
  built from lists, §10), not only for `T` not mentioning `i` or `T` a
  proposition; it still fails when `i` occurs in relevant data, e.g.
  `Id_ℕ(i, 0)`; (b) the non-conservativity example
  (`B₁ = Σ(z:Bool).𝟏`, `B₂ = Σ(z:Bool).(𝟏∧𝟏)`) works in the core:
  `B₁ ≅ B₂` under ¶ by Σ-Cong + Prop-Collapse. This example only
  shows non-conservativity over MLTT+SProp *without* funext (it is an
  instance of funext); the intended conjecture, conservativity of
  SepTT+funext over MLTT+SProp+funext, has no known counterexample
  (paper §5.2 "Conservativity").
- **Soundness (structural model).** In phase c type equality is
  equality of erased codes, and every proposition's erased code is `⋆`.
- In the ghost extension Prop-Collapse is derivable (as above).

## 5. The general ∀ (intersection over an index of any sort)

```
 Γ ⊢ I type    Γ, i:I ⊢ T type    Γ, i:I, j:I, 🔒♯, ¶ ⊢ T ≅ T[j/i]
───────────────────────────────────────────────────────────────── ∀-Form
 Γ ⊢ ∀(i:I).T type          (sort of T; level max of both, as for Π)

 Γ, i:I ⊢ u : T    Γ, i:I, j:I, 🔒♯, ¶ ⊢ u ≡ u[j/i] : T
──────────────────────────────────────────────────────── ∀-Intro
 Γ ⊢ Λi.u : ∀(i:I).T

 Γ ⊢ g : ∀(i:I).T    Γ ⊢ a : I
─────────────────────────────── ∀-Elim
 Γ ⊢ g • a : T[a/i]

 (Λi.u) • a ≡ u[a/i] : T[a/i]                               ∀-β
 Γ, i:I ⊢ g • i ≡ h • i : T  ⟹  g ≡ h : ∀(i:I).T            ∀-η
 Γ, 🔒♯, ¶ ⊢ g : ∀(i:I).T    Γ, 🔒♯, ¶ ⊢ a : I    Γ, 🔒♯, ¶ ⊢ b : I
 ⟹ Γ, 🔒♯, ¶ ⊢ g • a ≡ g • b : T[a/i]                       ∀-Irr
```

- The family must be constant under ¶ **behind ♯**: all `T(i)` share
  one structural carrier and differ only in validity.
- **The formation premise must be a type equality.** A code-level
  `Γ, i, j, 🔒♯, ¶ ⊢ T ≡ T[j/i] : 𝕃` would escape the lock by
  Eq-Contracted♯ and Eq-Structural and force `Γ, i, j ⊢ T ≡ T[j/i]`:
  a literally constant family.
- **∀-Irr lives in the locked, contracted context** `Γ, 🔒♯, ¶` (decided;
  replaces an earlier version with an extra `T[a/i] ≅ T[b/i]` premise).
  There the conclusion is well typed: weaken the formation premise to
  `Γ, 🔒♯, ¶`; the repeated lock and phase collapse (♯ idempotent, ¶
  already holds), so instantiating `i, j := a, b` gives
  `T[a/i] ≅ T[b/i]` in `Γ, 🔒♯, ¶`. Whenever `g • a` and `g • b` are
  typed at the same type outside the lock, Eq-Contracted♯ and
  Eq-Structural give the unlocked `Γ ⊢ g • a ≡ g • b`. (Removing the
  lock from a *type* equality is not a rule; a naive induction fails at
  TyEq-Trans, whose middle type may exist only under the lock.)
- **Soundness is a coherence property.** Membership is attached to a
  genuine element (`Λi.u` has one structure, that of `u`, the same at
  every index; `g • a` only asserts that this element is valid at `a`).
  The family being constant under ¶ behind ♯ means all the `T(i)` share
  one structural carrier, so the intersection is a subobject of it.
- **Structural model.** Erased/contracted layers of `∀(i:I).T` are those
  of `T` at the index's default element `(ε_e, ε_c)` (from the error
  points: `(e₀, c₀ e₀)` relevant, `(⋆, c₀)` ghost, `(⋆, ⋆)` prop);
  validity is a Π over the index's three components:
  `⟦Λi.u⟧ = (u_e[ε], u_c[ε], λ a c v. u_v[a,c,v])`,
  `⟦g • t⟧ = (g_e, g_c, g_v t_e t_c t_v)`. This is what the Coq
  translation is being changed to.
- In the core, for a family of propositions `P(i)`, `∀(i:I).P` and
  `Π(i:I).P` are logically equivalent.

## 6. ∀ and extension types: two pullbacks of η

Both are pullbacks of the unit `η : A → ○A`:

```
{A | ¶ ↪ a}   ≅ 1 ×_{○A} A                       along box a : 1 → ○A
∀(i:I).T      ≅ ○T₀ ×_{Π(i:I).○T} Π(i:I).T       along δ : ○T₀ → Π(i:I).○T, δ t = λi.t
```

(`○Π(i:I).T ≅ Π(i:I).○T`; `T₀` is the common carrier.)

|                 | extension type            | ∀                               |
|-----------------|---------------------------|---------------------------------|
| boundary        | a point (external)        | the diagonal (internal)         |
| sort            | prop (`𝕂(¶)`): η mono, so a pullback along a point is subterminal | sort of `T` |
| restriction     | boundary natural (closed lock, §12) | family constant under 🔒♯, ¶ |
| intro premise   | `Γ, 🔒♯, ¶ ⊢ a ≡ b : A`    | `Γ, i, j, 🔒♯, ¶ ⊢ u ≡ u[j/i] : T` |

The intro premises have the same shape: the element agrees structurally
with its boundary under ¶. An extension type's boundary is an external
point, so a family of extension types over the point's parameters
observes its structure (hence naturality, §12.2; formerly crispness).
∀'s boundary is internal, so the only family involved is `i ↦ T(i)` and
constancy suffices.

## 7. ∀ over a ghost index (ghost extension)

*Superseded (8 Dec 2026): holds in `SepTT_𝔾` only. In SepTT,
shape-constancy of an abstract family comes from `Param-Irr`
(`param-types.md` §2).*

For `I : 𝔾_m`, in `Δ := Γ, i:I, j:I, 🔒♯, ¶`: `Δ, ¶_e ⊢ i ≡ j` (Ghost-Irr),
so `Δ, ¶_e ⊢ T ≡ T[j/i] : 𝕃` by congruence, and Decode-Eq-Erased gives
`Δ ⊢ T ≅ T[j/i]`. So the formation premise is derivable and we recover
the previous ∀ (`∀-Form` with only `I : 𝔾`, `T : 𝕃`; same intro
premise). Likewise `T[a/i] ≅ T[b/i]` holds under ¶ without the lock,
so ∀-Irr and Eq-Contracted equate any two instances outright.

Open claim (not a theorem; future work at most): ∀ over a relevant
index `I` may be reducible to ∀ over `●_e I` via `letbox`.

## 8. Why ∀ needs the constancy premise: unrestricted glue

Semantically ∀ glues a raw part (the common structure of the `T(i)`,
visible under ¶) to a validity predicate (membership in every `T(i)`).
An unrestricted fracture/glue former `Glue(X; r.P)` — arbitrary raw part
`X`, arbitrary validity family `r.P` over it, no constancy condition —
is unsound. Informally: unrestricted, every type is the glue of its open
part and the fibres of `η : A → ○A`; for `A := ℙ` the fibre over an
*ordinary* `r : ○ℙ` is `{ℙ | ¶ ↪ unbox r}`, an extension type whose
boundary uses `r` relevantly (rejected by the closed lock). So there is
a family `P` with
`P(box(h ⋆)) = T(h) := {ℙ | ¶ ↪ h ⋆}`, which refutes funext
(`flat-sharp.md` §2, paper §2.8). The same freedom makes ∀ derivable as
`Σ(r : ○T₀). Π(i:I). {T | ¶ ↪ unbox r}` with ordinary `r` (the "old
encoding"), and that encoding refutes funext (§12.4). ∀ is the restriction in which the raw part is determined by
the family itself and is constant under ¶ behind ♯: validity varies
with `i`, structure does not.

(This argument is stated informally in the paper too; a precise
statement of the glue former and of the fracture property for SepTT has
not been written down.)

## 9. Type-level congruences (core)

One rule per type former, concluding a **type** equality `≅`. Premises:
type equalities for type arguments (in the extended context under a
binder, or in the modified context of the formation rule), term
equalities for term arguments. Both sides assumed well formed.

```
 Γ ⊢ A ≅ A'   Γ, x:A ⊢ B ≅ B'          ⟹ Γ ⊢ Π(x:A).B ≅ Π(x:A').B'      (likewise Σ)
 Γ ⊢ A ≅ A'   Γ ⊢ B ≅ B'               ⟹ Γ ⊢ A + B ≅ A' + B'
 Γ ⊢ A ≅ A'   Γ ⊢ a ≡ a' : A   Γ ⊢ b ≡ b' : A
                                       ⟹ Γ ⊢ Id_A(a,b) ≅ Id_A'(a',b')
 Γ, ¶_P ⊢ A ≅ A'                       ⟹ Γ ⊢ ○_P A ≅ ○_P A'
 Γ ⊢ A ≅ A'                            ⟹ Γ ⊢ ●_P A ≅ ●_P A'
 Γ, 🔒♭ ⊢ A ≅ A'                        ⟹ Γ ⊢ ♭A ≅ ♭A'
 Γ ⊢ A ≅ A'                            ⟹ Γ ⊢ ♯A ≅ ♯A'
 Γ, 🔒♭ ⊢ A ≅ A'   Γ, 🔒♭, ¶_P ⊢ a ≡ a' : A
                                       ⟹ Γ ⊢ {A | ¶_P ↪ a} ≅ {A' | ¶_P ↪ a'}
 Γ ⊢ I ≅ I'   Γ, i:I ⊢ T ≅ T'   Γ, i:I, j:I, 🔒♯, ¶ ⊢ T ≅ T[j/i]
                                       ⟹ Γ ⊢ ∀(i:I).T ≅ ∀(i:I').T'
```

(The constancy premise for `T'` follows from that for `T` and `T ≅ T'`.)

- **Why.** Prop-Collapse is a type-level equation; without congruences
  it cannot reach inside type formers. Under ¶ types are to be compared
  with all propositions identified, e.g. `Σ(l:L).P ≅ Σ(l:L).Q` under ¶
  for any families of propositions `P`, `Q`.
- **Analogue of Decode-Eq-Erased.** In the ghost extension types are
  compared through their codes under ¶ₑ, where codes of propositions are
  equal and ordinary (code) congruence applies. The type-level
  congruences are the core's analogue.
- **Type-level only.** There is no type-level Eq-Structural or
  Eq-Contracted♯, so a type equality obtained in `Γ, 🔒♯, ¶` (by
  Prop-Collapse and congruence) never escapes the lock. A code-level
  version would be inconsistent, as for Prop-Collapse:
  `Σ(z:Bool).𝟏 ≡ Σ(z:Bool).𝟎 : 𝕋₀` in `Γ, 🔒♯, ¶` would escape to `Γ`,
  giving `(true, ⋆) : Σ(z:Bool).𝟎`.
- **Soundness (structural model).** Phase c: type equality is equality
  of erased codes, and a former's erased code is built from the erased
  codes of its type arguments and erased components of its term
  arguments (∀: at the index's default element). Phase v: type equality
  is code equality, and each premise equates exactly the layers the
  former's code reads (only e/c for arguments under ¶, as in ○ and Ext).
  So each rule is target congruence.
- **Mechanisation.** To be added on the Coq side; the paper has
  `\todo{Coq: type-level congruences}` in the mechanisation section.
  The normalisation/decidability proof will also need them (the
  contracted logical relation recovers ∀'s constancy "by inversion,
  using Prop-Collapse when the codomain is a proposition"; with
  congruences, inversion must go through them).

## 10. Guiding example: cons commutes with transport (paper §2.6)

`ℕ`, `List` assumed as usual inductive types; `‖B‖ := ●B` (truncation
into ℙ).

```
Vec A n := Σ(l : List A). ‖len l = n‖
Γ := A : 𝒰, n m : ℕ, e : n = m, x : A, v : Vec A n,
     c : ∀(k:ℕ). A → Vec A k → Vec A (S k)
tr_e w := J_{y.y'.p. Vec A y → Vec A y'}(z. λw.w, n, m, e) w
L := tr_{ap S e}(c • n x v)        (cons, then transport)
R := c • m x (tr_e v)              (transport, then cons)
```

Both `: Vec A (S m)`. Goal: `Γ ⊢ L ≡ R`, because the ℕ parameter of `c`
is irrelevant. The cons function is a ∀ over the length (a *relevant*
index, no ghosts); the example abstracts over it (`c` is a variable).

(i) **`c`'s type is well formed.** In `Γ₀, k, k', 🔒♯, ¶`
(`Γ₀ = A : 𝒰`): under `l : List A`, `‖len l = k‖ ≅ ‖len l = k'‖` by
Prop-Collapse, so `Vec A k ≅ Vec A k'` by Σ-Cong, likewise at `S k`,
`S k'`, and Π-Cong gives
`(A → Vec A k → Vec A (S k)) ≅ (A → Vec A k' → Vec A (S k'))`.
An actual cons is an element:
`cons := Λk. λx. λ(v : Vec A k). (x :: π₁ v, p_k)` with
`p_k : ‖len (x :: π₁ v) = S k‖` from `π₂ v` (●-elim into ℙ, `ap S`).
∀-Intro premise: by Π-η and Π-β (v : Vec A k' by conversion) reduce to
`(x :: π₁ v, p_k) ≡ (x :: π₁ v, p_{k'})`; first components identical;
second ones inhabit propositions equal as types by Prop-Collapse, so by
conversion one proposition, equal by Prop-Irr. (Using η avoids needing
the λ-congruence to compare the annotations `Vec A k`, `Vec A k'`.)

(ii) **Reduce to the contracted phase.** `L`, `R` typed in `Γ`, hence in
`Γ, 🔒♯`. Eq-Structural then Eq-Contracted♯: it suffices to show
`Δ ⊢ L ≡ R`, `Δ := Γ, 🔒♯, ¶`. In `Δ`, `Vec A n ≅ Vec A m`.

(iii) **The length is irrelevant.** In `Δ`, ∀-Irr: `c • m ≡ c • n`, so
`R ≡ c • n x (tr_e v)` (well typed in `Δ` by conversion).

(iv) **What remains.** `Δ ⊢ tr_{ap S e}(c • n x v) ≡ c • n x (tr_e v)`.
With `c` abstract this needs transport along `e` to be the identity in
`Δ`. Types are equal there, but `J` along the variable `e` is stuck, and
Prop-Irr doesn't apply (Id is relevant). **SepTT as presented does not
provide this.**

**Resolved in §12.7** (the text below is the earlier future-work
sketch, kept for the reasoning). Transport
along a *type of equalities between two types* which is known, as an
extension type with boundary under ¶, to be refl under the contraction.
In `Δ` such an equality reduces to refl (Ext-Irr) and the transport
computes away, so it disappears when comparing terms.
Subtlety: refl as boundary of an extension type of the identity type on
**codes**, `{Id_𝒰(Vec A n, Vec A m) | ¶ ↪ refl}`, would need
`Vec A n ≡ Vec A m : 𝒰` under ¶, which is inconsistent (only the type
equality `Vec A n ≅ Vec A m` holds). So the type of equalities must
compare *types*, not codes. The answer (§12.6–12.7): use `¶_e` instead of
`¶`, where the *codes* `Vec A n`, `Vec A m` are equal, and closed-lock
extension types, which allow ordinary `A`, `n`, `m` in `refl`'s
annotation.

## 11. Rejected: J-regularity / "J-Structural"

Proposed rule: `Γ, 🔒♯, ¶ ⊢ J(B; d; e) ≡ d` whenever
`B[a, refl] ≅ B[b, e]` as types (i.e. transport along any path is the
identity in the locked contracted context when the motive is constant
there). This would close step (iv) of §10 directly.

**Rejected**: the current syntactic model cannot validate it. Under ¶,
`J` is interpreted by cases on the *erased* path (`idval q` → transport
along `q`; `iderr` → the default element of the motive), so for a
variable path its contracted layer is a stuck case, not `d`; and the
target MLTT has no regularity (transport along a path in a constant
family is not judgementally the identity). Not to be presented in the
paper.

## 12. Extension types: closed lock, naturality; H primitive (superseded by §13)

> **Superseded.** Extension types are no longer part of SepTT (§13).
> H primitive at ♭-types, the H-based funext refutation (§12.3) and
> the ∀-encoding counterexample (§12.4) are kept; the rest of this
> section is history.

> See `extension-types-fibrancy.md` for the precise model-level account
> (worlds, the lock as a functor, ¶ free in 𝕊 but not in 𝔼, fibrancy
> condition (F)) and a proposed relaxed formation rule replacing the
> closed lock below.

### 12.1 Keep ♭, ♯ and H

♭/♯ stay. They are what make Eq-Contracted♯ and its propositional
counterpart H safe: Eq-Contracted♯ is judgemental, H is the same
principle for structural identity types `Id(♭A, a♭, b♭)`. A principle
holding only for judgemental equality and failing propositionally would
be suspicious; with ♭ it holds for both, for *structural* equality.
H stays a **primitive rule** at ♭-types.

**Rejected: dropping ♭/♯.** Considered and rejected for that reason:
they are what make Eq-Contracted♯ and H work. Without the ♯-lock,
Eq-Contracted itself would have to be a rule (unsound in a reading
whose unlocked equality is observational, where every equation holds
under the false ¶);
without ♭ there is no safe place to state H (at `A` itself it
identifies all elements, since `Id(○A, …)` is observationally trivial).

### 12.2 Closed-lock extension types; the naturality criterion

```
 Γ ⊢ A : K_i     Γ, 🔒●_P, ¶_P ⊢ a : A
─────────────────────────────────────── Ext-Form
 Γ ⊢ {A | ¶_P ↪ a} : 𝕂(¶_P)_i

 x : X usable in Γ                      (Δ: variables, restrictions)
──────────────────────────────── Var-Closed
 Γ, 🔒●_P, Δ ⊢ box_●(x) : ●_P X
```

- `A` is formed in `Γ`: ordinary variables freely (type families
  transport fine).
- The boundary is checked behind the **closed lock** `🔒●_P` then `¶_P`:
  variables of `Γ` (ordinary *and crisp*, no exception) are usable only
  as `box_●(x) : ●_P X`, or in **annotation positions** (type
  information erased in every layer, e.g. `refl`'s annotation; the type
  of the boundary itself is formed in `Γ`). **Open point:** the precise
  formulation of "annotation positions".
- Lock weakening: `Γ, 🔒●_P ⊢ J ⟹ Γ ⊢ J` (Var-Closed read as ●-Intro).
- Ext-Intro/Ext-β keep the structural premise `Γ, 🔒♯, ¶_P ⊢ a ≡ b`.
  Ext-Cong: `Γ ⊢ A ≅ A'`, `Γ, 🔒●_P, ¶_P ⊢ a ≡ a' : A`.

**Naturality of the boundary (rationale).** Ext-Irr + Eq-Contracted♯ +
Eq-Structural make the boundary a judgemental fact about every element
(`outS s ≡ a`, out of the phase whenever both sides are typed there);
J makes `outS` commute with transport. So in a family
`x ↦ {A(x) | ¶ ↪ a(x)}`, transport along any path in the parameters
must carry `a(x)` to `a(x')`. Transport changes only validity, so it
suffices that the boundary's structure is constant under `¶_P` in the
ordinary variables. `●_P X` is contractible under `¶_P` (and `●_P`
eliminates only into `𝕂(¶_P)`, whose elements have no structure
there), so anything built from `●_P`-wrapped variables is constant;
annotations carry no structure. Crispness met this vacuously (J never
transports over crisp variables). This is a design criterion, not a
theorem: the structural model does not need it; a setoid model
would have to validate it.

Checks:
- `T(h) := {ℙ | ¶ ↪ h ⋆}`, ordinary `h : 𝟎 → ℙ`: **rejected** in the
  core (`●` eliminates only into propositions, not into the universe ℙ).
- `{ℙ | ¶_e ↪ let box k = box_e h in k ⋆}`: **formable** (`●_e`
  eliminates into ghost data, ℙ is ghost) but **harmless** (all codes of
  propositions are equal under `¶_e` by Ghost-Irr; no Eq-Contracted for
  `¶_e`).
- The ∀-encoding (§12.4): **rejected** (`unbox r` is relevant data).
- `{Id_A(a,b) | ¶_P ↪ refl_a}` for ordinary `A, a, b` with
  `Γ, ¶_P ⊢ a ≡ b`: **formable** (variables only in refl's annotation).

**Crisp boundaries are neither derivable nor needed.** Not derivable:
a crisp `u` used relevantly (`unbox u`) cannot be put under `●` (the
only comparison map `♭A → ●♭A` wraps rather than unwraps), and forming
the type under `🔒♭` makes the crisp variables ordinary, which the
closed lock hides again. Not needed: their two uses were deriving H
(now primitive) and refuting structural funext (now via H, §12.3).
The paper keeps the derivation as a remark ("in a system with crisp
extension types, H is derivable"), mechanised for the previous crisp
rules (`HDerivation.v`, `ty_Hterm`).

### 12.3 Structural funext refuted via H (paper Theorem "funext")

`e : Id(♭(𝟎→ℙ), f♭, g♭)`, `f = λx.𝟏`, `g = λx.𝟎`.
- `φ : ♭(𝟎→ℙ) → ♭○ℙ`, `φ z := let u♭ = z in (box(u ⋆))♭` (u crisp;
  `⋆ : 𝟎` under ¶ by Prop-Collapse).
- β: `φ(f♭) ≡ (box 𝟏)♭`, `φ(g♭) ≡ (box 𝟎)♭`, so
  `ap φ e : Id(♭○ℙ, (box 𝟏)♭, (box 𝟎)♭)`.
- H: `Id(♭ℙ, 𝟏♭, 𝟎♭)`; counit: `Id(ℙ, 𝟏, 𝟎)`; transport `⋆ : 𝟏` to `𝟎`.

No extension types involved. For an ordinary `p : Id(𝟎→ℙ, f, g)`
there is no such argument (φ needs crisp input, H needs ♭-types).
The mechanised version (`FunextDerivation.v`, `flat_funext_refuted`) is
still the old one via crisp extension types; `\todo{Coq: funext
refutation via H}`.

### 12.4 The ∀-encoding refutes funext (paper §2.5, Proposition)

`∀(x:A).B := Σ(r : ○B₀). Π(x:A). {B | ¶ ↪ unbox r}` is inconsistent
with funext. `A = 𝟏`, `B = Bool`, `w = (box true, λx. inS true)`.
`Φ : (𝟎 → ○Bool) → ○Bool`, `Φ k := box(unbox(k ⋆))` (`⋆ : 𝟎` under ¶).
Funext identifies `λ_. box true` and `λ_. box false` (exfalso), so
`ap Φ` gives `α : box true = box false` in `○Bool`. Transport `π₂ w`
along `α` in `r ↦ Π x. {Bool | ¶ ↪ unbox r}` to get `c`. In
`Γ, 🔒♯, ¶`, Ext-Irr: `outS(c ⋆) ≡ unbox(box false) ≡ false`;
Eq-Contracted♯ + Eq-Structural: `outS(c ⋆) ≡ false` in Γ. But `outS`
commutes with transport (J on α): `outS(c ⋆) = outS(inS true) ≡ true`.
So `true = false`. **No restriction admitting that encoding is
funext-safe.** ∀ (internal boundary: pullback along the diagonal) stays
primitive; extension types are pullbacks along a point (external
boundary).

### 12.5 What the structural model says (paper §4)

Locks are erased in the translation (`ctxE/ctxC/ctxV (elock _ :: G) =
… G` in `SoundBase.v`), so the old `🔒♭` in Ext-Form's premises was
never used for soundness; the closed lock is erased the same way,
Var-Closed is ●-Intro on a variable, and closed-lock Ext-Form/Ext-Cong
are instances of the existing cases (`SoundMod.v`). The restriction is
for funext-compatibility (§12.2), pending a setoid model. Coq
still has crisp ext types: `\todo{Coq: closed-lock ext types}`.

### 12.6 Ext-Irr for identity types under ¶; the type of type equalities

```
 Γ ⊢ ¶     Γ ⊢ r : {Id_A(a,b) | ¶_e ↪ refl_a}
─────────────────────────────────────────────── Ext-Irr-Id
 Γ ⊢ outS_e r ≡ refl_a : Id_A(a,b)
```

- Mirrors H_e (which holds under ¶ because identity types have trivial
  contracted data). `refl_a : Id_A(a,b)` under ¶ since types are
  compared through codes under `¶_e` (Decode-Eq-Erased).
- Soundness in the translation (`Translation.v`): phase e = Ext-Irr.
  Phase c: `E(toutS Pe b r) = E b = E refl = inl refl` (outS carries its
  boundary; refl's translation ignores its annotation);
  `C(toutS Pe b r) = C r : 𝟏` (Id's contracted family is `λ_. 𝟏`), equal
  to `C refl = tt` by unit-η. Not yet in Coq: `\todo{Coq: Ext-Irr for Id
  under ¶}`.
- Consequence via Eq-Contracted: if `refl_a : Id_A(a,b)` is typable
  without any phase (i.e. `a ≡ b`), then `outS_e r ≡ refl_a` outright:
  a K-like judgemental principle, but only for paths in this extension
  type (valid in the model; not UIP).

**Type of type equalities.**
`R(X, Y) := {Id_𝒰(X, Y) | ¶_e ↪ refl_X}` (paper: `𝓡(X, Y)`), formable
for ordinary `X, Y : 𝒰` with `Γ, ¶_e ⊢ X ≡ Y : 𝒰`. Needs the ghost
extension: ℙ is ghost, so codes of propositions collapse under `¶_e`,
and `Vec A n ≡ Vec A m : 𝒰` there (under ¶ only `≅`, and code equality
under ¶ would be inconsistent).

### 12.7 The vector example, completed (paper §2.6 (iv))

```
r_p     := J_{y.y'.q. R(Vec A y, Vec A y')}(z. inS_e refl, a, b, p)
                                        : R(Vec A a, Vec A b)
coe_q w := J_{Y.Y'.q. Y → Y'}(Z. λw.w, X₀, X₁, q) w      (q : Id_𝒰(X₀,X₁))
tr_p w  := coe_{outS_e r_p} w
```

The motive of `r_p` is a family of closed-lock extension types over
ordinary `y, y'`: legitimate because the boundary is natural. So
transport is coercion along a type equality built from `e`, not J on
`e` in the family `Vec A`.

Proof of `Γ ⊢ L ≡ R`: Eq-Structural + Eq-Contracted♯ reduce to
`Δ = Γ, 🔒♯, ¶`. In Δ: `outS_e r_p ≡ refl` (Ext-Irr-Id); the coercion is
`J(…; refl)` with `refl : Id_𝒰(Vec A a, Vec A b)` in Δ and
`Δ, ¶_e ⊢ Vec A a ≡ Vec A b`, so Id-β-Erased gives `tr_p w ≡ w`;
∀-Irr gives `c • m ≡ c • n`; so `L ≡ c • n x v ≡ R`. Uses the ghost
extension (¶_e).

## 13. Extension types dropped; ∀, ∃, coe; shape-irrelevance (decided, 6 Dec 2026)

Rationale and details: `extension-types-fibrancy.md` (two-world model,
fibrancy, condition (F)) and `structure-sharing-formers.md` (●ₑ claim,
setoid model with casts by shape, hyperdoctrine).

### 13.1 Decisions

- **Extension types are dropped completely**: Ext-Form/Intro/Elim/β/η/Irr,
  the closed lock and Var-Closed, R(X, Y) (type of type equalities),
  Ext-Irr-Id, Ext-Cong, the "two pullbacks of the unit" comparison (§6),
  and crisp boundaries as a feature. The paper keeps a section "Why not
  extension types": the boundary is a raw section chosen under ¶, where
  fibrancy is vacuous; the strict fibre is fibrant only under (F); T(h)
  and the Σ(r : ○T₀) encoding of ∀ fail (F) and refute funext; no
  syntactic condition we know captures (F) well, and a fibrancy
  judgement would need 2LTT.
- **Three structure-sharing formers in the core**, each with premises
  behind 🔒♯;¶ that duplicate only their own bound variable:
  - ∀(i:I).T as before (indexed meet).
  - ∃(i:I).T (indexed join). Form: same constancy premise as ∀, sort of
    T at the max level. Intro `[a]t` (a is an annotation). Elim
    `open s as [i]x in c` with motive C over z : ∃ and body constancy
    `Γ,i,j,x:T,🔒♯,¶ ⊢ c ≡ c[j/i]`. β. ∃-Irr in Γ;🔒♯;¶:
    `[a]t ≡ [b]t`. No judgemental η (propositional via the dependent
    eliminator). ∃-Cong added to the type-level congruences.
    Example: ∃(n:ℕ).Vec A n is List A up to adding/dropping the proof.
  - coe: `e : Id_T(a,b)`, family k.P with
    `Γ,k,k′,🔒♯,¶ ⊢ P ≅ P[k′/k]`, `v : P[a]` ⟹ `coe^{k.P}_e v : P[b]`.
    coe-Irr in Γ;🔒♯;¶: `coe_e v ≡ v`. coe-β (`coe_refl v ≡ v`) is
    derivable (Eq-Contracted♯ + Eq-Structural).
- **Shape.** Type-level premises are about shape: `Γ;🔒♯;¶ ⊢ A ≅ B`.
  In the full system type equality under ¶ is code equality under ¶ₑ.
- **○ and ● stay primitive.** ○A is the top of a fibre and
  ∀(i:𝟎).A is also the top, but only semantically (box vs Λ differ).
  ●A is logically equivalent to ∃(a:A).𝟏, and ∃ over propositions to
  ●Σ; ● stays primitive because ●ₑ is (●ₑ keeps A's value as ghost data,
  which no union does).
- **Kept**: base, ¶, Prop-Irr, Prop-Collapse (type-level only), the
  type-level congruences, ○/●, ♭/♯ with Eq-Structural and
  Eq-Contracted♯, H primitive at ♭-types with H-β. The structural
  funext refutation is proved from H. The derivation of H from crisp
  extension types is now a historical remark (mechanised for the earlier
  rule set: `HDerivation`, `ty_Hterm`).
- **Vector example in the core.** `tr_p w := coe^{k.Vec A k}_p w`. Steps:
  shapes by Prop-Collapse + Σ-Cong (+ Π-Cong for c's type); reduce to
  Δ = Γ;🔒♯;¶; in Δ coe-Irr removes both coercions and ∀-Irr equates
  `c • m` and `c • n`; so L ≡ R. No ghosts, no ¶ₑ, no 𝓡/r_e.
- **Ghosts reframed.** Ghost types and ●ₑ internalise
  *shape-irrelevance* (values that cannot affect the shape of any type;
  ℙ is the quintessential ghost type), not runtime erasure. Their role
  is to make more families shape-constant, so more ∀/∃/coe instances
  are formable. Rules unchanged otherwise (¶ₑ, Ghost-Irr, Dummy,
  Decode-(Eq-)Erased, ○ₑ/●ₑ primitive, H_e, Id-β-Erased).
- **No erased-layer formers** (∀ₑ, ∃ₑ, coeₑ): coeₑ coincides with coe
  (type premises at ¶ and ¶ₑ are the same condition, and coe-Irr implies
  the weaker Irr); ∀ₑ/∃ₑ would be Π/Σ over ●ₑI.
- **The open claim of §7 is settled**
  (`structure-sharing-formers.md` §2): rewriting a shape-constant family
  over a relevant index as a family over ●ₑI is
  - not derivable as SepTT stands (counterexample `El(g • i)`, argument
    via normal forms, assuming normalisation);
  - derivable when the index occurs only in ghost-value positions
    (covers Vec);
  - semantically valid (structural and setoid models);
  - derivable with the additional rule ●ₑ-Elim-Shape (with β), sound in
    both models. The paper states it as an optional strengthening that
    is **not adopted** (decidability unchecked). *Superseded by §15:
    adopted as the elimination of ●ₑ.* The ghost-index ∀
    remains a special case of ∀.
- **Hyperdoctrine** (paper §2.8): fibres are complete lattices of fibrant
  validity structures on a shape; ∃ ⊣ weakening ⊣ ∀ along projections for
  shape-constant families with Beck–Chevalley; coe is Lawvere equality
  (substitution property; ∃_δ ⊣ δ*). Rules = adjunction data (Irr makes
  units/counits raw identities). Not Heyting: fibres are PER lattices,
  not distributive; Frobenius fails for the intrinsic meet (holds for
  context extension). Not covered: strict fibres (extension types),
  quotients, shape-varying families.
- **Setoid model** M_set (paper §4.6, "The setoid model"; formerly
  "observational model", M_obs; full construction on paper in
  `shape-transparency.md` §3): casts by recursion on
  shape, strict regularity; key lemma: transport in a shape-constant
  family acts only on validity; per-former Fib check, funext at 𝟎;
  Π(z:𝟎).El(F z) is not shape-constant, so not a counterexample.
  Side findings recorded in the paper: the soundness invariant for
  unlocked equality must be raw equality (fine, since every rule is
  lock-stable); M_set validates J-Structural (§11) but the structural
  model blocks it, and coe-Irr is the common fragment.

### 13.2 Rejected options

- **Closed lock (and the relaxed closed lock with discrete passage,
  `extension-types-fibrancy.md` §7)**: sufficient for (F) but misses
  singletons and needs a precise notion of annotation position.
- **A naturality/fibrancy judgement** on boundaries: would need a
  fibrant/non-fibrant distinction.
- **2LTT** (fibrant and non-fibrant types): avoided by the author.
- **Erased-layer primitives ∀ₑ, ∃ₑ, coeₑ**: not needed (13.1).
- **J-Structural** (§11): still rejected; coe-Irr replaces it.


## 14. Shape transparency (decided, 6 Dec 2026)

○ (contracted), ♭, ♯, ∀ and ∃ are fibre operations: under ¶ they are
the identity on types (type-level only, like Prop-Collapse; in the
ghost extension code-level under ¶ₑ), and under 🔒♯,¶ the destructor of
each negative former and the constructor of each positive former is
the identity. Consequences: judgemental ∃-η and ♭-η, ∀-Irr/∃-Irr
derivable, the hyperdoctrine holds syntactically. Code-level ST under ¶,
ST without ¶, and transparency of ○ₑ, ●, ●ₑ are inconsistent or unsound.
Details: `shape-transparency.md`; paper §2.8; Coq `ShapeTransparency.v`,
`SoundST.v`. M_set is rebuilt with inductive-recursive codes (the raw
triple version was not transitive).

## 15. Eliminating the closed modalities (decided, 7 Dec 2026)

The closed modalities eliminate under the same constancy discipline as
∃-Elim, ∀-Intro and coe, not under a restriction on the sort of the
motive.

- **●ₑ.** The rule formerly called the optional ●ₑ-Elim-Shape
  (`structure-sharing-formers.md` §2.5) is **adopted** as the primitive
  elimination of ●ₑ (paper: ●ₑ-Elim, Fig. "Closed modalities"): any
  motive, with the premise
  `Γ, i : I, j : I, 🔒♯, ¶ₑ ⊢ u ≡ u[j/i] : C[boxₑ i/y]`; β unchanged.
  Meaning: the erased layer of the result (its shape) does not depend
  on the ghost index; the body may use the index's contracted data,
  which is why the phase is ¶ₑ and not ¶. The old rule (ghost or
  proposition motive, no premise) is derivable: Ghost-Irr / Prop-Irr
  discharge the premise.
- **●.** (Revised 7 Dec 2026.) ● has the same constancy-style rule as
  primitive, so there is one ●_P-Elim for both phases P (paper:
  ●-Elim, Fig. "Closed modalities"): any motive, with the premise
  `Γ, i : I, j : I, 🔒♯, ¶_P ⊢ u ≡ u[j/i] : C[box_P i/y]`. At ¶ the
  premise says that the structure of the result (erased and contracted
  layers) does not depend on i. A propositional motive discharges it
  by Prop-Irr, so the old rule into propositions is derived. Under ¶,
  `letbox_c s in u ≡ u[a/i]` for any `a : A` (s ≡ box a by Prop-Irr,
  then β); normalisation uses it as a reduction in phases c and e,
  like `unpack`. The iso `●A ≅ ∃(a:A).⊤` is a consequence, in both
  directions: ●-Elim into ∃ and ∃-Elim into ●, round trips by
  Prop-Irr. The earlier derivation of the general eliminator through
  the iso is superseded.
- **Payoff.** Every family over a relevant index I that is
  shape-constant (or just constant under `🔒♯, ¶ₑ`) descends to a family
  over ●ₑI: `T' := El(letboxₑ z as boxₑ i in T)`, `T'[boxₑ i/z] ≅ T`,
  using the converse of Decode-Eq-Erased (now mechanised). So ∀ₑ/∃ₑ are
  Π/Σ over ●ₑI. The core still needs ∀/∃ over relevant indices: through
  ● the constancy premise is a code equation under `🔒♯, ¶`, which forces
  literal constancy.
- **Model.** Erased layer of `letboxₑ` = body at the default element
  (constant by the premise); contracted and validity layers from the
  scrutinee. For `letbox_c`: erased and contracted layers = body at the
  default element (constant by the premise in phase c); validity layer
  eliminates the SProp-squashed validity of the scrutinee.
  Normalisation: `letbox_P` reduces to the body at the default element
  in every phase where P holds (● in phases c and e, ●ₑ in phase e); in
  phase c `letboxₑ` is neutral, recording its motive sort.
  Decidability covers the premise.
- **Coq.** `ty_letbox`, `closed_beta`, `cong_letbox` (primitive,
  generic in P; `ty_letboxE` etc. merged into them);
  `ty_letbox_irr`, `closed_beta_irr`, `cong_letbox_irr` (old rules,
  derived, via `irrk P kC`); `cex`/`ty_cex`/`cex_beta` and
  `xce`/`ty_xce`/`xce_beta` (the iso, both directions);
  `closedE_descend`, `tyeq_code_pc`; `lbcst`, `lbcst_C`,
  `s_letboxc_V` (soundness), `r_letbox_st` (generic),
  `letbox_st`, `letbox_st_at`, `lbc_red`, `lbc_cst_body`, `f_letboxC`,
  `nfneC_letbox`. `tletbox` records its motive sort. Removed:
  `ty_letboxc`, `letboxc_beta`, `ty_letboxc_nd`, `letboxc_nd_beta`.

This supersedes the "not adopted" status in §13.1 and in
`structure-sharing-formers.md` §2.5.

## 16. Open questions and watch list (7 Dec 2026)

- **Canonicity with new propositions** (to do, after conservativity).
  Theorem to prove: closed axioms of propositional type that hold in a
  model with standard ℕ preserve canonicity at ℕ. Precedents: OTT
  (Altenkirch–McBride–Swierstra), TT^obs (Pujet–Tabareau), Felicissimo et
  al. LICS 2026, Danielsson 2026 (erased postulates). Would cover
  truncated funext, truncated propext, quotient equations as ‖[a]=[b]‖,
  excluded middle in ℙ.
- **Canonicity with axioms: first analysis (9 Dec 2026).** Axioms
  `ax_i : P_i` are context variables of propositional type, so
  normalisation in `Γ_ax` is the existing theorem. Equality at data
  types is decided under `¶` (Eq-Contracted), so canonicity means: the
  `¶`-normal form of a phase-0 `t : Bool` in `Γ_ax` is `true` or
  `false`.
  - **Relevant eliminations of proofs** are only `exfalso` and
    `letbox` (`●`). `‖−‖` eliminates into propositions only, and `J`
    and `coe` need relevant paths, which no prop-typed context provides.
  - Under `¶`, `letbox` reduces to its body at the error point
    (`r_letbox_st`). So the only stuck relevant `¶`-normal form is
    `exfalso(•)`. Under `¶` every proposition is inhabited, so
    `exfalso(•)` is typable there even in a consistent `Γ_ax`.
  - **The claim** is that a stuck `exfalso(•)` in the `¶`-normal form of
    a phase-0 term comes from a phase-0 proof of `⊥` in `Γ_ax`. It may
    pass through `letbox`. Example: `π : ●A` and `f : A → ⊥` give the
    body `exfalso(f x)`, and `●⊥ → ⊥` is derivable, as `letbox` into
    `⊥` with body `x`. If the claim holds, **consistency of `Γ_ax`
    alone suffices for canonicity at data types**, with no model needed.
  - **Proof shape:** a Kripke relation at phase 0 whose `Bool` clause
    is "`≡ true`, `≡ false`, or `Γ_ax, Δ ⊢ ⊥`". The `letbox` case uses
    the constancy premise, so the body's `¶`-normal form does not
    mention `x`. The relation must allow open contexts `Δ` of letbox
    binders (`x : A`, `A` relevant). Here "`⊢ ⊥`" must be read in
    `Γ_ax, Δ`, and `letbox` turns `x : A ⊢ ⊥` together with `π : ●A`
    into `⊥`.
- **Erased canonicity** (idea, with the above). Canonicity stated for
  the erased phase: for closed relevant t, the ¶ₑ normal form of t is
  canonical, with consistent ghost and propositional postulates. Type
  conversion is decided under ¶ₑ (Decode-Eq-Erased), where ghost terms
  are all equal (Ghost-Irr) and a stuck ●ₑ elimination reduces to its
  body at the default element, so such postulates cannot block
  conversion of types. Relevant *term* conversion is decided under
  🔒♯,¶, where ghost data is visible, so it can still be blocked.
- **Effectiveness of quotients by proof-relevant relations.** Watch for
  whether SepTT helps. Pujet (LC 2026) shows strict setoids lack it (the
  quotient forgets R's content); his ‖A‖ for an hProp A is our ♯A, and
  the identity ♯A → A for hProp A is sound in both models.
- **Discrete types, Id as a proposition, J at discrete types**
  (explored, 7 Dec 2026; not pursued). "Discrete" in the cohesive sense:
  semantic equality is structural (A ≅ ♭A); not decidable equality
  (♭(ℕ→ℕ) is discrete but undecidable; Fin n → ℕ is decidable but not
  discrete). Proposals considered: a sort "A discrete" with Id(A,a,b)
  equal to its truncation; J at discrete types reducing on convertible
  endpoints (rejected: reduction conditioned on conversion breaks with
  η); head-matching J (not useful: first-order data has decidable
  equality); motive-directed J and lift/ap at discrete function types
  (`discrete-lift.md`: neutral motives need OTT cast); pointwise coe
  over discrete indexes (essentially admissible without ♭). All the
  interesting cases are at ♭-function types; none was worth its cost.
- **Scoping "add any proposition"** (kept, part of the canonicity task).
  An axiom such as ‖Id(♭(ℕ→ℕ), (λx.0+x)♭, (λx.x)♭)‖ is consistent with
  set-based models (raw equality read extensionally) but would block
  computation if Id at discrete types were identified with its
  truncation. State the canonicity theorem for axioms valid in the
  canonicity model itself, where a closed identity at a discrete type
  holds iff its endpoints are convertible. Allows truncated funext,
  quotient equations, LEM in ℙ; excludes ♭-funext-style axioms.
  (Alternative: an operator deciding structural equality of ♭-values on
  closed normal forms, cf. Pujet's ELEM, LC 2026.)
- **Relation to OTT/HOTT** (explored, 7 Dec 2026; nothing adopted).
  SepTT already has OTT's irrelevant equality (●Id) and transp (coe, with
  definitional regularity, coherence and Irr). The gap is one primitive:
  OTT's cast from El A to El B along an equality of codes, computing by
  type structure. Cast is sound in M_set (cast by shape, (L4)), but even
  its same-shape fragment (premise `El A ≅ El B` under 🔒♯,¶, i.e. coe
  with the constancy premise only at the endpoints, `P = El`) refutes an
  instance of univalence (`Σb.P b` vs `Σb.Q b`, two
  contractible subtypes of Bool with equal shape) and needs K for codes in
  the structural model, so it stays outside the conservativity claim (paper §4.6, "Cast, and
  the gap to observational type theory"). The UIP in it is endpoint-only coercion over families whose raw data varies;
  core coe is endpoint-only only over shape-constant families, which vary
  in validity alone, so it is UIP-free. The restriction to discrete
  indexes (UIP-free) was considered and dropped: without ♭ it is
  essentially admissible from coe (a code equation under 🔒♯,¶ escapes to
  Γ, and first-order data can differ only at neutral positions).
- **UIP as discreteness of 𝒰** (explored, 7 Dec 2026; negative). In an
  observational system UIP ⟺ "𝒰 is a set" (equality of codes by
  constructors). Raw discreteness of 𝒰 conflicts with funext through ap
  of the Π-code former, `λF.⌜Π(z:𝟎).El(F z)⌝` at `λ_.ℕ`, `λ_.Bool`.
  Making code formers take their function components crisply avoids the
  conflict (no crisp J, ♭ does not preserve Id), and the ♯-transpose
  `λF.(Π̂ F)^♯ : (A→𝒰) → ♯𝒰` lets helpers be written on ordinary
  arguments, but decoding still needs the composite crisp, so codes for
  families over ordinary F are lost. Not pursued.

**Naming (9 Dec 2026).** Keep "SepTT" for now. IrrTT is already in
casual use elsewhere. A better name is to be found later.
