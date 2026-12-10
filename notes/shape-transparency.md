# Shape transparency, existentials, and the setoid model in full

Status: research note (6 Dec 2026; §3 extended and the model renamed
M_set, the setoid model, later the same day). It answers the author's three
questions: (1) shape transparency of the validity-only formers ○, ♭, ♯,
∀, ∃; (2) existentials (η, and the well-typedness of the ∃-Elim
premise); (3) the hyperdoctrine and M_set (full construction, ghost
layer, Frobenius, rule table). Background:
`structure-sharing-formers.md` (cited as SSF; §3 the model M_set, §4 the
hyperdoctrine), `extension-types-fibrancy.md` (the two-world reading),
paper §2.5–§2.9 and §4.6 ("The setoid model").

Naming (6 Dec 2026): the model of §3, formerly the "observational model"
M_obs, is the **setoid model** M_set. Types are partial setoids and Id
is their relation, so Id is extensional and funext holds; judgemental
equality stays structural, as in every model (`equality-reflection.md`).
Transport must be *regular* (the identity between fibres with the same
shape, hence the same raw carrier) because ∀, ∃ and coe share one raw
element between fibres; casting by shape, as in Altenkirch's setoid
model and TT^obs, is how we achieve it, not a requirement that SepTT be
observational.

Notation. `D := Γ, 🔒♯, ¶`. A *locked contracted context* is any
context that contains a ♯-lock and proves ¶ (for instance
`Γ, 🔒♯, ¶, x:A` or `Γ, ¶, 🔒♯`). "Raw" means "at every raw point,
invalid points included". `ε_I := exfalso_I(⋆)`, where `⋆ : 𝟏 ≅ 𝟎`
under ¶; so every type has an element in a context that proves ¶.

## 0. Verdicts

**No change to the rules of SepTT is forced.** Two existing texts are
wrong and are corrected here.

1. **M_set, as sketched, is not well defined** (paper §4, items 2 and 4
   of "Casts by shape"; SSF §3.2). There a raw code is an arbitrary
   triple (σ, V, ~), and the code relation "relates codes with matching
   heads and related components". But a triple has no heads or
   components beyond its shape. If the relation is instead read
   semantically ("the cast is a correspondence"), it is **not
   transitive**: §3.1 gives three codes A ∼ B ∼ C with A ≁ C. The fix is
   standard. Codes must be inductive-recursive trees whose PER is
   computed from their structure, with a *heterogeneous* relation
   ≈_{A,B}. §3 builds this in full and proves coherence of transport
   along chains by one induction (Fundamental Lemma, §3.4). This is a
   change to the model sketch, not to SepTT.
2. **Without shape transparency the syntactic fibre does not contain
   ∀ and ∃.** The syntactic fibre over X₀ is `{A | D ⊢ A ≅ X₀}` (paper
   §2.8 "Fibres"; SSF §4.1). No rule gives `D ⊢ ∀(i:I).T ≅ T[a/i]`. So
   ∀(i:I).T, ∃(i:I).T and ∀(i:𝟎).A do not lie in the syntactic fibre
   over the shape of T (or of A). In particular, SSF §4.4 claims that
   `w ↦ open w as [e]v in coe_e v` is ≤ syntactically because
   "open … ≡ v behind the lock and phase". That equation is not
   derivable. It is not even well typed: ∃(e:Id).φ(x) and φ(y) are
   not equal types in D. The semantic theorem (paper Thm.
   "Validity hyperdoctrine") is unaffected. Its syntactic reading
   ("the rules are the adjunction data") holds only with shape
   transparency. SSF §4.1 and §4.4 are corrected accordingly.

**Shape transparency (ST, question 1).** Recommended: adopt it in
the form of §1.1.

- **The rules.** ST consists of five *type-level* equations under ¶:
  `○A ≅ A`, `♭A ≅ A`, `♯A ≅ A`, `∀(i:I).T ≅ T[a/i]` and
  `∃(i:I).T ≅ T[a/i]`. It also has one term equation per former under
  🔒♯,¶. For the negative formers (○, ♯, ∀) the eliminator is the
  identity; for the positive formers (♭, ∃) the introduction form is.
  All other equations asked about are derivable (§1.6).
- **Soundness.** ST is sound in the structural (Coq) model, in the
  two-world reading, and in M_set once M_set's shape constructors
  ○σ, ♭σ, ♯σ are removed. Removing them is harmless (§1.2).
- **Dangers.** These are precisely what must *not* be added (§1.3):
  - **code-level** ST under ¶ is inconsistent, by two independent
    derivations (via Eq-Contracted♯/Eq-Structural, and via ○-η and
    H). ST must be type-level only, exactly like Prop-Collapse. In the
    ghost extension the right primitive is code-level ST under ¶ₑ,
    from which the type-level rules follow by Decode-Eq-Erased;
  - ST **without ¶** (e.g. in `Γ, 🔒♯` alone) is inconsistent for ○,
    ∀ and ∃, and refutes funext for ♭;
  - ○ₑ, ● and ●ₑ must not be transparent: they change the carrier.
- **What escapes the lock** (§1.4). Unlocked conversion is decided in D
  (Eq-Contracted is admissible), and in D every term is equal to its
  *shape erasure*. So the new unlocked equations are exactly
  `Γ ⊢ a ≡ b` with `|a| ≡ |b|` in D. Among them:
  - **full judgemental ∃-η**, including commuting conversions;
  - **full judgemental ♭-η**, including commuting conversions (the
    paper says ♭ has no η; that remark concerns a negative η, which
    does not exist);
  - **single-instance ∀-η**: `g•a ≡ h•a` for one `a : I` gives
    `g ≡ h`;
  - judgemental idempotence of ○, `○○A ≅ ○A`, and more generally
    `○A ≅ ○B` *in Γ* whenever A and B have the same shape.

  All of these hold raw in both models. None identifies anything that
  funext or H separates.
- **Interactions** (§1.5). There is no conflict with H, with "Id
  stays semantic under locks", with the ♭-funext refutation, with
  crispness, or with the ghost rules. Optionally, add H-Irr
  `D ⊢ H e ≡ e`. H is then a structural identity like coe.
  *(10 Dec 2026: superseded. H is now structural path induction, and
  H-Irr for its instance at `Id(♭A, a♭, y♭)` fails in M_set. See
  `h-induction.md`.)*
- **○ ≅ ∀(i:𝟎).A is still not internal** (§1.7). Only
  `∀(i:𝟎).A ≤ ○A` holds syntactically. The converse needs a rule
  "`e : 𝟎` proves ¶". That rule is sound in M_set but not in the
  structural model.
- **Fibrewise structure** (§1.8). With ST, ○, ♭ and ♯ are genuine
  operations on the syntactic fibre:
  - ○X₀ is a judgementally unique top;
  - ♯ is a closure operator;
  - ♭ is an interior operator on the crisp part;
  - ♭ ⊣ ♯ holds within the fibre (over the crisp part), with
    ♭♯ ≡ ♭ and ♯♭ ≡ ♯ up to the preorder;
  - ∀ and ∃ become genuine adjoints in the syntactic preorder: the
    constancy premises hold automatically for maps that are the
    identity in D.

**Existentials (question 2).**
- (a) With ST, ∃-η is judgemental (§2.1). Without ST, the natural way
  is ST for ∃ alone: `∃(i:I).T ≅ T[a/i]` under ¶ and `[a]t ≡ t` under
  🔒♯,¶. The alternative is primitive full η. Both are sound in both
  models.
- (b) The ∃-Elim constancy premise is well typed by the admissible
  *functionality* lemma (substitution of judgementally equal terms
  into types and terms), together with the lock/phase commutation the
  paper already uses (§2.2). No restatement is needed.

**Hyperdoctrine and M_set (question 3).**
- (a) M_set is built in full in §3: inductive-recursive codes,
  heterogeneous relation, and a Fundamental Lemma proving symmetry,
  transitivity and "cast is related" by one induction. Coherent round
  trips, composites, the equal-shapes lemma and the characterisation
  `a ≈_{A,B} b ⟺ cast a ~_B b` are corollaries. Strict regularity is a
  separate lemma about shapes. Every former is checked (§3.7); the
  routine cases of the Fundamental Lemma are written out too. The
  existence of the inductive-recursive hierarchy is sketched in §3.9,
  and W-types, with ℕ as the example, in §3.10. Mismatched heads under vacuous
  quantifiers are harmless because the heterogeneous relation there is
  vacuous.
- (b) The ghost layer is defined in §3.8. The core ghost rules are
  checked, and so are Π, Σ and + in all sort combinations, ghost Id/J,
  cumulativity and the embedding of the core ℙ (§3.8, "Further
  cases"). Inductive types in the ghost layer are not written out.
- (c) **Frobenius fails for SepTT-definable types.** §4 gives explicit
  ψ and φ on the shape Σ(Bool, 𝟙), built with ♭○Bool and ♯. The
  intrinsic meets involved are themselves definable. Frobenius does
  hold on domains (after ♯), and whenever ψ or φ is discrete.
- (d) §5 gives the updated rule/adjunction table. With ST both
  transposition bijections are judgemental, and units and counits are
  identities in D.

Still conjectural: see §6.

## 1. Shape transparency of the validity-only formers

### 1.1 The rules

```
ST-Ty   Γ ⊢ ¶        (type level only, like Prop-Collapse)
        Γ ⊢ ○A ≅ A      Γ ⊢ ♭A ≅ A      Γ ⊢ ♯A ≅ A
        Γ ⊢ ∀(i:I).T ≅ T[a/i]      Γ ⊢ ∃(i:I).T ≅ T[a/i]      (Γ ⊢ a : I)

ST-Tm   in a locked contracted context Δ:
        Δ ⊢ unbox r ≡ r : A          (Δ ⊢ r : ○A)                 ○   negative: destructor
        Δ ⊢ M_♯ ≡ M : A              (🔒♭Δ ⊢ M : ♯A)              ♯   negative: destructor
        Δ ⊢ g • a ≡ g : T[a/i]       (Δ ⊢ g : ∀(i:I).T, a : I)    ∀   negative: destructor
        Δ ⊢ a♭ ≡ a : ♭A              (🔒♭Δ ⊢ a : A)               ♭   positive: constructor
        Δ ⊢ [a]t ≡ t : ∃(i:I).T      (Δ ⊢ a : I, t : T[a/i])       ∃   positive: constructor
```

The two sides of each ST-Tm equation have the same type by ST-Ty.
coe already has Coe-Irr, which is of the same kind.

**The principle in one sentence.** Under ¶ each validity-only former
is the identity on types. Under 🔒♯,¶ the canonical map between the
former and its argument is the identity on terms. For a negative
former (○, ♯, ∀ all have η) that map is the destructor. For a positive
former (♭, ∃ have no η) it is the constructor. §1.6 derives the rest
from β and η.

**Ghost extension.** Replace ST-Ty by its code-level form under ¶ₑ:

```
ST-Code  Γ ⊢ ¶ₑ     Γ ⊢ F : κ     ⟹    Γ ⊢ F ≡ F₀ : κ
         (F, F₀) ∈ {(○A, A), (♭A, A), (♯A, A), (∀(i:I).T, T[a/i]), (∃(i:I).T, T[a/i])}
```

ST-Ty then follows by Decode-Eq-Erased. Apply ST-Code in `Γ, ¶ₑ` and
discharge to `Γ ⊢ ¶`. This is how Prop-Collapse becomes derivable from
Ghost-Irr at ℙ. It also keeps the converse of Decode-Eq-Erased (SSF
§2.5) admissible: every type equality under ¶ again has a code-level
counterpart under ¶ₑ.

**Lemma 0 (locks are invisible under ¶).** *Mechanised since:* `LocksPhase.v` (`locks_phase_flat`, `locks_phase_sharp`, `locks_phase_move`); its type instance below is the lemma `tyeq_unlock_phase`, not a rule. Let Δ ⊢ ¶. Then
`Δ, 🔒♭ ⊢ J ⟺ Δ ⊢ J ⟺ Δ, 🔒♯ ⊢ J`, up to the obvious exchange of
variables past locks.

The paper uses this when it says "the repeated lock and phase
collapse" (paragraph on ∀-Irr). The reason is as follows:
- in Δ every usable variable is crisply usable (Fig. "Crisp
  variables", rule `acc Γ x, Γ ⊢ ¶ ⟹ accc Γ x`), so neither lock hides
  anything;
- the remaining lock-sensitive rules (Eq-Structural, Eq-Contracted♯
  and the Irr rules) are closed under adding and removing a lock in a
  context that proves ¶, by induction on derivations with
  presuppositions.

The induction is only sketched here. The only non-obvious case is an
Irr rule, whose conclusion lives behind the lock. For example
`g•a ≡ g•b : T[a/i]` moves to an unlocked ¶-context by Eq-Structural,
once `T[a/i] ≅ T[b/i]` is available there. That type equality comes
from the IH applied to the formation premise of ∀. With ST-Ty it is
immediate, since `T[a/i] ≅ ∀ ≅ T[b/i]`. Lemma 0 is sound in both models
however it is stated: in a context with no valid points the locks
change nothing semantically. If the author prefers, add its
type-level instance as a rule:

```
TyEq-Unlock¶   Γ, 🔒♯, ¶ ⊢ A ≅ B   ⟹   Γ, ¶ ⊢ A ≅ B
```

Lemma 0 is needed (i) to type the derived rules for ♭ and ♯ (§1.6) and
(ii) to make ○X₀ the top of the syntactic fibre (§1.8).

### 1.2 Soundness

**Structural model** (paper §4). The judgements involved are in phase
c (or e), so only layers e and c are checked. The checks:
- ⟦♭A⟧ = ⟦♯A⟧ = ⟦A⟧ outright, and a♭, M_♯ are interpreted as a, M;
- ⟦○A⟧_e = A_e, so the erased codes agree. ⟦unbox r⟧ = (r_e, r_c);
- ⟦∀(i:I).T⟧_e = T_e[ε_e], and ⟦T[a/i]⟧_e = T_e[a_e]. These agree
  because the formation premise, interpreted in phase c with i and j
  free, makes T_e independent of i_e. ⟦g•a⟧ = (g_e, g_c);
- ∃ is the same: ⟦[a]t⟧ = (t_e, t_c, …);
- ST-Code under ¶ₑ checks layer e only, and the erased codes agree as
  above. Under ¶ (phase c) code equality also compares validity
  predicates, ⊤ for ○A against A_c. So code-level ST under ¶ fails in
  this model, as it must (§1.3).

**Two-world reading.**
- *ST-Ty.* Type equality in any context means equal raw carriers at
  every raw point, plus equal V and ~ at valid points (SSF §5.1). A
  context proving ¶ has no valid points. The carriers agree because
  ○, ♭ and ♯ "change equality, not data", and ∀ and ∃ live on the
  shared carrier of T.
- *ST-Tm.* These are 𝕊-judgements. Each side is literally the same raw
  map: box, unbox, ♭, ♯, the instantiation of ∀ and the packing of ∃
  are raw identities.

**M_set.** Type equality in a context proving ¶ is equality of shapes
at all raw points. M_set as sketched has the shape constructors ○σ, ♭σ
and ♯σ, and with them `♭A ≅ A` is false. **Remove them**: put
σ(○A) = σ(♭A) = σ(♯A) = σ(A). Nothing used them:
- their casts were "the cast of the underlying shape";
- codes with heads ○, ♭, ♯ are related only to codes with the same
  head (§3.3), so no cast between ○σ and σ is ever used;
- ∀ and ∃ already had no shape constructor (shape X = σ_{T(err)}).

All ST-Tm equations then hold raw, by the clauses of §3.7. Hence, by
the raw invariant, so do all their consequences, including the escapes
of §1.4.

### 1.3 What must not be added

**(D1) Code-level ST under ¶ is inconsistent.** Two derivations, each
using only ST at the code level and existing rules:
- *Escape.* `Γ,🔒♯,¶ ⊢ ○𝟎 ≡ 𝟎 : ℙ` has both sides typed in Γ. So
  Eq-Contracted♯ and Eq-Structural give `Γ ⊢ ○𝟎 ≡ 𝟎 : ℙ`. Hence
  `○𝟎 ≅ 𝟎`, and `box ⋆ : 𝟎` in the empty context.
- *Via ○-η and H, not using Eq-Contracted♯.* Code-level ST, even if
  stated only behind the lock, holds in `Γ, ¶` by Eq-Structural (both
  sides are codes typed there). Take the closed codes ○𝟎 and 𝟎 of ℙ.
  1. ○-η gives the unlocked equation `⊢ box⌜○𝟎⌝ ≡ box⌜𝟎⌝ : ○ℙ`, since
     the unboxes agree under ¶.
  2. The codes are closed, hence crisp. So `refl` inhabits
     `Id(♭○ℙ, (box⌜○𝟎⌝)♭, (box⌜𝟎⌝)♭)`.
  3. H gives `Id(♭ℙ, ⌜○𝟎⌝♭, ⌜𝟎⌝♭)`.
  4. The counit gives `Id(ℙ, ○𝟎, 𝟎)`.
  5. Transporting `box ⋆ : ○𝟎` along it gives an element of 𝟎.

  For ♭ the same steps give `Id(𝒰, ♭X, X)` for crisp X. This refutes
  funext via Theorem "funext" (paper §2.9.1). For ∀ use a code such as
  ∀(i:Bool).Σ(x:Bool).‖x = i‖, which is empty, and
  Σ(x:Bool).‖x = tt‖, which is inhabited.

So ST must be type-level only, exactly as Prop-Collapse is, and for the
same reason (paper §2.2: "a code-level version would be
inconsistent"). Under ¶ₑ the code-level form is safe: there is no
Eq-Contracted for ¶ₑ, and H-ₑ demands ¶ in its conclusion's context.
Applied in the setting of the H derivation, H-ₑ yields only
`Γ ⊢ ¶ ⊢ Id(𝒰, ○B, B)`. That is harmless, and sound in both models: in
phase c the erased components of the codes ⌜○B⌝ and ⌜B⌝ agree.

**(D2) ST without ¶ is inconsistent.** Suppose ST, type-level and
term-level, holds in `Γ, 🔒♯`.
The common trick: a closed term typed behind 🔒♯ becomes a closed
element via `(t♯)_♯`, since closed terms are crisp.
- **○.** `Γ,🔒♯ ⊢ box ⋆ : ○𝟎 ≅ 𝟎`, so `((box ⋆)♯)_♯ : 𝟎` is closed.
- **∀.** Take `g := Λ… : ∀(i:Bool).Σ(x:Bool).‖x = i‖`, inhabited behind
  the lock by `(tt, ⋆)` via `∀ ≅ T[tt]`. Then:
  - `g•tt` and `g•ff` have equal first components (∀-Irr, escaped);
  - the proofs make that component equal to both tt and ff.
- **∃.** `[ff](ff,⋆) : ∃(i:Bool).Σ(x).‖x = i‖ ≅ Σ(x).‖x = tt‖`, and
  `[ff](ff,⋆) ≡ (ff,⋆)`. So `snd` gives `‖ff = tt‖`; close it by the ♯
  trick.
- **♭.** With a closed funext axiom `p : Id(𝟎→ℙ, f, g)`, behind the lock
  `p : Id(♭(𝟎→ℙ), f♭, g♭)`. Then `(p♯)_♯` contradicts Theorem
  "funext".
- **♯.** Not inconsistent by these routes, but unsound in M_set:
  Id(♯A, x, y) and Id(A, x, y) differ in validity behind the lock.

This is exactly "Id stays semantic under locks" (SSF §1; paper §2.7).
Behind 🔒♯ *without* ¶ the validity structures of ♭A, A, ♯A and ○A
differ, and identity types see them.

**(D3) ○ₑ, ● and ●ₑ must not be transparent.**
- ○ₑA forgets the contracted carrier (structural model: its erased
  code has C = λ_.1; M_set: C ≡ {⋆}).
- ●A has shape 𝟙. Transparency would make `●A ≅ A`, hence, with
  Prop-Collapse, `A ≅ ●A ≅ ●B ≅ B` under ¶ for *all* A and B. Every
  family would then be shape-constant, and ∀(X:𝒰).El X would be
  formable, which has no shared carrier.
- ●ₑA has trivial erased layer.

The proposal already excludes all three.

### 1.4 What escapes the lock

The paper notes that Eq-Contracted is admissible. Together with lock
weakening this gives, for Γ ⊢ a, b : A:

```
Γ ⊢ a ≡ b : A    ⟺    D ⊢ a ≡ b : A .
```

So **unlocked conversion is entirely decided in D**, and ST changes it
only through D. Define the *shape erasure* |−| on terms:
- it is homomorphic on all formers except the following;
- |box a| = |unbox a| = |a♭| = |a♯| = |M_♯| = |a|;
- |let u♭ = t in b| = |b|[|t|/u];
- |Λi.u| = |u|[ε_I/i];
- |g•a| = |g|, |[a]t| = |t|;
- |open s as [i]x in c| = |c|[ε_I/i, |s|/x];
- |coe_e v| = |v|.

**Codes are left alone.** The code formers ○, ♭, ♯, ∀ and ∃, applied to
terms of a universe, are homomorphic under |−|. Erasing them would need
code-level ST in D, which is inconsistent (§1.3, D1). Type annotations
need no erasure: a term equation is checked at a type, and the type
side is handled by ST-Ty. For example, `|∀(i:I).T|` may be read as
T[ε_I/i] *as a type*.

**Lemma (erasure).** With ST, `D ⊢ a ≡ |a|` for every a typed in D.
Hence `Γ ⊢ a ≡ b ⟺ D ⊢ |a| ≡ |b|`.

*Proof.* By induction on a. Each clause is an ST-Tm equation, Coe-Irr,
or a derived rule of §1.6, instantiated at `ε_I`, which exists in D,
then closed under congruence. ∎

So the escapes are exactly the pairs of Γ-terms of a common Γ-type with
equal erasures. Notable instances (each sound raw in both models):

1. **Full ∃-η** (§2.1):
   `open s as [i]x in d[[i]x/z] ≡ d[s/z]`, for any `Γ, z:∃ ⊢ d : C`.
   In particular `Γ ⊢ s ≡ open s as [i]x in [i]x`.
   - *Sound:* raw, `open s … ↦ d(γ, [err]s) = d(γ, s)` (M_set).
   - *Structural model:* the e and c layers are `d_e[s_e]` and
     `d_c[s_e, s_c]`.
2. **Full ♭-η**, with commuting conversions:
   `let u♭ = M in N[u♭/x] ≡ N[M/x] : C[M/x]`, for `Γ, x:♭A ⊢ N : C`.
   In particular `let u♭ = M in u♭ ≡ M`.
   - *Proof:* in D, `let u♭ = M in N[u♭/x] ≡ N[M♭/x] ≡ N[M/x]` by the
     derived let-rule and ST-Tm(♭).
   - *Sound:* raw, `let u♭ = M in N ↦ N(γ, M γ)`.
   - The paper (§2.3) says ♭ has no η "because an element of ♭A may
     depend on an ordinary variable". That is the reason why there is
     no *negative* η, `M ≡ (M′)♭`. The positive η derived here is
     unaffected: both sides are typed in Γ. Positive η with commuting
     conversions is usually a decidability concern. Here conversion is
     decided through D, where ♭ is erased, so it costs nothing.
3. **Single-instance ∀-η:** from `Γ ⊢ a : I` and
   `Γ ⊢ g•a ≡ h•a : T[a/i]` infer `Γ ⊢ g ≡ h : ∀(i:I).T`. Likewise
   `Λi.u ≡ Λi.u′` follows from `u[a/i] ≡ u′[a/i]`.
   - *Sound:* g•a is g raw. In the pure 𝔼-reading (~ at valid points)
     this rule would be wrong; it is sound because the soundness
     invariant is raw (SSF §5.1). That invariant was already forced.
4. **β with a moved index:** `(Λi.u)•a ≡ u[b/i]` whenever
   `T[a/i] ≅ T[b/i]` in Γ.
5. **○ is judgementally idempotent and depends only on shape.** This
   is a *type* equality in Γ, which arises because ○-Cong has its
   premise in the unlocked context Γ,¶. With ST-Ty in Γ,¶ (and
   Lemma 0 for shape equalities proved under the lock):
   - `Γ ⊢ ○○A ≅ ○A`, `○♭A ≅ ○A`, `○♯A ≅ ○A`;
   - `○(∀(i:I).T) ≅ ○(T[ε/i])`;
   - generally `Γ ⊢ ○A ≅ ○B` for any A and B of the same shape.

   Then, for example, `Γ ⊢ box a ≡ a : ○B` for a : ○B, by escape.
   *Sound:* both sides are the top validity structure on the same
   shape, and `box a` is `a` raw. The ghost extension adds the same
   for ○ₑ, from ST-Code under ¶ₑ. For example
   `Γ ⊢ boxₑ⌜○A⌝ ≡ boxₑ⌜A⌝ : ○ₑ𝒰`; sound, since ○ₑ keeps only
   erased data.

**No forbidden identification can escape.** Every escaped equation
holds raw in M_set, which validates funext. So no escape can produce
structural funext (`Id(♭(𝟎→ℙ), f♭, g♭)`), unrestricted H, or any
equation that M_set refutes. The ♭-related escapes are ♭-η only: they
never identify a♭ with b♭ for raw-different a and b. Type equalities
escape only through ○ (and ○ₑ), whose validity is trivial.

### 1.5 Interactions

- **H.** In D:
  - ♭○A ≅ ○A ≅ A, and (box a)♭ ≡ box a ≡ a;
  - so H's input `Id(♭○A, (box a)♭, (box b)♭)` and its output
    `Id(♭A, a♭, b♭)` are equal types in D, both ≅ Id(A, a, b).

  Nothing escapes, because in Γ the two types differ. H stays sound in
  M_set: H(e) is e raw, e is valid iff a = b raw, and then a♭ ~ b♭.
  *Optional:* add `H-Irr: D ⊢ H e ≡ e`. It is sound in both models: ⟦H
  e⟧ = ⟦e⟧ in the structural model, and H is the raw identity in M_set.
  With it H-β becomes derivable by escape, given `refl_x ≡ refl_{a♭}`
  in D. That equation follows from Id-injectivity, which is
  metatheoretic. At A := ○B, H becomes (with item 5 of §1.4) a trivial
  endomap of `Id(♭○B, a♭, b♭)`. Harmless.

  *(10 Dec 2026: superseded. H is now structural path induction, with
  a crisp motive variable, and the old H is its instance at the motive
  `Id(♭A, a♭, y♭)`. In M_set it is a cast, like J, so at a raw point
  with `e = err` the old instance gives `refl`, not `e`. H-Irr is then
  unsound in M_set and must not be added. See `h-induction.md` §3.)*
- **Structural identity and "Id stays semantic under locks."** ST
  holds only under ¶. Behind 🔒♯ without ¶, `Id(♭A,…)`, `Id(A,…)`,
  `Id(♯A,…)` and `Id(○A,…)` remain distinct types with different
  validity, as (D2) shows they must.
- **♭-funext refutation** (Theorem "funext"). Its derivation is
  untouched. Consistency with funext is untouched, because M_set
  validates ST, all escapes, and funext.
- **Crispness.**
  - In D all variables are crisply usable, so a♭, M_♯ and the
    ♭-eliminator are available for every term there. The derived
    let-rule needs `t` typed in `🔒♭D`, which is Lemma 0.
  - Escapes produce only *equations* between terms already typed in
    Γ. They never type a crisp construction on an ordinary variable in
    Γ.
  - Type equalities in Γ arise only under ○/○ₑ, whose introduction
    forms check their argument under the phase, where everything is
    crisp anyway.
- **Ghosts.**
  - With ST-Code under ¶ₑ, Decode-Eq-Erased gives ST-Ty, and its
    converse stays admissible.
  - Ghost-Irr and Dummy are unaffected.
  - ●ₑ and ○ₑ are not transparent (D3).
  - ●ₑ-Elim-Shape (SSF §2.5) is compatible: its body premise is under
    🔒♯,¶ₑ, which proves ¶, so ST applies there too.
  - Decode-Eq-Erased and ST-Code agree in M_set^gh (§3.8): code
    equality under ¶ₑ is equality of erased shapes.
- **∀-Intro and ∃-Elim premises.** These are unchanged. ST only makes
  more of them derivable, and so makes more families shape-constant.
  A family is now also shape-constant when its index occurs only:
  - in the index type of an inner ∀ or ∃, e.g.
    `X ↦ ∀(j : El X). ℕ` (shape ℕ);
  - under ○, ♭ or ♯ of something shape-constant.

  This is semantically right: the shape is still pulled back. For
  example `∀(X:𝒰). ∀(x : El X). Bool` is formable, with validity
  V_Bool. ∀(X:𝒰). X → X is still rejected.

### 1.6 Minimal set, and the derived rules

ST-Ty together with the five ST-Tm equations of §1.1 suffices.
Everything else is derivable:

| Derived | From |
|---|---|
| `D ⊢ box a ≡ a : ○A` | ○-η in D: unbox(box a) ≡ a ≡ unbox a |
| `D ⊢ a♯ ≡ a : ♯A` | ST at M := a♯, ♯-β, Lemma 0 (to type a in 🔒♭D) |
| `D ⊢ Λi.u ≡ u[a/i]` | ST at g := Λi.u, then ∀-β |
| `D ⊢ let u♭ = t in b ≡ b[t/u]` | t ≡ t♭ (ST at a := t; t : A by ST-Ty, typed in 🔒♭D by Lemma 0), congruence, ♭-β |
| `D ⊢ open s as [i]x in c ≡ c[a/i, s/x]` | s ≡ [a]s (ST), congruence, ∃-β (both sides at C[s/z] by functionality, §2.2) |
| ∀-Irr: `D ⊢ g•a ≡ g•b` | `g•a ≡ g ≡ g•b` |
| ∃-Irr: `D ⊢ [a]t ≡ [b]t` | `[a]t ≡ t ≡ [b]t` (t : T[b/i], since T[a/i] ≅ ∃ ≅ T[b/i]) |
| ∃-η, ♭-η, single-instance ∀-η | §1.4 |

The other choice in each case (box a ≡ a instead of unbox r ≡ r, and so
on) is equivalent. Each of ∀-Irr and ∃-Irr becomes redundant as a
primitive, but it is harmless to keep. The ST-Tm rules cannot be
derived from ST-Ty: no rule relates a♭ to a, or [a]t to t.

### 1.7 ○A versus ∀(i:𝟎).A

Semantically both are the top of the fibre. With ST:
- `D ⊢ ○A ≅ A ≅ ∀(i:𝟎).A`;
- `g ↦ box(g • ⋆)` is a Γ-map ∀(i:𝟎).A → ○A that is the identity in
  D. So `∀(i:𝟎).A ≤ ○A` in the syntactic fibre.

The converse ○A ≤ ∀(i:𝟎).A needs a Γ-term `Λi.u` with `r : ○A, i : 𝟎
⊢ u : A` and `D ⊢ u ≡ r`. In that context there is no ¶, so `unbox r`
is unavailable. Assuming normal forms, the only neutrals of type A
there are `exfalso_A(e)` with `e : 𝟎` built from i. Their erasure is
`exfalso ⋆ ≢ r`. **So the isomorphism is not internal, even with ST**
(conditional on normalisation). Dually, ∃(i:𝟎).A is the semantic
bottom. It is provably below every B with A ≤ B, but, by the same
normal-form argument, not below every B in the fibre.

What would make it internal is the rule

```
𝟎-Phase    Γ ⊢ e : 𝟎   ⟹   Γ ⊢ ¶
```

- It is sound in M_set and in the two-world reading: ¶ is the
  subterminal (1, ∅), and a context maps to it iff it has no valid
  points.
- It is **not** sound in the structural model. With 𝟎-Phase,
  Prop-Collapse would give `Γ, i:𝟎 ⊢ 𝟏 ≅ 𝟎`. In phase v that is
  `⊤ ≡ ⊥ : SProp` judgementally, under the hypothesis i_v : ⊥, and
  MLTT+SProp has no such rule.

So it should not be added.

### 1.8 The fibrewise structure (question 1c)

**Syntactic fibre with ST.**
- *Objects.* `𝒱_syn(Γ, X₀) := {A | Γ, ¶ ⊢ A ≅ X₀}`. By Lemma 0 this is
  the same as `D ⊢ A ≅ X₀`.
- *Preorder.* `A ≤ B` iff there is `Γ, x:A ⊢ t : B` with
  `Γ, x:A, 🔒♯, ¶ ⊢ t ≡ x : B`. The equation is well typed because
  A ≅ B in D.

**Observation (constancy is automatic).** Suppose `Γ, i:I, x:A ⊢ t : B`
is the identity in D. Then t is structure-constant in i:
`D ⊢ t ≡ x ≡ t[j/i]`. So the transposes of §5 always satisfy the Intro
and Elim premises of ∀ and ∃. Consequently, in 𝒱_syn:
- `p*φ ≤ ψ ⟺ φ ≤ ∀_I ψ` and `∃_I ψ ≤ φ ⟺ ψ ≤ p*φ`, via
  `t ↦ λx.Λi.t` and `g ↦ g•i`, and via `[i]−` and `open`. Each is the
  identity in D;
- Beck–Chevalley holds by substitution;
- `∃_δ ⊣ δ*`, and `∃(e:Id_I(x,y)).φ(x) ≤ φ(y)` via
  `w ↦ open w as [e]v in coe_e v`. In D this is
  `≡ coe_{ε} w ≡ w`, by the derived open-rule and Coe-Irr.

The adjunctions of SSF §4 thus hold in the *syntactic* fibre, which
they did not without ST (verdict 2).

**The modalities as fibre operations.** All maps below are Γ-terms that
are the identity in D; the derivations are routine:

| Fact | Witness |
|---|---|
| ○X₀ is top: B ≤ ○X₀ for every B in the fibre | `x ↦ box x` (`Γ,x:B,¶ ⊢ x : X₀` by ST-Ty/Lemma 0) |
| top is judgementally unique: ○A ≅ ○X₀ in Γ | ○-Cong, premise `Γ, ¶ ⊢ A ≅ X₀` |
| ♯ is a closure operator | A ≤ ♯A by `x ↦ x♯`; ♯♯A ≤ ♯A by `y ↦ ((y_♯)_♯)♯` (y is crisp behind 🔒♯); monotone: from t : A ≤ B, `y ↦ (t[y_♯/x])♯` |
| ♯A ≤ ○A | `y ↦ box y` |
| ♭ is an interior operator on the crisp part | ♭A ≤ A by `let u♭ = z in u`; ♭A ≤ ♭♭A by `let u♭ = z in (u♭)♭`; monotone along *crisp* witnesses t: `let u♭ = z in (t[u/x])♭` |
| ♭ ⊣ ♯ within the fibre (crisp part) | `♭A ≤ B ⇒ A ≤ ♯B`: `x ↦ (t[x♭/x])♯` (works for any t); `A ≤ ♯B ⇒ ♭A ≤ B`: `z ↦ let u♭ = z in (s[u/x])_♯` (needs s crisp) |
| ♭♯A ≡ ♭A and ♯♭A ≡ ♯A in the preorder | `let u♭ = z in (u_♯)♭` / `let u♭ = z in (u♯)♭`; `y ↦ (let u♭ = y_♯ in u)♯` / `y ↦ ((y_♯)♭)♯` |
| ∀(i:I).T ≤ T[a/i] ≤ ∃(i:I).T for Γ ⊢ a : I | `g ↦ g•a`, `t ↦ [a]t` |
| ∃♯ ≤ ♯∃ | `s ↦ open s as [i]x in ([i](x_♯))♯` |
| ♯∀ ≤ ∀♯ | `y ↦ Λi. ((y_♯)•i)♯` |
| ∃(i:𝟎).A ≤ A ≤ ∀(i:𝟎).A ≤ ○A | §1.7 |

**Semantic counterparts** (in 𝒱(Γ, X) of SSF §4, fibrewise):
- ○ is the top ⊤ = (|X|, total);
- ♯(V, ~) = (V, V×V) is a closure operator fixing the domain;
- ♭(V, ~) = (V, =) is an interior operator. It is fibrant only over a
  discrete base, which is why it lives on the crisp part;
- ♭ ⊣ ♯ fibrewise, since both sides of the adjunction say V_φ ⊆ V_ψ;
- ♭♯ = ♭ and ♯♭ = ♯;
- ♯ and ♭ preserve all meets, ♭ preserves all joins, and all three
  commute with reindexing;
- ♯∃ ≠ ∃♯ in general: on Σ(x:Bool).‖x = b‖ the union over b is
  ({(tt,⋆),(ff,⋆)}, =), and ♯ of it is total;
- ∀♯ = ♯∀ semantically. Syntactically only ♯∀ ≤ ∀♯ is derivable: the
  converse `g ↦ (Λi.(g•i)_♯)♯` fails crispness, since i is an ordinary
  variable behind the lock.

**Updated hyperdoctrine picture.** 𝒱 is an indexed complete lattice
over contexts-with-shapes with:
- ∃ ⊣ p* ⊣ ∀ along projections (with Beck–Chevalley);
- Lawvere equality along diagonals;
- a **fibrewise cohesive structure** ♭ ⊣ ♯ on discrete bases, and a
  fibrewise top ○;
- with ST, all of it realised in the syntactic preorder, by maps that
  are identities in D.

The shape-changing formers (Π, Σ, +, Id, ●, universes) remain the
comprehension-category structure. ● maps the fibre over X to the fibre
over 𝟙: it is ∃ along Γ.X → Γ with body ⊤.

## 2. Existentials

### 2.1 ∃-η

With ST, ∃-η is judgemental, in the full form (proof in §1.4, item 1):

```
Γ ⊢ s : ∃(i:I).T     Γ, z:∃(i:I).T ⊢ d : C
──────────────────────────────────────────────────────
Γ ⊢ open s as [i]x in d[[i]x/z] ≡ d[s/z] : C[s/z]
```

The left side is well formed: its body premise
`D′ ⊢ d[[i]x/z] ≡ d[[j]x/z]` holds by ∃-Irr and congruence, where
`D′ = Γ, i, j, x:T, 🔒♯, ¶`. In D both sides are `d[s/z]`.

**Without full ST** there are two natural options. Both are sound in
both models (the raw computation of §1.4 and the structural clause
`(c_e[ε, s_e], c_c[ε, s_e, s_c], …)` with `c = d[[i]x/z]`):

1. **ST for ∃ only.** Add `Γ ⊢ ¶ ⟹ ∃(i:I).T ≅ T[a/i]` and
   `D ⊢ [a]t ≡ t`. This is the smallest principle, and has the
   clearest reading: packing is the identity on structure. It yields
   full η by the escape argument and makes ∃-Irr derivable. Its
   consequences for conversion are exactly the ∃-cases of §1.4.
2. **Primitive full η** as displayed above. The simple instance
   `open s as [i]x in [i]x ≡ s` is not enough for the general form,
   since the commuting conversion does not follow from it. ∃ has no
   projections, so no negative presentation is available.

(1) is preferable. It explains η instead of postulating it, and it
keeps conversion checkable by erasure in D.

### 2.2 Well-typedness of the ∃-Elim constancy premise

The premise is `D′ ⊢ c ≡ c[j/i] : C[[i]x/z]`, with
`D′ := Γ, i:I, j:I, x:T, 🔒♯, ¶`. Here `c[j/i]` is typed in
`Γ, i, j, x:T[j/i]` at `C[[j]x/z]`. Two conversions are needed:
- **context conversion** `x : T[j/i] ↦ x : T`, by `T ≅ T[j/i]` in D′
  (formation premise, weakened);
- **type conversion** `C[[j]x/z] ≅ C[[i]x/z]` in D′.

The second follows from `D′ ⊢ [i]x ≡ [j]x : ∃(i:I).T` (∃-Irr) and:

**Lemma (functionality).** Suppose `Δ ⊢ a ≡ a′ : A`. Then:
- `Δ, z:A ⊢ C type` implies `Δ ⊢ C[a/z] ≅ C[a′/z]`;
- `Δ, z:A ⊢ t : B` implies `Δ ⊢ t[a/z] ≡ t[a′/z] : B[a/z]`.

*Proof sketch.* By simultaneous induction on the typing derivation of C
or t, using the congruence rule of the last rule used. SepTT has a
congruence rule for every former (Fig. "Type-level congruences", the
term congruences, and the Λ-congruence "with the same structural
premise for both bodies"). The cases for premises in a modified context
are as follows:
- **Γ,¶** (○): weaken `a ≡ a′` by ¶.
- **🔒♯Δ** (♯-intro, constancy premises): lock weakening. It is
  admissible for equations because every rule is lock-stable (paper,
  proof of Prop. Eq-Contracted).
- **🔒♭Δ** (♭-Form, ♭-Intro, crisp variables). If Δ ⊢ ¶, use Lemma 0.
  Otherwise z is an ordinary variable, which is not usable in 🔒♭Δ, so
  the subderivation does not mention z.
- **Constancy premises** `Δ, z, i, j, 🔒♯, ¶ ⊢ u ≡ u[j/i]`. The
  congruence rule needs the premise for both bodies `u[a/z]` and
  `u[a′/z]`. Each comes from the substitution lemma applied to the
  given premise.
- **Conv**, `t : B′` with `B′ ≅ B`. The IH gives `t[a] ≡ t[a′] : B′[a]`,
  and `B′[a] ≅ B[a]` by substitution.
- **Var at z**: `a ≡ a′`. ∎

To apply the lemma in D′ we need C in `D′, z:∃` with z *after* the
lock. C is given in `Γ, z:∃`. Weakening gives
`Γ, i, j, x, z, 🔒♯, ¶ ⊢ C`. Moving z past the lock and phase is the
exchange of Lemma 0: in a context proving ¶ every variable is crisply
usable, and the paper uses the same move for ∀-Irr. Semantically the
two contexts have the same raw points, and the 𝕊-reading is raw.

**Verdict:** the premise is well typed as stated, by admissible
functionality, context conversion and Lemma 0. Both models make this
evident:
- in M_set `[i]x` and `[j]x` are both `x` raw, so `C[[i]x/z]` and
  `C[[j]x/z]` are the same raw family;
- in the structural model their e and c components agree.

No restatement is needed. If the author wants the rule to be checkable
without the lemma, state the right-hand side explicitly as
"`c[j/i]`, retyped at `C[[i]x/z]` by conversion along
`C[[j]x/z] ≅ C[[i]x/z]`". This is a presentational change only. The
same lemma is used silently in ∀-Irr (whose conclusion type
`T[a/i]` must also accept `g•b`) and in Coe-Irr.

## 3. M_set in full (question 3a)

### 3.1 Why raw codes must be structured

Read the code relation semantically, as A ∼ B iff the cast is a
correspondence:
- (F1) `cast_{σA,σB}` maps V_A into V_B and ~_A into ~_B;
- (F2) the same holds from B to A;
- (F3) the round trips are ~-identities.

Then ∼ is not transitive on arbitrary PER-codes.

**Counterexample.** Casts across different heads are constant `err`.
Take shapes Bool, ℕ, Bool and the codes
- `A = (Bool, {tt, err}, total)`,
- `B = (ℕ, {err}, total)`,
- `C = (Bool, {ff, err}, total)`.

Then:
- A ∼ B: cast_{Bool,ℕ} sends everything to err ∈ V_B. Back,
  cast_{ℕ,Bool}(err) = err ∈ V_A, and the round trips are ~-identities
  because the relations are total.
- B ∼ C likewise.
- A ≁ C: cast_{Bool,Bool} = id sends tt ∈ V_A outside V_C.

Strict composition identities fail as well. For first-order shapes
`cast₂₃ ∘ cast₁₂ = cast₁₃ ∘ cast₂₁ ∘ cast₁₂`, but for Π-shapes this
already fails at the contravariant domain.

So the coherence of casts cannot be a lemma about arbitrary PERs. It
must come from the *structure* of codes, as in setoid models and in
TT^obs. A structured relation relates only codes with the same head,
with a few deliberate exceptions such as ○, whose relation is total.

### 3.2 Shapes, carriers, casts

Work in ZFC with inaccessibles κ₀ < κ₁ < ….

**Shapes.** For each level n, the set 𝔖_n of shapes, with pointed
carriers `(|σ|, err_σ)` of size below κ_n, is defined
inductive-recursively:
- `𝟙`: carrier {⋆};
- `𝕀`: {refl, err};
- `𝔹`: {tt, ff, err};
- `ℕ`: ℕ^err, the least set containing err and 0 and closed under S,
  so S(err) is a raw point (W-shapes, for infinitary inductive
  types, are in §3.10);
- `Π(σ, τ)` with `τ : |σ| → 𝔖_n`: carrier `∏_{x∈|σ|} |τ x|`, with
  err the function `λx. err_{τx}`;
- `Σ(σ, τ)`: carrier `Σ_{x∈|σ|} |τ x|`, with err `(err_σ, err_{τ err})`;
- `σ ⊕ σ′`: carrier `{inl x} ∪ {inr y} ∪ {err}`;
- `𝒰_m` (m < n): carrier Code_m (§3.3), with err the code Prf(0);
- `ℙ`: carrier Ω = {0, 1}, with err = 0.

There are **no** shape constructors for ○, ♭, ♯, ∀, ∃ or ●. This is
semantic shape transparency (§1.2).

**Cast.** `cast_{σ,σ′} : |σ| → |σ′|` is defined by recursion on
rank σ ⊕ rank σ′:
- different heads, or 𝒰_m and 𝒰_{m′} with m ≠ m′: `x ↦ err_{σ′}`;
- 𝟙, 𝕀, 𝔹, ℕ, 𝒰_m, ℙ against themselves: the identity;
- `Π(σ,τ) → Π(σ′,τ′)`: `f ↦ λx′. cast_{τ(c x′), τ′ x′}(f (c x′))`,
  with `c := cast_{σ′,σ}`;
- `Σ(σ,τ) → Σ(σ′,τ′)`: `(x, y) ↦ (cast x, cast_{τ x, τ′(cast x)} y)`;
- `⊕`: componentwise, with err ↦ err.

**Lemma S (strict regularity).** `cast_{σ,σ} = id`. Moreover
`cast(err_σ) = err_{σ′}`.

*Proof.* Induction on σ. In the Π case, `c = id` by the IH at σ. Then
`(cast f)(x′) = cast_{τx′,τx′}(f x′) = f x′` by the IH at τ x′. The
second claim is the same induction. ∎

### 3.3 Codes and the heterogeneous relation

**Codes.** Code_n, with `σ : Code_n → 𝔖_n`, is defined
inductive-recursively (Dybjer–Setzer; in ZFC, by recursion below κ_n),
as follows. Codes are well-founded trees, and Code_n ⊆ Code_{n+1}.

| Code | Arguments | σ(code) |
|---|---|---|
| `Prf(P)` | P ∈ Ω (types of sort ℙ) | 𝟙 |
| `Unit_T`, `Bool`, `Nat` | — | 𝟙, 𝔹, ℕ |
| `Pi(A, B)`, `Sg(A, B)` | A ∈ Code_n, B : \|σA\| → Code_n | Π(σA, σ∘B), Σ(σA, σ∘B) |
| `Sum(A, B)` | | σA ⊕ σB |
| `Id(A, a, b)` | a, b ∈ \|σA\| | 𝕀 |
| `U_m` (m < n), `Prop` | | 𝒰_m, ℙ |
| `Op(A)`, `Fl(A)`, `Sh(A)` | A ∈ Code_n | σA |
| `All(I, T)`, `Ex(I, T)` | T : \|σI\| → Code_n with σ(T x) = σ(T y) for all raw x, y | σ(T err_I) |

The formers whose result sort is ℙ are interpreted *sort-directedly*
(as in the structural model) by `Prf` of a truth value. That truth
value is computed from the validity defined below:
- `●A := Prf[V_A ≠ ∅]`;
- `Π(x:A).P := Prf[∀x ∈ V_A. P x = 1]`;
- ∀ and ∃ over a proposition, and Σ of propositions, likewise.

This makes Prop-Collapse true: every proposition has shape 𝟙. The side
condition of All/Ex is legitimate in an inductive-recursive definition,
because it mentions σ only on earlier codes.

**The relation.** By simultaneous recursion on (level, rank A ⊕ rank B)
we define:
- a code relation `A ∼ B` on Code;
- for all codes A and B, a heterogeneous relation
  `≈_{A,B} ⊆ |σA| × |σB|`.

Write `~_A := ≈_{A,A}` and `V_A := {a | a ~_A a}`. Any combination of
heads not listed gives ∼ false and ≈ = ∅.

| A, B | A ∼ B iff | a ≈_{A,B} b iff |
|---|---|---|
| Prf P, Prf Q | P = Q | P = Q = 1 |
| Unit_T, Unit_T | always | always |
| Bool, Bool / Nat, Nat | always | a = b, and a contains no err |
| Pi(A,B), Pi(A′,B′) | A ∼ A′ ∧ ∀x ≈_{A,A′} x′. Bx ∼ B′x′ | ∀x ≈_{A,A′} x′. f x ≈_{Bx,B′x′} f′ x′ |
| Sg(A,B), Sg(A′,B′) | as Pi | x ≈_{A,A′} x′ ∧ y ≈_{Bx,B′x′} y′ |
| Sum(A,B), Sum(A′,B′) | A ∼ A′ ∧ B ∼ B′ | inl-inl via ≈_{A,A′}, inr-inr via ≈_{B,B′} |
| Id(A,a,b), Id(A′,a′,b′) | A ∼ A′ ∧ a ≈_{A,A′} a′ ∧ b ≈_{A,A′} b′ | p = p′ = refl ∧ a ~_A b ∧ a′ ~_{A′} b′ |
| U_m, U_m | always | A ∼ B (at level m) |
| Prop, Prop | always | P = Q |
| Op A, Op B | **always** (any raw A, B) | **always** |
| Fl A, Fl B | A ∼ B ∧ σA = σB | a = b ∧ a ∈ V_A |
| Sh A, Sh B | A ∼ B | a ∈ V_A ∧ b ∈ V_B |
| All(I,T), All(I′,T′) | I ∼ I′ ∧ ∀i ≈_{I,I′} i′. Ti ∼ T′i′ | ∀i ≈_{I,I′} i′. g ≈_{Ti,T′i′} g′ |
| Ex(I,T), Ex(I′,T′) | as All | `s ≡_E ; (⋃_{i ≈_{I,I′} i′} ≈_{Ti,T′i′}) ; ≡_{E′} s′` |

In the last row, `≡_E` is the equivalence closure, on its field, of
`⋃_{i ≈_{I,I} i″} ≈_{Ti,Ti″}`. Every clause uses ≈ and ∼ only at proper
subcodes, or at a lower level for U_m. So the recursion is well
founded.

Validity and relation of each former:
- **Pi:** V = the f that respect ~_A heterogeneously (funext).
- **Id:** refl is valid iff a ~ b.
- **Op:** V = |σA|, ~ total.
- **Fl:** V_A, with raw equality.
- **Sh:** V_A, with total relation.
- **All:** g is valid iff g ∈ V_{T i} for every valid i.
- **Ex:** V = ⋃ V_{T i}, with the closure of the union of the ~_{T i}.

These are the clauses of SSF §3.4. The equality-related clauses agree
with the "pointwise at one index" formulation by Corollary C3 below.

### 3.4 The Fundamental Lemma

**Lemma F.** For all codes, by induction on (level, max rank):
- **(L2) symmetry.** A ∼ B ⇒ B ∼ A, and a ≈_{A,B} b ⇒ b ≈_{B,A} a.
- **(L3) transitivity.** A ∼ B ∼ C ⇒ A ∼ C. Moreover, if A ∼ B ∼ C,
  then a ≈_{A,B} b ≈_{B,C} c ⇒ a ≈_{A,C} c.
- **(L4) cast is related.** If A ∼ B and a ∈ V_A, then
  a ≈_{A,B} cast_{σA,σB}(a).

**Derived (L1).** If A ∼ B then ≈_{A,B} ⊆ V_A × V_B, and ~_A is a PER.
From a ≈ b, (L2) gives b ≈_{B,A} a, and (L3) with A ∼ B ∼ A gives
a ~_A a.

*Proof.* The measure is (level, the largest rank among the codes
involved): (L3) involves three codes. Combinations of different heads
are vacuous, since A ∼ B forces equal heads (Op relates any two Op
codes, but they still share the head Op) and ≈ is empty there. Wherever
an argument below needs an element x of a related pair to be valid, it
gets this from (L1) at the (smaller) codes of that pair.

(L2) is immediate from the symmetric shape of every clause, with the IH
(L2) at the subcodes where a clause quantifies over x ≈_{A,A′} x′: the
converse pairs x′ ≈_{A′,A} x are exactly the pairs x ≈_{A,A′} x′.

*Routine cases.*
- **Prf.** Let A = Prf P, B = Prf Q, C = Prf R.
  - (L3), codes: P = Q = R. Elements: a ≈_{A,B} b ≈_{B,C} c means
    P = Q = 1 and Q = R = 1, so P = R = 1.
  - (L4): A ∼ B gives P = Q, and a ∈ V_A gives P = 1. The cast 𝟙 → 𝟙
    is the identity, and ⋆ ≈_{A,B} ⋆ since P = Q = 1.
  - Prf P ≁ Unit_T, although both have shape 𝟙: different heads. No
    rule needs them related.
- **Unit_T.** All relations total, cast the identity.
- **Bool, Nat.** ≈ is raw equality restricted to err-free points (for
  ℕ^err: the points S^k 0), which is symmetric and transitive. (L4): the
  cast is the identity, and a valid a is err-free, so a ≈ a.
- **Prop.** ≈ is equality of truth values; the cast is the identity.
- **Sum.** A ∼ B iff the components are related.
  - (L3), codes: by the IH at the A-components and at the B-components.
    Elements: related elements have the same injection, since err is
    related to nothing and inl is never related to inr; then the IH at
    that component.
  - (L4): a valid element is inl x with x ∈ V_A (or inr y with
    y ∈ V_B). The cast is componentwise, cast(inl x) = inl(cast x), and
    the IH (L4) at A ∼ A′ gives x ≈ cast x.
- **Sg.** Let A″, B″ be a third code where needed.
  - (L3), codes: as for Pi below (midpoint in the domain).
  - (L3), elements: (x,y) ≈ (x′,y′) ≈ (x″,y″). Both components are
    given, so no midpoint is needed: x ≈_{A,A″} x″ by the IH at
    (A, A′, A″); Bx ∼ B′x′ ∼ B″x″ by the code relations, so the IH at
    the codomain triple gives y ≈_{Bx,B″x″} y″.
  - (L4): (x, y) valid means x ∈ V_A and y ∈ V_{Bx}. The cast is
    `(cast x, cast_{σ(Bx), σ(B′(cast x))} y)`. The IH (L4) at A ∼ A′
    gives x ≈ cast x, hence Bx ∼ B′(cast x), and the IH (L4) there gives
    y ≈ cast y.

  So Sg is Pi without the contravariance.

*Key cases.*

- **Pi, (L4).** Let f ∈ V_{Pi(A,B)} and x ≈_{A,A′} x′. Put
  `c := cast_{σA′,σA}`.
  1. By (L4) at A′ ∼ A, x′ ≈_{A′,A} c x′.
  2. By (L3) at A, x ≈_{A,A} c x′.
  3. Since f is valid, f x ≈_{Bx, B(c x′)} f(c x′).
  4. The codes B(c x′) and B′ x′ are related, because
     c x′ ≈_{A,A′} x′ (from step 1 and L2).
  5. By (L4) at them, f(c x′) ≈ cast(f(c x′)) = (cast f)(x′).
  6. (L3) at the codomain triple (Bx, B(cx′), B′x′) chains the two.
- **Pi, (L3).** Let x ≈_{A,A″} x″ (so x ∈ V_A by L1). Choose the midpoint
  `x′ := cast_{σA,σA′} x`. Then x ≈_{A,A′} x′ by (L4), and
  x′ ≈_{A′,A″} x″ by the chain x′ ≈_{A′,A} x ≈_{A,A″} x″. Apply (L3)
  at (Bx, B′x′, B″x″). The code part is the same argument.
- **Id.**
  - (L4): from a ≈ a′, b ≈ b′ and a ~ b, the chain a′ ≈ a ~ b ≈ b′
    gives a′ ~_{A′} b′.
  - (L3): from a ≈_{A,A′} a′ ≈_{A′,A″} a″ we get a ≈_{A,A″} a″ by the
    IH, and likewise for b.
- **U_m.** The relation is ∼ at level m, a lower level, where the
  whole lemma holds. The cast is the identity.
- **Op.** Everything is total, and Op A ∼ Op C always.
- **Fl.** σA = σB = σC, so the cast is the identity. By the IH,
  a ≈_{A,B} cast a = a, so a ∈ V_B. Raw equality is transitive.
- **Sh.** By the IH (L4), cast maps V_A into V_B. Total relations
  compose.
- **All, (L4).** Let g ∈ V_All and i ≈_{I,I′} i′.
  1. Since g is valid, g ≈_{Ti,Ti} g.
  2. By (L4) at Ti ∼ T′i′, g ≈_{Ti,T′i′} cast_{σTi,σT′i′} g.
  3. The side conditions on T and T′ make this cast
     `cast_{X,X′}`, the same map for every i and i′.
  4. So the single raw element cast_{X,X′} g is related at every pair.

  *This is the one place where casting by shape is essential.*
- **All, (L3).** Midpoint `i′ := cast_{σI,σI′} i`, as for Pi.
- **Ex, (L4).** If s ∈ V_{Ti} for a valid i, put i′ := cast i.
  1. (L4) at Ti ∼ T′i′ gives s ≈_{Ti,T′i′} cast_{X,X′} s.
  2. Pad with reflexive ≡_E and ≡_{E′} steps.
- **Ex, (L3).** Given
  `s ≡_E s₀ ≈_{Ti,T′i′} s₀′ ≡_{E′} s₁′ ≈_{T′j′,T″j″} s₁″ ≡_{E″} s″`,
  push the middle chain forward with `cast := cast_{X′,X″}`.
  1. A generating link t ≈_{T′k′,T′k‴} t′ maps to a link
     cast t ≈_{T″(cast k′), T″(cast k‴)} cast t′. This follows from
     (L4) and (L3) at T-level, and cast k′ ≈ cast k‴ by (L4) and (L3)
     at I-level.
  2. Then `s₀ ≈_{Ti, T″(cast i′)} cast s₀′`, by (L3) at T-level.
  3. Then `cast s₀′ ≡_{E″} cast s₁′ ≡_{E″} s₁″`. The last step holds
     because cast s₁′ ≈_{T″(cast j′), T″j″} s₁″, by (L2), (L4) and (L3),
     with cast j′ ≈ j″. ∎

**Corollaries.** Let A ∼ B (and B ∼ C where needed).
- **C1 (Fib).** The cast maps V_A into V_B and ~_A into ~_B.
  Round trips satisfy `cast_{BA} cast_{AB} a ~_A a`.
  *Proof:* the chain a ≈ cast a ≈ cast cast a.
- **C2 (coherence along chains).**
  `cast_{BC}(cast_{AB} a) ~_C cast_{AC} a` for a ∈ V_A. In particular
  transport in a type along γ ~ γ′ ~ γ″ composes up to ~.
  *Proof:* both sides are ≈_{A,C}-related to a, by (L4) twice and
  (L3).

  This settles SSF §6's open point. Mismatched heads under vacuous
  quantifiers cause no trouble. For example Pi(𝟎, ℕ) ∼ Pi(𝟎, Bool),
  and the relation `∀x ≈_{𝟎,𝟎} x′. …` is vacuous, because no valid x
  exists. The proof never compares B x with B′ x′ at unrelated
  arguments.
- **C3 (equal shapes).** If σA = σB then
  `≈_{A,B} = ~_A = ~_B` on the common carrier.
  *Proof:* by (L4), a ≈_{A,B} cast a = a. Then chain.
- **C4 (characterisation).**
  `a ≈_{A,B} b ⟺ a ∈ V_A ∧ cast_{σA,σB} a ~_B b`.
  So the heterogeneous relation is determined by the shapes and the
  two PERs.
- **C5 (key lemma, SSF §3.3).** A family whose shape is constant in i
  transports by cast_{X(γ),X(γ′)}, independently of i. Related indices
  give equal V and ~, by C3.

### 3.5 Contexts, types, terms, judgements

- **Contexts.** A context is `(|Γ|, ~_Γ)`, with ~_Γ a PER and
  V_Γ := dom ~_Γ. The empty context is ({∗}, total).
- **Types** of level n over Γ are maps `A : |Γ| → Code_n`, defined at
  every raw point, with γ ~_Γ γ′ ⇒ A γ ∼ A γ′. *Fibrancy is exactly
  this.* Transport along γ ~ γ′ is cast_{σAγ, σAγ′}. Its coherence is
  C1 and C2.
- **El.** A term of U_n over Γ is, by the definitions, a type of level
  n. So `El` and Decode are the identity on raw code families. Code
  equality, `a ≡ b : U_n`, is raw equality of codes.
- **Type equality** `A ≅ B` means: σ(Aγ) = σ(Bγ) at every raw γ, and
  `~_{Aγ} = ~_{Bγ}` at valid γ. By C4 this implies that
  `≈_{Aγ,Aγ′} = ≈_{Bγ,Bγ′}` for valid γ ~ γ′. So conversion is sound:
  A and B have the same terms.

  Type equality is coarser than code equality. For example,
  All(Unit_T, λ_.Bool) ≅ Bool, but the two codes differ and are not
  ∼-related. ∼ is structural, as in TT^obs; there is no univalence.
  This is the model's form of the distinction between type-level and
  code-level equality that Prop-Collapse and ST need. No SepTT rule
  forces ∼ between differently headed codes: refl at `Id(𝒰, A, B)`
  needs code-level `A ≡ B`.
- **Up to ≅, a type is a pair (shape family, fibrant validity
  structure).** This gives an *embedding*
  `Ty(Γ)/≅ ↪ ∐_X 𝒱(Γ, X)`, where 𝒱 is defined as in SSF §4.1 with
  fibrancy = C1 + C2. It is not a bijection: not every fibrant PER
  family is a code family. The hyperdoctrine is stated on all of 𝒱.
  The definable structures are closed under the quantifiers, as §3.4
  shows.
- **Comprehension.**
  - `|Γ.A| = Σ_γ |σ(Aγ)|`, and (γ, a) ~ (γ′, a′) iff γ ~ γ′ and
    a ≈_{Aγ,Aγ′} a′. This is a PER by (L2) and (L3).
  - A crisp extension `Γ.u::A`, with A over 🔒♭Γ, has the relation
    γ ~ γ′ ∧ u = u′ ∈ V_{Aγ}.
- **Phase and locks.**
  - `Γ, ¶ := (|Γ|, ∅)`.
  - `Γ, 🔒♯ := (|Γ|, =|_{V_Γ})`, which is L(Γ).
  - `Γ, 🔒♭` is the crisp part (raw equality on valid crisp
    coordinates), with the weakening Γ → Γ,🔒♭ the projection. If
    V_Γ = ∅ it is Γ itself; this is "under ¶ every variable is crisp".
  - By construction of the interpretation (the Var rule), a term typed
    in 🔒♭Γ reads only the crisp coordinates. So it is raw-constant
    along ~_Γ.
- **Terms** are raw sections t, defined at every raw point, with
  γ ~ γ′ ⇒ tγ ≈_{Aγ,Aγ′} tγ′. Validity preservation is the diagonal
  case, by L1.
- **Judgemental term equality**, in every context, is raw equality at
  every raw point (the invariant of SSF §5.1). This implies ~ at valid
  points.

### 3.6 Strict regularity, and where it is used

Lemma S holds for every shape. It is used:
- by Coe-Irr (coe is the raw identity, while its type changes from
  P(a) to P(b), which have the same shape);
- by Id-β, where J at refl casts between equal shapes;
- by ∀-β and ∀-Intro (u(γ, err) = u(γ, a) raw);
- by ST-Tm.

Mere regularity up to ~ would break all of these at invalid raw
points.

### 3.7 Formers and rules

Each item gives the raw interpretation and, where needed, why validity
and ~ are respected (by Lemma F and its corollaries).

- **Π.** The shape is Π(σA, x ↦ σ B(γ,x)) at every raw x.
  - λ and application are raw; β and η hold raw.
  - Π-η needs carriers that contain err, so that `Γ, x:A` has a raw
    point over every γ.
  - Respect for ~: by the Pi clause.
- **Σ, +, Unit_T.** Raw pairs and injections. Σ-η and unit-η hold raw,
  because every raw point is a pair or ⋆.
- **Id, J.** refl ↦ refl. J(B; d; a, b, e) ↦ cast_{σB(a,a,refl),
  σB(a,b,e)}(d a).
  - Validity: by L4.
  - Respect for ~: chain `J γ ≈ d(γ,a) ≈ d(γ′,a′) ≈ J γ′` with L3/L4.
  - Id-β holds raw by Lemma S.
- **Universes, El, ℙ.**
  - Type-Form: U_i ∈ Code_{i+1}. Cumulativity: Code_i ⊆ Code_{i+1},
    with the same ∼.
  - Large elimination at err returns err_𝒰 = Prf(0).
  - Prop-Irr: ⋆ is the unique raw proof. Prop-Collapse: all
    propositions have shape 𝟙.
  - ℙ's codes and elements are truth values. Codes `𝟏 ≠ 𝟎` stay raw-
    distinct, so no code-level collapse holds.
- **○.** box a ↦ a and unbox r ↦ r. Op(A γ) ∈ V_𝒰 for *any* raw A,
  which is what ○-Form (A typed only under ¶) needs. Respect for ~ is
  trivial. ○-β, ○-η and ST hold raw.
- **●.** Prf[V_A ≠ ∅]. Its intro and elim are ⋆ raw, since the motive
  is a proposition. If A ∼ B then V_A ≠ ∅ ⟺ V_B ≠ ∅, by C1.
- **♭.** a♭ ↦ a, and let u♭ = M in N ↦ N(γ, M γ).
  - A is over 🔒♭Γ, so A γ = A γ′ along ~_Γ, and Fl(Aγ) ∼ Fl(Aγ)
    holds by reflexivity.
  - a♭ is raw-constant along ~, hence related.
  - In let, M γ ≈_{Fl} M γ′ means M γ = M γ′ raw, so (γ, Mγ) and
    (γ′, Mγ′) are related in the crisp extension.
  - β, η (§1.4) and ST hold raw.
- **♯.** a♯ ↦ a and M_♯ ↦ M.
  - ♯-Intro takes a term over L(Γ), which respects only =, and the
    total relation on V absorbs this.
  - In ♯-Elim, M and ♯A are over 🔒♭Γ, so they are raw-constant along
    ~.
  - β, η and ST hold raw.
  - ♯-Form takes A over Γ, and Sh(Aγ) ∼ Sh(Aγ′) iff Aγ ∼ Aγ′. Behind
    the lock, families over L(Γ) need only respect =. That is why
    spatial ♯-formation from 🔒♯-types would be a different and
    harmful former (paper §2.9.1).
- **H.** H(e) ↦ e raw.
  - Validity: e ∈ V iff (box a)♭ = (box b)♭ raw iff a = b raw, and
    then a♭ ~_{Fl A} b♭.
  - H-β holds raw.
  - *(10 Dec 2026: for H as structural path induction the clause is
    `H(C, d, e) ↦ cast_{C(a, refl), C(b, e)}(d)`; see
    `h-induction.md` §3.)*
- **∀.** The shape is X = σ(T(γ, err)). Λi.u ↦ u(γ, err), which is
  u(γ, a) raw by the premise. g•a ↦ g.
  - Validity and respect for ~: by the All clause and L4 (§3.4).
  - β, η, Irr and ST hold raw.
- **∃.** [a]t ↦ t, and open s as [i]x in c ↦ c(γ, err, s γ).
  - Validity: s γ ∈ V_{T(γ,i)} for some valid i, and
    c(γ, i, sγ) = c(γ, err, sγ) raw, landing in V_{C(γ,[i]sγ)}, which
    is V_{C(γ,sγ)}.
  - Respect for ~: each link of the chain witnessing sγ ≈ sγ′ is a
    related pair in Γ.I.T; apply c and compose by L3 in C.
  - β, η, Irr and ST hold raw.
- **coe.** coe_e v ↦ v.
  - Validity: if e is valid then x ~ y, so P(γ,x) ∼ P(γ,y), and these
    have equal shapes, so equal V (C3).
  - Respect for ~: by C4, ≈_{P(γ,x),P(γ′,x′)} = ≈_{P(γ,y),P(γ′,y′)},
    since the casts are equal (same shapes) and the PERs are equal
    (C3).
- **Structural rules.**
  - Lock weakening is reindexing along L(Γ) → Γ and along Γ → Γ,🔒♭.
  - Eq-Structural and Eq-Contracted♯ are trivial under the raw
    invariant.
  - The context Γ, 🔒♯, ¶ has the raw points of Γ, so the 𝕊-reading of
    the paper is exactly the raw invariant.
- **Funext.**
  - `|Π(z:𝟎).B|` is the raw functions on {⋆}, the one raw point of 𝟎.
    All of them are valid and all are related, so funext holds.
  - Theorem "funext" (the ♭-version) is refuted, as it should be:
    f♭ and g♭ differ raw at err.

### 3.8 The ghost layer (question 3b)

**Objects.** An object has:
- an erased raw carrier X_e;
- contracted raw carriers X_c(e) for e ∈ X_e, which together form a
  fibration X_c → X_e;
- a PER on the total contracted space Σ_e X_c(e).

**Shapes.**
- Shapes are *erased* shapes σ. Each has a pointed erased carrier E_σ
  and pointed contracted fibres C_σ : E_σ → Set. This mirrors the
  record (E, e₀, C, c₀) of the structural model.
- Ghost shapes have E = {⋆}.
- `Π(σ, τ)` takes `τ : E_σ → 𝔖`, so the *shape of the codomain depends
  only on the erased argument*. Its carriers are
  `E = ∏_e E_{τe}` and `C(f) = ∏_e ∏_{c∈C_σ e} C_{τe}(f e)`. For a
  ghost codomain, E = {⋆}.
- `●ₑσ` has E = {⋆} and C(⋆) = Σ_e C_σ(e). `○ₑσ` has E = E_σ and
  C ≡ {⋆}.
- `𝒰_m` has as erased carrier the erased shapes of level m. Its fibre
  over σ is the codes with erasure σ.
- `𝔾_m` is the same for ghost codes, and ℙ is the ghost shape with
  C(⋆) = Ω.
- Again there are no shapes for ○, ♭, ♯, ∀ or ∃.

**Cast.** A cast is a pair: `cast^e : E_σ → E_σ′`, and
`cast^c_e : C_σ(e) → C_σ′(cast^e e)` fibred over it. It is defined by
recursion on the pair of erased shapes, as in §3.2, now on both layers.
For Π, `cast^c(f, g)(e′, c′) := cast^c(g (c^e e′) (c^c c′))`. Lemma S
holds by the same induction. The cast never reads ghost data, because
shapes contain none.

**Codes.**
- Codes are inductive-recursive trees as in §3.3, with an erasure map
  `σ : Code → 𝔖`. Ghost arguments (e.g. the length of a Vec, or the
  index of a ghost Π) occur only where the erasure forgets them.
- Codes Pi(A, B) with ghost A, and All/Ex over a ghost index, carry
  the side condition that σ(B(e, c)) depends on e only.
  Decode-Eq-Erased forces this: it is the "types are erased" lemma.
- ≈ and ∼ are defined as in §3.3 on total contracted points. Lemma F
  goes through unchanged, by the same induction.

**Contexts, types, terms, phases.**
- A context has `|Γ|_e`, `|Γ|_c → |Γ|_e` and a PER on |Γ|_c.
- A type is a code family `A : |Γ|_c → Code` whose erasure
  `σ(A γ)` depends only on the erased projection of γ.
- A term has components t_e (on |Γ|_e) and t_c (on |Γ|_c, over t_e).
- The interpretation is **phase-directed**, as in the structural
  model:
  - phase e: only t_e is used and compared;
  - phase c: t_e and t_c;
  - phase v: also the PERs.
- The 𝕊-reading of `Γ, 🔒♯, ¶ₑ ⊢ a ≡ b` is equality of erased
  components at every raw erased point.
- The erased component of a code is its erased shape, and its
  contracted component is the code itself (with its PER). So:
  - code equality under ¶ₑ is equality of erased shapes;
  - code equality under ¶ is equality of codes.

**Ghost rules.**

| Rule | Why it holds |
|---|---|
| Pred-Erase | phase e is below phase c |
| Ghost-Irr | a ghost term's erased component lies in {⋆} |
| Dummy | in phase e only the erased component ⋆ is needed |
| Decode-Erased | a code under ¶ₑ gives an erased shape; under ¶ a type is only a shape (no valid points) |
| Decode-Eq-Erased | equal erased shapes ⇒ equal shapes ⇒ type equality in phase c |
| ●ₑ-Intro / Elim | boxₑ a ↦ (⋆, (a_e, a_c)); letboxₑ into a ghost motive ↦ (⋆, b_c[t_c.1, t_c.2]), well typed because the motive's erased layer is trivial; the PER of ●ₑA is A's, so ~ is respected |
| ○ₑ | boxₑ a ↦ (a_e, ⋆), unboxₑ t ↦ t_e (phase e only); ○ₑ-η compares erased components |
| H-ₑ | premise Γ ⊢ ¶, so phase c; H(e) ↦ e; the carrier {refl, err} is erased data, and the contracted data of Id is trivial |
| Id-β-Erased | `Γ, ¶ₑ ⊢ a ≡ b` gives a_e = b_e, so B(a, a, refl) and B(a, b, refl) have the same erased shape and J is cast_{σ,σ} = id raw (Lemma S) |
| ●ₑ-Elim-Shape (optional) | as SSF §2.4–2.5: erased layer u_e[ε_e], the rest by substitution |
| ST-Code under ¶ₑ | σ(○A) = σ(♭A) = σ(♯A) = σA, and σ(∀(i:I).T) = σ(T[a/i]) |

**Further cases.** Notation: a raw element of a code A is a *total
point* (a, c) with a ∈ E_{σA} and c ∈ C_{σA}(a); for a ghost code
a = ⋆, for a proposition a = c = ⋆. ∼, ≈ and casts act on total points,
and every cast is *fibred*: its erased component reads only erased data.
For a family B over x : A the erased shape depends only on the erased
argument, σ(B(a, c)) = τ(a) (Decode-Eq-Erased, "types are erased").

1. **Π(x:A).B, all sort combinations** (A of sort s, B of sort s′).
   - s′ = 𝕋: shape Π(σA, τ) with E = ∏_{a∈E_A} E_{τa} and
     C(f) = ∏_{a∈E_A} ∏_{c∈C_A(a)} C_{τa}(f a). For s = 𝔾 or ℙ the
     product over a is over {⋆}, so E = E_{τ⋆}: the erased layer takes
     no argument. For s = ℙ also C(f) = C_{τ⋆}(f). These are the
     telescopes Θ^e_A, Θ^c_A of the structural model (paper
     Fig. "model-core"), with Θ^v_A replaced by the PER.
   - s′ = 𝔾: a ghost shape, E = {⋆}, C(⋆) = ∏_a ∏_c C_{τa}(⋆).
   - s′ = ℙ: Prf[∀x ∈ V_A. B x = 1], sort-directed as in the core.

   The relation is the Pi clause on total points: (f, g) ≈ (f′, g′) iff
   (f a, g a c) ≈_{B(a,c), B′(a′,c′)} (f′ a′, g′ a′ c′) for all
   (a, c) ≈_{A,A′} (a′, c′), dropping the components a sort lacks. The
   cast is `f ↦ λa′. cast^e(f (k^e a′))` on the erased part and
   `g ↦ λa′ c′. cast^c(g (k^e a′) (k^c c′))` on the contracted part,
   with (k^e, k^c) the cast of the domains backwards; it is fibred
   because τ reads only a. Lemma S is the same induction, and Lemma F's
   Pi case reads verbatim on total points. λ and application are
   componentwise, so β and η hold raw in every layer. For a ghost domain
   the erased application is f itself, which is what Ghost-Irr on the
   argument needs in phase e.
2. **Σ(x:A).B, sort s ⊔ s′.** E = Σ_{a∈E_A} E_{τa} and
   C(a, b) = C_A(a) × C_{τa}(b), with {⋆} for what a sort lacks: a
   relevant Σ with ghost first component has E = E_{τ⋆} and
   C(b) = C_A(⋆) × C_{τ⋆}(b); a ghost Σ has E = {⋆} and
   C = C_A(⋆) × C_{τ⋆}(⋆); a propositional component contributes ⋆ and
   its truth value to validity (a subset type); Σ of two propositions is
   Prf of the conjunction. The relation is the Sg clause on total
   points and the cast is `(x, y) ↦ (cast x, cast_{τ x_e, τ′(cast x)_e} y)`,
   fibred. Pairs and projections are componentwise; η holds raw.
3. **+** (both summands of sort 𝕋, or both 𝔾). Relevant: as in the
   core, with C(inl a) = C_A(a), C(inr b) = C_B(b), C(err) = {⋆}. Ghost:
   E = {⋆}, C(⋆) = C_A(⋆) ⊕ C_B(⋆) ⊕ {err}. The relation is the Sum
   clause on total points. Case on a ghost sum into a ghost or
   propositional motive has erased component ⋆ and contracted component
   by cases on the contracted part, err going to the contracted error
   point of the motive at err. Into a relevant motive the erased
   component of the result would depend on which injection was taken,
   which is contracted data and not available in phase e: this is the
   side condition `κ = 𝔾 ⇒ κ′ ≠ 𝕋` of +-Elim.
4. **Id and J over a ghost or propositional A.** Id(A, a, b) has shape
   𝕀 (E = {refl, err}, trivial C), and refl ≈ refl iff a ~_A b on total
   points, as in the core. J(B; d; a, b, e) is
   cast_{σB(a,a,refl), σB(a,b,e)}(d a) as before. The motive's shape
   reads only erased data, and a, b have erased component ⋆, so for
   e = refl the two shapes are equal and J is the raw identity
   (Lemma S). This matches the structural model, whose refl branch for
   ghost A is d_e[a_e] without transport.
5. **Cumulativity.** Type-Cumul and Ghost-Cumul are inclusions
   Code_m ⊆ Code_{m+1} and Code^𝔾_m ⊆ Code^𝔾_{m+1} (§3.9), with erased
   shapes likewise. ∼ and ≈ are defined per code, by its least level, and
   casts by shape, so neither changes. Ghost-Form, `𝔾_m : 𝕋_{m+1}`: the
   relevant code G_m ∈ Code_{m+1} has a shape whose erased carrier is the
   set of ghost erased shapes of level m (each with E = {⋆}), with fibre
   over a shape the ghost codes with that erasure, and err the shape 𝟙
   with the code Prf(0). Its relation is ∼ at level m, and its cast
   against itself is the identity, so (L2)–(L4) are those of U_m. There
   is no cumulativity between sorts (paper §2.1); the explicit embedding
   Σ(x:A).𝟏_T of a ghost A into 𝕋 is case 2, with E = {⋆},
   C = C_A(⋆) × {⋆} and A's relation.
6. **The core ℙ as Σ(x:𝟏_T).ℙ.** Case 2 with A = 𝟏_T (E = C = {⋆}) and
   the ghost ℙ (E = {⋆}, C = Ω, err 0) gives E = {⋆}, C = {⋆} × Ω,
   err (⋆, 0), and (⋆, P) ≈ (⋆, P′) iff P = P′. So P ↦ (⋆, P) is a
   bijection from the core's shape ℙ (carrier Ω, err 0, relation =)
   that preserves err, the relation and the casts (identities on both
   sides). A core code P is read as ⟨⋆, P⟩ and decodes as
   El(snd ⟨⋆, P⟩) = Prf(P), the core's decoding. So the core
   interpretation is the extension's up to this renaming of raw points,
   Prop-Form and Prop-Irr included. Under ¶ₑ all these codes have
   erased component ⋆, and Decode-Eq-Erased gives Prop-Collapse, as in
   the syntax.

Not written out: inductive types in the ghost layer (vectors over a
ghost length; W-types with ghost arities). I expect them to follow §3.10
with the erased/contracted split of the structural model's vectors
(erased carrier the lists, the index contracted, the length constraint
in the PER). The optional ●ₑ-Elim-Shape is covered only by the table
above.

### 3.9 Existence of the inductive-recursive hierarchy

Work in ZFC with inaccessibles κ₀ < κ₁ < …. Fix n and assume 𝔖_m,
Code_m and σ for m < n, with |Code_m| ≤ κ_m.

1. **Shapes.** Define S^α ⊆ 𝔖_n and the carriers |σ| by recursion on
   α ≤ κ_n. S⁰ holds the constant shapes 𝟙, 𝕀, 𝔹, ℕ, ℙ and 𝒰_m
   (m < n), with their carriers (|𝒰_m| = Code_m). S^{α+1} adds Π(σ, τ),
   Σ(σ, τ) and W(σ, τ) for σ ∈ S^α and τ : |σ| → S^α, and σ ⊕ σ′ for
   σ, σ′ ∈ S^α, each with the carrier of §3.2 (§3.10 for W). Limits are
   unions. Put 𝔖_n := S^{κ_n}.
2. **Sizes.** By induction on α < κ_n, every carrier and S^α itself
   have size below κ_n. A Π-carrier is a product of fewer than κ_n sets
   of size below κ_n, and there are at most |S^α|^{|σ|} < κ_n maps τ;
   both bounds use that κ_n is a strong limit. |𝒰_m| = |Code_m| ≤ κ_m
   < κ_n. A W-carrier is a least fixed point reached after a regular
   number of steps below κ_n.
3. **Closure.** 𝔖_n is closed under the constructors: for σ ∈ 𝔖_n and
   τ : |σ| → 𝔖_n, |σ| < κ_n = cf(κ_n), so τ takes values in some S^β
   with β < κ_n, and Π(σ, τ) ∈ S^{β+1}.
4. **Codes.** Code_n with σ : Code_n → 𝔖_n is built in the same way:
   stage α + 1 adds the constructors of §3.3 applied to codes of stage
   α, with σ computed alongside, and adds All(I, T) and Ex(I, T) only
   when σ(T x) = σ(T y) for all raw x, y. That condition mentions σ
   only on codes of earlier stages. U_m (m < n) are constant codes.
   Sizes and closure are as for shapes.
5. **Cumulativity.** The stages for n + 1 contain those for n (the same
   constructors plus 𝒰_n and U_n, and κ_n < κ_{n+1}), so
   𝔖_n ⊆ 𝔖_{n+1} and Code_n ⊆ Code_{n+1}, with the same carriers and
   the same σ.
6. **The relations.** No code mentions ∼ or ≈, so they are defined
   afterwards by well-founded recursion. The *level* of a code is the
   least n with A ∈ Code_n, its *rank* the least stage at which it
   appears at that level. Each clause of §3.3 refers to ∼ or ≈ at
   codes of smaller (level, rank), or, for U_m, at level m. For W-codes
   there is an inner recursion on the trees (§3.10).

This is an instance of Dybjer–Setzer induction–recursion: the decoded
part is |·| for shapes and σ for codes. It is a single fixed definition
per level, with the lower levels as parameters, so one inaccessible per
level suffices. (As far as I know the set-theoretic models of the
*general* schema use a Mahlo cardinal; that is not needed here.)

### 3.10 W-types, and ℕ as an example

**Shape.** For σ ∈ 𝔖_n and τ : |σ| → 𝔖_n, |W(σ, τ)| is the least set
containing err and the trees sup(x, f) with x ∈ |σ| and
f : |τ x| → |W(σ, τ)|; err_W := err. Carriers are pointed, so every
sup node has at least one child slot, and every branch ends in err.

**Cast.** Different heads: constant err. W against W, by recursion on
the tree:
- `cast(err) := err`;
- `cast(sup(x, f)) := sup(x′, λy′. cast(f (k y′)))` with
  `x′ := cast_{σ,σ′} x` and `k := cast_{τ′x′, τ x}`.

So the label is cast as in Σ and the subtrees as in Π. Lemma S holds by
induction on the tree: k = id and x′ = x when the shapes agree.

**Code.** W(A, B) with B : |σA| → Code_n, shape W(σA, σ∘B).
- `W(A,B) ∼ W(A′,B′)` iff A ∼ A′ and Bx ∼ B′x′ for all x ≈_{A,A′} x′
  (as for Pi).
- `≈_{W(A,B), W(A′,B′)}`, by recursion on the trees: err is related to
  nothing, and `sup(x, f) ≈ sup(x′, f′)` iff x ≈_{A,A′} x′ and
  f y ≈ f′ y′ for all y ≈_{Bx, B′x′} y′.

**Lemma F for W**, by an inner induction on the (sum of the ranks of
the) trees, inside the outer induction on codes:
- (L2): the clause is symmetric.
- (L3), elements: given sup(x,f) ≈ sup(x′,f′) ≈ sup(x″,f″), the labels
  chain as for Sg (outer IH at A). For y ≈_{Bx,B″x″} y″, take the
  midpoint y′ := cast_{σBx, σB′x′} y as for Pi (y ∈ V_{Bx} by L1); then
  f y ≈ f′ y′ ≈ f″ y″, and the inner IH (L3) at the subtrees chains
  them.
- (L4): let sup(x, f) be valid. The outer (L4) at A ∼ A′ gives
  x ≈ x′ := cast x, so Bx ∼ B′x′. For y ≈_{Bx, B′x′} y′: as in Pi (L4),
  y ≈_{Bx,Bx} k y′, so f y ≈ f (k y′) by validity of sup(x, f); the
  inner IH (L4) at the subtree f (k y′) gives f (k y′) ≈ cast(f (k y′)),
  which is the subtree of the cast at y′; the inner IH (L3) chains.

**Rules.** sup is raw. The eliminator `wrec(P, s)` is raw recursion on
the tree: `wrec(err) := err_{P(err)}` and
`wrec(sup(x, f)) := s(x, f, λy. wrec(f y))`, so β holds raw. Validity
and respect for ~ hold by induction on related pairs of trees, using the
validity of s.

**Example: ℕ as a W-type.** Take A := Bool and B t := Prf 1 (successor:
one recursive argument), B f := Prf 0 (zero: none), B err := Prf 0 (large
elimination at err gives the code of 𝟎). Every arity has the single raw
point ⋆, so:
- a raw tree is a finite string over {t, f, err} ending in err:
  `x₁ … x_k ↦ sup(x₁, λ⋆. sup(x₂, … sup(x_k, λ⋆. err)))`;
- sup(t, g) is valid iff g ⋆ is; sup(f, g) is valid for *every* g,
  because the clause quantifies over related points of Prf 0, of which
  there are none; err and sup(err, g) are invalid;
- so the valid trees are those starting with t^k f, and two valid trees
  are related iff they have the same k, whatever follows the f.

V/~ is ℕ. The raw maps ℕ^err → W (0 ↦ sup(f, λ⋆.err),
S n ↦ sup(t, λ⋆. n), err ↦ err) and W → ℕ^err (by wrec) are inverse up
to ~ on valid points, so W(Bool, B) ≅ Nat through Id. But the relation
on W is not raw equality: under ♭ (raw equality on V) the W-type has a
different zero for every raw subtree, e.g. sup(f, ⟦λx:𝟎. 0⟧) and
sup(f, ⟦λx:𝟎. S 0⟧). This is the model's form of the fact that W-types
encode ℕ only up to funext, and it is why ℕ is a primitive shape:
ℕ^err is the initial algebra of X ↦ {err} + {0} + X, whose zero has *no*
argument rather than an argument of type 𝟎 (whose carrier is {⋆}, not
∅). Inductive types whose constructors have finitely many recursive
arguments (ℕ, lists, finitely branching trees) should be given such
primitive shapes, with the recursive arguments counted rather than
indexed by a shape; W(σ, τ) covers the infinitary ones. Indexed
families are not written out.

## 4. Frobenius (question 3c)

**Frobenius fails for SepTT-definable types.** Work in the empty
context. Let:
- `B̂ := ♭○Bool`, a closed type, hence crisp;
- points `t̂ := (box tt)♭`, `f̂ := (box ff)♭` and
  `ê := (box (exfalso_Bool ⋆))♭`, where ⋆ : 𝟏 ≅ 𝟎 under ¶ makes the
  last box well typed.

In M_set:
- σ(B̂) = 𝔹, every raw point of 𝔹 is valid, and ~ is raw equality;
- `Id_{B̂}(x, t̂)` is valid iff x = tt raw, and likewise for f̂ and
  ê = err.

Write `x ∈ {c₁, c₂}` for `●(Id_{B̂}(x, c₁) + Id_{B̂}(x, c₂))`, a
proposition. Define

```
R(b, x) := ●( (Id_Bool(b, ff) × x ∈ {t̂, f̂}) + (Id_Bool(b, tt) × x ∈ {f̂, ê}) )
S(x)    := x ∈ {t̂, ê}
ψ(b)    := ♯ Σ(x : B̂). R(b, x)              (b : Bool)
φ       := ♯ Σ(x : B̂). S(x)
```

**ψ is shape-constant in b**, without ST: by ♯-Cong, Σ-Cong and
Prop-Collapse. With ST its shape is Σ(𝔹, 𝟙). Writing points by their
first component:
- ψ(ff) = ({t, f}, total);
- ψ(tt) = ({f, err}, total);
- φ = ({t, err}, total).

These are exactly the structures of SSF §4.6. The **intrinsic meet is
definable** here: `ψ(b) ∧ φ = ♯Σ(x:B̂). R(b,x) × S(x)`, since the meet
of two total-on-domain structures is total on the intersection. So
both sides of Frobenius are SepTT types:

```
E₁ := ∃(b:Bool). ♯Σ(x:B̂). R(b,x) × S(x)        = ({t, err}, =)
E₂ := ♯Σ(x:B̂). ●(Σ(b:Bool). R(b,x)) × S(x)      = ({t, err}, total)
```

E₂ is the meet of ∃_bψ with φ: semantically ∃_bψ = ({t,f,err}, total)
by the chain t–f–err, which is the same as ♯Σ(x).●Σb.R. The canonical
map E₁ → E₂ is definable and is the identity in D:

```
s ↦ open s as [b]y in ( ⟨fst y′, ⟨box_●⟨b, π₁(snd y′)⟩, π₂(snd y′)⟩⟩ )♯     where y′ := y_♯
```

There is **no map E₂ → E₁ that is the identity in D**: by soundness in
M_set it would give ({t,err}, total) ≤ ({t,err}, =). So
`∃(ψ ∧ p*φ) ≠ (∃ψ) ∧ φ` for definable ψ and φ. Internally, φ relates
the t̂-point and the ê-point, while E₁ does not.

The example uses ♭ essentially: raw equality makes err valid and
distinguishable. It also uses ♯ essentially, for a non-discrete
relation on a proper subset.

**What does hold.** Let ψ be a family on a pulled-back shape and φ a
structure on the base. The canonical map ∃(ψ ∧ p*φ) ≤ ∃ψ ∧ φ always
exists, and:
1. **On domains Frobenius always holds**:
   `⋃(V_i ∩ W) = (⋃ V_i) ∩ W`. Equivalently,
   `♯∃(ψ ∧ p*φ) = ♯(∃ψ ∧ φ)`. Sets are distributive; only the relations
   are not.
2. **If φ is discrete** (~_φ is raw equality on W, e.g. φ ≅ ♭φ), both
   sides are (⋃(V_i ∩ W), =). Equality follows.
3. **If every ψ(i) is discrete**, both sides are discrete on the same
   set.
4. For φ a proposition pulled back (`P ∧ −`, i.e. ∃(_:P).−), and for
   the cartesian conjunction A × −, Frobenius holds (SSF §4.6).

Precisely, Frobenius holds at (ψ, φ) iff every (⋃_i ~_{ψ(i)})-chain
between points of W can be replaced by one that stays inside W. In the
counterexample the chain t–f–err leaves W at f.

## 5. Updated rule/adjunction table (question 3d)

The bijections, now judgemental in both directions:

```
Hom_Γ(A, ∀(i:I).T)   ≅  Hom_c,Γ.I(p*A, T)      t ↦ (t x)•i,     u ↦ λx.Λi.u
Hom_Γ(∃(i:I).T, C)   ≅  Hom_c,Γ.I(T, p*C)      c ↦ c([i]x),     d ↦ λs. open s as [i]x in d
```

The round trips are:
- ∀-β and ∀-η;
- ∃-β, and the now judgemental ∃-η: `λs. open s as [i]x in c([i]x) ≡ c`.

| Syntax | Adjunction content | With ST |
|---|---|---|
| Form premise (T ≅ T[j/i] under 🔒♯,¶) | T lies over the pulled-back shape | **∀(i:I).T and ∃(i:I).T lie in the same syntactic fibre (ST-Ty)** |
| ∀-Intro, ∃-Elim premises | transposes lie in Hom_c | automatic for maps that are identities in D (§1.8) |
| ∀-β, ∀-η | first bijection | η strengthened to a single instance |
| ∃-β, ∃-η | second bijection | **η judgemental (derived)** |
| ∀-Irr, ∃-Irr | counit and unit land in Hom_c | **derivable**; strengthened to `g•a ≡ g` and `[a]t ≡ t`: the counit and unit are *identities in D*, i.e. ≤ in the syntactic preorder |
| Coe, Coe-Irr | substitution property of Eq, as a raw identity | `∃_δψ ≤ φ(y)` now holds syntactically (`open … ≡ coe_ε w ≡ w` in D) |
| substitution rules | Beck–Chevalley | unchanged |
| ST for ○ | — | **top of the fibre, judgementally unique** (`○A ≅ ○B` in Γ for equal shapes) |
| ST for ♯ | — | fibrewise closure operator |
| ST for ♭ | — | fibrewise interior on the crisp part; ♭ ⊣ ♯ within the fibre |
| H (+ optional H-Irr) | internalised Eq-Contracted♯ at ♭-types | with H-Irr, H is the identity in D |

## 6. What remains conjectural, and doubts

- **Lemma 0: resolved (mechanised)**, `LocksPhase.v`. TyEq-Unlock¶ is
  its type instance, the lemma `tyeq_unlock_phase`; it is not a rule.
- **Functionality: mechanised** (`Functionality.v`) with its
  presuppositions as hypotheses; without them only under ¶ₑ.
- **Normalisation and decidability with ST: resolved (mechanised).**
  The Coq development now includes ST (code-level under ¶ₑ as primitive,
  `st_open` … `st_exists`; type-level under ¶ derived, `tyeq_st_*`; the
  five term rules `st_unbox`, `st_sel`, `st_inst`, `st_fint`,
  `st_pack`). Its decision procedure implements ST by reduction where ¶
  holds, so normal forms are shape erasures; soundness, `tmeq_dec`,
  `tyeq_dec` and judgemental ∃-η (`exists_eta`) are axiom-free.
- **Non-derivability claims** rely on normal forms (conjectural):
  `○A ≤ ∀(i:𝟎).A` (§1.7), and `∀ ≇ T[a/i]` without ST (verdict 2).
- **M_set.** On paper only, not formalised (by the author's decision,
  not before conservativity). The construction of §3 is complete in its
  definitions; Lemma F is proved in all cases for the core codes (§3.4),
  the existence of the hierarchy is sketched (§3.9), and W-types, with
  ℕ as the example, are sketched (§3.10). Not written out: indexed
  inductive families.
- **Ghost layer.** The core ghost rules, Π, Σ and + in all sort
  combinations, Id/J over ghost types, cumulativity and the embedding
  of the core ℙ are checked (§3.8). Not written out: inductive types in
  the ghost layer.
- **H-β from H-Irr** needs injectivity of Id up to ≡ (metatheory).
- **Doubt: ♭-η.** I derive full positive ♭-η from ST and check it in
  both models. I have not checked it against the cohesive (sheaf-style)
  intended models of spatial type theory. There, as far as I know,
  judgemental positive η for ♭ holds, because let is interpreted by
  composition with an isomorphism. In any case M_set and the
  structural model are the models SepTT relies on.
