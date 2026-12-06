# Extension types, the ♯-lock, ¶ and fibrancy: a precise account

Status: **extension types have been dropped from SepTT** (author's
decision, 6 Dec 2026; `separated-type-theory.md` §13). This note is the
rationale, and the paper's section "Why not extension types" is written
from it. The relaxed formation rule of §7 was a proposal and is not
adopted. Originally: explanation agreed with the author (6 Dec 2026),
plus a proposed relaxed formation rule (§7) that was never in the paper
or the Coq development. Supersedes the informal "naturality" discussion in
`separated-type-theory.md` §12, which it makes precise.

## 1. The model

The intended two-level (separated) model, made explicit.

- **Objects.** An object is A = (|A|, V_A, ~_A): a set |A| of raw
  structures, a subset V_A ⊆ |A| of valid elements, and an equivalence
  relation ~_A on V_A, the observational equality. Every type has raw
  structures that are not valid; e.g. |𝟎| = {err}, V_𝟎 = ∅ (the
  default/error elements of the Coq translation).
- **Contexts** are interpreted as objects (|Γ|, V_Γ, ~_Γ).
- **Types.** A type A over Γ gives a raw set |A(γ)| at *every* raw
  point γ ∈ |Γ|, and validity V_{A(γ)} and ~ only at *valid* points
  γ ∈ V_Γ.
- **Terms.** A term t : A over Γ is a raw function γ ↦ t(γ) ∈ |A(γ)|
  defined on every raw point. At valid points it preserves validity and
  respects ~ (below).
- **Fibrancy is a property of validity.** A is fibrant if, for valid
  γ ~_Γ γ′, there is a correspondence between V_{A(γ)} and V_{A(γ′)}
  (total and functional up to ~), coherently. Id and J need this:
  Id_A(a, b) is valid at γ iff a(γ) ~ b(γ), and J transports along the
  correspondences. Terms respect them. Fibrancy mentions only valid
  points, valid elements and ~: raw-but-invalid points impose nothing.
- **Two worlds, two judgement forms.**

  | World | Δ ⊢ a ≡ b : A means |
  |---|---|
  | 𝔼 (unlocked) | ∀δ ∈ V_Δ. a(δ) ~ b(δ) |
  | 𝕊 (behind ⚿♯) | ∀δ ∈ \|Δ\|. a(δ) = b(δ) (raw equality, every raw point) |

- **The lock is a functor** L : 𝔼 → 𝕊. It keeps raw structure and
  validity and replaces ~ by raw equality as judgemental equality.
  Γ, ⚿♯ is interpreted as L(Γ). Types behind the lock are still the
  fibrant types seen through L; that is why Id stays semantic there
  (its validity still records ~) and J still transports.
- **¶ is a subterminal**, ¶ = (1, ∅): one raw point, no valid point.
  Γ, ¶ is Γ × ¶: the same raw points as Γ and no valid points.

## 2. Proving under ¶ versus demanding that the context proves ¶

- **Proving under ¶**, Γ, ¶ ⊢ J: J evaluated over Γ × ¶.
  - In 𝔼 this is **not free**: it removes every valid point, so every
    equation becomes vacuous ("¶ makes every type inhabited and all
    elements equal").
  - In 𝕊 it is **free**: judgements range over raw points and ¶
    removes none. It only makes more terms typable (⋆ : 𝟎, unbox,
    defaults); equations about them are as strong as without ¶.
- **Demanding that the context proves ¶**, a premise Γ ⊢ ¶: the rule
  applies only in contexts with a map to ¶, i.e. with V_Γ = ∅. In 𝔼 any
  equation concluded there is vacuous; in 𝕊 (e.g. L(Γ₀) × ¶) it has
  content.

## 3. What the lock-related rules rest on

- **Weakening under ⚿♯** (Γ ⊢ t : A ⟹ Γ, ⚿♯ ⊢ t : A) is L applied
  to terms: L is a functor.
- **Eq-Structural** (lock comes off): raw equality at every raw point
  implies ~ at every valid point, since = ⊆ ~.
- **Eq-Contracted♯** (L(Γ) × ¶ to L(Γ)): ¶ is free in 𝕊, both contexts
  have the same raw points.
- **Equalities do not move under the lock**: a ≈ b in 𝔼 does not give
  a = b in 𝕊. The admissible `tmeq_sharp_in` / `tmeq_phase_sharp` hold
  only because every syntactic equality rule happens to be raw-valid.
- **Fibrancy under ¶ is vacuous**: Γ × ¶ has no valid points, so every
  raw family is a fibrant type over it and every raw function a term.

## 4. Extension types

```
Ext-Form    Γ ⊢ A type     Γ, ¶ ⊢ b : A             (+ a restriction, §6–7)
            ───────────────────────────
            Γ ⊢ Ext(A; ¶ ↦ b)

Ext-Intro   Γ ⊢ a : A      Γ, ⚿♯, ¶ ⊢ a ≡ b : A
            ──────────────────────────────────
            Γ ⊢ inS a : Ext(A; ¶ ↦ b)

Ext-Elim    Γ ⊢ c : Ext(A; ¶ ↦ b)
            ─────────────────────
            Γ ⊢ outS c : A

Ext-Irr     Γ ⊢ ¶      Γ ⊢ c : Ext(A; ¶ ↦ b)
            ────────────────────────────────
            Γ ⊢ outS c ≡ b : A
```

Ext-β and Ext-η as usual.

**The boundary.** b is a term over Γ × ¶, a context with no valid
points, so b is an *arbitrary raw function* γ ↦ b(γ) ∈ |A(γ)|: typing it
under ¶ imposes no validity and no fibrancy. This is the precise sense
of "boundary point": a raw section of A chosen in the world where
validity and fibrancy are switched off.

### (a) The strict fibre (current rules)

|Ext(γ)| = {b(γ)}, validity {b(γ)} ∩ V_{A(γ)}, ~ from A, outS the
inclusion.

- **Ext-Irr** needs no lock in its statement. In 𝔼 its conclusion is
  vacuous; in 𝕊 (e.g. L(Γ₀) × ¶) it says raw outS c = b at every raw
  point, which holds because |Ext(γ)| is a singleton. Its content lives
  only in 𝕊, reached "by other means" (inside the premise of
  Eq-Contracted♯ or ∀-Intro).
- **Ext-Intro.** inS a must be a raw function into {b(γ)} at *every raw
  point*, so the premise must say ∀γ ∈ |Γ|. a(γ) = b(γ). The only
  judgement saying this is the 𝕊-judgement over L(Γ) × ¶, i.e.
  Γ, ⚿♯, ¶ ⊢ a ≡ b. The lock-free premise Γ, ¶ ⊢ a ≡ b is an
  𝔼-judgement over a context with no valid points: vacuous.

So the lock in Ext-Intro is semantically justified, not by
Eq-Structural, but by (i) terms being raw functions on all raw points
and (ii) raw equality everywhere being what judgements behind L express.
It is also what makes L commute with Ext.

### (b) "Only add the proposition"

Read in 𝔼, the proposition contributes nothing, so Ext_𝔼 = A and the
lock-free Ext-Intro is sound. Read in 𝕊 (type formed behind the lock) it
is the strict fibre. The meaning depends on the world and **L does not
commute with Ext**: L(Ext_𝔼) = L(A). Syntactically, weakening commutes
with every former, so elements of extension types formed outside would
be mere elements of L(A) behind the lock and Ext-Irr must not apply to
them.

## 5. Fibrancy and the counterexample

Ext-Form takes b, chosen where fibrancy is vacuous, and builds a type
over Γ, which has valid points. That type must be fibrant. For the
strict fibre this is a real condition:

> **(F)** For valid γ ~_Γ γ′: b(γ) is valid iff b(γ′) is valid; when
> both are valid they correspond under A's transport.

Typing b under ¶ guarantees nothing of the kind.

- **T(h) = Ext(ℙ; ¶ ↦ h ⋆)** over Γ = 𝟎 → ℙ. Raw functions include
  their value at err; all are valid; ~_Γ is total (funext). b(h) =
  h(err). With f(err) = 𝟏, g(err) = 𝟎 we have f ~ g but the boundaries
  are valid and not ~-related: (F) fails. The funext counterexample is J
  in this non-fibrant family; Ext-Irr read in 𝕊 exposes the mismatch and
  Eq-Structural carries it back to 𝔼.
- **Crisp boundaries.** Over ♭Γ = (|Γ|, V_Γ, =), ~ is equality: (F) is
  trivial. Every family over a discrete base is fibrant.
- **Closed lock.** If b depends on ordinary variables only through ●,
  then b is constant along ~ in them: (F) holds (given §7's caveat on A).
- **∀ needs no such condition.** Its raw part is T's (made independent
  of i by the formation premise) and its validity is the intersection
  of T's; it introduces no raw data chosen under ¶, so its fibrancy
  follows from T's.
- **Meaning (b) does not escape (F).** Extension types formed behind the
  lock are the strict fibre and must still be fibrant there (J operates
  in 𝕊 along semantic paths); those formed outside satisfy (F) only
  because they are A in disguise.

## 6. Consequences

- Removing the lock from Ext-Intro breaks meaning (a) and, under (b),
  makes extension types formed outside the lock useless (they are A);
  those formed behind it are subject to (F) again.
- **The restriction is (F).** Crispness and the closed lock are two
  sufficient syntactic conditions for it.
- Exact (F) is a fibrancy judgement on a raw section. A two-level type
  theory with fibrant and non-fibrant types could express it, but the
  author prefers to avoid 2LTT; good syntactic fibrancy conditions are
  subtle and still active research in HoTT. So we look for a syntactic
  rule implying (F) that covers all known uses.

## 7. Proposed relaxed formation rule (not yet adopted)

### 7.1 Discreteness

A variable is **discrete** if it is crisp, or its type is a ♭-type ♭Y,
or its type is a proposition (sort ℙ). Semantically ~ is raw equality
on ♭Y (♭ = ΔU) and props have one raw point, so along ~ a discrete
coordinate does not move raw. Discrete types reached through ♭-induction
(e.g. toFlat : ℕ → ♭ℕ) count by substitution: form the extension type
over z : ♭ℕ, then substitute z := toFlat n.

### 7.2 The closed lock with discrete passage

Behind Γ; 🔒●_P, a variable x : X of Γ is available
- as x : X itself if it is discrete;
- otherwise only through ●_P (rule Var-Closed: box_●(x) : ●_P X).

In the ghost extension, annotations are typed as erased, so
annotation-only uses are ●ₑ-uses (author's remark: annotation-only is
the same as validity-only).

### 7.3 The rule

```
Ext-Form    Γ ⊢ A type     Γ; 🔒●_P; ¶_P ⊢ b : A
            ──────────────────────────────────    provided A is (i) or (ii)
            Γ ⊢ Ext(A; P ↦ b)

  (i)  A is formed behind the closed lock: Γ; 🔒●_P ⊢ A type;
  (ii) A is an identity type Id_T(x, y), formed in Γ.
```

(In the ghost extension A is available behind 🔒●ₑ as an erased
annotation, so the boundary typing makes sense in case (ii).)

### 7.4 Soundness via (F)

- **Case (i).** A and b depend on non-discrete coordinates only through
  ●_P, whose raw part is a single point and whose validity (inhabitation)
  is ~-invariant. Along γ ~ γ′ the discrete coordinates are raw-equal,
  so A(γ) = A(γ′) (transport is the identity) and b(γ) = b(γ′) raw.
  (F) holds.
- **Case (ii).** In the separated model paths carry no structure:
  |Id_T(x, y)| = {refl, err}, independent of x, y, T; all valid elements
  are ~ (a subsingleton). A raw-constant boundary (refl) is valid iff
  x ~ y, which is ~-invariant because x, y are terms. (F) holds.
- **Open:** a general condition on A replacing (i)/(ii): "A's raw carrier
  and transport do not depend on non-discrete coordinates except through
  validity". Not checked; e.g. Π(z : 𝟎). El(F z) has a raw carrier that
  depends on the raw value F(err).

### 7.5 Coverage

| Use | Covered? | How |
|---|---|---|
| H (derivation via T(u) = Ext(A; ¶ ↦ unbox u), u crisp) | yes | (i), u and A crisp |
| Structural funext refutation | yes | via H, or (i) with crisp u |
| Validity-only dependence (proofs, ●) | yes | (i) |
| Boundaries over ℕ, Bool, … | yes, up to propositional equality | (i) after toFlat |
| R(X, Y) = Ext(Id 𝒰 X Y; ¶ₑ ↦ refl), the vector example | yes | (ii); refl's annotation is erased |
| T(h) | rejected, correctly | h non-discrete, b uses it raw |
| ∀ encoding Σ(r : ○T₀). Π x. Ext(T; ¶ ↦ unbox r) | rejected, correctly | r non-discrete |
| Singletons Ext(A; ¶ ↦ a), a an ordinary term | no | fibrant by (F) but raw-varying |

What remains outside is exactly the boundaries that satisfy (F) by
~-invariance rather than raw invariance (singletons and similar). Those
need a genuine fibrancy judgement.

### 7.6 Unchanged

Ext-Intro (lock in the premise, §4(a)), Ext-Irr, Ext-Irr-Id, H at
♭-types, ∀ primitive.
