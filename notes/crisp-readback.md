# The crisp readback: shape-only glue with raw path actions (11 Dec 2026)

> **Superseded as a proof route (11 Dec 2026, `two-step.md` E43).** An
> independent review found gaps in §1 (`G_U`), §3 (`valid_♭`) and §9
> ((Nat♭) needs data term glue cannot supply). The current route is
> `glue-model.md`. It reuses the raw-path machinery here, with the
> corrections listed there.

This is obligation 2 and the set-up of obligation 3 of
`conservativity-plan.md`. It consolidates `two-step.md` E37, E38 and
E40, and replaces `shadow-world.md` §1–2, whose raw-`std` design fails
at `♭`-typed code arguments (E36). `shadow-world.md` §3 (H) and §4 (the
chain rule) carry over, restated in §8–§9 below. Where the log and this
document disagree, this document is current.

**Lineage, in one paragraph.**
- E29–E35 read crisp data through raw values with standard links. E36
  showed that raw codes cannot see the respect data.
- E37–E38 carried the standard side as a partial, junk-sensitive
  *glue*, with respect (`Coh`) at function types compared with a
  standard value.
- E39 found that `○-Cong` puts non-respecting elements into `♭○(B →
  U)`, and that `Coh` is not a proposition without UIP.
- E40 hunted for a counterexample and found none. The groupoid model
  (`groupoid-model.md`) is Hofmann–Streicher on MLTT, and it shows the
  fix:
  - respect is the raw action of every element on raw paths, not data
    compared with a standard value;
  - validity is a proposition;
  - glue types depend only on shape.

**Ambient theory.**
- The target is MLTT with `SProp` and funext; no UIP, no univalence,
  no propext.
- `L X := now X | later (D : SProp) (D → X)`, with `def : L X →
  SProp` and `val : (m : L X) → def m → X` (`PartialShadows.v`).
- `Box : SProp → Type`.
- An **`L`-algebra** is a type `X` with `alg : (D : SProp) → (D → X) →
  X`. `L X` is one, by flattening, and `Π` and `Σ` of `L`-algebras are
  pointwise. All glue types are `L`-algebras.
- **Match on `now` first.** In `L`, `later ⊤ (λ_. x) ≠ now x`. They
  are equal only with propext for `SProp` and a `Σ`-presentation of
  `L`, which we avoid. So every operation on raw paths first matches
  `inl (now e)`, a defined identity (§1), and acts by `ap` along `e`.
  Only otherwise does it use a guarded definition. So raw actions send
  `r` to `r` *judgementally* (`RawPathGlue.v`, `apRG`).
  - *Why this is needed.* Hereditary substitution of crisp variables
    contracts `J`- and H-redexes on `refl` inside box bodies. (Nat♭)
    then compares `tr_r(G d)` with `G d` as points of a glue type.

## 1. Glue types and raw paths, by shape

Every phase-0 type `A` has a **glue type** `G_A` and a family of **raw
paths** `R_A(w, w')`, with a reflexivity `r_w`. Both are determined by
the *shape* of `A`, i.e. by `A` up to type equality under `¶`.

**Why shape.** `○-Cong` makes `⌜♭○A⌝ ≡ ⌜♭○A'⌝` whenever `A ≡ A'`
under `¶`, and `⟦♭○A⟧ := G_A` (§4). For example, every pair of
propositions `P`, `Q` gives `⌜♭○P⌝ ≡ ⌜♭○Q⌝`. Prop-Collapse and the
type congruences propagate this through every former. E38's
`G_P := L(Box ⟦P⟧)` violated it.

A raw path is **either** a partial identity **or** a value part:
```
R_A(w, w') := L(w = w') + V_A(w, w')          r_w := inl (now refl)
```
Every raw path has a value part: for `inr v` it is `v`, and for
`inl ℓ` it is *derived* from `ℓ` (`ℓ ↦ V(ℓ)`, defined by `J` and
`alg`). So the two never disagree.

| shape of `A` | `G_A` | value part `V_A(w, w')` |
|---|---|---|
| proposition | `𝟏` | `𝟏` |
| data (`Bool`, `ℕ`, `+`, …) | `L ⟦A⟧ₛ` (shape reading) | `L(Σ(f : def w → def w')(f' : def w' → def w). Π d. val w d = val w' (f d))` |
| `U` | `L U` (partial standard codes) | as for data, with paths of codes |
| `El X` | partial elements of `X`'s partial code | as for data, over the code |
| `Π(x:B).C` | `Σ(ap : Π w. G_C(w)). apR : …` (§2) | `Π w. R_C(g w, g' w)` |
| `Σ(x:B).C` | `Σ(w : G_B). G_C(w)` | `Σ(ρ : R_B(w₁, w₁')). R_C(tr_ρ w₂, w₂')` |
| `Id_A(a, b)` | `R_A(a, b)` | as for data, with `unlift` of raw paths (`Φ`) |
| `♭A'`, `♯A'`, `○A'` | `G_{A'}` | `V_{A'}` |
| `∀(i:I).T`, `∃(i:I).T` | `G_T`: the shape of `T` does not depend on `i` (the constancy premise) | `V_T` |
| `Param(I)` families | as `Π` out of `G_I` into `G_U`, with the trivial raw action along index paths | pointwise |

Notes on the table.
- **Why a value part.** Two valid glue points can differ only in how
  their definedness is presented, e.g. `later D k` and `now x` with
  `val (later D k) d = x`. They are standard-equal, and `Ψ` (§5) must
  give a raw path between them. A partial path of *glue points*,
  `L(w = w')`, cannot: identifying them would need propext for
  `SProp`. The value part is a partial path of *standard values*.
- **Why a definedness transfer `f`.** Transport in `El` along a value
  part has to keep the definedness of the element it moves. Otherwise
  transport along `r` would change it, which `tr_r = id` forbids. With
  `f` it is
  `tr (D, k) := (D, λz. (f (k z).1, transport (p (k z).1) (k z).2))`,
  which is the identity on `r` by η. `Ψ` gives `f := λ_. d'` and
  `f' := λ_. d`. The reverse transfer `f'` is used by `†`.
- **Why an identity alternative.** A value part does not determine a
  path of glues: at `Π` the `apR` components are missing, and at
  `L`-shapes the definedness presentation is. Formers over `♭`-codes
  need such a path (§2), and so does validity in `♭A` (§3). It is an
  *alternative*, not a second component, for two reasons:
  - a pair could carry a value part and an identity that disagree, and
    an opaque crisp path would then read back inconsistently at
    ordinary and at `♭`-positions;
  - "is `inl`" is a decidable tag, so `valid_♭` is an `SProp`.
- **`alg` on raw paths** produces `inr` of the `alg` of value parts. A
  guard `D` does not reveal which constructor `k d` has. `alg` is only
  used under validity guards at ordinary positions (`lift`, `Ψ`), so
  nothing is lost.
- **Matching.** Raw actions match `inl (now e)` first and act by `ap`
  along `e`. So `r ↦ r` judgementally (see "Match on `now` first" in
  the ambient theory).
- **Proofs** are erased in `¶`-normal forms, so the glue of a proof is
  `tt`. Which proposition it proves is recorded only by validity (§3).
- **Value parts at `Π`** are pointwise families of full raw paths over
  *all* glue points, with no naturality (groupoid model §1.4: funext
  needs fillers at invalid points).
- **Points of `Id` are raw paths** (groupoid model §3). This is what
  makes `J` and H act on junk.
- **The error path** is `inr` of `later ⊥ (λ_. ·)` at `L`-shapes, and
  pointwise at `Π`.
- **`idtoR e := inl (now e)`.**
- **Composition** `∘ : R_A(w₁, w₂) → R_A(w₂, w₃) → R_A(w₁, w₃)`, needed
  by applications whose function and argument both vary (§7). It
  matches identities first: on the left, then on the right. So
  `inl (now e) ∘ ρ` and `ρ ∘ inl (now e)` are `ρ` transported along `e`.
  - `r` is then a judgemental unit on both sides, except when *both*
    arguments are identities. In MLTT, concatenation cannot be
    judgementally unital on both sides.
  - That case never arises from a term's raw action. On an identity
    input `inl ℓ`, a term acts directly, by `inl` of `ap` of its glue
    function along `ℓ`, without composing (§2).

  Otherwise:
  - two identities give an identity;
  - value parts compose by composing transfers and concatenating paths
    at `L`-shapes, and pointwise at `Π`;
  - a mixed pair uses the derived value part of the identity.

  `∘` preserves validity, since identities are valid everywhere.
- **Involution `†`.** Raw paths have a raw inverse
  `† : R_A(w, w') → R_A(w', w)`, as in the groupoid model (§2 there).
  - `(inl ℓ)† := inl (sym ℓ)`.
  - Value parts carry their transfers *in both directions*. At
    `L`-shapes a value part is `L(Σ(f : def w → def w')(f' : def w' →
    def w). Π d. val w d = val w' (f d))`, and `†` swaps `f`, `f'` and
    reverses the path. At `Π` it is pointwise.
  - `r† ≡ r` judgementally.
  - `†` preserves validity.
  - It is needed by transport in `Π`-shaped families, which goes
    backwards in the domain.
- **Types act on raw paths, by recursion on the family's shape.** A
  family `C` over `B` has a transport `tr^C_ρ : G_C(w) → G_C(w')` for
  `ρ : R_B(w, w')`, defined from the normal form of `C` as in the
  groupoid model (§1.2, §3 there):
  - **neutral `El X`**: transport in `El` along `X`'s raw path in `U`,
    `X(ρ)`. On `inl (now e)` it is `tr_e`; otherwise it is transport
    along the value part, as in the note on definedness transfer;
  - **`Π(z:D).E`**: conjugation,
    `(tr f).ap z := tr^E(f.ap(tr^D_{ρ†} z))`, with the same pattern on
    `apR`;
  - **`Σ`**: componentwise, the second along the first;
  - **`Id_A(a, b)`**: `e ↦ b(ρ) ∘ tr^A_ρ(e) ∘ a(ρ)†`, where `tr^A_ρ` acts
    on raw paths of `A`;
  - **propositions**: `tt ↦ tt`. **Data**: the identity;
  - **`♭`, `♯`, `○`**: as for the underlying family.

  Every clause matches `inl (now e)` first. So `tr_r = id`
  judgementally, using `r† ≡ r` and the unit laws of `∘`.
  - Transport never uses `ρ`'s own identity, except through `X(ρ)`
    at a neutral code. A crisp `J` along `funext h` has a raw path that
    is not an identity, yet its glue must be defined. At phase 0, a
    variable `y` of a type `B` without an outer `♭` occurs only at
    positions of type `B`. A `♭`-position would need `y♭`, which needs
    `y` crisp. So the motive's raw action in `y` uses only `valid_B`,
    which a funext path satisfies. A variable of type `♭A` occurs at
    `♭`-positions. Its paths in a crisp `J` are crisp elements of
    `Id_{♭A}`, which are valid there and so are identities (`inl`).
  - **Laws**, for valid `ρ`:
    - `tr` preserves validity;
    - `unl(tr_ρ z) = transport_{Φ ρ}(unl z)`. At neutral `El` this is
      `trE_law` in `GlueDep.v`; at `Π` it follows by funext from the
      domain and codomain laws.

## 2. Function glue and the actions of formers

`G_{Π(x:B).C} := Σ(ap : Π w. G_C(w))
  (apR : Π w w' (ρ : R_B(w, w')). R_C(tr^C_ρ(ap w), ap w')).
  Π w. apR(r_w) = r_{ap w}`.

There is no standard component and no `Coh`.
- **The glue of a term** sends `inl ℓ` to `inl` of `ap` along `ℓ`. So
  its `apR(r) = r` holds judgementally, and the last field is `refl`.
  The same holds for `lift`, `alg` and `Ψ`, provided they too match
  identities first.
- **An opaque glue point**, such as the value of an ordinary variable
  of function type, has arbitrary `apR`, and the last field is data. It
  is needed by (Nat♭) (§9 (a)).
- **A 2-dimensional raw action (E42).** Function glue also carries:
  - `apR₂ : R²(σ, σ') → R²(apR σ, apR σ')`;
  - `apR∘ : R²(apR(σ ∘ τ), apR σ ∘ apR τ)`.

  Here `R²` are *raw 2-paths*: a partial identity, or a value part.
  At `L`-shapes a value part is a partial 2-path between paths of
  shape-level standard values; at `Π` it is pointwise. They are
  shape-level, so they belong to the glue for every glue point. Term
  glue has them by induction; opaque points carry them as data.
  Type-directed links `Φ₂` (valid raw 2-path ⇒ 2-cell) and `Ψ₂` (2-cell
  ⇒ valid raw 2-path) go with them. This is the groupoid model's `≈`
  and strict functoriality, made proof-relevant, and it is what the
  chain rule of §9 (b) needs at an opaque crisp function. At set
  codomains it is trivial.
- **Raw actions of terms.** On an identity input `inl ℓ`, every term
  acts by `inl` of `ap` (along `ℓ`) of its glue as a function of `x`.
  On a value part it acts compositionally. **Applications act by
  syntactic cases**, so that the unit laws are judgemental where
  substitution needs them. The raw action of `F N` in `x` on a value
  part is chosen by cases on the normal form:
  - if `F` does not mention `x`, it is `apR_F(N(ρ))`;
  - if `N` does not mention `x`, it is `F(ρ)` at `N`;
  - otherwise it is the composite.

  Variable-freeness is decidable on normal forms, and a term that does
  not mention `x` has action `r`.

**Glue of terms.** It is computed per `¶`-normal form, compositionally.
A binder ranges over *all* glue points of its shape, so the binder's
`¶`-type is never consulted, and E35's directing types are not needed
for the glue. Validity is type-directed and is only asked of phase-0
terms, whose phase-0 types supply it (§7).
- `λx. M` ↦ `(λw. G(M)[w/x], λρ. G^R(M)[ρ/x], …)`, where `G^R(M)`
  is the raw path action of `M` in `x`, defined by the same recursion.
- An application is `ap` (respectively `apR`) of the head. The glue of
  a redex is therefore the glue of its contractum, by construction
  (E38).
- `flet u = p in N` ↦ `G(N)[G(p)/u]`, and on paths `N`'s action. This
  is positive `♭`-η, as shape transparency demands.
- Introductions and eliminations of `♭`, `♯` and `○` are the identity
  on glue, as shape transparency demands (`a♭ ≡ a`, `sel M ≡ M`,
  `unbox(box M) ≡ M` under `¶`).
- `J_C(d, a, b, e)` ↦ `tr^C_{G(e)}(G(d))`. **H** is the same formula over
  `♭A`. `J`-β and H-β hold judgementally on `r`.
- **funext** `h : Π x. f x = g x` ↦ `inr (λw. G(h)(w))`, a pointwise
  raw path that is not an identity. It is valid at `Π`
  (§3) but not at `♭Π`, matching `FunextDerivation.v`.

**Code formers act on raw paths by partial paths in `U`.** The glue of
a code is a partial *standard* code, so a code's raw action must
produce partial paths of standard codes. A path is needed here, not an
equivalence: ♭-β at `(F g)♭` needs `unlift(ap_F(G g)) =
unlift(ap_F(lift ⟦g⟧))` in `U` (§6), and there is no univalence. The
argument positions are of three kinds. In every case the action on
`inl ℓ` is `inl` of `ap former` along `ℓ`. The cases below describe the
action on `inr v`.
- **Ordinary positions** (`Id(B, x, f)`, `Π`, `Σ`, `El`, …). The
  former acts by the value part
  `inr (later (valid_B ρ ∧ def w ∧ def w') (λd. (…, ap former (Φ ρ d))))`,
  whose transfers come from the guards. This is possible because path
  validity is an `SProp`.
- **`♭`-positions** (`Id(♭B, x, f♭)`, …). On `inr v` the action is the
  error path. `inr` paths are never valid in `♭B` (§3), so nothing is
  lost.
- **`♯`-positions.** `⟦♯A'⟧` is a proposition, so the former acts by
  `later (def w ∧ def w') (λd. ap former (prop-path))`.
- **`○`-positions** contribute nothing.

¶-normal forms keep modal code formers (`nfcC`), so the case is chosen
by the code, never by the type of a variable.

## 3. Validity

Validity is type-directed, not shape-directed. Under `¶` no validity
is asked, so type equality under `¶` places no constraint on it.

**Points** (`def_A : G_A → SProp`):
- proposition `P`: `⟦P⟧`;
- data, `U`, `El`: `def`;
- `Π(x:B).C`: `(Π w. def_B w → def_C(ap w)) ∧ (Π w w' ρ. valid_B ρ →
  valid_C(apR ρ))`, i.e. preserves valid points and valid paths, as in
  the groupoid model;
- `Σ`: componentwise;
- `Id_A(a, b)`: `valid_A`;
- `♭A'`, `♯A'`: as `A'`. `○A'`: `⊤`.
- `∀(i:I).T`: `Π(i valid in I). def_{T(i)}`. `∃(i:I).T`: the
  `SProp`-truncated `Σ`. Both are `SProp`s over the shared glue.
  `coe` is the identity on glue, as the groupoid model's constancy
  premise makes transport along index paths the raw identity.

**Validity of codes is computed from glue.** The validity of glue
points of `El X` is determined by the shape of `X` and by `unl` at its
leaves. For example, a proof of a proposition code `P` is valid when
`unl P` holds, and `El X` for a neutral `X` uses definedness. So the
glue of a code determines the validity predicate of its elements, even
inside box bodies, where the code may be junk: an undefined `unl` makes
validity `⊥`. In particular:
- the glue of `⌜♭A⌝` is `later (def A) (λd. Σ(g : G_A). Box(def_A g))`;
- the glue of `⌜○A⌝` is always defined, and its validity is `⊤`. So
  `⌜♭○A⌝ ≡ ⌜♭○B⌝` (`○-Cong`) gives equal glue, as both depend only on
  the shape.

**Paths** (`valid_A : R_A(w, w') → SProp`, used between valid points).
At ordinary types, `valid_A(inl ℓ) := def ℓ`, and on `inr v`:
- `L`-shapes: `def v`. Propositions: `⊤`;
- `Π(x:B).C`: `Π w. def_B w → valid_C(v w)`, i.e. valid at valid points
  only.
- `♯A'`: `⊤`. `♯in(a)` acts on paths as `a` does, and that action is
  arbitrary on paths of `Γ`, because `a` is typed in `Γ, 🔒♯`
  (groupoid model §1.5);
- `♭A'`: `valid(inl ℓ) := def ℓ` and `valid(inr v) := ⊥`. These are
  the identities, as in the groupoid model. "Is `inl`" is a decidable
  tag, so this is an `SProp`.
  - An identity is valid in every type, so `λz:♭♯A. flet u = z in
    sel u`, which acts by the identity, preserves validity.
  - *Why not `Σ e. idtoR e = ρ` on a product of parts.* It is not a
    proposition, since `L(x = y)` is not a set without propext for
    `SProp`. The sum avoids the question.
- `○A'`: `⊤`.

Every use of a variable of `♭`-type is covered:
- formers at `♭`-positions use the identity `ℓ`;
- formers at ordinary positions use the value part derived from `ℓ`;
- formers at `♯`-positions use only the endpoints;
- `○` needs nothing.

Reflexivity is valid everywhere.

## 4. Readings of crisp types

```
⟦♭○A⟧ := G_A          ⟦♭A⟧ := Σ(g : G_A). Box(def_A g)
```
- **β** `: ⟦♭A⟧ → ⟦♭○A⟧` is the first projection. Its fibres are `Box`
  of an `SProp`, so it is an embedding, and H-η holds (`HReadback.v`,
  `RawPathGlue.v` `flat_embedding`).
- **Counit** `♭A → A` is `unlift` (§5).
- **Elements.**
  - `(box M)♭ ↦ G(¶nf M)`.
  - `a♭ ↦ (G(¶nf a), FL_a)`, with `FL_a : def(G(¶nf a))` from the
    fundamental lemma (§7).
- **`♯A`** is read as `Box ‖⟦A⟧‖`, a proposition. **`○A`** at phase 0
  is read as `𝟏`.
- **Ordinary MLTT types** keep their standard readings. The glue is
  only consulted under `♭`.

**Ordinary variables under a lock.** Under `🔒♯`, and in box bodies
whose context proves `¶`, ordinary variables are crisp and may occur at
crisp positions. There an ordinary `x` is read with glue `lift ⟦x⟧`,
which is valid.
- In a `♯`-introduction, the result lands in `Box ‖⟦A⟧‖`. Any
  well-typed reading suffices, and no coherence is needed.
- In a box body under `¶` at phase 0, the box is read as `tt`.
- At phase 0, a `♭`-introduction never sees ordinary variables
  (`two-step.md` E40, item 1).

## 5. Standard links

These are defined hereditarily on the phase-0 type.
- `unlift : (w : G_A) → def w → ⟦A⟧`:
  - `val` at `L`-shapes;
  - the identity on `⟦P⟧` at propositions;
  - `λy. unlift(ap_w(lift y))` at `Π`;
  - the pairing `(w, box d)` at `♭A'`, which is injective.
- `lift : ⟦A⟧ → G_A`, with `def(lift x)`:
  - at `Π`: `ap w := alg (def w) (λd. lift(x (unlift w d)))`, and `apR`
    through `Φ`.
- `Φ : valid ρ → unlift w = unlift w'`: `ap unlift` along `ℓ` on
  `inl ℓ`; on `inr v`, from the value part, pointwise at lifts with
  funext at `Π`. `Φ(r) = refl`.
- `Ψ : unlift w = unlift w' → R_A(w, w')`, valid:
  - `inr` of the value part `(λ_. d', λ_. e)` at `L`-shapes;
  - `inr`, pointwise through `apR` of the arguments' lifts, at `Π`;
  - `idtoR` of the injective `unlift` at `♭A'`.

  `Ψ` is what turns standard equality of junk-different glue points
  into a raw path along which a valid function must act.

*Mechanised* (`coq/theories/GlueTypes.v`, funext only), for data
types, propositions and non-dependent function types:
- the generic record `GTy`, with `lft`, `unl`, `alg`, `Phi`, `Psi` and
  their laws;
- the instance `Arr`, which defines these hereditarily;
- `app_FL`, the application case of §7, which uses no axioms;
- `cst_path`, E39's junk example.

`coq/theories/GlueDep.v` (no axioms) covers the dependent case at
`U`:
- value parts with definedness transfer (`VT`);
- `El` transport, the identity on `r` judgementally (`trE_r`), with the
  law `unl(tr ρ z) = transport (Φ ρ) (unl z)` (`trE_law`);
- the dependent application case for `Π(X:U). El X` (`dapp_FL`).

`Σ` and general dependent `Π` over arbitrary glue families are still
on paper.

## 6. The test suite (examples from E29–E39)

| example | where | outcome |
|---|---|---|
| `f := λx:𝟎. 𝟏`, `g := λx:𝟎. 𝟎`, `φ z := flet u = z in (box(u ⋆))♭` | E39 (1), `FunextDerivation.v` | `ap_f tt = now ⊤ ≠ now ⊥ = ap_g tt`, so `f♭ ≠ g♭`; `φ(f♭)` and `(box 𝟏)♭` have the same glue (`RawPathGlue.v` `f_ne_g`) |
| valid crisp `F : (𝟎 → ℙ) → U` | E39 (2), E30 (F2) | `apR_F ρ_{fg}` is a defined path `F f = F g`, part of `F`'s glue (`respect`) |
| `G p := ⌜Id(♭B, p, f♭)⌝`, `(box G)♭ ∈ ♭○(B → U)` | E39 (3) | valid out of `♭B`, not out of `B`; owes nothing at `ρ_{fg}` (`G_valid_flat`, `G_not_valid`) |
| `(box(λx. u(x♭)))♭`, `u := λp. flet v = p in K v` | E39 | `apR` is `K`'s before and after `flet`-β |
| E30's bad shadow `ĝ ↦ code(El(def(ĝ X̂ᵇ)) → Bool)` | E30 (F2) | not valid: its `apR` at `Ψ(|g|, lift⟦g⟧)` would be a path between `⊤ → Bool` and `⊥ → Bool` |
| `u ⋆` with `u := λx. 𝟏` | E36 | glue `ap_u tt`, equal to the glue of `𝟏` after β |
| `⌜Id(♭A, F♭, G♭)⌝` | E36 | the glue of the code is built from the arguments' glue; its raw action goes through identity components |
| `λz:♭♯A. flet u = z in sel u` | E40 | requires the second conjunct of `valid_♭` |

## 7. The fundamental lemma (obligation 3)

**Statement.** For a crisp phase-0 term `t : A`, in an environment that
reads crisp variables as elements of `⟦♭·⟧` and ordinary variables
standardly:
1. `def_A(G(¶nf t))`;
2. `unlift(G(¶nf t)) = ⟦t⟧`, a path in `⟦A⟧`.

For `¶`-normal box bodies there is no validity obligation (`○`).

**Cases** (sketch).
- **Crisp variable `u`.** Its element `(g_u, d_u)` gives both parts
  directly.
- **`λ`.** (1) asks that the body's glue preserve valid points and
  valid paths in the variable. This is the induction hypothesis
  together with the raw-path fundamental lemma below.
- **Application `F a`.** (1) is immediate from `F`'s validity. For
  (2): `unlift(ap_F(G a)) = unlift(ap_F(lift ⟦a⟧))` by `Φ(apR_F(Ψ
  …))`, where `Ψ` uses (2) for `a`; then `= ⟦F⟧ ⟦a⟧` by (2) for `F`.
  This is where respect is used, and it is part of `F`'s glue.
  Mechanised for non-dependent functions (`app_FL`) and for
  `Π(X:U). El X` (`dapp_FL`). In the dependent case the first step
  also transports along `Φ` of the codomain's action, by the transport
  law of §1.
- **Codes.** By the action rules; (2) is `ap` of the standard former.
- **`J`, H.** Transport along `G(e)`, and `Φ(G(e))` relates it to the
  standard `J`; H through §8.
- **`♭`, `♯`, `○`.** Identity on glue; validity by §3's clauses.
- **funext.** `Φ` at `Π` is funext of the pointwise `Φ`s.

The induction is on the phase-0 normal form `v` (WP3,
`phase0-normalisation.md`). The glue is computed on its erasure
`ε(v)`, which is the `¶`-normal form by Lemma E. Validity is
type-directed, so the phase-0 types in `v` are what (1) is checked
against.

**The raw-path fundamental lemma.** Let `M` be a phase-0 normal form
with an ordinary variable `x : B`, and let `ρ : R_B(w, w')` be valid in
`B` between valid points. Write `M(ρ)` for its raw action
`G^R(M)[ρ/x] : R_C(tr(G(M)[w]), G(M)[w'])`. Then `M(ρ)` is valid in
`C`. By induction on `M`, simultaneously with (1):
- **`x`**: `ρ`. **Another variable**: `r`.
- **`λy. N`**:
  - on `ρ = inl ℓ`, `inl` of `ap` along `ℓ`, which is valid;
  - otherwise `inr (λw₀. N(ρ)[w₀/y])`, which is valid at valid `w₀` by
    the induction hypothesis.
- **Application `F N`**: `F(ρ)` at `N[w']` composed with
  `apR_{F[w]}(N(ρ))`.
  - `apR_{F[w]}` preserves valid paths, since `F[w]` is valid by (1).
  - `N(ρ)` is valid by the induction hypothesis.
  - `F(ρ)` is valid at the valid point `N[w']`.
  - `∘` preserves validity.
- **Code formers**: by §2's action rules.
  - At ordinary positions the guard is the validity just established.
  - At `♭`-positions the argument's raw path is valid in `♭A'`, hence
    an identity, and the action is an identity.
  - At `♯`-positions only the endpoints are used.
- **`J`, H, transport**: transport along composites of valid raw paths.
- **`♭`/`♯`/`○` introductions and eliminations, `flet`**: the identity
  action.
  - `M♭` can depend on `x` only through crisp variables bound by
    `flet` over terms that vary with `x`. Their raw paths are valid in
    `♭A`, so they are identities, and actions along identities are
    identities, which are valid in `♭`.
  - `sel` applies only to crisp terms, which likewise vary only by
    identities.
- **Proofs**: `R = 𝟏`. **funext**: closed, so `r`.

Identities are valid everywhere, and every action sends identities to
identities. So the only non-trivial cases are value parts at ordinary
positions. There validity is checked at valid points, which (1)
supplies.

## 8. H

`β : ⟦♭A⟧ → ⟦♭○A⟧` is an embedding (§4), so `ap_β : Id(p, q) ≃
Id(β p, β q)`. The readback of `H(C, d, a, b, e)`:
1. read `e` standardly: `ê := ⟦e⟧ : G(a) = G(b)`, a path in
   `⟦♭○A⟧ = G_A`. The glue of `e` is needed only when H occurs inside a
   box body, where §2's transport formula is used;
2. lift `ê` to `pack(a) = pack(b)` in `⟦♭A⟧` by `ap_β⁻¹`;
3. apply `J` in `⟦♭A⟧` with the motive read at packs, which is defined
   at every point;
4. fix the endpoints along the paths given by (Nat♭) and (Nat).

Mechanised in `HReadback.v` (`Hread`, `Hread_refl`), with no axioms.
H-η is `ap_β`.

## 9. (Nat♭)

H's motive is read at `pack(b)` and must match the readback of
`C[b/u]`. Both the glue and the fundamental-lemma paths must therefore
be natural under hereditary substitution `[b/u]` of a crisp variable.

**(a) The glue half is judgemental, up to `apR(r) = r` at opaque
points.**
```
G(nf(M[b/u])) = G(M)[G(b)/u]
```
This holds for every `¶`-normal `M` and crisp phase-0 `b`. It holds
judgementally except at one kind of step, described after the list,
provided the glue is defined as follows:
- **Compositionally**, on the erasure of the normal form.
- **With code glue built from glue**, never from standard readings.
  The glue of `⌜Id(B, x, f)⌝` is
  `later (def x ∧ def f ∧ def B) (λd. Id(unl B, unl x, unl f))`, and
  likewise for every code former. Standard readings enter only
  through `unl` at leaves.
- **With eliminators that match on `now`/`inl (now ·)`.** Hereditary
  substitution only contracts redexes, and each has a judgemental
  counterpart in the glue:
  - β for `λ`: `ap` of a λ-glue is the body's glue;
  - `flet`-β: `flet` is substitution in the glue;
  - `J`/H-β on `refl`: transport along `r` is the identity;
  - `○`/`♯`/`♭` β: identities on glue;
  - projections, and `case`/recursors on constructors: matching on
    `now`;
  - raw actions of redexes: `r` is a judgemental unit for `∘`.
- **η needs no work.** η-long forms agree: the glue of `λy. f y` is
  `(ap_f, r ∘ apR_f) ≡ (ap_f, apR_f)`.
- **Prop-Irr and Prop-Collapse** are invisible to glue: proofs have
  glue `tt`, and glue types are shape-only.

**The exception.** Hereditary substitution can remove a subterm's
dependence on an ordinary variable `x`. For example, in `x (u x)` with
`u := λy. c`, the argument becomes `c`, which does not mention `x`.
- The left side then uses the case "argument constant": `F(ρ)` at `c`.
- The right side uses the composite, whose second factor is
  `apR_w(r_c)`, where `w` is the opaque glue point of `x`.

These agree by the field `apR_w(r) = r`. So (a) holds up to paths built
from these fields. The paths are used once, to compare the readback of
H's motive at `pack(b)` with that of `C[b/u]`, and nothing depends on
them further, as in (Nat). In the other direction, when a *function*
becomes constant in `x`, both sides give `r` judgementally, because
`G(b)`'s raw action is computed syntactically. That case needs no
field.

**(b) The FL paths.** FL(1) is an `SProp`, so it needs no naturality.
FL(2), `unl(G t) = ⟦t⟧`, needs naturality only at `U`-positions; data
types and propositions are sets. At `U`, FL(2) is built from:
- `ap` of standard code formers along the arguments' FL paths;
- at applications of crisp functions, `Φ(apR_F(Ψ(FL_a)))`, followed by
  `F`'s FL at `⟦a⟧`.

After `[b/u]`, hereditary substitution contracts `(λy. N) a` to
`N[a/y]`, and FL is recomputed on the contractum. So (b) reduces to a
**raw-path chain rule**:
```
FL(N[a/y]) = Φ(N(Ψ(FL_a))) · FL(N)[lift ⟦a⟧ / y]
```
That is, the FL path of `N` at a junk-presented argument is `Φ` of
`N`'s raw action along the `Ψ`-path, followed by FL at the lift. It is
proved by induction on `N`, using three facts about `Φ`:
1. `Φ(former action on ρ̄) = ap former (Φ ρ̄)` at ordinary positions,
   by the definition of the action (§2). At `♭`- and `♯`-positions the
   arguments are identities or irrelevant.
2. `Φ(ρ ∘ σ) = Φ ρ · Φ σ`. On value parts at `L`-shapes this is the
   definition of `∘`; with an identity on either side it follows by
   `J`. Mechanised at `U` (`PhiU_comp` in `GlueDep.v`).
3. `Φ(Ψ e) = e` (`PhiU_PsiU` in `GlueDep.v`, by `refl`).

The code-former steps then use functoriality of `ap`, and at `Π` and
`Id` codes the chain rules `PiPath_comp` and `apF_comp` of
`ChainRule.v`, as in `shadow-world.md` §4. At `N = F M`, with `F` an
opaque crisp function (E42), the step needs
`Φ(apR_F(Ψ(p · q))) = Φ(apR_F σ) · Φ(apR_F(Ψ q))` with `p = Φ σ`.
- `Ψ₂` gives a valid raw 2-path between `Ψ(p · q)` and `σ ∘ Ψ q`,
  whose `Φ`s agree by facts 2 and 3.
- `apR₂_F` carries it across, and `Φ₂` gives the 2-cell.
- `apR∘_F` and fact 2 split the composite.

Crisp variables `v ≠ u` contribute their `apR_v`, which is unchanged by
`[b/u]`. The
occurrence of `u` contributes `G(b)` and `FL_b` by the definition of
`pack(b)`.

**Compared with `shadow-world.md` §4.** The old `Resp` data and its
`apd`-naturality are gone. Respect is now `apR`, which is substituted
judgementally by (a). What is left is (b), a statement about `Φ`-paths
in `U`, of the same form as (Nat) in `uniformity.md` §6.

## 10. Open items

1. **The raw-path fundamental lemma** (§7) is sketched case by case.
   Still to write in full: `Σ`-codes with dependent transport, and
   dependent application.
   - In dependent application, `F(ρ)` lives over the conjugation
     `tr^{Π}_ρ`. Composing it with `apR_{F[w]}(N(ρ))` needs a raw path
     `z → tr_{ρ†}(tr_ρ z)` in the domain.
   - The groupoid model gets this from `p† ∘ p ≈ r`. Here it is built
     as `alg (valid ρ ∧ def z) (λ_. Ψ(…))`, from the transport law.
     It is a value part, valid at ordinary positions, which is all the
     lemma asserts. At `♭`-positions `ρ` is an identity, and the
     filler is `r` up to `J`.
2. **The Σ raw paths**: transport in the family along the first
   component, and the derived value part of an `inl`.
3. **(Nat♭)**: (a) holds judgementally by the design rules of §9, up to
   the `apR(r) = r` fields of opaque points. (b) reduces to the raw-path
   chain rule and three facts about `Φ`, of which 2 and 3 are
   mechanised at `U`. The induction remains to be written out (task
   #72).
4. **`Φ ∘ Ψ = id`** is fact 3 of §9 (b): `refl` at `L`-shapes
   (`PhiU_PsiU`), and pointwise with funext's computation rule at
   `Π`.
5. **Raw 2-paths (E42)**: write out `R²`, `Φ₂`, `Ψ₂` and the term
   glue's `apR₂`, `apR∘` former by former. At `U`, the chain-rule step
   at an opaque function is mechanised (`chain_step` in `GlueDep.v`).
6. **Universes and cumulativity of glue codes**: `G_U` at each level,
   and the inclusion.
7. **`∀`, `∃`, `coe`, `Param`.** By the groupoid model's rows: the
   glue is the shared raw structure of the fibre at the error index,
   and the raw transport along index paths is the identity.
