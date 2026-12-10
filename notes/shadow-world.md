# The shadow world and the crisp readback (consolidated, 10 Dec 2026)

> **Superseded in part (10 Dec 2026, `two-step.md` E36–E38).** Raw
> standard components (`std`, links, `R''` via `unlift`, `W`) do not
> work at `♭`-typed code arguments (E36). The current design reads
> `♭○A` as a partial, junk-sensitive standard *glue* `G_A`, with
> respect (`Coh`) at function types, computed per normal form (E38).
> E40 amends this: glue types are shape-only, `Coh` is replaced by a raw
> path action with `SProp` validity, and E39's obstruction disappears.
> **The current design is in `crisp-readback.md`.**
> §3's H argument, §4's chain rule, and the former checks carry over;
> §1–2 are kept as a record. A rewrite is pending.


This collects `two-step.md` E10–E35, with their corrections, into one
definition. It is obligation 2, and the set-up of obligation 3, of
`conservativity-plan.md`. Where the log and this document disagree,
this document is current.

**Ambient theory.**
- MLTT with `SProp` and funext. Prop-ext for `SProp` may be used where
  marked.
- Partiality: `L X := X ⊎ Σ(D : SProp). D → X`, with `def` and `val`.
  `Conv(m, x) := Σ(d : def m). val m d = x`.
- Carriers are `L`-algebras: `alg : Π(D : SProp). (D → P) → P`.

**Two layers.**
- **The shadow model `|−|`.** A strict model of the `¶`-theory, built
  by shape only. It interprets crisp contexts and box bodies.
- **The standard links.** `lift`, `unlift`, `R''` and `Resp` connect
  shadows to standard readings. They are defined by the *phase-0 type*,
  or by a *code*, never by a `¶`-type. So shape transparency and
  Prop-Collapse never see them.

## 1. The shadow model

### 1.1 Carriers (by shape)

| shape | carrier `|T|` | notes |
|---|---|---|
| `Bool`, sums | `L Bool`, `L(|A| ⊎ |B|)` | |
| proposition `El P` | `𝟏` | every proposition, whatever `P` (Prop-Collapse) |
| `Π(x:A).B` | `Π(x̂ : |A|). |B x̂|` | raw functions; no monotonicity (E33) |
| `Σ(x:A).B` | `Σ(x̂ : |A|). |B x̂|` | |
| `Id(A, a, b)` | `RawId_A(|a|, |b|)` (§1.2) | |
| `U` | shadow codes (§1.3) | |
| `El Ĉ` | the carrier stored in `Ĉ` | |
| `○A`, `♭A`, `♯A` | `|A|` | ST-○, ST-♭, ST-♯ |
| `∀(i:I).T`, `∃(i:I).T` | `|T|`, constant in `i` by the formation premise | |
| `Param(I)` | one shape code | E28 |

`abort` and the other error points are the undefined elements
`alg ⊥ (λ())`.

### 1.2 Identity carriers

- **Coarse component `Co_T(x̂, ŷ)`.** It is defined by shape.
  - At `L`-shapes it compares where both sides are defined. At
    propositions it is `𝟏`.
  - At function shapes it is **partial pointwise** (E19):
    `Co_{Π(x:A).B}(f̂, ĝ) := Π x̂ ŷ (e : Co_A(x̂, ŷ)). L(Co_{B ŷ}(cast_B
    e (f̂ x̂), ĝ ŷ))`.
  - At Σ it is componentwise over the cast.
  - At `U` it is a path between standard components (proof-relevant,
    partial): `Co_U(Ĉ, D̂) := Π d d'. val(std Ĉ) d = val(std D̂) d'`.
  - At `Id` it is the identity of coarse components.
- **Structural component, with a compatibility witness** (E32):
  `RawId_T(x̂, ŷ) := Σ(c : Co_T(x̂, ŷ)). L(Σ(s : x̂ = ŷ). c = co(s))`,
  where `co(s)` is defined by `J` on `s`, so `co(refl) ≡ co_refl`. The
  witness is what makes the fundamental lemma hold for `J`: a cast's
  standard behaviour is that of `unlift c`.
- `refl := (co_refl, now(refl, refl))`.

### 1.3 Shadow codes

A shadow code `Ĉ ∈ |U|` is a record with these fields:
- a carrier `P_Ĉ`, its algebra, and `Co`/`RawId`/`cast` structure, by
  the shape of the code;
- a partial standard component `std Ĉ : L U`, computed from **raw**
  values (E29). For example, `std ⌜Id(Â, â, b̂)⌝ := Id(std Â,
  unlift_Â â, unlift_Â b̂)`, and `std ⌜Π Â B̂⌝ := Π(x : std Â).
  std(B̂(lift_Â x))`;
- under `d : def(std Ĉ)`, a link `lift_Ĉ`/`unlift_Ĉ` between `P_Ĉ` and
  `El(val(std Ĉ) d)`, with `lift_ok : Conv(unlift(lift x), x)`.

`lift_U X := GenP X`, the generic code with carrier `L X` and
`std = now X` (`PartialShadows.v`). There is no typecase.

### 1.4 Casts

`cast_C(e, x̂)` picks a transport by `e`'s structural component:
- `now(s, q)`: `transport_{|C|} s x̂`. So `cast(refl, x̂) ≡ x̂`, and
  `J`-β and H-β hold on the nose (E21).
- `later`: the **coarse cast** `lift_{C ŷ}(transport_{std∘C}(unlift e)
  (unlift x̂))`. It is partial, and goes through standard components
  (E24).

### 1.5 Validity (two modes)

Validity is a family of SProp predicates chosen by the formers (E18).
Under `¶` validity is forgotten, so it need not respect shape
transparency.
- **Phase-0 meaning of a path.**
  - MLTT formers: the coarse component on valid endpoints.
  - `♭A`: the structural component.
  - `○A`: trivial. `♯A`: valid endpoints.
- **`♯A` has two modes** (E24): `⊤` for ordinary values, `V_A` for
  crisp ones.

## 2. Standard links (phase-0 types and codes)

**Readings.** For a phase-0 type `A` in a crisp context, define
`⟦A⟧`, `lift_A : ⟦A⟧ → |A|` and `unlift_A : |A| → L⟦A⟧` by recursion
on `A`'s normal form.

| `A` | `⟦A⟧` | `lift_A` | `unlift_A` |
|---|---|---|---|
| `Bool` | `Bool` | `now` | `id` |
| `El P` | `Box ⟦P⟧` | `tt` | `later ⟦P⟧ box` |
| `Π(x:B).C` | `Π(x:⟦B⟧).⟦C⟧` | `λx̂. bind(unlift_B x̂, lift_C ∘ f)` | `λŝ. later(Π y₀. def …) (…)` |
| `U` | `U` | `GenP` | `std` |
| `El Ĉ` | `El(std Ĉ)` | the code's link | the code's link |
| `○A` | `𝟏` | the undefined element | `now ⋆` |
| `♭A` | `Σ(s : |A|)(w : W_A(s))(x : ⟦A⟧). R''(x, s)` | `(s, w, x, r) ↦ s` | `ŝ ↦ bind(unlift_A ŝ, …)`, guarded by `W` |
| `♯A` | `Box ‖⟦A⟧‖` | undefined | trivial |
| `Param(I)` | `⟦I⟧ → U` | per term | per term |

- In the `Π` row, `unlift` probes only at lifts. It converges when
  every probe does; that is the double-negation shift, solved by
  SProp-partiality.
- `○` and `♯`: shadows matter only crisply.
- `∀` and `∃` are pushed into propositions (§28.4).

**The convergence relation and respect.**
- **Convergence.** `R''_A(x, ŝ) := Conv(unlift_A ŝ, x)`. So
  `Σ x. R''(x, ŝ)` is a proposition.
- **`unlift`-equivalence `RR_A`** (E35). It is agreement of `unlift`s,
  pointwise at lifts for functions. At `U` it is a path between `std`s,
  and at `♭A'` a path of shadows.
- **Hereditary respect:**
  `Resp_{B→C}(ŝ) := Π(x̂ valid)(y₀)(c : unlift x̂ ↓ y₀).
  RR_C(ŝ x̂, ŝ(lift y₀)) × Resp_C(ŝ x̂)`.
  It is trivial when `C` has no `U`-valued position.
- **Guarded respect:** `W_A(ŝ) := Σ(D : SProp). D → Resp_A(ŝ)`, with
  `D := def(unlift_A ŝ)`.

**`♭○A` and the embedding.** `⟦♭○A⟧ := Σ(s : |A|). W_A(s)`.
- `(box M)♭` reads as `(|M|, W(¶nf M))`, where `W(¶nf M)` is computed
  on the `¶`-normal form (E35). Open-Cong then holds by uniqueness of
  normal forms.
- `⟦♭A⟧ → ⟦♭○A⟧` is an embedding, since `Σ x. R''` is a proposition.
  That is what H-η requires (E30 F1).

**Why respect is not in the carrier.** E31 tried to put respect in the
carrier as monotonicity for a shape-defined definedness order. That
works without `♭` (`MonotoneShadows.v`). It fails at `♭`-positions,
where `unlift_{♭A}` is not monotone (E33).

## 3. The fundamental lemma (crisp phase-0 terms)

For a crisp phase-0 term `t : A` in an environment of packs:
1. `R''_A(⟦t⟧, |t|)`;
2. `W_A(|t|)` is defined, and its value is `W(¶nf t)`. The latter
   agrees with the former by (Nat♭).

**Application case `F g`.**
- If the head `F` is a crisp variable, use `Resp_F` from its pack, at
  `(|g|, lift⟦g⟧)`.
- If the domain is a `♭`-type, lifts are exact, so no respect is
  needed.
- At probes `lift F'`, evaluation goes through `unlift`, so no respect
  is needed either.
- Mechanised for the `♭`-free fragment in `MonotoneShadows.v`
  (`app_conv`, `app_convD`), with monotonicity in place of `Resp`.

**`J`.** A cast along a lifted path is a standard transport, by `J` on
the path, using the compatibility witness.

**H, precisely.** Let `β : ⟦♭A⟧ → ⟦♭○A⟧`, `(s, w, x, r) ↦ (s, w)`.
Its fibres are `Σ x. R''(x, s)`, which are propositions
(`pack_prop`). So `β` is an embedding, and
`ap_β : Id(p, q) ≃ Id(β p, β q)`. This is a standard MLTT fact about
`Σ`-projections with propositional fibres; no funext is needed.

The readback of `H(C, d, a, b, e)`:
1. Read `e` as `ê : (|a|, W_a) = (|b|, W_b)` in `⟦♭○A⟧`.
2. Lift it: `ε := ap_β⁻¹(ê) : pack(a) = pack(b)` in `⟦♭A⟧`.
3. Apply `J` in `⟦♭A⟧` along `ε`, with motive
   `λ(w : ⟦♭A⟧)(π : pack(a) = w). readback(C)[w/u, ap_β π/p]`, and base
   `readback(d)`. The motive is well defined at *every* `w`, because
   `w` is a pack. Working in `⟦♭○A⟧` directly would need `unlift s`
   to be defined at intermediate points.
4. Two coercions fix the endpoints, along paths that exist:
   - the motive at `(pack(b), ε)` has `ap_β ε = ê` (by `ap_β ∘ ap_β⁻¹ =
     id`);
   - `readback(C)[pack(b)/u]` is compared with `readback(C[b/u])` by
     (Nat♭) and (Nat), and the base case at `pack(a)` likewise.

*Mechanised* (`coq/theories/HReadback.v`, no axioms), in a slightly
simpler form. `Hread` eliminates the path of images by `J` with the
fibre element free, then crosses the fibre along a canonical path.
`Hread_refl` is H-β up to a path. `lift_path`, `ap_lift` and `lift_ap`
show that `ap_β` is an equivalence.

**H-β.** On `e = refl`, `ê` is `refl` up to the path between `W_a`
computed twice. `ap_β⁻¹(refl) = refl`, so `J` computes, and H-β holds
up to these paths. **H-η** is the equivalence `ap_β`.

## 4. (Nat♭): naturality of the crisp data under substitution

This parallels `uniformity.md` §6. It is needed at H, whose motive is
read at `pack(b)` and must match the readback of `C[b/u]` (E34).

**Setting.**
- A crisp variable `u : A` has the pack `(s_u, w_u, x_u, r_u)`, where
  `w_u = (D_u, Resp_u)`.
- `σ := [u := b]` for a crisp phase-0 term `b`, whose pack is
  `pack(b) := (|b|, W(¶nf b), ⟦b⟧, FL_b)`.
- Shadows commute with `σ` judgementally, since the shadow model is
  strict: `|M[σ]| ≡ |M|[|b|/u]`.

So all data compared below are paths between the *same* endpoints,
except for the standard endpoints in (ii), and (Nat♭) asks for 2-cells.

**The data that depend on `u`.**
- **(i) Respect data `Resp(M)`** of `¶`-normal box bodies `M`
  (§2, E35).
- **(ii) Fundamental-lemma paths `FL(t) : R''(⟦t⟧, |t|)`** at
  `U`-positions of crisp phase-0 normal forms `t`. At data types and
  propositions they live in sets, so they need no naturality.

**Statement.** Write `ς_t : ⟦nf(t[σ])⟧ = ⟦t⟧[⟦b⟧/u]` for the
standard-side substitution path of the coherence lemma (plan item 5),
whose own naturality is (Nat). Then:
- **(i)** `Resp(¶nf(M[σ])) = Resp(M)[pack(b)/u]`, pointwise;
- **(ii)** `FL(nf(t[σ])) = ap_{unlift}(…) · FL(t)[pack(b)/u] · ς_t`,
  i.e. the square commutes.

**Building blocks.** Every path in (i) and (ii) is a composite of:
- (a) `ap` of a `std`-former (Π, Σ, Id, `El`, …) along paths of its
  arguments;
- (b) `RR`-paths, which are paths between `unlift`s, and concatenate
  as paths;
- (c) the base data: `c` (the input convergence), the free crisp
  variables' `Resp_v` and `r_v`, and `R''` at lifts (`lift_ok`).

**Proof.** By induction along hereditary substitution, i.e. on the
normal form, with the type of the substituted variable as the outer
measure. This is the measure that makes hereditary substitution
terminate.
- **`u` does not occur.** Both sides are judgementally equal.
- **Former cases (codes, λ, pairs, casts).** Both sides are `ap` of
  the same former along the arguments' paths. Those agree by the
  induction hypothesis, and `ap` of a 2-cell gives a 2-cell.
  - Π- and Σ-code families use funext's computation rule, as in (Nat).
  - For casts, the compatibility witness (§1.2) reduces them to `J` on
    the structural path, uniformly.
- **The neutral `u t̄`.**
  - *Right side:* `Resp_b`, i.e. `Resp(¶nf b)`, at the arguments'
    shadows, composed with the `RR`-paths of `t̄` given by the
    induction hypothesis.
  - *Left side:* hereditary substitution β-reduces `¶nf b = λz̄. T`
    at `¶nf(t̄[σ])`, and `Resp` is recomputed on `T[t̄/z̄]`.
  - The two agree by the chain rule below.
- **Chain rule.** For a normal form `λz̄. T` and arguments `ā`:
  ```
  Resp(T[ā/z̄])(x̂) = Resp_{λz̄.T}(ā[x̂]) · (Resp_{λz̄.T}(ā[lift y₀]))⁻¹
  ```
  where both `Resp_{λz̄.T}` terms are taken relative to
  `lift(⟦ā⟧ y₀)`. Each `RR(ā[x̂], ā[lift y₀])` is split through
  `lift(⟦ā⟧ y₀)`.
  - By induction on `T`. At codes this is functoriality of `ap`,
    `ap_f(p·q) = ap_f p · ap_f q`.
  - At an occurrence `zᵢ s̄` it is the same statement for `aᵢ`, at a
    smaller type, which is the outer measure.
  - At a crisp variable `v` it is naturality of the homotopy `Resp_v`
    along the `RR`-path of its argument, i.e. `apd` of `Resp_v`.
- **(ii) at `u`.**
  - At an occurrence of `u` the right side uses `r_u[σ] = FL_b`, by the
    definition of `pack(b)`.
  - The standard endpoint moves along `ς`, and its naturality is (Nat).
  - The remaining steps are the former and neutral cases above, with
    `R''_U` in place of `Resp`.

As in (Nat), no case needs a coherence *between* homotopies. Each case
composes `ap`s and uses each homotopy (`Resp_v`, `r_v`, `lift_ok`)
once, through its naturality. ∎ (sketch)

**What remains to check in a full write-up.**
- The chain rule at Σ-codes and `Id`-codes. There `std` uses `unlift`
  of a *pair* or of the endpoints, and their `RR`-paths decompose
  componentwise. The code-path part is mechanised in
  `coq/theories/ChainRule.v`:
  - `apF_comp` covers `Id`, whose endpoints are compared over the path
    of their type;
  - `PiPath_comp` covers Π, whose family is compared pointwise over the
    path of the domain, via `fe_trans`;
  - Σ is analogous.

  **Matching with `RR`.** For a code former applied to shadow
  arguments, `std` is the former applied to the `std` of the code
  arguments and the `unlift` of the term arguments, at lifts for
  binders (§1.3). So `RR` of the code is `ap` of the former along:
  - for code arguments: their `RR` (a `std`-path);
  - for term arguments `â` at a code `Â`: `tr_{RR(Â)}(unlift_{Â₁} â₁) =
    unlift_{Â₂} â₂`. This is a path over the type path, which is
    exactly the `DPath` of `ChainRule.v`;
  - for families: pointwise at `lift_{Â} z₀`, i.e. the `FamPath` of
    `PresentationPi.v`.

  Splitting `RR(x̂, lift y₀)·RR(lift y₀, x̂')` therefore splits each
  argument path, and `apF_comp`/`PiPath_comp` identify the two code
  paths. In `dcomp`, the concatenation of paths over is taken after
  generalising the type path, which matches how `RR` composes at
  `El`: transport along the composite is the composite of transports.
- That (Nat)'s `ς` and (Nat♭)'s squares can be chosen together. Both
  are defined by the same induction on normal forms, so this should
  amount to running the two inductions in parallel.

## 5. Open items

1. **(Nat♭)**: sketched in §4. It remains to write out the Σ/Id cases
   of the chain rule, and the joint induction with (Nat).
2. **Former-by-former checks** of the strict shadow model. Status
   against the respect design:
   - **`♯A` as a domain.** `unlift_{♯A}` lands in `Box ‖⟦A⟧‖`, so all
     valid shadows are `unlift`-equivalent. `Resp` for `F : ♯A → U`
     therefore asks `std ∘ s_F` to be constant on valid shadows.
     - Terms meet this: a non-crisp `w : ♯A` cannot be eliminated
       (`sel` needs a crisp argument). So a term depends on `w` only by
       passing it to other functions, whose `Resp` composes (E35).
     - Packed `F` carry it in `W`.
   - **`Param(I)`.** The shadow of a `Param` value stores its standard
     family as a function of *standard* arguments (E28). So
     `std(|F·a|) = family(unlift |a|)` factors through `unlift`, and
     respect is automatic. No `W` data is needed at `Param`-valued
     positions.
   - **`∀`/`∃`/`coe`.** Pushed into propositions or validity-only, so
     they carry no `U`-data.
   - **Casts and shape transparency** (E17's risk). Casts must be
     shape-directed, because they occur inside the `Co` types of the
     carriers.
     - **Definition.** They are defined by recursion on the motive's
       *shape normal form* (`nfT`), which is the ST/Prop-Collapse
       quotient. Formers are cast componentwise. A subfamily that does
       not mention the variable is cast by the identity. At `El` of a
       varying code, the coarse cast goes through the codes' own links
       (element data). So no cast consults a type-directed `unlift`.
     - **Check.** `♭C(x)` with `x` ordinary is ill-formed unless `C`
       does not mention `x`, since `C` is formed in `lockf Γ`. So
       `♭`-families are constant, and cast by the identity. Their packs
       are therefore never sent through `lift ∘ unlift`, which would
       lose the shadow.
     - At `○C(x)` the reading is `𝟏`, and at `♯C(x)` it is SProp. So the
       fundamental lemma's statement for `J` holds at every motive.
3. **Phase-0 normal forms with proofs** (WP3). `nfC` is computed under
   `¶` and strips `♭`/`♯`/`○`, so it cannot serve. The readback needs
   phase-0 normal forms that keep modal structure. Proofs may be any
   well-typed terms, since their readback lands in SProp.
