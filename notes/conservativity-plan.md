# Conservativity: current proof plan (10 Dec 2026)

This document consolidates `two-step.md` E8–E35, which records the
exploration and its corrections. The shadow world is consolidated in
`shadow-world.md`, and phase-0 normalisation in `phase0-normalisation.md`. Where the two disagree, this
document is current.

**Statement.** If `Γ ⊢_SepTT t : S` with `Γ` and `S` in MLTT + SProp +
funext, then `Γ ⊢ t' : S` in MLTT + SProp + funext for some `t'`.
- Closed and open conservativity coincide: use `⊢ Π Γ. S`.
- Context variables are opaque hypotheses. The proof never uses their
  truth.

**Route.** Normalise, then read back each normal form into MLTT. The
readback is per normal form, not a model. A model fails at the universe
condition for `♯` and `Param` codes (E21, `conservative-model.md`
§28.4). The readback has a canonical derivation per normal form, so
every SepTT conversion it uses becomes a transport along a path that
merely *exists*. Neither UIP nor regularity of transports is needed on
the standard side.

**Status of the obligations (§4), 10 Dec 2026.** The crisp side is
now the glue design of `two-step.md` E37–E38, as amended by E40:
- glue types and raw paths are determined by shape;
- function glue carries a raw path action, where a raw path is a
  pointwise family of partial paths with an optional identity
  component;
- validity is type-directed and `SProp`-valued.

This supersedes the raw-`std` design in `shadow-world.md` §1–2. E39's
obstruction is resolved there, and the counterexample hunt found none:
the groupoid model of `groupoid-model.md` is Hofmann–Streicher on MLTT.

| # | obligation | state | where |
|---|---|---|---|
| 1 | phase-0 normal forms (WP3) | plan on paper: existence only, via a reducibility relation with declarative equality; uniqueness modulo `ε` from layer C, by Lemma E (sketched) | `phase0-normalisation.md` |
| 2 | crisp readback (glue) | consolidated: shape-only glue, raw path actions, type-directed `SProp` validity; E39's example mechanised | `crisp-readback.md`; `RawPathGlue.v` |
| 3 | fundamental lemma | statement and case sketch for the glue; the raw-path fundamental lemma is to be written former by former; the H readback (embedding, `J` on images, H-β up to a path) is mechanised | `crisp-readback.md` §7–§8; `HReadback.v` |
| 3′ | (Nat♭) | proof sketch (chain rule), restated for `apR`; code-path chain rule mechanised | `crisp-readback.md` §9, `shadow-world.md` §4; `ChainRule.v` |
| 4 | WP2 uniformity | clean ghost-free statement without `uip` (Hedberg at propositions); extended to modal normal forms; still to write: CONV from `CDecide.v`, the J case | `uniformity.md` §7, §8 |
| 5 | coherence | reduced to (Nat); (Nat) proved on paper; presentation equivalences mechanised | `uniformity.md` §6; `PresentationPi.v` |
| 6 | assembly | routine given 1–5 | §4 item 6 |

The proof is not yet complete. Each row needs a full write-up, and rows
1, 3′ and 4 also need the details of their inductions.

## 1. Standard readings

| SepTT | standard reading |
|---|---|
| MLTT formers | themselves |
| `○A` (ordinary context) | `𝟏` |
| `¶` in an ordinary context | `⊥` (the context has no standard points) |
| `♯A` | `Box ‖⟦A⟧‖` (total identity) |
| `♭A` | `Σ(s : |A|)(w : W(s))(x : ⟦A⟧). R''(x, s)`; `⟦♭○A⟧ = Σ s. W(s)` with `W` the guarded respect data (E30, E33) |
| `∀`, `∃` | pushed into the propositions (§28.4) |
| `Param(I)` | per term, up to paths |
| an opaque call `φ ⌜T⌝ …` | `φ` applied to the code of `T`'s reading |

Here `R''(x, s) := Σ(d : def(unlift s)). x = val(unlift s, d)`. So
`Σ x. R''(x, s)` is contractible when `s` is defined, and H is a
transport in a contractible based space. H-β holds up to a path in that
space.

## 2. The shadow world (crisp contexts and box bodies)

A *pack* for each type in the normal form consists of:
- **Carrier `|A|`.** It is fixed by shape and strictly `¶`-invariant,
  so Prop-Collapse, Open-Cong, ○-Cong and shape transparency hold on
  the nose. Error points become partiality:
  `L X := X ⊎ Σ(D:SProp). D → X`, and `abort ↦` undefined. Carriers
  are `L`-algebras.
- **Identity carrier.** `RawId_A(x̂, ŷ) := Σ(c : Co_A(x̂, ŷ)).
  L(Id_{|A|}(x̂, ŷ))`. It has a coarse component and a partial
  structural component, both defined by shape.
  - `Co` at function types is **partial pointwise**, with definedness
    as data (E19): `Co_{Π(x:A).B}(f̂, ĝ) := Π x̂ ŷ e. L(Co_B(cast e (f̂
    x̂), ĝ ŷ))`.
  - `Co_U` is the identity of standard components (proof-relevant).
  - `Co` at `Bool`/sums compares partial values where defined.
  - `refl := (co_refl, now refl)`.
- **Validity.** Formers choose which elements, and which identity
  elements, are valid (E18):
  - MLTT types use the coarse component on valid arguments;
  - `♭` requires the structural component to be defined, and reads it;
  - `○` and `♯` are total.
- **Casts along motives.** These are defined by recursion on the
  motive's syntax (per term):
  - they use the structural component when it is defined, so they are
    *regular* on `refl`, judgementally (E21);
  - otherwise they use a coarse cast, which is partial, through
    `unlift`/`lift` at code families.
- **Standard component and maps.** `unlift : |A| → L ⟦A⟧` and
  `lift : ⟦A⟧ → |A|` satisfy `Conv (unlift (lift x)) x`.
  - `lift` takes partial arguments, so it is total. This includes the
    double-negation-shift type over `U` (`PartialShadows.v`).
  - Codes carry standard components, computed from *raw* values
    (E29), never from standard readings. `lift_U` uses a generic
    structure (`GenP`), so no typecase is needed.
- **Respect (E30, E33).** It is not in the carriers. It is in
  `⟦♭○A⟧`, indexed by `unlift`-equivalence. E31's monotone carriers
  fail at `♭`-positions.

`J` under `¶` is the cast. Crisp `J` under `¶` (Lemma `locks-phase`)
uses the structural component (E16).

## 3. Why H is readable everywhere

`⟦♭A⟧ = Σ(s : |A|)(w : W(s))(x : ⟦A⟧). R''(x, s)` embeds into
`⟦♭○A⟧ = Σ s. W(s)`, since `Σ x. R''(x, s)` is a proposition. So H, a
path in `⟦♭○A⟧` between `(box a)♭` and `(box b)♭`, is `ap` of the
contractible pack along it, and H-η is the embedding (E30, E33).
- **Ingredients of the paths given to H:**
  - shadows, which come from the strict shadow model;
  - `W`, the guarded respect data, computed per `¶`-normal form (E35).
- **Where coherence is needed.** At H's substituted motive, (Nat♭)
  is needed (E34, E35).
- **Phantom paths.** Standard paths between `lift`s lift to partial
  pointwise raw paths (E15, E19; `PartialShadows.v`).

## 4. Obligations

1. **Phase-0 normal forms keeping proofs** (WP3; on paper first, by the
   user's choice; `phase0-normalisation.md`). Only *existence* is
   needed. Uniqueness modulo erasure follows from the mechanised
   `complete_c`, and relating `ε`-equal normal forms moves to WP2.
   - The mechanisation decides phase-0 equality *through* `¶`
     (`Decide.v`), so no phase-0 normal form exists yet.
   - `nfC` cannot serve: it is computed under `¶`, where shape
     transparency strips `♭`, `♯` and `○`. The readback needs that
     modal structure.
   - **Cheaper target.** Proofs are read into SProp, where every
     coherence is free. So the normal forms may carry *any* phase-0
     well-typed proof term in proof positions, not necessarily normal.
     Uniqueness is needed only up to `¶`-equality, which is phase-0
     equality by Eq-Contracted.
   - The readback reads such proofs by recursion on any derivation,
     with transports along CONV paths between propositions.
   - **Scope (10 Dec).** No phase-0 normaliser exists: `NRed.v`'s `ph0`
     is used only by the definitions. The layers S and C (about 22k
     lines) live at `¶`-worlds. WP3 is a new logical relation at
     phase-0 worlds whose normal forms keep:
     - `♭`/`♯`/`○` introductions and eliminations;
     - `flet` over neutrals (with commuting conversions);
     - proofs.

     Packs can come from layer S, as layer C does.
   - **Uniqueness.** Uniqueness is needed only modulo annotations
     (types inside terms, which WP2 relates) and proofs. Without it the
     readback's coherence lemma loses canonical derivations.
   - **Why derivations cannot replace normal forms.** Reading
     derivations would need coherence between different derivations of
     one judgement. That is the UIP-dependent step of
     reflection-elimination translations (Oury; Winterhalter et al.).
2. **The shadow world, written in full, former by former.**
   Consolidated in `shadow-world.md`. The cases
   are Π (dependent, partial casts), Σ, Id, `U` (packs with standard
   components), `♭`, `○`, `♯`, `∀`/`∃`/`Param`/`coe`, H. It must be a
   strict model of the `¶`-theory at the level of carriers and
   `RawId`.
   - **Risk:** a hidden dependence on validity in a cast term that
     occurs inside a `Co` type.
   - **Risk (E23), resolved in E24:** coarse casts go through standard
     readings, so shadows store no functoriality data.
   - **`♯` codes:** use two-mode validity (E24): `⊤` for ordinary
     values, `V_A` for crisp ones.
3. **Fundamental lemma for crisp phase-0 terms.**
   - E29 and E30 found that `U`-valued packed crisp functions need
     *respect* data. By H-η the data cannot sit in the pack beside the
     shadow, so it must sit in `⟦♭○A⟧`.
   - E31 put it in the carrier as monotonicity. E33 shows that fails at
     `♭`-positions: `unlift_{♭A}` is not monotone. The relation must be
     `unlift`-equivalence, which is type-directed.
   - So `Resp` is computed per `¶`-normal form of box bodies, as E30
     proposed.
   - What remains is shadow-side coherence (Nat♭): `Resp` commutes with
     substitution, up to 2-cells, at H's motive.
     - E35 defines `Resp` on `¶`-normal forms with directing types, so
       collapsed `¶`-types are never consulted.
     - E35 also reduces (Nat♭) to an induction of the same form as
       (Nat), using `RR`-paths, functoriality of `ap` and naturality
       of homotopies.
   - The lemma itself is at the level of `R''`: `unlift |a|` converges
     to `⟦a⟧`.
4. **CONV and uniformity** (WP2, `uniformity.md`). SepTT-equal MLTT
   terms are propositionally equal, and the readback of SepTT-equal
   normal types are path-equal in `U`. With WP3's choice this extends
   to `ε`-equal phase-0 normal forms, which also differ in modal
   bookkeeping such as `flet` placement and `♭`-η
   (`phase0-normalisation.md` §5).
5. **Coherence lemma.** On canonical derivations of normal forms, the
   readback with inserted transports is well typed, given:
   - substitution into types up to code paths, built by `ap` of type
     formers (no univalence);
   - the paths of items 3–4 and of H-β.

   No equation between transports is required.

   **Risk (found 10 Dec, see `two-step.md` E22).** This is the weakest
   point of the plan. The substitution lemma for a neutral application
   `e v`, after substituting `u`, compares two coercions of the
   argument. They go along two different paths in `U` between the same
   pair of types:
   - `σ_{A_v} · γ'`, where `γ'` is the conversion used after
     substitution;
   - `γ[u] · σ_dom`, where `γ` is the conversion used before.

   Both are `ap` of type formers along *term* paths produced by
   uniformity. They agree when those term paths live in sets. They need
   not agree when the varying terms are codes in `U`, which is not a
   set without UIP.

   **Candidate fix.** Do not insert transports one at a time. Make the
   readback and the uniformity relation one *binary* translation over
   the common skeleton (`uniformity.md` §3). Substitution is then
   judgemental for the relational part, and identity extension is used
   once, at the end.
   A candidate proof that the needed 2-cells exist is in `two-step.md`
   E24: abstract the shared neutrals over based path spaces.
   E25 reduces the whole obligation to one lemma shared with WP2,
   **(Nat)**: the presentation equivalences of `uniformity.md` §3.5
   are natural under substitutions that turn a neutral code into a
   canonical one.
   (Nat) is now proved on paper (`uniformity.md` §6). It is an
   induction that uses only the equivalences `E` and their homotopies.
   The `E` themselves are mechanised at Π, Σ and Id for arbitrary
   component paths (`PresentationPi.v`).
6. **Assembly.** Given `Γ ⊢_SepTT t : S` with `Γ` and `S` in MLTT,
   assume `Γ = ∅` and use `Π Γ. S` (the statement above).
   1. **Normalise.** `v := nf₀(t)`, with `⊢ t ≡ v : S` (WP3).
   2. **Read the type.** `S` and its phase-0 normal form `nf₀(S)` have
      one `nfC`. So uniformity, for type pairs, gives a path
      `γ_S : ⟦nf₀ S⟧ = S` in `U`. For a large `S`, use the code at a
      higher level.
   3. **Read the term.** `readback(v) : ⟦nf₀ S⟧`. This is defined by
      recursion on `v`'s canonical derivation. It uses:
      - the standard readings (§1);
      - for crisp positions, the shadow world, packs and `W`
        (`shadow-world.md`);
      - for each conversion in the derivation, a transport along a path
        from uniformity, from (Nat) for substituted types, and from
        (Nat♭) at H's motive.
      - **Opaque calls.** In the open form, a variable `φ` of `Γ`
        applied to a code `⌜T⌝` reads as `φ ⟦⌜T⌝⟧`. This is well typed
        because the code's reading is an element of `U`.
   4. **Conclude.** `t' := tr_{γ_S}(readback(v)) : S`.

   Nothing here depends on the choice of normal form or derivation
   beyond what WP2 and (Nat)/(Nat♭) provide. The only axiom used on the
   MLTT side is funext.

## 5. Where to find the arguments

- **Obstructions overcome:**
  - totality, i.e. the double-negation-shift and `U` cases
    (`readback.md` §22; `two-step.md` E10(d), `PartialShadows.v`);
  - phantom paths (E11, E15, E19);
  - regularity (E14, E21).
- **Obstructions that force per-term rather than a model:** the
  universe condition at `♯` and `Param` (E21, `conservative-model.md`
  §28.4).
- **Corrections made along the way:**
  - E11 corrects E10(d);
  - E19 corrects E15;
  - E18 and E21 correct E17.
