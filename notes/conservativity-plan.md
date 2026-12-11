# Conservativity: current proof plan (10 Dec 2026)

This document consolidates `two-step.md` E8–E41, which records the
exploration and its corrections. The crisp readback is consolidated in
`crisp-readback.md`, and phase-0 normalisation in
`phase0-normalisation.md`. Where the two disagree, this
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

**Route change proposed (11 Dec 2026, `two-step.md` E43).** An
independent review found that the per-normal-form readback's crisp
coherence, (Nat♭), needs data that term glue cannot supply. The
proposed route avoids it: read *every* term through the glue, computed
on the mechanised `¶`-normal form `nfC`, and prove `SProp` validity by
induction on typing derivations. The standard world is consulted once,
for the closed MLTT statement `S` (`std(G S) = S`, a unary form of
WP2). This removes:
- WP3;
- the per-normal-form readback and its coherence;
- (Nat♭) and E42.

The obligations below are kept as a record until the new route is
written out.

**Gap found (11 Dec 2026, `glue-model.md` §10).** Writing out the glue
formers found three problems:
- (A) motives in `nfC` are shapes: fixed by raw paths of codes that
  carry their transport;
- (B) `♯` needs two-mode validity: fixed;
- (C) the statement's hypotheses are interpreted by `lift`, so every
  code needs a standard copy up to raw paths (`η`, `ε`, `Φ`, `Ψ`). That
  is the universe condition again, and at `Param(I)` it appears
  impossible in MLTT + SProp: `Φ` forces the standard part to forget
  shapes, while `lift` with `η` needs them.

So the glue route is not complete, and `conservativity-draft.tex`
overstates it.

**Paper draft (11 Dec 2026).** `conservativity-draft.tex` is the
section that will replace the conjecture in `paper.tex`. It is not yet
`\input`; it compiles when swapped in. It states the theorem, the
three supporting results (phase-0 normal forms, the glue with its
fundamental lemma, uniformity and coherence) and the assembly, with
proof sketches at paper level.

**Status of the obligations (§4), 11 Dec 2026.** The crisp side is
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
| 1 | phase-0 normal forms (WP3) | on paper: normal forms, reducibility clauses per world, and the lemma sequence with the modal cases (§6); existence only, via a relation with declarative equality; uniqueness modulo `ε` from layer C, by Lemma E | `phase0-normalisation.md` |
| 2 | crisp readback (glue) | consolidated: shape-only glue; raw paths as identity-or-value-part sums with an involution; function glue with raw actions in dimensions 1 and 2 (E42); type-directed `SProp` validity. Mechanised: data, propositions, functions (`GlueTypes.v`), `U`/`El`/dependent `Π` with transport, composition and raw 2-paths (`GlueDep.v`), E39's example (`RawPathGlue.v`) | `crisp-readback.md` |
| 3 | fundamental lemma | statement and case sketch, including the raw-path fundamental lemma; application case mechanised, non-dependent and dependent (`app_FL`, `dapp_FL`); the H readback mechanised (`HReadback.v`) | `crisp-readback.md` §7–§8 |
| 3′ | (Nat♭) | (a) glue half judgemental up to `apR(r) = r` fields; (b) reduces to a raw-path chain rule, whose facts are mechanised at `U` (`PhiU_comp`, `PhiU_PsiU`, `chain_step`); the induction to be written out | `crisp-readback.md` §9; `GlueDep.v`, `ChainRule.v` |
| 4 | WP2 uniformity | ghost-free statement without `uip` (Hedberg at propositions); extended to modal normal forms; the J case written in full (§9); CONV from the mechanisation via Lemma E; still to write: bidirectional typing of normal forms | `uniformity.md` §7–§9 |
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

## 2. The crisp readback (crisp contexts and box bodies)

Superseded design: the shadow world of E10–E35 (`shadow-world.md`
§1–2), with carriers, `RawId = Co × L(Id)`, `std` on raw codes and
respect `W`. The current design is in `crisp-readback.md`. In brief:
- **Glue types `G_A`**, determined by shape. `⟦♭○A⟧ := G_A`.
  - Propositions have `G := 𝟏`, data `L ⟦A⟧ₛ`, `U` partial standard
    codes.
  - Functions have `ap` together with a raw path action `apR`.
- **Raw paths** `R_A(w, w') := L(w = w') + V_A(w, w')`: a partial
  identity, or a value part. At `L`-shapes a value part is a partial
  path of standard values with a definedness transfer; at `Π` it is a
  pointwise family over all glue points. Raw actions send identities
  to identities, so `r ↦ r` judgementally.
- **Validity** is type-directed and `SProp`-valued: on points (`def`)
  and on raw paths. Identities are valid everywhere. At ordinary types
  value parts are checked at valid points; in `♭A` only identities are
  valid; in `♯A` every path is valid.
- `⟦♭A⟧ := Σ(g : G_A). Box(def g)`, with counit `unlift`.
- **Standard links** `unlift`, `lift`, `Φ` (valid raw path ⇒ equal
  standard values) and `Ψ` (equal standard values ⇒ valid raw path).
  `Ψ` gives valid raw paths between junk-different glue points, and a
  valid function's raw action carries them to paths in `U`. That is the
  respect E30 and E39 needed.
- **Why this shape.** The groupoid model (`groupoid-model.md`) is
  Hofmann–Streicher on MLTT. Read in MLTT + SProp, it gives exactly
  this, and it blocks counterexamples of dimension ≤ 1 (E40).

## 3. Why H is readable everywhere

`β : ⟦♭A⟧ → ⟦♭○A⟧` is the first projection, with `SProp` fibres, so it
is an embedding, and H-η is `ap_β`. H's path `ê := ⟦e⟧` lives in
`⟦♭○A⟧`. It lifts along `ap_β⁻¹` to a path of packs, and `J` in `⟦♭A⟧`
reads the motive at packs (`HReadback.v`). At H's substituted motive
(Nat♭) is needed (`crisp-readback.md` §8–§9).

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
2. **The crisp readback (glue), written in full, former by former.**
   Consolidated in `crisp-readback.md` (E37, E38, E40, E41), which
   supersedes the shadow world of `shadow-world.md` §1–2.
   - Glue types `G_A` and raw paths `R_A` are determined by shape.
   - A raw path is a partial identity or a value part.
   - Function glue carries a raw path action.
   - Validity is type-directed and `SProp`-valued.
   - `⟦♭○A⟧ := G_A` and `⟦♭A⟧ := Σ g. Box(def g)`.

   Still to write out: the dependent cases (`Π`, `Σ`, `El` transport
   along raw actions), `U` at each level, and `∀`/`∃`/`coe`/`Param`.
   Mechanised so far: data types, propositions and non-dependent
   functions (`GlueTypes.v`), and E39's example (`RawPathGlue.v`).
3. **Fundamental lemma for crisp phase-0 terms**
   (`crisp-readback.md` §7). For a crisp phase-0 `t : A`:
   `def(G(¶nf t))` and `unlift(G(¶nf t)) = ⟦t⟧`.
   - Respect at `U`-valued crisp functions (E29–E39) is now the
     function's own raw action along `Ψ`. Its application case is
     mechanised (`app_FL`, no axioms).
   - Still to write: the *raw-path* fundamental lemma (terms preserve
     valid raw paths), former by former, and (Nat♭) with the `apR`
     data (`crisp-readback.md` §9). Raw actions send `r` to `r`
     judgementally, so hereditary substitution's `refl`-redexes need no
     extra 2-cells.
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
      - for crisp positions, the glue (`crisp-readback.md`);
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
