# Deep mechanised conservativity (started 11 Dec 2026)

The user asked for the conservativity proof to be mechanised against the
actual syntax of SepTT (`Syntax.v`, `Typing.v`) and the actual target `N`
(`TSyntax.v`, `TTyping.v`), not against the shallow Rocq stand-in of the
`RB*.v` files. Files: `coq/theories/RD*.v`.

## The statement

`N` is `TTyping` (MLTT + SProp + Σ, sums, unit, Id with based J, ⊤, ⊥,
truncation, cumulative universes). Function extensionality is not a rule
of `TTyping`: it enters as context hypotheses. Since funext is a closed
`N`-type, "SepTT + funext" derivations are SepTT derivations in a context
`Φ, Γ` with `Φ` a list of funext hypotheses (finitely many levels).

**Theorem.** If `Φₙ, Γ ⊢ t : S` in SepTT, with `Γ` and `S` in the MLTT
fragment (`Extension.v`: `mwf`, `misty`), then
`⟦Φₘ, Γ⟧ ⊢ t' : ⟦S⟧` in `TTyping` for some `m ≥ n` and `t'`.

`⟦-⟧` is `RDFrag.nt` (translation of the fragment, with soundness).

## Components

1. **D0** `RDFrag.v`: `nt`, `nctx`, soundness of the fragment's rules.
2. **D1** `RDNf.v`: phase-0 normal forms `nf0`/`nfne0` (syntactic,
   typed, no η; bodies under `¶` unnormalised) and the statement
   `Normalisation0`.
3. **D2** readback core: the relation for the MLTT formers, with
   conversion along `N`-paths at neutrals; soundness by construction;
   renaming and substitution.
4. **CONV / uniformity**: readings of `¶`-equal terms are related; at the
   universe, related means path-equal. Needed already for the MLTT core:
   `J_P(d, e) ≡ J_{P'}(d, e)` in SepTT when `P`, `P'` have one shape
   (propositions in type position differ), but not in `N`.
5. **D3** modal formers, unions, intersections, coercion, `Param`
   (the E68 semantic category in `N` syntax).
6. **D4** phase-0 normalisation (`Normalisation0`).
7. Assembly.

## Design decisions

- Normal forms carry no η: the readback needs only that eliminations
  have neutral principal arguments. Normalisation is then easier too.
- Proofs are normalised (the readback of a proof term needs its normal
  form: a β-redex through a non-`N` type has no reading).
- Conversions in normal forms happen only where a neutral is checked
  against a type (`nf0_ne`), and at the reduction of a type to its head
  (`redTy0`), which on `N`-syntax is `N`-β.

## Log

- 11 Dec: plan; `RDNf.v` compiles; `RDFrag.v` delegated.

## D2 status (11 Dec, later)

- `RDCore.v`: the readback relation `RTm Cv Γ Δ t R v` (MLTT formers,
  `R_sub` for judgemental conversion/cumulativity, `R_conv` for transport
  along an admissible path `Cv`), sound by construction (`RTm_sound`).
- `RDExist.v`: `exist0`. Every MLTT phase-0 normal form has a reading at
  every reading of its type, given:
  - `O_conv`: readings of phase-0-equal types are *joined* (admissible
    paths both ways);
  - `O_inv`: a reading of a type reducing to a canonical type is joined
    to a canonical reading of the reduct;
  - renaming/substitution for `RTm` (`RDCoreSubst.v`, delegated).
- Finding (agent, `RDFrag.v`): `N` has no `Id`, `J`, `‖-‖` or relevant-Σ
  first component at a proposition; the readings use `idT`/`sigT`/`R`.

## Coherence: design (the remaining core)

`O_conv` is false for arbitrary `Cv` (a reading `coe h x` along a loop
`h : Bool = Bool` from the context is not path-equal to `x`). So `Cv`
must be the paths produced by the coherence construction itself, and
coherence is a *binary* statement about readings.

**One binary relation for three purposes.**
1. CONV: `¶`-equal terms in one context (variables *linked*:
   `x₂ := cast x₁`).
2. Motive propositions: `J_P(d,e)` vs `J_{P'}(d',e)` with `P`, `P'` of
   one shape. Proof variables bound under the motives are *unlinked*
   (`x₁ : P₁`, `x₂ : P₂`, relation `⊤`).
3. Structure-constancy (the paper's `rb-fl`): the premise
   `c ≡ c[j/i]` under `♯` and `¶` is `¶`-equality of `c(i)`, `c(j)` in a
   context where the index variables are *unlinked*.
So `rb-fl` and `rb-coh` are one lemma: readings of `¶`-equal terms in a
pair context are related.

**Glued universe relation.** At `U`, relate codes by
`(p : X₁ = X₂, ρ : X₁ → X₂ → U, e : Π x₁ x₂. ρ x₁ x₂ ≃ Id(coe p x₁, x₂))`.
Then `⟦El X⟧ := ρ` is compositional: substituting a canonical code `c`
for `X` gives `π₂(c^r)`, which is `c`'s structural relation by Σ-β, so
no naturality lemma (Nat) is needed. Related codes have a path (first
projection), so identity extension at `U` holds. The cost is one
presentation equivalence per code former (Π, Σ, Id, sums, unit, props,
`U`), each a closed `N`-term checked by `RDCheck`.

**β only up to paths.** A coerced canonical value in head position
(`(coe p λx.b) a`) arises after substitution, so readings respect β only
propositionally. The binary relation absorbs paths between values
(transport of relation proofs), so the fundamental lemma uses
propositional β, with coercion along `ap`-built paths pushed inside by
`J`.

## Two-step architecture (11 Dec, later): coherence by `¶`-equality

The coherence problems above come from reading into `N`, whose judgemental
equality lacks SepTT's `¶`-equalities. Split the readback in two.

- **Step A (the modal readback).** Read phase-0 normal forms into *MLTT
  syntax typed in SepTT itself* (`typ` at phase 0, with SepTT's
  conversion). Two terms of the same type are equal at phase 0 exactly
  when they are `¶`-equal (Eq-Contracted). So every coherence question of
  Step A is a *judgemental* `¶`-equality of readings, provable in SepTT,
  with no paths, no presentations and no 2-cells.
  - Structure: a phase-0 reading `⟦t⟧` of `nf0` forms, and a `¶`-reading
    `ρ(w)` of `¶`-normal forms `w = nfC(t)` (proofs are `⋆`, which is fine
    under `¶`).
  - Key lemma (**commutation**): `⟦t⟧ ≡ ρ(ε t)` under `¶`. Then `¶`-equal
    normal forms have `¶`-equal, hence phase-0-equal, readings.
  - E68's shape reading is `ρ`, its ordinary reading is `⟦-⟧`, and its
    coherence (`ost ∘ sh = ord`) is the commutation lemma. So the bridge
    holds judgementally in the SepTT target.
  - `rb-fl` (structure-constancy): if `c(i) ≡ c(j)` under `♯` and `¶`,
    then `⟦c(i)⟧ ≡ ⟦c(j)⟧`, by commutation and Eq-Contracted. This makes
    union observations index-independent judgementally.
  - Readings must be designed so that the validity-only information
    (proofs, motive props, ♭/○/♯/∀/∃ bookkeeping, pack indices, `coe`
    paths) is `¶`-invisible. Two examples:
    - read `flet` by pack *projections*, so commuting conversions and
      ♭-η hold;
    - read `coe` by a structural cast that moves only proofs, so it is
      `¶`-equal to the identity.
- **Step B (CONV).** An MLTT-syntax term typed in SepTT, in an `N`-context,
  reads into `N`. This is `RDExist.exist_mltt` plus the coherence oracles
  for MLTT only: the uniformity theorem (`uniformity.md`), isolated from
  every modal feature.
  - The only `N`-invisible difference between `¶`-equal MLTT normal forms
    is propositions in type positions of `J`/`case` motives.
  - A "frozen motive" reading (props instantiated at the endpoint, uses
    transported by `J`/convoy) makes these differences judgemental when
    the props sit on the Π/Σ spine of the motive.
  - It fails for props inside the type argument of an `Id` in the motive,
    so Step B still needs the binary relation with funext, for MLTT alone.

Final assembly: `Normalisation0` gives `nf0`; Step A gives an MLTT-syntax
reading typed in SepTT; Step B gives an `N`-term.

## D4 finding (12 Dec): `nf0` is not closed under conversion

Agent report; mechanised in `RDN0Inj.v`, `RDN0Obstr.v` and `RDN0Nf.v`.

**The obstruction.** `coe`, `unpack` and `letbox` never compute at
phase 0, but they compute under `¶`. By Eq-Contracted, a phase-0-neutral
type can therefore equal a canonical one.
- `T2 := coe_{x.𝕋₀}(refl ⋆, 𝟏)` is neutral at phase 0, and
  `T2 ≡ 𝟏` (`T2_eq`).
- `⋆` is in `nf0` at `𝟏` but not at `T2` (`star_not_nf0`).
- In context: `T := unpack s as (i,x) in (𝟏 → R)` is neutral and `≡ 𝟏 → R`.
  With `f : T`, the term `f ⋆` is a whnf but not in `nf0`
  (`fstar_not_nf0`). Its normal form needs a cast through the `unpack`.

So a reducibility relation that analyses types by phase-0 reduction
fails its conversion lemma.

**Proposed fix** (`RDN0Nf.v`: `nf0x`, with `nf0_nf0x` and
`Normalisation0 -> Normalisation0x`):
- types are taken up to conversion (`tyTo0`), not reduction;
- `coe` is a neutral head (`ne0x_coe`).

Proved tools: phase-0 injectivity and no-confusion of type formers
(`inj0_*`, `noconf0`), and phase-0 equality decided by layer C
(`tmeq0_iff_nf`, `tyeq0_iff_nf`, `chead_invariant`).

**What is still open.**
- A "head expansion" lemma: a type whose `¶`-code normal form is headed
  by a former is convertible at phase 0 to that former applied to
  phase-0 components. This needs stuck `unpack`/`letbox`/`coe` to be
  pushed inside.
- The relation and the fundamental lemma, comparable in size to layer C.

## Coherence: analysis of the routes (12 Dec)

Every route needs some two-dimensional statement. The options:

1. **Binary relation, with a structural relation at motives and
   transport elsewhere** (§ above, and `uniformity.md` §6–§9). It needs
   presentation equivalences and (Nat). At `¶`-mismatched switches the
   unary readings need same-side paths. Those come from the diagonal, so
   it also needs identity extension (`ρ`, `π`).
2. **Transport presentation everywhere, plus propext.** Propext is in
   the target, and the user allows it. Propext derives UIP for `SProp`
   (Hedberg: `p ↦ propext(idtoiff p)` is constant, because its argument
   is a proof).
   - Prop variance in `J` motives is between logically equivalent props,
     via the contractible based path space, so motive families are
     path-equal.
   - `case` becomes `J`-like when taken over the singleton
     `Σ z. n = z` (keep `w : n = z`).
   - So there are no structural relations, no presentation switches and
     no (Nat).
   - The cost is oracles for prop pairs (SProp hypotheses) and a
     transitivity coherence (TC) lemma for the same-side switch squares.
     TC is two-dimensional, and each Id level is handled by generic path
     algebra.
   - TC fails for structural (non-transitive) relations. That is a
     further reason for route 2.
3. **Judgemental coherence** (frozen motives, readings syntactically
   equal modulo proofs). This fails:
   - `κ` at Id-shapes is `ap`, which is not judgementally functorial;
   - so `J`-β under substitution, as in inferred types `B[a]`, breaks
     judgemental equality.
4. **Read relevant content from `¶`-normal forms** (`nfC`, which is
   mechanised, unique per class, and needs no phase-0 normalisation).
   Coherence is then automatic. But:
   - proofs (`⋆` in `nfC`) must come from phase-0 validity;
   - context variables need partial shapes;
   - so this is the E68 design (D3) made deep.
