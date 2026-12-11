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
