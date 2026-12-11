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
