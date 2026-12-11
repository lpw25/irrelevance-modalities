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
