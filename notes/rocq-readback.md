# Mechanising the readback (started 11 Dec 2026)

The user asked for the existence-only readback to be built in Rocq
rather than on paper, so that the construction itself shows where the
problems are. This note records the architecture and the log. The paper
analysis it supersedes is in `two-step.md` E43–E46 and `glue-model.md`
§10.

## Goal

For a SepTT fragment: every phase-0 normal form `v` of an MLTT type `A`,
in a context `Δ` of MLTT hypotheses, has a value of `⟦A⟧` in Coq. The
value is a function of the hypotheses' values, and Coq stands in for
the base theory `N`:
- `eq` is the identity type, and no UIP is assumed;
- `SProp` is strict propositions;
- funext is a section hypothesis;
- no other axioms.

This is the existence-only formulation (user, 11 Dec): a value for each
normal form. It is not a model, and the readback need not commute with
substitution judgementally. Where it needs an equation (a substitution
in a type, a crisp/ordinary interface), the equation is an explicit
lemma, proved or left open, and that is where the problems show.

A deep version, producing terms of the target theory (`TSyntax.v`) in
place of Coq values, is a later step. It is needed only once the shallow
construction is known to work.

## Fragment

Files `coq/theories/RB*.v`.
- **Syntax** (`RBSyn.v`): de Bruijn terms, with types as terms
  (Russell). The formers are:
  - universes `U i`, `Π`, `λ`, application;
  - `Id`, `refl`, `J`;
  - `♭`, `a♭`, `flet`;
  - `○`, `box`;
  - `H`;
  - `Param`, `λᵖ`, `papp`.

  Contexts hold ordinary variables, crisp variables, `🔒♭` and `¶`.
- **Normal forms and their typing** (`RBTyp.v`): bidirectional, in
  `Type`. The types of neutrals come with a premise that they are the
  hereditary substitution.
- **Readback** (`RBRead.v`): by recursion on the typing derivation.
  - Ordinary types read as Coq types: `Π`, `Id` and `U` structurally;
    `○A` as `unit`; `Param I` as a stand-in to be chosen.
  - `♭A` reads as packs `Σ(g : G_A). Box(dp♭ g)`.
  - Crisp terms read through glue (`RBGlue.v`).
  - Hypotheses are context variables. Per-occurrence instantiation of a
    hypothesis at an exotic code is the choice of the stand-in at that
    occurrence.

## Milestones

1. Syntax, renaming, substitution.
2. Normal-form typing for the fragment.
3. Readback of the MLTT part (`U`, `Π`, `Id`, `J`), with its
   substitution equations.
4. Glue for crisp terms, and the `♭` readback (packs, `flet`).
5. H.
6. `Param`.
7. Hypotheses at exotic codes.

## Log

- (start) Plan written.
- **Architecture changed** from a recursive function to a *relation*
  `RTm C t T v` (`RBRel.v`). This has three advantages:
  - Each occurrence of a subterm may be read differently, which is what
    per-occurrence instantiation needs.
  - Application needs no syntactic substitution lemma: the semantic
    type of `f a` is `SB (e, va e)`.
  - Typing rules become admissibility lemmas, and a rule that cannot be
    shown admissible is a precise problem.
- **MLTT core done**: two universes of codes, `Π`, `Id`/`J`, booleans,
  conversion along type equalities. Renaming (`RTm_ren`) and
  substitution (`RTm_subst`, `RTy_inst1`) are admissible. No axioms.
- **Syntax extended** with `♭`, `a♭`, `flet`, `○`, `box`, `H`, `Param`,
  `plam`, `papp` (`RBSyn.v`). They have no rules yet.
- **Design of the modal stage.**
  - Crisp variables carry two readings: a pack `(g, valid)` and the
    ordinary reading `unl g`.
  - `♭A` reads as the packs of `A`'s glue code. `♭○A` reads as `A`'s
    shape points. `H` is `J` over packs.
  - A simplification for the first cut:
    - glue codes have a *total* standard map, which holds at codes,
      `Param` points and functions out of them;
    - they have no junk points.

    So ○-Cong and junk `¶`-terms are left out. Neither is involved in
    the `Param` conflicts of E46–E48.
  - The open choice is the ordinary reading of `Param(I)`.
    - Function glue out of `Param(I)` needs either a `lift` (E44) or an
      observation interface (E48(b)).
    - The interface cannot be stated uniformly inside the type of glue
      codes, because it would quantify over all glue codes.

### Log: unions and `coe` (11 Dec 2026)

The details are in `two-step.md` E51.
- **New rules**: `SProp` and `El` of a proposition, `∃`, `pack`,
  `unpack` (with a factorization premise), booleans in the modal
  relation, and `coe` (reading its path only through `Sq`).
- **New tests** (`RBTestEx.v`): `funext_chain`, `unpack_q`,
  `coe_pack_readback`.
- **Stand-ins** (`RBUnion.v`):
  - the polarity instance, whose laws hold by `eq_refl`;
  - functorial continuations, whose union data is derived from the
    shapes' data.
- **No-go** (`RBUnion.v`): total standard maps together with lifts are
  inconsistent once propositions are present. So the first cut's
  simplification ("total standard map") has to go next.
- **E40's partial glue** is checked in isolation (`RBPartial.v`): the
  lift exists by `later`. It is now also in `RBMod`: guarded `gstd`,
  `GOn` with `olat`, and shape variables without an ordinary reading
  (`mexts`/`mextsv`). Every test still reads back.
- **Intersections**: `∀`, `@` and `Λ` (with a factorization premise),
  read by polarity.
- **Next**: the factorization lemma; junk points and ○-Cong.
