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
