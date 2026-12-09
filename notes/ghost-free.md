# Removing ghosts from the mechanisation (started 8 Dec 2026)

The goal is a Coq development of SepTT itself, with no ghost sorts, no
erased phase `¶ₑ`, no `○ₑ`/`●ₑ`, no `dummy` and no `SepTT_𝔾`:
- syntax and typing;
- the model translation with soundness and consistency;
- normalisation and decidability of conversion.

The paper then presents SepTT and its model directly. The ghost
development is kept in git history at commit `ff29a78` (it has
`GhostLoops.v`, `GhostSeparation.v` and `ParamTypes.v`).

## 1. Rule set (`Syntax.v`, `Typing.v`)

- **One predicate.** `pred` goes. Restrictions are `erestr` (that is,
  `¶`), and `haspred G` is unary. `○`, `●`, `H` and `letbox` lose their
  predicate argument.
- **Sorts.** `kind := kT i | kP`, with `usort kP = kT 0` (`ℙ : 𝕋₀`,
  relevant). `kpi`: `kT` if the codomain is `kT`, else `kP`. `ksig`:
  `kP` only if both components are `kP`. Sums are of relevant types only
  (`k ≠ kP`); there is no `elimok`.
- **Removed:** `kG`, `ty_ghostform`, the `G`-cumulativity rules,
  `decode_erased`, `tyeq_decode_erased`, `ghost_irr`, `tdummy`,
  `H_e`, `st_*` at the code level.
- **Type-level rules, now primitive:**
  - Prop-Collapse;
  - shape transparency (`○A ≅ A`, `♭A ≅ A`, `♯A ≅ A`,
    `∀(i:I).T ≅ T[a/i]`, `∃(i:I).T ≅ T[a/i]`) in contexts proving `¶`;
  - the type-level congruences for every type former (Π, Σ, +, Id, ○,
    ●, ♭, ♯, ∀, ∃, Param), with both sides' formation as premises.
- **`○`-Cong at the code level.** `Γ, ¶ ⊢ A ≅ A'` (with `A`, `A'` codes
  under `¶`) gives `Γ ⊢ ○A ≡ ○A' : 𝒰`. It is sound in the structural
  model, since the code of `○A` is the erased code of `A` with validity
  `⊤`, and in the setoid model with `○` taking a shape. It makes type
  equality in a context without `¶` coincide with code equality, so
  phase 0 needs no type relation of its own. The paper's item "`○`
  depends only on shape" becomes judgemental at the code level.
- **Parameterised types, primitive:**
  - `tparam kI k I` of sort `kpi kI (usort k)`;
  - `tplam kI k I T`, with `T` binding one variable and the constancy
    premise under `🔒♯, ¶`;
  - `tpapp kI k F a`;
  - β, Param-Irr (`haspred G → F a ≅ F b`), and congruences.
- `J`-β on any `refl x` keeps its premise `a ≡ b`, now in `Γ` itself.

## 2. Model translation (`Translation.v`, `Sound*.v`)

The three layers stay, read as shape (e), data beyond shape (c) and
validity (v). No phase uses layer e alone any more.
- `ℙ`: a relevant code with erased carrier `𝟏` and contracted fibre
  `SProp`. This is what `Σ(x:𝟏).ℙ_𝔾` gave before.
- `Param(I)`: the translation of `Π(z : ●ₑI). 𝒰`. Its erased component
  is a single code, and its contracted component is a family of
  validity predicates over the components of `I`.
- Ghost-sort cases go. The type-level rules are checked layerwise:
  phase-c type equality is equality of erased codes.

## 3. Normalisation (replaces `N*`, `M*`, `C*`)

The old proof decided `Γ, ¶` judgements through layer e at `Γ, ¶, ¶ₑ`,
where type equality was code equality. Without `¶ₑ`, types under `¶`
are compared as **shapes**: the code is reduced at phase c, and the
validity-only formers at the head are stripped (`○A ↦ A`, `♭A ↦ A`,
`♯A ↦ A`, `∀(i:I).T ↦ T[ε/i]`, `∃ ↦ T[ε/i]`). Propositions are
collapsed, and the argument of a neutral `F a` with `F : Param(I)` is
ignored.
- **Reduction (`NRed.v`).** Phases `ph0 | phc`. Term reduction is phase
  reduction as before, minus the `¶ₑ` steps. *Type reduction* `redTy` at
  `phc` is term reduction of the code plus head stripping of
  `○`/`♭`/`♯`/`∀`/`∃`.
- **Layer S (first pass, replaces `N*`).** A typed relation at
  `¶`-worlds:
  - types are analysed by `redTy`, and terms by phase-c reduction;
  - propositions are irrelevant;
  - universe elements are codes whose decoding has a pack, related when
    they are declaratively equal and their packs are equal;
  - `Param(I)` elements are families with a code pack at every argument
    and equal packs at any two arguments.

  It gives normalisation, injectivity and no-confusion of shapes, and
  packability.
- **Layer C (second pass, adapted from `C*`).** As now, except:
  - packs come from layer S;
  - type annotations are normalised by a new `nfT` (shape normal forms
    at phase c), not by `nfE`;
  - the code `○A` is normalised with `nfT` of `A` (code-level `○`-Cong).

  Type packs carry `nfT` data, so equal types have equal `nfT`.
- **Decide.** In a context with `¶`, decide terms by `nfC` and types by
  `nfT`. In a context without `¶`, decide terms at `Γ, ¶` and types as
  codes (`tyeq` there is code equality, by induction, using code-level
  `○`-Cong).

## 4. Order of work and log

1. Syntax, Typing, structural metatheory (`SyntaxLemmas`, `NSubst`,
   `NRen`, `NRenC`, `NDecl`, `NLift`, `LocksPhase`, `Functionality`),
   `FunextDerivation`, `Extension`.
2. Translation and soundness.
3. Layer S.
4. Layer C and Decide; derived rules (`ShapeTransparency`, `STEscape`,
   `ClosedElim`).
5. Paper, notes and README; remove the shallow model, which is a
   prototype of an obsolete version with ghost-indexed `∀`.

Log:
- (start) design recorded.
- Rule set, structural metatheory and the model translation ported;
  `soundness` and `relative_consistency` closed under the global context.
  The type-level congruences of `∀` and `∃` carry the constancy of their
  family (the model needs it to type the validity predicates, and it is
  the premise of their formation rules).
- Layer S ported (`NLRe` … `NFundMain`, `NFundParam`, `NEInv`); the
  fundamental theorem is closed under the global context. Codes of the
  validity-only formers are valid when they are valid as types and their
  syntactic premises hold (`code_of_ty`); a type is equal to its one-step
  shape reduct when both are reducible (`f_tyeq_step`), by determinism of
  reduction to weak-head normal form.
- Layer C restarted from new normal forms (`CNf.v`): `nfT` gives shapes of
  types, mutually with `nfC`/`nfcC`/`nfneC`; Param elements are compared
  through weak-head normal forms, the λ annotation erased.
- The shallow model is removed.
- Layer C and Decide ported: `fundamentalC`, `complete_c`,
  `complete_ty_c`, `conv_iff_nf_c`, `tyeq_iff_nfT_c`, `tyeq_code_nopc` and
  `conversion_decidable`, all closed under the global context. Changes to
  `CNf.v` during the port: the inferred type of a neutral `H a e` is the
  type of `e`, with `a` normalised at its shape; `nfC_plam` records the
  domain equality and the constancy of the body; `nfT_papp` records the
  sort bound of the family.
- Derived rules ported (`LocksPhase`, `Functionality`, `ClosedElim`,
  `Extension`, `STEscape`, new `DeclAdm`). `TyCong`, `NCode`, the phase-e
  normal forms, layer M, `GhostLoops`, `GhostSeparation` and `ParamTypes`
  are deleted, as are `attic/` and the migration tools.
- Paper and `coq/README.md` rewritten for SepTT without ghosts.
- The substitution theorem (`NSubstTyp.v`, well-typed substitutions through
  locks, restrictions and crisp variables) and the presupposition theorem
  (`Presup.v`; `J` on `refl x` uses the inversion of `refl x` at `Γ, ¶` from
  layer S). Functionality is stated as in the paper, and the derived rules
  lose the hypotheses that are presuppositions of others; `exists_eta`
  moves to `STEscape`.
