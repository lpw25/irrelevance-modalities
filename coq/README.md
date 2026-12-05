# IGTT in Coq/Rocq

Two developments of the model in the paper's model section (`paper.tex`):

1. **A syntactic translation with a soundness proof** (main result). IGTT
   and the target theory MLTT + SProp + unit-η are both deep-embedded.
   A three-layer translation maps IGTT syntax to target syntax, and
   *every derivable IGTT judgement translates to derivable target
   judgements* (`SoundMain.v`, theorem `soundness`). `Print Assumptions
   soundness` reports *Closed under the global context*: no axioms and no
   admitted lemmas. Relative consistency follows (`relative_consistency`).
2. **A shallow model** that interprets IGTT directly by Coq data. It was
   the prototype for the translation and checks the rules by
   `reflexivity`.

## The translation and its soundness

The target (`TSyntax.v`, `TTyping.v`) is MLTT with Russell-style
universes `U_i` with cumulative subtyping, an impredicative universe `SProp` of definitionally
proof-irrelevant propositions, Π, Σ with η (also in SProp, for conjunctions), a unit type with η, binary
sums, identity types with based `J`, `⊤`, `⊥` and the truncation `‖A‖`.
`TTyping.v` is exactly what the model relies on. Weakening, single
substitution and functionality are primitive target rules (they are
admissible in standard presentations). The general substitution lemma
is proved (`TFunc.v`).

IGTT (`Syntax.v`, `Typing.v`) is the paper's rule set with sort
annotations on binders and eliminators, including the relevant unit,
Σ-types and sums. `SyntaxLemmas.v` has renaming and substitution
lemmas for IGTT syntax. Every rule of the paper is
included, and so is a congruence rule for each term former, which the
paper omits. Weakening (by a variable or a restriction) and single
substitution are primitive rules; the paper states they are admissible. Cumulativity
(`Type-Cumul`, `Ghost-Cumul`) is included, with equality versions and
rules lifting the sort a judgement records. It is validated by the
target's Rocq-style cumulative subtyping (`tsub`: `U_i ≤ U_j`,
covariant in Σ and Π-codomains), which makes a code record of level
`i` a code record of level `i+1` (`SoundCumul.v`).

The translation (`Translation.v`) has three layers, matching the model:

| Layer | Function | Context | Meaning |
|---|---|---|---|
| erased | `E` | `ctxE Γ` | visible under `¶_erase` |
| contracted | `C` | `ctxC Γ` (two entries per variable) | visible under `¶_contract` |
| validity | `V` | `ctxV Γ` (three entries per variable) | a strict proposition |

A context of phase `q` provides the layers up to `q`. The soundness
statement (`Sound.v`) quantifies over `q ≤ ph Γ`, so restrictions are
just phase lowering. Each case of the induction is a separate lemma:

| File | Cases |
|---|---|
| `SoundBase.v`, `SoundCodes.v` | Context translations, embedding of lower layers, codes and `El` |
| `Sound.v` | Statement; contexts, decoding, structural rules (variables, conversion, weakening, restriction, discharge), equality rules, `Eq-Contracted`, `Prop-Irr`, `Ghost-Irr`, universes, `𝟏`, `𝟎`, `exfalso` |
| `SoundPi.v` | Π: formation, λ, application, β, η, application congruence |
| `SoundFall.v` | `∀`: formation, `Λ`, instantiation, β, η, `∀-Irr` |
| `SoundMod.v` | Open modalities, closed-modality formation and `cbox`, extension types (`Ext-β/η/Irr`, `outS` congruence), `dummy` |
| `SoundId.v` | Identity types, `refl`, `H_c`, `H_e`, `H-β` |
| `SoundLet.v` | `letbox` and its β-rule |
| `SoundCong.v`, `SoundCongPi.v` | Congruence for `Id` and Π codes |
| `SoundJ.v` | `J` and `J-β` for every type sort and motive sort |
| `SoundCumul.v` | Cumulativity of codes and of judgements |
| `SoundSubst.v` | Single substitution |
| `SoundCongMisc.v` | Weakening and discharge for types; congruences for `exfalso`, `refl`, `H`, the modalities, `letbox`, extension types and `dummy` |
| `SoundCongFun.v` | Congruences for λ, Λ and ∀-instantiation |
| `SoundCongFall.v` | Congruence for ∀-codes |
| `SoundCongJ.v` | Congruence for `J` |
| `SoundUnit.v` | The relevant unit with η |
| `SoundSig.v` | Σ-types over components of any sorts: formation, pairs, projections, β, η, congruences |
| `SoundSum.v`, `SoundSumCase.v` | Sums of relevant or ghost types: formation, injections, case analysis, β, congruences |
| `SoundMain.v` | Assembly by mutual induction; relative consistency |

`J` is translated through closed generic terms (`JEgen`, `JCgen`,
`JVgen`), typed once in a generic context and instantiated by
substitution.

Build time is about three minutes (`make -j4`).

## The shallow model

Every IGTT context, type and term is interpreted by Coq
data in three layers:

- **erased (`e`)**: visible under `¶_erase`;
- **contracted (`c`)**: visible under `¶_contract`;
- **valid (`v`)**: a strict proposition (`SProp`).

The interpretation is sort-directed:

| Sort | Erased layer | Contracted layer | Validity |
|---|---|---|---|
| relevant | ✓ | ✓ | ✓ |
| ghost | — | ✓ | ✓ |
| proposition | — | — | ✓ |

Rules that are judgemental equalities in IGTT hold by `reflexivity`. Rules
with judgemental-equality premises take those premises as Coq equations.
No axioms are used (`Print Assumptions` reports none).
The exception is `○_e-η`, which needs unit-η and is proved pointwise; see below.

## Build

Needs Coq 8.18 or later (tested with 8.18.0); `apt install coq` works.

```
make
```

## Files

| File | Contents |
|---|---|
| `Prelude.v` | The target fragment: `SProp` connectives, truncation, Σ with η, identity types, the erased identity type |
| `Base.v` | Contexts, types and terms for each sort, phase-c restrictions, context extension, substitutions and their laws |
| `Pi.v` | Π for every domain and codomain sort: β, η, substitution |
| `Universes.v` | Erased codes, the universes `𝕋`, `𝔾`, `ℙ`, decoding, "types are erased", `Decode-Eq-Erased`, codes for Π, `𝟏 ≢ 𝟎` as codes under `¶_c`, consistency in miniature |
| `Forall.v` | Irrelevant functions `∀[x : A]. B`: intro with the irrelevance premise, elim, `∀-Irr` by reflexivity, β, η, code |
| `Rules.v` | `Eq-Contracted`, `Prop-Irr`, the open modality `○_c` |
| `Id.v` | Identity types on relevant and ghost types, `refl`, `J` for every type sort and motive sort with `Id-β` by reflexivity, `H_c` |
| `Ext.v` | `exfalso`, extension types for `¶_c` and `¶_e` (intro, elim, β, η, `Ext-Irr`), the open modality `○_e`, `H_e` |
| `Funext.v` | The model refutes funext: no closed term of `(Π(x:𝟎). Id(ℙ, f x, g x)) → Id(𝟎→ℙ, f, g)` for `f = λ_.𝟏`, `g = λ_.𝟎` |
| `Closed.v` | Closed modalities `●_c` (a proposition) and `●_e` (a ghost type): intro, elim, β |
| `Codes.v` | Codes in the universes for every type former; each decodes to its semantic type by `reflexivity` |
| `Hierarchy.v` | Codes `𝕋ᵢ : 𝕋ⱼ`, `𝔾ᵢ : 𝕋ⱼ` (`i < j`) and cumulativity, with explicit universe levels |

The deep embedding and translation files are listed in the previous
section. `Extension.v` proves that IGTT extends MLTT + SProp. It defines
MLTT + SProp (Π, Id and `J`, cumulative universes, `⊤`, `⊥`, SProp with proof
irrelevance, the truncation `‖A‖` as `●_c A`) on IGTT's syntax and shows that every derivable judgement is
derivable in IGTT. Proof irrelevance comes from `Prop-Irr` and
`Eq-Contracted`. `FunextDerivation.v` checks the funext refutation as an
explicit typing derivation. Since the deep embedding includes ♭ and ♯
(below), the refutation is at `♭(𝟎→ℙ)`: `¬Id(♭(𝟎→ℙ), f♭, g♭)`.
`HDerivation.v` derives `H_c` at ♭-types from `J` (`ty_Hterm`): for
crisp `A`, `a`, `b` and `e : Id(♭(○_c A), (box a)♭, (box b)♭)`, it
transports `λt. let s♭ ≔ t in refl(a♭)` along `e` in the motive
`D(x) := let u♭ ≔ x in Π(t : ♭T(u)). let s♭ ≔ t in Id(♭A, a♭, (outS s)♭)`,
where `T(u) := {A | ¶c ↪ unbox u}`, and applies the result to
`(inS b)♭`. The base case uses `Ext-Irr` and `Eq-Contracted` under the
♭-lock. The term does not use `H`. Its type is the one `ty_Hc` gives
`H_c(a, e)` (`ty_Hc_same`).

## ♭ and ♯

The theory called "IGTT♭" in earlier notes is now simply IGTT: the deep
embedding includes the cohesive modalities ♭ and ♯, with locks and crisp
variables. The rules and their justification from the PER model are in
`../notes/flat-sharp.md`. Two formers are restricted accordingly:
- extension types are crisp, i.e. formed under a ♭-lock;
- `H` is stated at ♭-types.

**Eq-Contracted in two steps.** Judgemental equality under a ♯-lock is
structural, so the old rule is split (`Typing.v`):
- `eq_structural`: from `Γ/♯ ⊢ a ≡ b : A` (and `a, b` typed in `Γ`) conclude
  `Γ ⊢ a ≡ b : A`;
- `eq_contracted_sharp`: from `Γ/♯, ¶c ⊢ a ≡ b : A` conclude `Γ/♯ ⊢ a ≡ b : A`.

The premises that must be structural are stated in `Γ/♯, ¶P` (lock first,
then phase): the irrelevance premise of `ty_Lam`, `fall_beta` and `cong_Lam`,
and the boundary premise of `ty_inS`, `cong_inS` and `ext_beta`.

None of this changes what is derivable. `NDecl.v` proves the old forms
admissible: `eq_contracted_adm` (the one-step rule, via `tmeq_sharp_in`,
`tmeq_phase_sharp`, `eq_contracted_sharp` and `eq_structural`) and
`ty_Lam_adm`, `fall_beta_adm`, `cong_Lam_adm`, `ty_inS_adm`, `cong_inS_adm`,
`ext_beta_adm` (premises under `Γ, ¶P`). Under a phase the ♯-lock is
invisible in both directions (`tmeq_phase_sharp`, `tmeq_phase_unsharp`).

## Normalisation and decidability

`Decide.v` proves `tmeq_dec` and `tyeq_dec`: judgemental equality of
well-typed terms and well-formed types is decidable in every context. It
needs no axioms.
- **Contexts with `¶e`:** phase-e normal forms, using the relations
  `NLRe*`/`NFund*` and `MLRe*`/`MFund*`, with `MComplete` and `MDecide`.
- **Other contexts:** phase-c normal forms at `Γ, ¶c`, using `CLR*`,
  `CFund*`, `CComplete` and `CDecide`.

The design is in `../notes/normalisation.md`. An earlier phase-c relation
over `¶e`-contexts, superseded by this one, is kept in `attic/` and is not
built.

## Unit-η

The paper's model uses definitional η for the unit type in two places:
- the contracted family of identity types;
- the open modality `○_e`.

Coq has no definitionally-irrelevant type in `Type`, so here those
components are a plain `unit`. In the erased and contracted layers this
never matters. In the validity layer (an `SProp`) we case on the `unit`,
which is how `J` is validated. The one rule that genuinely needs unit-η
judgementally is `○_e-η`. It is proved pointwise using the propositional
η of `unit` (`openE_eta_pointwise`).

So the paper's target must include η for `𝟏`, which is standard, as in
Agda and Lean.

In the translation, the target has unit-η, so this caveat applies only
to the shallow model.

## Not yet done

- Consistency of the target itself is not mechanised, so consistency of
  IGTT is relative to MLTT + SProp + unit-η.
- Conservativity. IGTT is *not* a conservative extension of MLTT + SProp,
  because it refutes function extensionality.
- Inductive types.
