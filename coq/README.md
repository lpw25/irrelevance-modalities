# SepTT in Coq/Rocq

Separated Type Theory (SepTT, formerly IGTT). Notation in comments: the
contracted phase is `¶` and the erased phase `¶ₑ`; the contracted open and
closed modalities are `○` and `●`, the erased ones `○ₑ` and `●ₑ`. Coq
identifiers keep their names (`Pc`, `Pe`, the logical path `IGTT`).

The deep embedding is of the paper's larger system `SepTT_𝔾`: SepTT
together with ghost sorts and the erased phase `¶ₑ`. SepTT itself has
no ghosts; its parameterised types are encoded in `SepTT_𝔾` and its
rules derived there (`ParamTypes.v`, below), so the results here cover
SepTT. Below, "SepTT" in the description of the deep embedding means
`SepTT_𝔾`.

Two developments of the model in the paper's model section (`paper.tex`):

1. **A syntactic translation with a soundness proof** (main result). SepTT
   and the target theory MLTT + SProp + unit-η are both deep-embedded.
   A three-layer translation maps SepTT syntax to target syntax, and
   *every derivable SepTT judgement translates to derivable target
   judgements* (`SoundMain.v`, theorem `soundness`). `Print Assumptions
   soundness` reports *Closed under the global context*: no axioms and no
   admitted lemmas. Relative consistency follows (`relative_consistency`).
2. **A shallow model** that interprets SepTT directly by Coq data. It was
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

SepTT (`Syntax.v`, `Typing.v`) is the paper's rule set with sort
annotations on binders and eliminators, including the relevant unit,
Σ-types and sums. `SyntaxLemmas.v` has renaming and substitution
lemmas for SepTT syntax. Every rule of the paper is
included, and so is a congruence rule for each term former, which the
paper omits. Type equality has no congruence rules of its own; they are
admissible (`TyCong.v`, see below). Weakening (by a variable or a restriction) and single
substitution are primitive rules; the paper states they are admissible. Cumulativity
(`Type-Cumul`, `Ghost-Cumul`) is included, with equality versions and
rules lifting the sort a judgement records. It is validated by the
target's Rocq-style cumulative subtyping (`tsub`: `U_i ≤ U_j`,
covariant in Σ and Π-codomains), which makes a code record of level
`i` a code record of level `i+1` (`SoundCumul.v`).

The translation (`Translation.v`) has three layers, matching the model:

| Layer | Function | Context | Meaning |
|---|---|---|---|
| erased | `E` | `ctxE Γ` | visible under `¶ₑ` |
| contracted | `C` | `ctxC Γ` (two entries per variable) | visible under `¶` |
| validity | `V` | `ctxV Γ` (three entries per variable) | a strict proposition |

A context of phase `q` provides the layers up to `q`. The soundness
statement (`Sound.v`) quantifies over `q ≤ ph Γ`, so restrictions are
just phase lowering. Each case of the induction is a separate lemma:

| File | Cases |
|---|---|
| `SoundBase.v`, `SoundCodes.v` | Context translations, embedding of lower layers, codes and `El` |
| `Sound.v` | Statement; contexts, decoding, structural rules (variables, conversion, weakening, restriction, discharge), equality rules, `Eq-Contracted`, `Prop-Irr`, `Ghost-Irr`, universes, `𝟏`, `𝟎`, `exfalso` (`Prop-Collapse` is admissible, so needs no case) |
| `SoundPi.v` | Π: formation, λ, application, β, η, application congruence |
| `SoundFall.v` | `∀` over a domain of any sort: formation with the constancy premise, `Λ`, instantiation, β, η, `∀-Irr` |
| `SoundMod.v` | Open modalities, closed-modality formation and `cbox`, `dummy` |
| `SoundId.v` | Identity types, `refl`, `H_c`, `H_e`, `H-β` |
| `SoundLet.v` | `letbox` for both closed modalities (motive of any sort, with the constancy premise under `🔒♯, ¶_P`), its β-rule |
| `SoundCong.v`, `SoundCongPi.v` | Congruence for `Id` and Π codes |
| `SoundJ.v` | `J` and `J-β` for every type sort and motive sort |
| `SoundCumul.v` | Cumulativity of codes and of judgements |
| `SoundSubst.v` | Single substitution |
| `SoundCongMisc.v` | Weakening and discharge for types; congruences for `exfalso`, `refl`, `H`, the modalities, `letbox` and `dummy` |
| `SoundCongFun.v` | Congruences for λ, Λ and ∀-instantiation |
| `SoundCongFall.v` | Congruence for ∀-codes (with the constancy premise for both sides) |
| `SoundCongJ.v` | Congruence for `J` |
| `SoundUnit.v` | The relevant unit with η |
| `SoundSig.v` | Σ-types over components of any sorts: formation, pairs, projections, β, η, congruences |
| `SoundSum.v`, `SoundSumCase.v` | Sums of relevant or ghost types: formation, injections, case analysis, β, congruences |
| `SoundCoe.v` | `coe`: typing, `coe-Irr`, congruence |
| `SoundExists.v` | `∃`: formation, `pack`, `unpack`, β, `∃-Irr`, congruences |
| `SoundST.v` | Shape transparency: the code-level rules under `¶ₑ` (the erased codes agree) and the term-level rules under `🔒♯, ¶` (both sides agree in the erased and contracted layers) |
| `SoundMain.v` | Assembly by mutual induction; relative consistency |

**∀ is an intersection.** `∀(x : A). B` takes a domain of any sort `kA`
(`tfall kA kB A B`; `Λ` is `tLam kA kB A b`). The translation reads `B` at
the default ("error") element of `A`, which every type has in its erased and
contracted layers (`erre`, `errc`):
- the erased code of `∀(x:A).B` is that of `B[err_A/x]` (`fallE`);
- `Λ`'s erased and contracted components are those of `b[err_A/x]`
  (`errsub`), and instantiation `f • a` keeps those of `f`, ignoring `a`;
- the predicate (contracted layer of the code) of `∀` and the validity of
  `Λ` quantify over the full translation of `A`: an element is valid when it
  satisfies `B`'s predicate at every valid point of `A` (`fallC`).
This is sound because of the **constancy premise** of ∀-formation,
`Γ, x : A, y : A, 🔒♯, ¶ ⊢ B ≡ B[y/x] type` (a type equality), and of `Λ`
(`b ≡ b[y/x]`). The ♯-lock is the identity in the translation and `¶`
lowers the phase, so these premises become the target equalities of the
erased layer (and, for `Λ`, the contracted layer) needed to retype at
`err_A` and to validate β. Since the target has no uniqueness of types,
the constancy premise is also carried by `Λ`, instantiation, β, η and the
congruences. `∀-Irr` is stated in `Γ, 🔒♯, ¶`. For a ghost domain the
constancy premise is derivable (`fall_cst_ghost`, via `Ghost-Irr` and
`Decode-Eq-Erased`), so the old ghost-domain formation rule is admissible
(`ty_fallform_ghost`).

`J` is translated through closed generic terms (`JEgen`, `JCgen`,
`JVgen`), typed once in a generic context and instantiated by
substitution.

**∃ is a join, coe moves only validity.** Both follow the default-element
idea of ∀:
- `∃(i : A). B` (`texists kA k A B`, of sort `kpi kA k`) has the erased
  code of `B[err_A/i]`, like ∀. Its predicate (`existsC`) is the
  truncation of: a valid point `a` of `A` (all three layers) at which the
  element satisfies `B`'s predicate. `pack a t` is `t` in the erased and
  contracted layers; its validity is the truncated witness
  `⟨a_e, a_c, a_v, t_v⟩`. `unpack C c s` (`c` binds `i` and `x`) is
  `c[err_A/i, s/x]` in the erased and contracted layers; its validity
  eliminates the truncated witness of `s` (`tSqE`) and uses `c`'s validity
  at the witness point, retyped at the error point by the **body premise**
  `Γ, i, x : B, j, 🔒♯, ¶ ⊢ c ≡ c[j/i]` (`bcst_E`, `bcst_C`).
- `coe_{A,P}(x, y, e, v) : P[y]` (`tcoe`, with the constancy premise on
  `P`) is `v` in the erased and contracted layers (`P[x]` and `P[y]` have
  equal erased codes there). In the validity layer `v`'s validity is
  transported along the validity of `e`: by cases on the erased path, then
  `J` on it and on the truncated contracted path (`coeV`, through the
  closed generic term `COEgen`, typed in `SoundCoe.v`).
- `coe-Irr` (`coe e v ≡ v`) and `∃-Irr` (`pack a t ≡ pack b t`) are
  stated in `Γ, 🔒♯, ¶`; `NDecl.v` proves them in any context proving `¶`
  (`coe_irr_adm`, `exists_irr_adm`). coe-β (`coe refl v ≡ v`) is
  admissible: `Eq-Contracted♯` and `Eq-Structural` from `coe-Irr`.

Build time is about four minutes from clean (`make -j4` on four cores).

## The shallow model

Every SepTT context, type and term is interpreted by Coq
data in three layers:

- **erased (`e`)**: visible under `¶ₑ`;
- **contracted (`c`)**: visible under `¶`;
- **valid (`v`)**: a strict proposition (`SProp`).

The interpretation is sort-directed:

| Sort | Erased layer | Contracted layer | Validity |
|---|---|---|---|
| relevant | ✓ | ✓ | ✓ |
| ghost | — | ✓ | ✓ |
| proposition | — | — | ✓ |

Rules that are judgemental equalities in SepTT hold by `reflexivity`. Rules
with judgemental-equality premises take those premises as Coq equations.
No axioms are used (`Print Assumptions` reports none).
The exception is `○ₑ-η`, which needs unit-η and is proved pointwise; see below.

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
| `Universes.v` | Erased codes, the universes `𝕋`, `𝔾`, `ℙ`, decoding, "types are erased", `Decode-Eq-Erased`, codes for Π, `𝟏 ≢ 𝟎` as codes under `¶`, consistency in miniature |
| `Forall.v` | Irrelevant functions `∀[x : A]. B` for a ghost domain: intro with the irrelevance premise, elim, `∀-Irr` by reflexivity, β, η, code (the deep embedding has the general ∀) |
| `Rules.v` | `Eq-Contracted`, `Prop-Irr`, the open modality `○` |
| `Id.v` | Identity types on relevant and ghost types, `refl`, `J` for every type sort and motive sort with `Id-β` by reflexivity, `H_c` |
| `Ext.v` | `exfalso`, extension types for `¶` and `¶ₑ` (intro, elim, β, η, `Ext-Irr`), the open modality `○ₑ`, `H_e` |
| `Funext.v` | The model refutes funext: no closed term of `(Π(x:𝟎). Id(ℙ, f x, g x)) → Id(𝟎→ℙ, f, g)` for `f = λ_.𝟏`, `g = λ_.𝟎` |
| `Closed.v` | Closed modalities `●` (a proposition) and `●ₑ` (a ghost type): intro, elim with an irrelevant motive (the earlier rules, derivable in the deep embedding), β |
| `Codes.v` | Codes in the universes for every type former; each decodes to its semantic type by `reflexivity` |
| `Hierarchy.v` | Codes `𝕋ᵢ : 𝕋ⱼ`, `𝔾ᵢ : 𝕋ⱼ` (`i < j`) and cumulativity, with explicit universe levels |

The deep embedding and translation files are listed in the previous
section. `Extension.v` proves that SepTT extends MLTT + SProp. It defines
MLTT + SProp (Π, Id and `J`, cumulative universes, `⊤`, `⊥`, SProp with proof
irrelevance, the truncation `‖A‖` as `●A`) on SepTT's syntax and shows that every derivable judgement is
derivable in SepTT. Proof irrelevance comes from `Prop-Irr` and
`Eq-Contracted`. `FunextDerivation.v` checks the funext refutation as an
explicit typing derivation. Since the deep embedding includes ♭ and ♯
(below), the refutation is at `♭(𝟎→ℙ)`: `¬Id(♭(𝟎→ℙ), f♭, g♭)`. It uses
`H` directly: from funext, `J` gives a path between the ♭-boxed open
values of `f` and `g`, `H` turns it into `Id(♭ℙ, 𝟏♭, 𝟎♭)`, and transport
along it in `λu. let s♭ ≔ u in s` maps `⋆ : 𝟏` to an element of `𝟎`.
Extension types have been removed from the deep embedding, and with them
`HDerivation.v` (which derived `H_c` at ♭-types from `J` and `Ext-Irr`);
`H` is primitive.

## ♭ and ♯

The theory called "IGTT♭" in earlier notes is now simply SepTT: the deep
embedding includes the cohesive modalities ♭ and ♯, with locks and crisp
variables. The rules and their justification from the PER model are in
`../notes/flat-sharp.md`. `H` is stated at ♭-types.

**Eq-Contracted in two steps.** Judgemental equality under a ♯-lock is
structural, so the old rule is split (`Typing.v`):
- `eq_structural`: from `Γ/♯ ⊢ a ≡ b : A` (and `a, b` typed in `Γ`) conclude
  `Γ ⊢ a ≡ b : A`;
- `eq_contracted_sharp`: from `Γ/♯, ¶ ⊢ a ≡ b : A` conclude `Γ/♯ ⊢ a ≡ b : A`.

The premises that must be structural are stated in `Γ/♯, ¶P` (lock first,
then phase):
- the constancy premise `Γ, x, y, 🔒♯, ¶ ⊢ B ≡ B[y/x]` of `ty_fallform`,
  `ty_Lam`, `ty_inst`, `fall_beta`, `fall_eta`, `cong_fall` (both sides),
  `cong_Lam` and `cong_inst`;
- the irrelevance premise `b ≡ b[y/x]` of `ty_Lam`, `fall_beta` and `cong_Lam`;
- the constancy premise of `ty_coe`, `cong_coe` (both sides),
  `ty_existsform`, `ty_pack`, `ty_unpack`, `cong_exists`, `cong_pack` and
  `cong_unpack` (both sides);
- the constancy premise `b ≡ b[j/i]` of `ty_letbox`, `closed_beta` and
  `cong_letbox` (both bodies), under `🔒♯, ¶_P` for the phase `¶_P` of the
  modality;
- the body premise `c ≡ c[j/i]` of `ty_unpack` and `cong_unpack` (for both
  bodies).

`fall_irr` (∀-Irr), `coe_irr`, `exists_irr` and the term-level
shape-transparency rules (below) have their premises and conclusion in
`Γ, 🔒♯, ¶`.

None of this changes what is derivable. `NDecl.v` proves the old forms
admissible: `eq_contracted_adm` (the one-step rule, via `tmeq_sharp_in`,
`tmeq_phase_sharp`, `eq_contracted_sharp` and `eq_structural`) and
`ty_fallform_adm`, `ty_Lam_adm`, `ty_inst_adm`, `fall_beta_adm`, `cong_Lam_adm`
(premises under `Γ, ¶P`), and `fall_irr_adm`, `coe_irr_adm`,
`exists_irr_adm` (the Irr rules with premises and conclusion in any `Γ`
proving `¶`). Under a phase the ♯-lock is
invisible in both directions (`tmeq_phase_sharp`, `tmeq_phase_unsharp`).

## Shape transparency

`○`, `♭`, `♯`, `∀` and `∃` change validity only: under `¶` a type formed
with them has the shape of its argument. The rules (`Typing.v`, after the
congruences; the design is in `../notes/shape-transparency.md`):

- **ST-Ty**, primitive at code level under `¶ₑ`: `st_open` (`○A ≡ A`,
  for the contracted open modality `○ = ○_¶` only), `st_flat` (`♭A ≡ A`),
  `st_sharp` (`♯A ≡ A`), `st_fall` (`∀(i:I).T ≡ T[a/i]`) and `st_exists`
  (`∃(i:I).T ≡ T[a/i]`), as codes in a context proving `¶ₑ`.
  `ShapeTransparency.v` derives the type-level rules in every context
  proving `¶` (`tyeq_st_open`, `tyeq_st_flat`, `tyeq_st_sharp`,
  `tyeq_st_fall`, `tyeq_st_exists`), by `Decode-Eq-Erased`.
- **ST-Tm**, in `Γ, 🔒♯, ¶`: `st_unbox` (`unbox r ≡ r`), `st_sel`
  (`M♮ ≡ M`), `st_inst` (`g • a ≡ g`), `st_fint` (`a♭ ≡ a`) and `st_pack`
  (`pack a t ≡ t`). The typing of the right-hand side at the left-hand
  type is a premise; it follows from ST-Ty. `ShapeTransparency.v` proves
  the rules in every context proving `¶`, without that premise
  (`st_unbox_gen`, `st_sel_gen`, `st_inst_gen`, `st_fint_gen`,
  `st_pack_gen`).

**Only at type level, only under `¶`.** Under `¶` the rules equate
*types*, never codes, exactly as Prop-Collapse does. A code-level version
under `¶` is inconsistent: `○𝟎 ≡ 𝟎 : ℙ` under `🔒♯, ¶` has both sides
typed in `Γ`, so `Eq-Contracted♯` and `Eq-Structural` would give
`○𝟎 ≡ 𝟎` in the empty context, and `box ⋆ : 𝟎` (`H` gives a second
derivation). Under `¶ₑ` the code-level form is safe, since there is no
`Eq-Contracted` for `¶ₑ`; that is where the primitive rules live, and the
type-level rules under `¶` follow by `Decode-Eq-Erased`, which compares
types at `¶ₑ`. Without a phase there are no rules at all: ST in `Γ, 🔒♯`
alone is inconsistent. There is no `H-Irr`.

**Derived rules** (`ShapeTransparency.v`, note §1.6), in every context
proving `¶`: `box_st` (`box a ≡ a : ○A`), `sint_st` (`a♯ ≡ a : ♯A`),
`Lam_st` (`Λi.u ≡ u[a/i]`), `flet_st` (`let u♭ ≔ M in N ≡ N[M/u]`) and
`unpack_st_at` (`unpack s ≡ c[a/i, s/x]` for any `a : A`). In every
context, `exists_eta` (∃-η): `s ≡ unpack s as [i]x in [i]x : ∃(i:A).B`;
under `¶` both sides are `s` (`exists_eta_c`), and `Eq-Contracted` moves
the equation out. `∀-Irr` and `∃-Irr` become derivable (`g • a ≡ g ≡
g • b`, `pack a t ≡ t ≡ pack b t`); they are kept as primitive rules.

**What escapes the lock** (`STEscape.v`; paper "What escapes the lock",
note §1.4). Each rule is proved in a context proving `¶` (the `_c`
lemma) and moved to any context by `eq_contracted_adm`:
- `flat_eta` (full ♭-η, with commuting conversions): for `Γ ⊢ M : ♭A` and
  `Γ, x : ♭A ⊢ N : C`, `let u♭ ≔ M in N[u♭/x] ≡ N[M/x] : C[M/x]`
  (`N[u♭/x]` is `flatinst N`); `flat_eta_var` is `let u♭ ≔ M in u♭ ≡ M`;
- `exists_eta_full` (full ∃-η, with commuting conversions): for
  `Γ, z : ∃(i:A).B ⊢ d : C`,
  `unpack s as [i]x in d[[i]x/z] ≡ d[s/z] : C[s/z]`; the body premise
  holds by `∃-Irr` and functionality (`exists_body_cst`);
- `fall_eta_one` (∀-η from one instance): `g • a ≡ h • a : T[a/i]` for one
  `a : I` gives `g ≡ h : ∀(i:I).T`; `Lam_cong_one`: `Λi.u ≡ Λi.u'` from
  `u[a/i] ≡ u'[a/i]`;
- `fall_beta_moved` (β at a moved index): `(Λi.u) • a ≡ u[b/i] : T[a/i]`
  whenever `T[a/i] ≅ T[b/i]`;
- `openE_shape`: `Γ, ¶ ⊢ A ≅ B` gives `○ₑA ≅ ○ₑB` in any `Γ`; hence
  `○ₑ○A ≅ ○ₑA`, `○ₑ♭A ≅ ○ₑA`, `○ₑ♯A ≅ ○ₑA`, `○ₑ(∀(i:I).T) ≅ ○ₑ(T[a/i])`
  and the same for ∃ (`openE_open`, `openE_flat`, `openE_sharp`,
  `openE_fall`, `openE_exists`); `boxE_code_open` is
  `boxₑ⌜○A⌝ ≡ boxₑ⌜A⌝ : ○ₑ𝒰`.

For the contracted `○` the paper's item "○ depends only on shape"
(`○○A ≅ ○A` in a context without `¶`) is not derived: here `○`'s
type-level congruence `tyeq_open` needs `Γ ⊢ ¶`, and its only congruence
in other contexts is the code-level `cong_open`, whose premise
`Γ, ¶ ⊢ A ≡ A' : 𝒰` is a code equality under `¶`, which ST does not give.
The non-derivability of `○A ≤ ∀(i:𝟎).A` (note §1.7) is not mechanised: it
concerns typing in a context without `¶`, for which there are no normal
forms here (conversion is decided at `Γ, ¶`, where `○`, `∀` and `coe` are
erased). `CheckAssumptions.v` prints the assumptions of the main theorems
and of these rules.

## Admissible rules

`NDecl.v` also proves:
- `tyeq_prop_collapse` (**Prop-Collapse**): if `Γ` proves `¶`, any two
  propositions `P, Q : ℙ` are equal types. Proof: `ℙ` is a ghost universe
  (`ℙ : 𝔾₀`), so under `¶ₑ` the codes of `P` and `Q` are equal by
  `Ghost-Irr`, and `Decode-Eq-Erased` compares types at `¶ₑ`. Only the
  type-level rule holds: the codes are not equal under `¶` (their contracted
  layers are the propositions themselves).
- `ty_fallform_ghost`: the old ghost-domain ∀-formation, without the
  constancy premise.
- `cst_inst`: the constancy premise gives `B[a/x] ≡ B[b/x]` in a context
  proving `¶`. So `∀-Irr` needs no premise `B[a/x] ≡ B[b/x]`.

**Type-level congruences** (`TyCong.v`). Type equality `tyeq` has no
congruence rules of its own (it is generated by `Decode-Eq`,
`Decode-Eq-Erased` and structural rules), but they are admissible, so a
type equality such as Prop-Collapse reaches inside type formers. Type
equality is code equality: in the context itself when it does not prove `¶`
(`tyeq_code_nopc`), and under `¶ₑ` when it does (`tyeq_code_pc`). Each
type-level rule follows from the code-level congruence, applied in `Γ` or
in `Γ, ¶ₑ` (premises are moved under `¶ₑ` by inserting the restriction
below binders and locks). Premises are type equalities for type arguments
(for binders in the context extended by the left type) and term
equalities for term arguments:

| Lemma | Conclusion | Premises |
|---|---|---|
| `tyeq_pi`, `tyeq_sig` | `Π(x:A).B ≅ Π(x:A').B'`, same for Σ | `A ≅ A'`, `x : A ⊢ B ≅ B'` |
| `tyeq_fall`, `tyeq_exists` | `∀(x:A).B ≅ ∀(x:A').B'`, same for ∃ | as Π, and the constancy premise for both sides |
| `tyeq_id` | `Id(A, a, b) ≅ Id(A', a', b')` | `A ≅ A'`, `a ≡ a' : A`, `b ≡ b' : A` |
| `tyeq_sum` | `A + B ≅ A' + B'` | `A ≅ A'`, `B ≅ B'` |
| `tyeq_open` (`tyeq_openE`, `tyeq_open_phase`) | `○_P A ≅ ○_P A'` | `Γ, ¶P ⊢ A ≅ A'`, and `P = ¶ₑ` or `Γ` proves `¶` |
| `tyeq_closed` | `●_P A ≅ ●_P A'` | `A ≅ A'` |
| `tyeq_flat`, `tyeq_sharp` | `♭A ≅ ♭A'`, `♯A ≅ ♯A'` | `Γ/♭ ⊢ A ≅ A'`, resp. `A ≅ A'` |

Nullary formers (universes, `𝟏`, `𝟎`, the relevant unit) need only
reflexivity. The open modality is the exception: in a context without `¶`,
a type equality in `Γ, ¶` is only a code equality under `¶ₑ`, which does
not give equal codes `○A`, `○A'` in `Γ` (for example `○⊤` and `○⊥`, with
`⊤ ≅ ⊥` under `¶` by Prop-Collapse). There `○` has only its code-level
congruence `cong_open`. The rule holds in the translation (the erased layer
of `○A` is that of `A` and its predicate is trivial), but taking it as
primitive would break `tyeq_code_nopc`, on which `tyeq_dec` rests.
`tyeq_sig_prop_collapse` is the example: under `¶`,
`Σ(l:L). P l ≅ Σ(l:L). Q l` for any two families of propositions. These
rules are admissible because type equality reduces to code equality
(Prop-Collapse itself comes from `Decode-Eq-Erased` and `Ghost-Irr`); a
fragment without ghosts and `¶ₑ`, with Prop-Collapse as a primitive type
equality, would need them as primitive rules.

## Loops and propositions (`GhostLoops.v`)

SepTT proves uniqueness of identity proofs for `ℙ` (paper,
Proposition "ghost-uip", ghost types are sets; `../notes/conservative-model.md` §24),
which MLTT + SProp + funext does not. It comes from coe: a family whose
instances differ only in propositions is shape-constant, so coe along a
loop in it is judgementally the identity, and by `J` coe agrees with
transport:
- `coeK_eq_refl`: for `K y := ‖y‖ → 𝟏`, `P k := Id(𝕋₀, K X, K k)` and a
  loop `p : Id(𝕋₀, X, X)`, `coe_P(X, X, p, refl) ≡ refl`; transport of
  `refl` along `p` in `P` is `ap_K p`, so `K` sends every loop to `refl`.
- `apK_eq_cK`: the same with `J`,
  `J_{x y q. Id(K x, K y)}(refl, X, X, p) ≡ J_{x y q. Id(K x, K x)}(refl, X, X, p)`.
- `ghost_uip`: for a ghost type `G`, any `p q : Id(G, a, b)` are equal
  (`ghost_loop_refl`: every loop is `refl`); the judgemental step is the
  same trick with the motives `Id(G, x, y)` and `Id(G, x, x)`.
- `jP_eq_cP`: that step for `G = ℙ`,
so every loop in `ℙ` is `refl`.

`GhostSeparation.v` shows a second consequence: families of paths
indexed by propositions are constant (`../notes/conservative-model.md`
§26). In the context `X : 𝕋₀, P Q : ℙ, p : Id(ℙ → 𝕋₀, λz. X, λz. X)`:
- `trP_eq_trQ`: `J_{x y q. El(x P) → El(y P)}(z. λ(w : El(z P)). w, …, p) ≡
  J_{x y q. El(x Q) → El(y Q)}(z. λ(w : El(z Q)). w, …, p) : El X → El X`.
The two sides are transport along `happly p P` and along `happly p Q`.
MLTT + SProp + funext + UIP for SProp does not prove them equal: in the
groupoid model with classical SProp, `happly p z := if z then refl else
swap` at `X := Bool` is a counterexample.

`ParamTypes.v` derives SepTT's parameterised types
(`../notes/param-types.md`) in the mechanised system, which still has the
ghost sorts and the erased phase `¶ₑ` that SepTT has dropped.
`Param(I)` is encoded as `Π(z : ●ₑI). 𝕋ₖ`, application `F a` as
`F (boxₑ a)`, and `λi. T` as `λz. letbox_ₑ z as boxₑ i in T`.
- `isty_param`, `ty_plam`, `ty_papp`: Param-Form, Param-Intro (with the
  constancy premise at `Γ, i, j : I, 🔒♯, ¶`) and Param-Elim.
- `param_beta`: `(λi. T) a ≡ T[a/i]`.
- `param_irr_gen`: Param-Irr, `El(F a) ≅ El(F b)` in any context that
  proves `¶`, from Ghost-Irr on `boxₑ a` and `boxₑ b`; `param_irr` is
  its instance `Γ, i, j : I, ¶ ⊢ El(F i) ≅ El(F j)`.

So every SepTT rule is a rule, or an admissible rule, of the mechanised
system, and `soundness` and `consistency` cover SepTT. The
decidability theorems are proved for the larger system. They decide
the larger system's equality between SepTT terms, which may equate
more than SepTT itself does: it is not known whether the larger system
is conservative over SepTT. Decidability of SepTT's own conversion is
open.

## Normalisation and decidability

`Decide.v` proves `tmeq_dec` and `tyeq_dec`: judgemental equality of
well-typed terms and well-formed types is decidable in every context. It
needs no axioms.
- **Contexts with `¶ₑ`:** phase-e normal forms, using the relations
  `NLRe*`/`NFund*` and `MLRe*`/`MFund*`, with `MComplete` and `MDecide`.
- **Other contexts:** phase-c normal forms at `Γ, ¶`, using `CLR*`,
  `CFund*`, `CComplete` and `CDecide`.

**Shape transparency in reduction.** Weak-head reduction (`NRed.v`)
implements shape transparency. In phases e and c (both prove `¶`) the
term formers that ST makes the identity reduce away: `box_¶ a`,
`unbox_¶ r`, `a♭`, `a♯`, `M♮`, `g • a` and `pack a t` reduce to their
argument, `Λi.u` to `u[ε/i]`, `let u♭ ≔ M in N` to `N[M/u]`,
`unpack s` to its body at `(ε, s)` and `letbox_c s` to its body at `ε`
(`r_*_st`; `letbox_ₑ` too, at phase e). Here `ε = exfalso ⋆`
(`errt`) is the error point of the domain, which exists under `¶`. In
phase e the codes `○_¶A`, `♭A` and `♯A` reduce to `A`, and `∀(i:I).T`,
`∃(i:I).T` to `T[ε/i]`. Types are analysed by phase-e reduction of their
codes, so none of the three relations has a case for `○_¶`, `♭`, `♯`,
`∀` or `∃`, and normal forms of terms contain none of the ST term
formers. At phase c codes are terms of a universe and are not erased:
their normal forms keep `∀`, `∃`, `♭`, `♯` and `○_¶` (the `∀`/`∃` normal
forms record the constancy premise), and the code-level `H` has separate
neutral forms for `H_¶` and `H_ₑ`.

The fundamental lemma for each ST construct is anti-reduction at every
world, plus conversion along the ST type equation (`MFundST`; at phase c
`CFundST`, with `RedAtC`, `VTmEqC_conv_w` and the error point
`f_errtC`). The irrelevance premise of `Λ` and the body premise of
`unpack` and the constancy premise of `letbox_c` move a body between the
error point and any other point (`f_cst_substC`, `ex_cst_body`,
`lbc_cst_body`); this gives `∀-β`, `∃-β` and `●-β`. `coe`
reduces to its argument at phases e and c (`r_coe`), so its fundamental
lemma is also anti-reduction plus constancy of the family (`MFundCoe`,
`CFundCoe`).
`NTyping.v` is generated from `Typing.v` by `gen_ntyping.py`; rerun it
after changing the rules.

The design is in `../notes/normalisation.md`. An earlier phase-c relation
over `¶ₑ`-contexts, superseded by this one, is kept in `attic/` and is not
built.

## Unit-η

The paper's model uses definitional η for the unit type in two places:
- the contracted family of identity types;
- the open modality `○ₑ`.

Coq has no definitionally-irrelevant type in `Type`, so here those
components are a plain `unit`. In the erased and contracted layers this
never matters. In the validity layer (an `SProp`) we case on the `unit`,
which is how `J` is validated. The one rule that genuinely needs unit-η
judgementally is `○ₑ-η`. It is proved pointwise using the propositional
η of `unit` (`openE_eta_pointwise`).

So the paper's target must include η for `𝟏`, which is standard, as in
Agda and Lean.

In the translation, the target has unit-η, so this caveat applies only
to the shallow model.

## Not yet done

- Consistency of the target itself is not mechanised, so consistency of
  SepTT is relative to MLTT + SProp + unit-η.
- Conservativity. SepTT is *not* a conservative extension of MLTT + SProp,
  because it refutes function extensionality.
- Inductive types.
- The shallow model (`Forall.v`) still has ∀ only for ghost domains.

## Eliminators of the closed modalities

**One rule set for both phases** (`ty_letbox`, `closed_beta`,
`cong_letbox`, parametric in `P ∈ {Pc, Pe}`). The term is
`tletbox P kA kC A B a b`: `A` (of sort `kA`) is the annotation
`a : ●_P A`, `B` the motive over `y : ●_P A`, `b` the body over `i : A`,
and `kC` the sort of the motive, which may be any sort. It is recorded in
the syntax, like the motive sort of `case` and `J`, so that neutral normal
forms determine their sort. The rule has the constancy premise
`Γ, i : A, j : A, 🔒♯, ¶_P ⊢ b ≡ b[j/i] : B[box_P i/y]` (`¶_Pc = ¶`,
`¶_Pe = ¶ₑ`); `β` is unchanged. The congruence asks the premise of both
bodies.

*Translation* (`Translation.v`, `SoundLet.v`). The erased layer of
`letbox_P` is the body at the error point `b[ε/i]` for both `P`. For `●ₑ`
the contracted and validity layers are the body at the contracted and
validity layers of `a`; the premise, at the erased layer, makes `E(b)[x/i]`
independent of `x` (`lbcst`). For `●` (a proposition, with trivial erased
and contracted layers) the contracted layer is also the body at the error
point (`tsubst (errsub kA (Ec A)) (C b)`, as for `Λ`), and the validity
layer eliminates the truncated witness `⟨a_e, a_c, a_v⟩` of `a` and uses
the body's validity at the witness (`lbVsub`, `s_letboxc_V`), retyped at
the error point by the premise in its erased and contracted layers
(`lbcst`, `lbcst_C`: `¶` lowers the phase to 1, so the premise is an
equation of both layers). This is the treatment of `unpack`, with one
bound variable.

*Shape transparency for `●`* (`ShapeTransparency.v`). In a context proving
`¶_P` the elements of `●_P A` are all equal (Prop-Irr for `●`, Ghost-Irr
for `●ₑ`), so the scrutinee is `box_P x` for any `x : A`, and `β` gives
`letbox_P s ≡ b[x/i]` (`letbox_st_at`); at the error point this is
`letbox_st`. Conversion uses it as a reduction where the phase holds:
`r_letbox_st` reduces `letbox_P` to `b[ε/i]` when `holds ph P`, so
`letbox_c` reduces from phase c on and `letbox_ₑ` at phase e (`lbopen ph P
= negb (holds ph P)`). Hence conversion under `¶` erases `●`-eliminations,
as it erases `unpack`. The phase-e fundamental lemma treats both
modalities uniformly by anti-reduction (`NFundLb.v`, `MFundLb.v`:
`f_letbox`, `f_closed_beta`, `f_cong_letbox`, with `f_closed_eq`); at phase
c `letbox_c` is valid by anti-reduction (`CFundMod.v`: `lbc_atW`,
`lbc_core`, `lbc_cst_body`, `f_cong_letboxCc`, `f_closed_betaCc`), and
`letbox_ₑ` is neutral on a neutral scrutinee, with a normal form that
records the motive sort (`nfneC_letbox`, `f_cong_letboxCE`).

**Derived rules** (`ClosedElim.v`).
- The earlier rule, with an irrelevant motive and no premise
  (`ty_letbox_irr`, `closed_beta_irr`, `cong_letbox_irr`): a proposition
  motive for `●` and `●ₑ`, also a ghost motive for `●ₑ` (`irrk`). Under
  `¶_P` the boxes `box_P i`, `box_P j` are equal (Prop-Irr, resp.
  Ghost-Irr), so the two instances of the motive are equal
  (`inst_cong_c`) and so are the two instances of the body (Prop-Irr,
  resp. Ghost-Irr). Under `¶` alone a ghost motive is not covered: the
  elements of a ghost type are not all equal there. `Extension.v` uses
  `ty_letbox_irr` for the truncation of MLTT + SProp.
- `●A` and `∃(a : A). ⊤` are logically equivalent, both ways by the
  primitive eliminators into a proposition: `cex` (`●A → ∃(a : A). ⊤`, by
  `letbox_c`; `cex (box a) ≡ pack(a, ⋆)`) and `xce`
  (`∃(a : A). ⊤ → ●A`, by `unpack`; `xce (pack(a, ⋆)) ≡ box a`): `ty_cex`,
  `cex_beta`, `ty_xce`, `xce_beta`. The former route to the general
  eliminator of `●` through `∃` (`letboxc`, `ty_letboxc`,
  `letboxc_beta`, `letboxc_nd`) is subsumed by the primitive rule and has
  been removed.

**Families over `●ₑI`** (`closedE_descend`). If `Γ, i : I ⊢ T : 𝒰` and
`Γ, i, j, 🔒♯, ¶ₑ ⊢ T ≅ T[j/i]`, then `T' := letbox_ₑ z as boxₑ i in T`
satisfies `Γ, z : ●ₑI ⊢ T' type` and `Γ, i : I ⊢ T'[boxₑ i/z] ≅ T`. The
premise is a type equality; the converse of `Decode-Eq-Erased`
(`tyeq_code_pc`) turns it into the code equality that the constancy
premise of `letbox_ₑ` into `𝒰` asks for. The analogue over `●I` would need
a code equality under `¶`, which a type equality does not give.

## Locks under the phase and functionality

The paper's two admissibility lemmas "Locks under the phase" and
"Functionality" are proved in `LocksPhase.v` and `Functionality.v`.

- **Locks under the phase** (`LocksPhase.v`). `judg_equiv Γ Δ` says that
  `Θ ++ Γ` and `Θ ++ Δ` prove the same judgements (`wf`, `isty`, `typ`,
  `tyeq`, `tmeq`) for every telescope `Θ`. Part (1): if `Δ` proves `¶`,
  then `judg_equiv (Δ, 🔒♭) Δ` (`locks_phase_flat`) and
  `judg_equiv Δ (Δ, 🔒♯)` (`locks_phase_sharp`); the halves that hold in
  every context are `flat_out_judg` and `sharp_in_judg`. Part (2): if
  `Γ ⊢ A type`, then `judg_equiv ((Γ, x : A), 🔒♯, ¶) ((Γ, 🔒♯, ¶), x : A)`
  (`locks_phase_move`). The induction on derivations is the renaming
  theorem (`NRen.v`): every direction is an identity renaming
  (`wren_flat_out`, `wren_flat_in_phase`, `wren_sharp_in`,
  `wren_sharp_out_pc`, `wren_move_in`, `wren_move_out`), extended through
  `Θ` by `wren_id_app`. Usability is preserved because under `¶` every
  usable variable is crisply usable (`cl_phase`); the rules concluding in
  `Γ, 🔒♯, ¶` are the `ren_locked` cases of the renaming theorem. No
  presupposition is needed.
- **Functionality** (`Functionality.v`). From `Δ ⊢ a ≡ a' : A`,
  `functionality_ty` gives `Δ ⊢ C[a/z] ≅ C[a'/z]` for `Δ, z : A ⊢ C type`,
  and `functionality_tm` gives `Δ ⊢ t[a/z] ≡ t[a'/z] : B[a/z]` for
  `Δ, z : A ⊢ t : B`. No induction is needed: `t[a/z]` is `(λz. t) a` by
  `β`, and application is a congruence (for a type, the same argument on
  its code, under `¶ₑ` when the context proves `¶`). The paper's
  presuppositions are hypotheses here (`Δ ⊢ a : A`, `Δ ⊢ a' : A` and, for
  terms, `Δ, z : A ⊢ B type`), since there is no syntactic presupposition
  lemma for contexts without a phase. They are dropped where the
  normalisation proof provides one: the type presupposition in contexts
  proving `¶` (`functionality_tm_c`), and all of them in contexts proving
  `¶ₑ` (`functionality_ty_e`, `functionality_tm_e`).
