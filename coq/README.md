# Shallow model of IGTT in Coq/Rocq

A shallow embedding of the model in the paper's model section
(`paper.tex`). Every IGTT context, type and term is interpreted by Coq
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
| `Syntax.v` | Deep embedding: raw syntax of IGTT (de Bruijn), renaming, substitution, contexts with restrictions |
| `Typing.v` | Deep embedding: IGTT's typing rules as a mutual inductive definition |
| `FunextDerivation.v` | **IGTT refutes funext, syntactically**: an explicit typing derivation of `⊢ λF. … : funext(f, g) → 𝟎` |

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

## Not yet done

- Soundness of the deep embedding with respect to the shallow model, i.e. "every derivable judgement is interpreted". See `PLAN.md` §5 for the obstacle and the options.
- The deep embedding takes weakening as primitive and includes only the congruence rules used so far.
- Inductive types.
