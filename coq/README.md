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

## Build

Needs Coq 8.18 or later (tested with 8.18.0); `apt install coq` works.

```
make
```

## Files

| File | Contents |
|---|---|
| `Prelude.v` | The target fragment: `SProp` connectives, truncation, Σ with η, identity types |
| `Base.v` | Contexts, types and terms for each sort, phase-c restrictions, context extension, substitutions and their laws |
| `Pi.v` | Π with relevant domain (`PiRR`) and ghost domain (`PiGR`): β, η, substitution |
| `Universes.v` | Erased codes, the universes `𝕋`, `𝔾`, `ℙ`, decoding, "types are erased", `Decode-Eq-Erased`, codes for Π, `𝟏 ≢ 𝟎` as codes under `¶_c`, consistency in miniature |
| `Forall.v` | Irrelevant functions `∀[x : A]. B`: intro with the irrelevance premise, elim, `∀-Irr` by reflexivity, β, η, code |
| `Rules.v` | `Eq-Contracted`, `Prop-Irr`, the open modality `○_c` |

## Not yet done

- Π with propositional domain or ghost/propositional codomain
- Identity types and `J`, `H`
- `○_e`, closed modalities, extension types, `exfalso` and error points in use, `dummy`
- Universe codes for `𝕋ᵢ : 𝕋ᵢ₊₁` (needs explicit universe levels)
- A deep embedding of IGTT syntax and a soundness theorem
