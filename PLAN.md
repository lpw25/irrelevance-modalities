# Plan: "Erasure and Irrelevance via Open and Closed Modalities" → POPL

*Written 2026-11-30 from `paper.tex` at commit 2589189.*

## 1. What the draft is about (my reading; please correct me)

**Problem.** Current systems make you choose:
- **Definitionally irrelevant** arguments: Agda `.x`, Pfenning, Abel–Scherer. `f a ≡ f b`, but `x` can't appear in a type (shape-irrelevance is only a workaround).
- **Erasable / ghost** arguments: GTT [Winterhalter ICFP'24], Agda `@0`, QTT. These can be used in types and are removed at runtime, but they aren't definitionally irrelevant.
- **SProp**: definitional irrelevance, but only for propositions.

IGTT aims for **definitionally irrelevant functions whose ghost argument can appear in the codomain**: `∀[x:A].B` with `A : 𝔾`, and `f[a] ≡ f[b]`. The equation is heterogeneous: it holds under `P_contract`, where `B[a/x] ≅ B[b/x]` as types even though their codes differ.

**Ingredients**
- **Three sorts.** `ℙ` (impredicative strict props), `𝔾ᵢ` (ghost types, `ℙ : 𝔾₀`, `𝔾ᵢ : 𝕋ᵢ₊₁`) and `𝕋ᵢ`.
- **Two phases (semantic propositions)**, with `P_erase ⇒ P_contract`:
  - Under `P_contract`, every proposition is a *type* equal to `𝟏`, while prop *codes* stay distinct.
  - Under `P_erase`, every ghost type is a singleton (`Ghost-Irr`, `dummy`).
- **Two equalities.** Type equality `≅` is strictly coarser than code equality `≡`. This is unusual and essential.
- **Three key rules.**
  - `Eq-Contracted`: definitional faithfulness. If `Γ;P_c ⊢ a ≡ b` then `Γ ⊢ a ≡ b`.
  - `Decode-Erased` and `Decode-Eq-Erased`: under `P_c`, things that are types or type equalities under `P_e` become real ones.
  - Together these give observations (1) and (2) in §1.3 and make `∀`-Irr well typed.
- **Open and closed modalities.** `○_P A ≈ P → A`. `●_c A` is the SProp truncation; `●_e A` is GTT's ghost form.
- **Extension types.** `{A | P ↪ a}` lands in `𝕂(P)`, which is presumably `ℙ` for `c` and `𝔾` for `e`. Note that every `P_c`-extension type is automatically a strict proposition, by `Eq-Contracted` and `Ext-η`. `{Id(A,a,b) | P_c ↪ refl}` is a GTT-style erasable cast between terms that agree up to ghost data.
- **`H_c` and `H_e`** internalise faithfulness for identity types.
- **Model.**
  - Start from the target theory MLTT+SProp.
  - *Contraction* is Pédrot–Tabareau's exceptional translation, followed by mapping props to `𝟏`.
  - *Erasure* is contraction followed by mapping `ℙ` to `𝟏`.
  - Glue erasure, build contraction on top of that, then glue contraction to the initial model.
  - Corollaries: consistency and conservativity over MLTT+SProp.

A nice detail you could state explicitly: the intro's claim `P_c ⊢ 𝟏 ≅ 𝟎` is *derivable*. Because `ℙ : 𝔾₀`, `Ghost-Irr` gives `P_e ⊢ 𝟎 ≡ 𝟏 : ℙ`, and `Decode-Eq-Erased` then gives `P_c ⊢ 𝟎 ≅ 𝟏`. Likewise, `Prop-Irr` without `P_c` is admissible through `Eq-Contracted`.

## 2. The funext problem, made precise

The following derivation uses only Π, Id/J, `𝟏`/`𝟎`, `ℙ : 𝔾₀`, Ghost-Irr, Decode-Eq-Erased, Ext-Form/Intro/Irr and Eq-Contracted. It uses no `H` and no inductive types.

1. Take `f := λ(x:𝟎).𝟏` and `g := λ(x:𝟎).𝟎`, both of type `𝟎 → ℙ`. Funext gives `e : Id(𝟎→ℙ, f, g)`.
2. Under `P_c`, `⋆ : 𝟎` (see above). So `T(h) := {ℙ | P_c ↪ h ⋆}` is a well-formed type for `h : 𝟎→ℙ`.
3. `inS 𝟏 : T(f)`. Transporting it along `e` gives `c : T(g)`.
4. By `Ext-Irr`, `P_c ⊢ outS c ≡ g ⋆ ≡ 𝟎`. By `Eq-Contracted`, `⊢ outS c ≡ 𝟎`.
5. By based J on `e`, `Id(ℙ, outS c, 𝟏)`. So `Id(ℙ, 𝟎, 𝟏)`, and transporting `⋆` gives an inhabitant of `𝟎`.

**Theorem (for the paper):** IGTT ⊢ `funext(𝟎, ℙ) → 𝟎`.

Through the open modality, the escape route is `H_c` rather than `○_c` itself. Transport gives `Id(○_c ℙ, box 𝟏, box 𝟎)`, and only `H_c` turns that into `Id(ℙ, 𝟏, 𝟎)`. So the culprits are:
- *boundaries that only typecheck under `P_c`* (like `h ⋆`), together with definitional faithfulness (`Eq-Contracted`);
- *propositional* faithfulness (`H_c`).

This matches your note. `∀` uses `Eq-Contracted` but never exposes such a boundary.

**Consequence for semantics.** Every model must be intensional. You can't build a shallow (Set-like) model in which contraction acts on semantic functions: `(λx:𝟎.t) ⋆ ≡ t[⋆]` under `P_c` needs contraction to look at the *syntax* of the function. This drives the formalisation choice in §5.

Framing for POPL: an intensional theory that refutes funext is respectable. There is precedent in syntactic models that negate funext, e.g. Boulier–Pédrot–Tabareau CPP'17, and Pédrot's "Russian constructivism" LICS'20. Present it as the price of *definitional* irrelevance with type dependency, and point to the follow-up.

## 3. State of the draft

| Part | State |
|---|---|
| Abstract | empty |
| Intro (§1) | Rough notes. Mixes overview, model and language. No motivating examples and no contributions list. |
| Rules (Figs 2–7) | Mostly there. Gaps are listed in §4.1. |
| Erasure translation (Fig 6) | Written, but for *MLTT+SProp*, not IGTT. Mentions `‖A‖` and sort-annotated `Π^𝕋/Π^ℙ`, which the IGTT syntax lacks. |
| Gluing (Figs 8–9) | Records defined. **Every clause is `?`.** |
| Contraction translation | `TODO` |
| Metatheory, Inductive types, Related work | empty section headers |
| Appendix (target MLTT+SProp) | Mostly done, with typos |
| Bibliography | 3 entries |

## 4. Technical work still needed

### 4.1 Fix and complete the rules (small, do first)
- **Phase judgement `Γ ⊢ P`.** Add the hypothesis rule (`Γ;P ⊢ P`), weakening past bindings, and `P_e ⇒ P_c`.
- **Equality.** Add reflexivity, symmetry and transitivity, congruence rules, and conversion for `≡`.
- **Sorts and levels.**
  - Define `𝕂(P)`.
  - Π-Form uses `max(i,j)` with an impredicative, level-less `ℙ`; fix this.
  - Decide on `ℙ ≤ 𝔾 ≤ 𝕋` (does `A : ℙ` imply `A : 𝔾`?).
  - Decide the sort of `Id` on `ℙ` and `𝔾` types. IGTT puts it in `𝕋ᵢ`; the appendix puts it in `Kᵢ`.
- **Sort annotations.** The translations are sort-directed, as in GTT, so binders and eliminators need sort annotations (`Π^K`, `J^{K,L}`, …).
- **`○`-Form.** It probably wants `Γ;P ⊢ A : K`, not `Γ ⊢ A : K`.
- **Missing premises.** `Ext-η` needs typing premises for `a` and `b`, and `H-β` needs the premise `Γ ⊢ P`.
- **Typos.**
  - `∀`-Irr concludes `: A`; it should be `: B[a/x]`.
  - The `\exfalso`/`\exfalsok` macros use `#2` twice.
  - Appendix Π-η uses `\app` with three arguments, and Π-Intro is missing a `\\`.
  - `fig:mltt` is labelled twice.
  - `fug:gluing` should be `fig:gluing`.
  - `\tyname` duplicates `\tyvalname`.
- **`●` rules.** Decide whether `●` needs an explicit point under `P` (for `e`, `dummy` covers it; for `c`, it follows from the derived `𝟏 ≅ 𝟎`). Decide whether `●` needs an η or uniqueness rule.

### 4.2 Complete the model (the bulk of the work; highest risk)
1. **State the gluing construction precisely.**
   - Say which component the open modality exposes.
   - Check the orientation of `α` in Fig 8 (`D → F(C)`). I couldn't make it match "under `P` you see the contracted component".
   - The requirement for `Eq-Contracted`: a glued term must be determined by its `P_c`-visible component.
2. **Write the contraction translation**, i.e. the exceptional translation plus props ↦ `𝟏` for MLTT+SProp. Check that the exceptional translation works with SProp; Pédrot–Tabareau predates SProp.
3. **Prove contraction is faithful.** This is the key lemma behind `Eq-Contracted`, and I think it's the biggest risk.
   - It is a statement about target *syntax*, so it probably needs normalization of MLTT+SProp, or a parametricity/gluing argument.
   - Alternative: choose the glued model so that faithfulness holds by construction, e.g. the tracking data lives in SProp.
4. **Prove observation 2** (P_e-equal codes give P_c-equal types). It underlies `Decode-Eq-Erased`, and the Id-type clause (Id between erased parts) is the delicate case.
5. **Fill in Fig 9 for every IGTT construct:**
   - `ℙ`, `𝔾`, `𝕋`, Π, `𝟏`, `𝟎`, Id;
   - `○` and `●` (`●_e` needs a target encoding; `●_c` can be the SProp squash);
   - extension types, `∀`, `H`, `dummy`.
6. **Validate every rule.** Then derive consistency and conservativity over MLTT+SProp.

### 4.3 Metatheorems for the paper
- **Proved via the model:** consistency, conservativity, funext refutation (§2).
- **Erasure/extraction soundness:** a statement like GTT's or Abel–Danielsson–Eriksson's. Erased programs of type ℕ compute correctly.
- **Canonicity:** would need a proof-relevant (Set-valued) gluing. Decide whether it's in scope.
- **Normalization and decidability.** `Eq-Contracted`, `Decode-Erased` and the `∀`-Intro premise are not syntax-directed, so reviewers will ask. At minimum, sketch an algorithm: compare contracted/erased normal forms and treat ghost arguments of `∀` as wildcards. Put the full proof in future work.

### 4.4 Inductive types
You need these for the motivating examples (`Vec A n` with ghost `n : ●_e ℕ`).
- Minimum: `𝟐`, ℕ, Σ, and one indexed family with ghost indices.
- Specify:
  - the ghost forms;
  - which eliminations are allowed from ghost data (only into `𝔾` and `ℙ`, as in GTT);
  - how inductives are interpreted in the gluing.

### 4.5 Scope of the funext follow-up
For this paper, the plan is just a theorem and a discussion. Optionally, also conjecture a funext-compatible fragment: drop or restrict `P_c`-only boundaries and `H`, and keep `∀`.

## 5. Formalisation

**What needs formalising**
- (a) IGTT and target syntax and typing;
- (b) contraction, erasure, the gluing translation and their soundness, giving consistency and conservativity;
- (c) the funext refutation;
- (d) stretch goals: faithfulness, normalization and decidability.

**Constraint from §2.** The model must be intensional, so a shallow embedding (models as host-language functions) won't work. Lean also *proves* funext. You need a deep embedding of target syntax, with translations as functions on syntax.

| | Rocq | Agda | Lean 4 |
|---|---|---|---|
| Closest prior art | **ghost-reflection**, Winterhalter's GTT formalisation: erasure and parametricity translations, Autosubst-OCaml, Coq 8.19. DCOI, the Liu–Chan–Weirich POPL'25 consistency proof. logrel-coq (MLTT decidability). MetaCoq (verified erasure). | logrel-mltt (Abel–Öhman–Vezzosi). Its **graded extension with erasure**: subject reduction, normalization, decidability, extraction soundness (Abel–Danielsson–Eriksson ICFP'23). Pujet–Tabareau's SProp/OTT extension. | Lean4Lean; little else for syntactic metatheory of dependent types |
| Binders | Autosubst 2 / OCaml: mature | manual or generic de Bruijn | manual |
| Translations (b) | **best fit**: this is exactly GTT's style | fine | fine, more manual |
| Normalization and decidability (d) | logrel-coq, but no SProp | **best fit**: SProp and erasure already exist in logrel-mltt variants | from scratch |
| SProp in metatheory | native | `--prop` | Prop is definitionally irrelevant |

**Recommendation: Rocq.** Start by forking or imitating ghost-reflection.
- Use extrinsic de Bruijn syntax for both IGTT and MLTT+SProp, generated with Autosubst-OCaml.
- Keep the universe hierarchy small: one `𝕋`, one `𝔾`, `ℙ`. GTT did the same.
- Prove each translation type-preserving by induction on derivations.

You may want to state faithfulness of contraction as an explicit assumption, i.e. an axiom about the target. ghost-reflection does the same with Π-injectivity. If normalization becomes a goal later, the Agda logrel ecosystem is the better base; that would be a separate, later project.

**Staging**
1. **Sanity check.** Encode the IGTT rules and check the §2 derivation and the `∀` examples. This quickly catches errors in the rules.
2. **Target and contraction.** Prove that the exceptional translation and contraction are type-preserving MLTT+SProp → MLTT+SProp.
3. **Gluing.** Prove gluing soundness for IGTT, which gives consistency and conservativity, with faithfulness as an explicit hypothesis.
4. **Faithfulness.** Discharge it if feasible.
5. *(stretch)* Prove extraction soundness.

## 6. Writing work
1. **Abstract and contributions list.**
2. **Introduction.**
   - Motivate with irrelevant ghost indices used in types, e.g. `f : ∀[n:●_e ℕ]. Vec A n → …` with `f[3] ≡ f[5]`, and erasable casts.
   - Compare with the Agda, GTT and SProp corners.
   - Contributions.
3. **Overview section.**
   - Phases as a reasoning tool.
   - The `≅`/`≡` split, with the `Vec A 4`/`Vec A 7` example. It currently sits in the prop paragraph by mistake.
   - Observations 1 and 2, worked examples, and the "heterogeneous equality" intuition.
4. **Formal system.** Present the rules after the §4.1 fixes, plus inductives.
5. **Model.** Present:
   - target theory;
   - exceptional translation, contraction, erasure;
   - generic gluing;
   - the two-stage construction;
   - validation of the key rules;
   - theorems.
6. **Intensionality and funext.** The theorem, the derivation, a diagnosis, and the conjectured fragment.
7. **Metatheory and decidability.** What's proved, what's conjectured, and the algorithm sketch.
8. **Formalisation.** One section summarising the Rocq development.
9. **Related work.** Cover:
   - Pfenning'01; Abel–Scherer'12; Miquel's ICC and Barras–Bernardo's ICC*;
   - Mishra-Linger–Sheard (EPTS);
   - Atkey's and McBride's QTT; Moon–Eades–Orchard (GrTT); Abel–Danielsson–Eriksson;
   - Gilbert–Cockx–Sozeau–Tabareau (SProp);
   - Pédrot–Tabareau (exceptional TT; fire triangle);
   - Winterhalter (GTT);
   - Nuyts–Devriese (shape and degrees of relatedness);
   - Liu–Chan–Weirich (DDC, DCOI);
   - Sterling–Harper (phase distinctions, STC), Calf and decalf;
   - Gratzer et al. (controlling unfolding: extension types with phase propositions);
   - Pujet–Tabareau (OTT), for future work.
10. **Clean-up.** Unify notation (`\contract`/`\erase` glyphs vs `c`/`e`), fix the macro bugs, and remove the TODO prose.

## 7. Milestones
The POPL 2027 deadline has passed, so the realistic target is **POPL 2028**. Its deadline is likely around July 2027; check the call for papers.

| When | Milestone |
|---|---|
| Dec–Jan | §4.1 rule fixes. Precise gluing definition on paper (§4.2.1). Formalisation stage 1. |
| Feb–Mar | Contraction translation and faithfulness strategy (§4.2.2–3). Stage 2. |
| Apr–May | Full glued model, inductives, theorems. Stage 3. Draft §§2–5 of the paper. |
| Jun | Funext section, related work, intro and abstract. Polish. Artifact. |

## 8. Open questions for you
1. Is the orientation of the gluing in Fig 8 intended? Which component does `○_P` expose?
2. Do you have an argument for faithfulness of contraction? Or should the model make it hold by construction?
3. Should canonicity, normalization or decidability be in this paper, or conjectures?
4. Do you prefer Rocq, or is there a reason (e.g. team familiarity) to pick Lean or Agda?
