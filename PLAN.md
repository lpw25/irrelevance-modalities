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

**Consequence for semantics (corrected).** A model can't interpret IGTT's Π as the host's Π with the host's Id. Gluing already avoids that: a glued function carries its contracted form, so `λ_.𝟏` and `λ_.𝟎` are distinct values because their contracted components differ. No syntax is needed. In the Artin gluing (§4.2.1), the real component of Π holds the contracted function `f_c` alongside the real one. So a real function out of `𝟎` still carries `f_c`, which acts on the error point, and funext fails semantically.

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
*Mostly done in `paper.tex` on this branch (2026-11-30). Still open: sort annotations and the `●` rules.*

- **Phase judgement `Γ ⊢ P`.** Add the hypothesis rule (`Γ;P ⊢ P`), weakening past bindings, and `P_e ⇒ P_c`.
- **Equality.** Add reflexivity, symmetry and transitivity, congruence rules, and conversion for `≡`.
- **Sorts and levels.**
  - Define `𝕂(P)`.
  - Π-Form uses `max(i,j)` with an impredicative, level-less `ℙ`; fix this.
  - **Decided: no cumulativity between sorts.** The translations are directed by sort. If a ghost type could also be used as a `𝕋` type, the erasure of a variable would depend on which typing derivation was used, a coherence problem. GTT keeps its sorts separate for the same reason.
  - **Decided: `Id` always lands in `𝕋ᵢ`.** In the appendix's target theory, `Id` stays sort-indexed.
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
**Status (2026-11-30): written up in `paper.tex` §3.** These are Figs 8–10, Lemma "Types are erased", and the Soundness theorem with a per-rule proof sketch. The presentation there supersedes the notes below:
- **Three layers:**
  - erased (`e`): the erased value, with an error point;
  - contracted (`c`): a *family over the erased value*. This is the fibred form of gluing along erasure, so the coherence disappears;
  - valid (`v`): an SProp predicate on contracted values.
- **Codes:** a code is interpreted by an erased code (a pointed carrier plus a fibrewise-pointed contracted family) and a validity predicate. `El` reads only the erased code. That gives `Decode-Eq-Erased` and the `≅`/`≡` split, and makes `∀` work.
- **Still to do:**
  - universe levels (`SProp ∈ U₀`, cumulative code records);
  - sort annotations;
  - inductive types;
  - turning the proof sketch into full proofs or a formalisation.
- The old erasure translation and the placeholder gluing figures were removed. The erased layer differs from Winterhalter's: it keeps ghost *types* and removes ghost *values*.

1. **State the gluing construction precisely (Artin gluing).**
   - **Open part:** the contracted model `M`, built in the target by the exceptional translation. The open modalities expose this part. `F : M → N` includes it into the target `N`.
   - **Type:** `(C, D, α)`, with `C` contracted, `D` real and `α : D → F(C)`.
   - **Term:** a pair `(g, f)` with `α ∘ f = F(g)`. The record in the draft's gluing figure already has this orientation, so it is correct as written.
   - **Examples:**
     - Prop `A`: `C = 𝟏`, `D = A`, `α` is constant.
     - `𝟐`: `C` is the exceptional `𝟐`, `D = 𝟐`, `α` is the inclusion.
     - Π: `D_Π = Σ f_c f_r. ∀a. α_B(f_r a) = f_c(α_A a)`, and `α_Π` is the first projection. Here `f_c` is a contracted function and `f_r` a real one.
     - This is where funext fails: `λ_.true` and `λ_.false` on `𝟎` share `f_r` but differ in `f_c`.
   - **Coherence: resolved. Target is plain MLTT+SProp (2026-11-30).**
     - The coherence is used in two places, and both need judgemental equality:
       - eliminators (application must yield a valid glued term);
       - `Eq-Contracted`, which says exactly that `α` is a judgemental mono.
     - Because `α` must be mono, represent real parts as `D := Σ (c : C). V c` with `V : C → SProp` and `α := π₁`. Injectivity follows from Σ-η and SProp irrelevance. This is still Artin gluing, specialised to monos, and nothing is lost since `Eq-Contracted` forces monos.
     - Π: `V_Π f := ∀a. V_A a → V_B (f a)`. There is no stored real function and no equation. Funext still fails.
     - Universes: validity of a code is a predicate, not an SProp, so it lives *inside the contracted code*. `El` ignores it, so code equality is finer than type equality: exactly the `≅`/`≡` split.
     - Sanity checks:
       - `○_c A`: contracted part `C_A`, `V = ⊤`.
       - `{A | P_c ↪ a}`: contracted part `𝟏`, `V ⋆ = V_A(a_c)`. It is an SProp, as required.
       - `H_c`: immediate.
     - **Erasure stage (resolved in outline, 2026-11-30).** This is standard gluing with a *propositional* coherence. It needs no injectivity, because there is no `Eq-Erased`, and each glued term carries its own proof.
       - The coherence is an SProp relation (truncated `Id` at base types; `R_Π f_c f_e := ∀c e. R_A c e → R_B (f_c c) (f_e e)`). It is not a relevant `Id`, so β/η hold on proof components for free.
       - **Constraint:** every contracted type former reads only *erased* components of codes. Then `Decode-Eq-Erased` holds by construction, and we never transport along the coherence.
       - Layering: under `P_e` you see `e`; under `P_c`, `(e, c, r : R c e)`; in Γ, that triple plus `v : V(…)` in SProp.
       - TODO: check `Ghost-Irr`, `dummy`, the contracted `Id` and `●_e` against this.
     - TODO: cite the erasure paper Leo recalls that used a truncated propositional equality.
   - The erasure stage is presumably the same construction one level down. A contracted value carries its erased form.
2. **Write the contraction translation**, i.e. the exceptional translation plus props ↦ `𝟏` for MLTT+SProp. Check that the exceptional translation works with SProp; Pédrot–Tabareau predates SProp.
3. **Faithfulness and `Eq-Contracted`.**
   - `Eq-Contracted` holds iff `α` is injective for every interpreted type.
   - Leo's argument ("contraction preserves each type's notion of equality") becomes a lemma: every type former preserves injectivity of `α`.
     - Props: `D` is a strict proposition.
     - Π: `f_r` is determined by `f_c` through the coherence.
   - Faithfulness of contraction as a statement about target *syntax* is a separate, harder result. It is only needed for strong conservativity, which may not even hold, since real Π contains `f_c`.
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

**Status (2026-11-30): Coq development in `coq/`** (see `coq/README.md`). Everything is axiom-free except as noted.
- **Shallow model, complete for the current rule set:**
  - all three sorts, substitutions, Π for every domain and codomain sort;
  - universes with the hierarchy and cumulativity, and codes for every type former (each decodes to its semantic type by `reflexivity`);
  - `∀` (into relevant and ghost types), `Eq-Contracted`, `Prop-Irr`;
  - identity types with `J` for every type and motive sort, `H_c`, `H_e`;
  - extension types, all four modalities, `exfalso`;
  - the funext refutation inside the model.

  `○_e-η` needs unit-η and is proved pointwise.
- **Deep embedding of IGTT's rules** (`Syntax.v`, `Typing.v`), and **the syntactic funext refutation** (`FunextDerivation.v`): an explicit derivation of `⊢ … : funext(f, g) → 𝟎`. Weakening is taken as primitive, and only the congruence rules used so far are included.
- **Sort-directed model:** forced by Coq (no definitional η for `Type`-records with only `SProp` fields). The paper's model section has been updated to match.
- **Soundness of the translation: done (2026-12-01).** Option 2 below was chosen. IGTT and MLTT + SProp + unit-η are both deep-embedded, and a three-layer syntactic translation (erased / contracted / validity) is proved sound by induction on IGTT derivations: every rule, including `J` for all sorts, `Eq-Contracted`, `Decode-Erased`, restriction and discharge. `Print Assumptions soundness` reports *Closed under the global context*. The corollary `relative_consistency` maps a closed proof of `𝟎` to a closed target proof of `⊥`. The target's typing rules (`TTyping.v`) are exactly what the model relies on. Earlier status claims made before the build was checked with timeout detection were unverified; all are now checked by a clean `make`.
  - Options that were considered:
    1. Graph/partial interpretation into the shallow model (needs a coherence proof).
    2. **Translation into a deep embedding of MLTT+SProp(+unit-η)** (chosen): no coherence problem, since target judgemental equality is syntactic.
    3. Shallow model plus the deep rules only.
  - **Extension (2026-12-01):** `Extension.v` proves that IGTT extends MLTT + SProp (Π, Id/J, universes, ⊤, ⊥, SProp with proof irrelevance), with the identity embedding on syntax.
  - **Conservativity: dropped.** IGTT is not conservative over MLTT + SProp, since it refutes funext. Conservativity for positive types over data is plausible via a logical relation, but only meaningful once IGTT has inductive types.
  - **Cumulativity (2026-12-01):** IGTT's `Type-Cumul`/`Ghost-Cumul` are in the deep embedding and proved sound, using Rocq-style cumulative subtyping in the target.
  - **Full rule set (2026-12-01):** the deep embedding now has every rule of the paper, a congruence rule for each term former, weakening and discharge for every judgement form, and single substitution (primitive, like weakening), all proved sound.
  - **Unit, Σ and sums (2026-12-02):** a relevant unit with η, Σ over mixed sorts (sort = the larger component sort, P < G < T) and sums of relevant or ghost types (ghost sums eliminate into G and P only), with formation, intro/elim, β, η and congruences, all proved sound. The target gained Σ in SProp. Upward embeddings into T are explicit, Σ(x : A). 1_T.
  - **Next: normalisation and decidability of type checking** for IGTT, by a logical relation (conversion reduces to the contracted phase via Eq-Contracted).
  - **Still open:** consistency of the target itself (assumed), inductive types beyond Σ and sums.

**What needs formalising**
- (a) IGTT and target syntax and typing;
- (b) contraction, erasure, the gluing translation and their soundness, giving consistency and conservativity;
- (c) the funext refutation;
- (d) stretch goals: faithfulness, normalization and decidability.

**Two layers.**
- *Semantic model* (a shallow embedding in the host). This is enough to validate the rules and to prove consistency and the funext refutation. The host's own funext is no obstacle, because the glued Π is not the host Π. This layer is cheap and catches design errors in the gluing early.
- *Syntactic layer* (a deep embedding). This is needed for conservativity over MLTT+SProp, erasure/extraction soundness, and any normalization or decidability results.

| | Rocq | Agda | Lean 4 |
|---|---|---|---|
| Closest prior art | **ghost-reflection**, Winterhalter's GTT formalisation: erasure and parametricity translations, Autosubst-OCaml, Coq 8.19. DCOI, the Liu–Chan–Weirich POPL'25 consistency proof. logrel-coq (MLTT decidability). MetaCoq (verified erasure). | logrel-mltt (Abel–Öhman–Vezzosi). Its **graded extension with erasure**: subject reduction, normalization, decidability, extraction soundness (Abel–Danielsson–Eriksson ICFP'23). Pujet–Tabareau's SProp/OTT extension. | Lean4Lean; little else for syntactic metatheory of dependent types |
| Binders | Autosubst 2 / OCaml: mature | manual or generic de Bruijn | manual |
| Translations (b) | **best fit**: this is exactly GTT's style | fine | fine, more manual |
| Normalization and decidability (d) | logrel-coq, but no SProp | **best fit**: SProp and erasure already exist in logrel-mltt variants | from scratch |
| SProp in metatheory | native | `--prop` | Prop is definitionally irrelevant |

**Recommendation.** The model is a syntactic translation into plain MLTT+SProp (§4.2.1). So formalise in **Rocq**: native SProp, deep embedding, Autosubst, following ghost-reflection. Optionally prototype the translation first as a shallow embedding in Rocq or Agda (`--prop`). A shallow model only needs the host's SProp and Σ-η, not funext or UIP.
- Use extrinsic de Bruijn syntax for both IGTT and MLTT+SProp, generated with Autosubst-OCaml.
- Keep the universe hierarchy small: one `𝕋`, one `𝔾`, `ℙ`. GTT did the same.
- Prove each translation type-preserving by induction on derivations.

You may want to state faithfulness of contraction as an explicit assumption, i.e. an axiom about the target. ghost-reflection does the same with Π-injectivity. If normalization becomes a goal later, the Agda logrel ecosystem is the better base; that would be a separate, later project.

**Staging**
1. **Semantic model.** Build a shallow glued model and check that it validates every IGTT rule. This gives consistency and refutes funext.
   - Also encode the rules and check the §2 derivation.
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
1. ~~Gluing orientation~~: resolved. This is Artin gluing with the contracted model as the open part, and the draft's figure is correct (§4.2.1).
2. Faithfulness: this is the lemma "each type former preserves injectivity of `α`" (§4.2.3). **Open:** the type of the Π coherence; and how strong a conservativity claim the paper needs.
3. Should canonicity, normalization or decidability be in this paper, or conjectures?
4. Do you prefer Rocq, or is there a reason (e.g. team familiarity) to pick Lean or Agda?
