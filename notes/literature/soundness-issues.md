# Soundness / decidability / subject-reduction problems with irrelevance, shape-irrelevance and strict Prop

Topic: `soundness-issues`. Raw data (issue search JSON, manual sources, release notes, PDFs) in
`dl-soundness-issues/`. Issue bodies were read from GitHub search results; issue *comments* were
NOT accessible (`gh api repos/agda/agda/...` refused), so resolutions come from the Agda release
notes (doc/release-notes/*.md on master), the manual, and regression-test files. Where I could not
see how something was fixed, I say so.

Agda issue tracker: label `false` = proof of ⊥ / soundness bug. Of the 104 `false` issues, 16 involve
irrelevance, Prop or the cohesion modalities (listed below). Search coverage: all issues labelled
`irrelevance` (106), `prop` (53), `shape-irrelevance` (12), `irrelevant-projections` (12),
`experimental-irrelevance` (10), plus keyword searches (irrelevant, Prop, "subject reduction",
canonicity, cubical, flat/sharp, impredicative Prop...).

-------------------------------------------------------------------------------
## A. Agda manual: what is unsafe and why (master, fetched from doc/user-manual)

- language/safe-agda: `--safe` is incompatible with
  "`--experimental-irrelevance` and `--irrelevant-projections`; enables potentially unsound
  irrelevance features (irrelevant levels, irrelevant data matching, and projection of irrelevant
  record fields, respectively)." Also incompatible: `--cumulativity` ("due to its poor heuristic for
  solving universe levels"), `--rewriting`, "`--without-K` together with `--flat-split`" (no reason
  given), `--sized-types`.
- tools/command-line-options:
  - `--irrelevant-projections` (since 2.5.4): "The option ``--irrelevant-projections`` makes Agda
    inconsistent." Default `--no-irrelevant-projections`.
  - `--experimental-irrelevance` (since 2.3.0): "Enable potentially unsound irrelevance features
    (irrelevant levels, irrelevant data matching)".
  - `--irrelevance/--no-irrelevance` (new in 2.9.0, default on); made *infective* (#8666, 2026).
  - `--prop` (since 2.6.0), default `--no-prop`; infective; not listed as unsafe.
  - `--cohesion` (♭, and since 2.9.0 ♯), `--flat-split`; infective.
- Release notes 2.6.0: "Option `--irrelevant-projections` is now off by default and not considered
  `--safe` any longer. Reason: There are consistency issues that may be systemic [Issue #2170]."
- language/irrelevance: irrelevant args are "only typechecked but never evaluated or compared for
  equality". `.irrAx : ∀ {ℓ} {A : Set ℓ} -> .A -> A` "is not provable inside Agda ... The
  irrelevance axiom is a form of non-constructive choice." "Irrelevant projections are justified by
  the irrelevance axiom." "Like the irrelevance axiom, irrelevant projections cannot be reduced."
  (doc PR #5814/issue #5807: with `--irrelevant-projections`, irrAx is provable; the PR author notes
  the reason projections cannot reduce is that "it's inconsistent" — cf. #543.)
- language/prop: Prop is "based on the POPL 2019 paper Definitional Proof-Irrelevance without K";
  matching on Prop data into Set "is restricted to the absurd pattern"; Prop is a *predicative*
  hierarchy (Prop₀ : Set₁ ...); a Prop-valued `_≐_` "cannot be eliminated" except to refute.
  Impredicative Prop is an open feature request (#3883, 2019, open).

-------------------------------------------------------------------------------
## B. Agda issues, grouped by root cause

### B1. Irrelevant projections / the irrelevance axiom (non-constructive choice in irrelevant positions)
- #543 (reported 2011, closed 2019; listed fixed in 2.6.1) "Irrelevant projections are inconsistent".
  `record Squash A where .unsquash : A`; `squash true ≡ squash false` by refl; in an irrelevant
  definition, `subst` along it with `unsquash (squash true)` *reducing* to `true` gives
  `.true ≡ false`, hence `.⊥`, and `rel⊥ : .⊥ → ⊥; rel⊥ ()` lifts it to ⊥. Root: an irrelevant
  projection that computes (β) is incompatible with the identification of all `squash x`.
  Resolution: projections of irrelevant fields do not reduce (manual), flag off by default and
  unsafe since 2.6.0.
- #2170 (2016, closed 2019; labels false, irrelevant-projections): an irrelevant module parameter
  `.(x : A)` could be returned by an irrelevant definition inside the module, while the equivalent
  top-level definition was rejected. Cited by 2.6.0 notes as the reason projections became unsafe
  ("consistency issues that may be systemic").
- #6359 (2022, OPEN): irrelevant projection obtained under `--safe` by `open Box (box x)`.
- #7193 (2024, closed; release blocker; labels false, cubical): "Agda always has irrelevant
  projections": an irrelevant record field of function type `.extract : ⊤ → A` plus an eta-expanded
  local definition yields `.flat : .A → A` without the flag. Fixed in 2.7.0 (PR #7252 "persistently
  remember what is a projection").
- #6708 (2023, OPEN): eta for records with irrelevant fields makes Agda *compute* the term
  `index u` (an irrelevant projection) as a meta solution although the user cannot write it.
- #8557 (2026, closed; labels false, cubical): "Proof of global choice and of false" under
  `--cubical --safe` *without* irrelevant projections: `squash-global-choice : Squash (∀ {A} →
  Squash A → A)` by copattern `.lower (lift x) = x` (the pattern variable `x`, irrelevant, is
  "resurrected" because the field body is checked in irrelevant mode). With univalence one proves
  `(∀ {A} → Tr A → A) → ⊥` (Bool's `not`-path), and `Squash ⊥ → ⊥` by absurd matching, so ⊥.
  Fixed in 2.9.0 by PR #8576 "Only resurrect irrelevant variables once". NB the derived principle
  (squashed global choice) is valid in set-level models; the contradiction is with univalence.
- Related: #3627 (where-blocks could use irrelevant variables), #6756, #7063, #6703 (open
  design questions about using irrelevant variables in irrelevant local definitions).

### B2. Irrelevance annotations not respected by an auxiliary mechanism (leaks of irrelevant data)
These are implementation bugs where a component other than the core typing rules failed to track
the modality; each gives ⊥ (or wrong runtime results).
- #551 (2012/2015): instance search filled a *relevant* instance argument with an irrelevant variable
  → `true ≡ false`.
- #610 (2012, closed 2016): naming a `where`-module in an irrelevant definition made an irrelevant
  variable relevant → ⊥.
- #2301 (2016, fixed same day): `weird : .A → Box A; weird = wrap` accepted by eta-contraction /
  subtyping of a relevant constructor at an irrelevant type → `make-relevant : .A → A`, ⊥.
- #2819 (2017; fixed 2.5.4): forcing analysis treated a constructor argument as *forced* by an
  index `irr x` in which x occurs only irrelevantly → `d true ≡ d false` by refl → ⊥.
- #2640 (2017; fixed 2.5.4): unifier dotted the wrong pattern variables with `..`; compiled code
  printed the wrong string (runtime unsoundness).
- #4390 (2020): meta solution used a bound variable at the wrong modality (@0 vs @ω); also #4727.
- #8231 (2025, fixed 2.9.0): rewrite-rule matching ignored irrelevance (completeness, not ⊥).
- #8686 (2026, fixed 2.9.0): projection-like functions drop parameters; an *irrelevant data
  parameter* (`data D .(A : Set)`) is not determined by the type `D A`, so the conversion checker
  reconstructed the wrong parameter and compared `a b : Bool` at type ⊤ → `true ≡ false` (`--safe`).
- #8694 (2026, fixed 2.9.0): LHS unifier's cycle rule (x ≟ c(..x..) has no solution) looked inside
  irrelevant (`t : .T → T`) and Prop-typed constructor arguments, but conversion identifies
  `t a ≡ t b`, so `x ≡ t x` IS inhabited (x = t w) → absurd clause accepted → ⊥.
- #8699 (2026, fixed 2.9.0): termination checker descended into irrelevant / Prop-typed constructor
  arguments of dot patterns (`sq m` "smaller than" `sq (suc m)` although they are definitionally
  equal) → non-terminating ⊥; reproduced with stdlib `Data.Irrelevant` and with `--prop`.
  Fix PR #8707: "masking irrelevant/Prop-sorted subterms in dot patterns".
- #2464 (2017): eta-contraction `\ .x -> f M ↦ f` for irrelevant f broke subject reduction (ill-typed
  `F ≡ F'`); restricted.
Common root: definitional equality ignores irrelevant/Prop subterms, but syntactic analyses
(forcing, cycle/occurs checks, termination, projection-likeness, instance search, eta-contraction,
rewriting) still look at, or reconstruct from, those subterms.

### B3. Shape-irrelevance (`..`, `--experimental-irrelevance`)
- #2595 (2017, closed 2026-11-04) "Shape-irrelevance breaks constraint solving": with
  `data IsTrue : ..(x : Bool) → Set`, meta `nada : IsTrue false` is solved by `tt : IsTrue true`
  via an equation `H true tt ≡ H false nada` where H's first argument is irrelevant → ⊥.
  Older: test/Fail/IrrelevantLevelHurkens.agda (Ulf Norell, 2011): irrelevant universe levels
  (`data Irr .(i : Level) (A : Set i)`) let the solver set `↓ A := A` for `A : Set i`, giving a small
  copy of large types and Hurkens' paradox. The test file now says: "Andreas, 2026-11-02, issue
  #2595. The solver now re-type-checks to make sure solutions are correct." Root: conversion at an
  irrelevant/shape-irrelevant argument is skipped, but the *types* of later arguments depend on it
  (heterogeneous situation); the issue says "We need either heterogeneous equality with the
  `..`-modality, or double checking of meta-variable solutions".
- #6707 (2023, OPEN): record with `.size : Nat` and `slist : SList size X` where `SList : ..Nat →
  Set → Set`: `[]0 ≡ []1` by refl but `slist []0 : SList 0 A` and `slist []1 : SList 1 A`, so
  replacing a subterm by a definitionally equal one does not preserve typing. Proposed fix
  (A. Nuyts): no projections for fields depending shape-irrelevantly on an irrelevant field;
  eliminate "by matching on the constructor as is the case for the parametric existential in
  System F".
- #2757 (2017): proposal to split `..` into shape-irrelevance, parametricity, runtime irrelevance.
- #7258 (2024): the ICFP 2017 sized-ℕ definition with `..(s : Size)` is rejected since 2.6.2
  ("working as intended").
- #3140, #3141, #6577, #8811/#8823 (occurs-check regressions with `--experimental-irrelevance`).

### B4. Strict Prop: cumulativity, large elimination, sort bookkeeping
- #7503 (2024, fixed 2.8.0) `--prop --cumulativity`: `data Foo : Prop` with `tt ff`; via
  `Boo : Set; Boo = Foo` one may match on tt/ff into Bool; `f tt` is then stuck ("loses
  canonicity"). Declaratively this would give `true ≡ f tt ≡ f ff ≡ false`. Fix PR #7504: "Use
  principal sort of datatype for checking if split is ok". Issue notes Coq: "SProp is not related
  by cumulativity to any other term".
- #7963 (2025, OPEN) "Cumulativity and prop break subject reduction": `x y : A : Prop`;
  `refl : x ≡ y` at `A` viewed in Set fails, but `ap lower refl : x ≡ y` succeeds and normalises to
  `refl`.
- #5481 (2021, closed): an *inductive record* in Prop with pattern matching allowed eliminating
  `Acc` into Set (the paper's §2.3 example; decidability hazard).
- #4371 (2020, fixed 2.6.1): rewrite rule under an unbound Prop hypothesis `p : ⊥` → `2 ≡ 0`.
- #7761 (2025): `Propω` was not proof-irrelevant; #7535 (2024): `Propω` with `--cubical` allowed
  transport over large propositions (both fixed 2.8.0).
- #3883 (2019, OPEN): request for impredicative Prop ("--prop-in-prop").
- #6439 (2023, OPEN): inferred "unused" polarity makes conversion ignore arguments of
  non-postulates; complicates the equational theory (definitional equalities that depend on
  inference).

### B5. Cohesion (♭/♯)
- #8834 (2026, fixed 2.9.0, PR #8843) "Escape from sharp modality": `module Test (@♯ A : Set)`,
  `@♯ B : _ ; B = A` (alias path with `_` signature) let a ♯-only parameter escape: `C : Set; C = B`
  accepted. Cause per report: `checkAlias` re-added the constant without `applyCohesionToContext`;
  harmless with only ♭ since 2019, exploitable once ♯ (whose body sees every parameter as crisp)
  was added in Feb 2026.
- `--without-K` + `--flat-split` is unsafe (manual lists it, no reason given).

-------------------------------------------------------------------------------
## C. Rocq/Coq SProp (repo rocq-prover/rocq; refman doc/sphinx/addendum/sprop.rst)
Refman: "In order to keep conversion tractable, cumulativity for SProp is forbidden." Inductives in
SProp are squashed except empty ones. Flag `Definitional UIP` (off by default) allows
non-squashed 1-constructor SProp inductives such as `seq`; it adds "a special reduction rule
through which reduction depends on conversion" (a match on `seq x y` reduces iff `P x ≡ P y`).
§"Non Termination with UIP": "The special reduction rule of UIP combined with an impredicative
proof relevant sort (i.e., `Prop`) breaks termination of reduction [Abel–Coquand]"; example
`c (top -> top) (fun x => x) c` "infinitely reduces to itself".
Issues (kind: inconsistency / part: SProp):
- #11043 (2019): de Bruijn mishandling in SProp conversion shortcut → `0 = 1`, False. Fixed.
- #14015 (2021, closed 2022): "Broken SR with SProp": `Eval cbv` of a term with an SFalse
  eliminator produced a term whose stated type no longer checked.
- #19041 (2024): empty matches from `x : T true` and `y : T false` (different SProp indices) were
  convertible — not implied by "same SProp type" irrelevance. Fixed.
- #21690 (2026): missing stack conversion for CaseInvert: `(fun x:sFalse => f x 0) = (... f x 1)` by
  refl; with Definitional UIP gives False.
- #22376 (2026): variance analysis ignoring CaseInvert data + Definitional UIP → universe collapse,
  Hurkens → False.
- #22924 (2026): wrong binder relevance for mutual/indexed SProp inductives during constructor
  typechecking → cast `sTrue → sFalse` → False.
- #20663 (2025, OPEN): cbv subject-reduction failure with Definitional UIP and universe levels.
Root causes: (i) relevance-mark bookkeeping (relevance is cached on binders: #11043, #22924);
(ii) reduction that depends on conversion (Definitional UIP / CaseInvert: #21690, #22376, #20663).

-------------------------------------------------------------------------------
## D. Lean / impredicative Prop with definitional proof irrelevance

```bibtex
@article{AbelCoquand2020,
  author  = {Andreas Abel and Thierry Coquand},
  title   = {Failure of Normalization in Impredicative Type Theory with Proof-Irrelevant Propositional Equality},
  journal = {Logical Methods in Computer Science},
  volume  = {16}, number = {2}, pages = {14:1--14:5}, year = {2020},
  doi     = {10.23638/LMCS-16(2:14)2020}, eprint = {1911.08174}, archivePrefix = {arXiv}}
@mastersthesis{Carneiro2019,
  author = {Mario Carneiro}, title = {The Type Theory of {Lean}},
  school = {Carnegie Mellon University}, year = {2019},
  note   = {PDF dated April 16, 2019; https://github.com/digama0/lean-type-theory/releases (school/department as cited by Abel--Coquand: Dept. of Philosophy)}}
```
- Abel–Coquand (read in full, 5 pp.): with impredicative Prop and a proof-irrelevant equality with
  `cast A A e x ▷ x` (reduction that checks only that endpoints are definitionally equal, never
  inspects e), `δ z = z ⊤ z`, `ω h A = cast ⊤ A (h ⊤ A) δ`, `Ω h = δ (ω h)` reduces to itself:
  "normalization is lost in the presence of a hypothesis ... equality of open terms cannot be
  decided just by normalization." "Consistency and canonicity is not at stake." A second version
  uses only propext and is *closed* in Lean 3.4.2 ("does not even have a weak head normal form").
  On Lean: "As both [Eq and Acc] may be eliminated into computational universes, decidability of
  definitional equality is lost, as demonstrated by Carneiro for the case of accessibility." Open
  problem (1): "Does the theory with impredicative strict Prop have normalization and decidability
  of type checking as well?" (2): does Werner's rule preserve decidability of conversion "Since
  proofs are irrelevant for equality, they need not be normalized during type checking".
- Carneiro (§3.1, pp. 16–17): `acc` in impredicative Prop with subsingleton elimination; by proof
  irrelevance `a ≡ intro_acc x (inv_x a)`; with f : ∀n. acc_> n → 1 defined by acc-recursion,
  "a : acc_> 0 ⊢ f 0 a ≡ () holds if and only if ∀n. P n, and hence ≡ is undecidable".
  §3.1.1 "Algorithmic equality is not transitive": `f 0 a ⇔ f 0 (intro (inv a)) ⇔ f 1 (...)` but
  `f 0 a ⇎ f 1 (...)`; "another, less known source of non-transitivity: quotients of propositions":
  `lift_R α f H q ⇔ lift_R α f H (mk_R h) ⇔ f h` but `lift_R α f H q ⇎ f h`. §3.1.2: with algorithmic
  equality in the conversion rule, subject reduction fails "directly from failure of transitivity".
  Abstract: "type checking is undecidable, and the type checking as implemented by the Lean theorem
  prover is a decidable non-transitive underapproximation of the typing judgment".
- Felicissimo, Leray, Pujet, Tabareau, Tanter, Winterhalter, "Definitional Proof Irrelevance Made
  Accessible" (PDF in dl-sprop-obs-ghost/irracc.pdf; venue not verified by me) summarise: Lean's
  proof-irrelevant J "breaks canonicity in the presence of function extensionality ... and proof
  normalization in the presence of impredicativity"; "elimination of Acc breaks decidability of
  conversion regardless of function extensionality or (im)predicativity"; "Rocq and Agda use a
  weakened version of the subsingleton criterion for SProp, which only allows the elimination of
  False"; Lean's definitional equality implementation "is no longer transitive"; "Lean makes all
  well-foundedness proofs opaque by default since v4.19 (2024)".
- Gilbert–Cockx–Sozeau–Tabareau POPL 2019 (hal-01859964): could NOT be downloaded (the HAL file
  host inria.hal.science is blocked by the proxy). Not read by me.

-------------------------------------------------------------------------------
## E. Mapping to SepTT (checked against paper.tex in the repo)

1. **Irrelevant projections / irrAx (B1).** SepTT has no projections out of irrelevant data:
   ∀-Elim `g @ a` needs a relevant `Γ ⊢ a : I`; unions ∃(i:I).T and the truncation ●¶A are
   eliminated only by `unpack`/`letbox` with a constancy premise (body ≡ body[j/i] in the
   ♯-locked, ¶-restricted context), and the ∃-Elim motive C depends on the packed element z, not
   on i. So `.A → A` / squashed global choice are not obtained by the #543/#7193 route. The #8557
   route (checking a witness in a mode that "resurrects" irrelevant variables) has no direct
   counterpart: ∃-Intro and ●-Intro type the witness `a : I` / `a : A` in Γ itself. Within
   Λi.u, i may occur wherever the constancy check succeeds (proofs, further @-instantiations,
   pack witnesses), which is a *semantic* check rather than Agda's mode-tracking. I did not find a
   derivation of ●(∀A. ●A → A); I have not proved it underivable. NB #8557's principle is valid in
   UIP/set models, so it matters only for univalent extensions; SepTT's stated models are MLTT+SProp
   and a setoid model (funext), not univalent ones.
2. **Shape-irrelevance and heterogeneous typing (B3: #2595, IrrelevantLevelHurkens, #6707).**
   SepTT's ∀/∃-Form demand `T ≅ T[j/i]` under 🔒♯,¶ (type equality), so a universe level or
   relevant type structure cannot vary with i; universes are predicative and levels are not
   variables. #6707's projection `slist` has no SepTT analogue (no second projection from ∃; the
   elimination is exactly the "match on the constructor" fix proposed in #6707). Param(I) gives
   F·a ≅ F·b only under ¶, never as codes. The metavariable-solving bug class (#2595) concerns
   elaboration, which SepTT does not formalise.
3. **Mechanism leaks (B2, Coq relevance marks).** These are implementation bugs in unifier,
   termination, forcing, projection-likeness, instance search. SepTT's mechanisation covers the
   core calculus with eliminators only; an implementation with pattern matching would face the
   same obligation (e.g. a cycle rule must not look inside ∀-arguments, ∃-witnesses or proofs,
   which SepTT's conversion ignores under ¶). The paper itself says "Decidability of type
   *checking* needs, in addition, a bidirectional algorithm. We have not formalised one."
4. **Cumulativity Prop ≤ Type (#7503, #7963; Coq forbids it).** SepTT: "There is no cumulativity
   between sorts" and the embedding Σ(x:A).1 is explicit — not exposed. But paper.tex l.642–643
   says "Upward cumulativity is sound, since a type only loses its irrelevance rule"; Agda's
   #7503 (canonicity) and #7963 (subject reduction, open) show this needs qualification in
   general (it relies on SepTT propositions having no eliminations into Type beyond ⊥ and the
   constancy-guarded ●-Elim). Suggest citing these issues and Coq's refman there.
5. **Impredicative Prop + definitional irrelevance (Abel–Coquand, Carneiro).** SepTT has no
   Werner/Lean-style cast that reduces on a neutral equality proof, no Definitional UIP-style
   "reduction depending on conversion", no Acc or Eq in Prop with large elimination; J computes
   only on refl. The only Prop eliminator into Type besides ⊥ is ●-Elim with the constancy
   premise. Carneiro's *quotient-of-propositions* non-transitivity
   (`lift q ⇔ lift (mk h) ⇔ f h`) has a direct analogue — `letbox p (x.b) ≡ letbox (box a) (x.b)
   ≡ b[a]` — and SepTT handles it by deciding in the contracted phase, where ●-elimination
   reduces to b[ε] and constancy makes b[ε] and b[a] share a normal form (paper §Normalisation:
   "Λ, open and the elimination of ●¶ reduce to their body at the default element ε_I"). Lean's
   `lift` has only a propositional premise H, hence no such decision procedure.
   Caveat worth stating in the paper: under ¶, Prop-Collapse makes Abel–Coquand's hypothesis "all
   propositions are equal" hold *definitionally as types*, so e.g. `δ δ` (δ : ⊤ ≅ ⊥ = ΠA:Prop.A)
   is typeable under ¶; decidability survives because normal forms erase proofs to unit ("elements
   of propositions are erased to unit") rather than normalising them — the answer to Abel–Coquand's
   question (2) style, not a proof-normalisation result for their question (1). The paper
   (Thm. decidable; `conversion_decidable` in Decide.v, "mechanised with no axioms") claims
   normalisation to such normal forms and decidability of conversion for SepTT, which includes
   impredicative Prop; it does not cite Abel–Coquand or Carneiro (grep finds neither).
6. **Cohesion (#8834).** SepTT's ♭/♯ and crisp variables are in the mechanised syntax and the
   substitution lemma covers "locks, restrictions and crisp variables"; #8834 is an Agda
   definition-alias bug, but it shows that ♯ (every variable crisp under 🔒♯) reverses the safety
   argument that sufficed for ♭ — a useful citation for the ♯-lock.
