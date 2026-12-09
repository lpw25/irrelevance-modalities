# erasure-quantities: erasure, quantities, dependency levels, AOV lineage

Downloads + extracted text: `scratchpad/lit/dl-erasure-quantities/`.

## Access status (READ THIS FIRST)
NOT OBTAINED (hosts blocked: springer, acm, pdx, strath personal pages, upenn, st-andrews, core.ac.uk, par.nsf.gov, electriclam.com):
- Mishra-Linger & Sheard, EPTS (FoSSaCS 2008): **not read**. Only secondary descriptions below.
- McBride, "I got plenty o' nuttin'" (2016): **not read**. Only secondary descriptions (Atkey, ADE).
- Weirich, Voizard, de Amorim, Eisenberg, "A specification for dependent types in Haskell" (ICFP 2017): **not read**
  (no arXiv version exists). Secondary source used: Weirich, Choudhury, Voizard, Eisenberg, "A Role for Dependent
  Types in Haskell" (arXiv 1905.13706, ICFP 2019), which extends System D/DC.
- Liu, Chan, Weirich, "Consistency of a dependent calculus of indistinguishability" (POPL 2025): **paper not read**.
  Read instead: its official Coq artifact (github.com/yiyunliu/DCOI: README + typing.v, geq.v, conv.v) and the
  predecessor paper Liu, Chan, Shi, Weirich, "Internalizing Indistinguishability with Dependent Types" (POPL 2024,
  author copy from jwshii.github.io repo).
- Tejiščák, ICFP 2020: **not read**. Secondary: DDC, ADE.
READ in full text: Atkey QTT (bentnib.org), Choudhury et al. GraD (arXiv 2011.04070), DDC (arXiv 2201.11040),
DCOI POPL 2024, ADE ICFP 2023 (nad's Chalmers page) + its 2026 arXiv journal version (2603.29716),
Moon–Eades–Orchard (arXiv 2010.13163), AOV POPL 2018 (abela/popl18.pdf), Martin-Löf à la Coq (arXiv 2310.06376).

Bibliographic data for unread papers is taken from the reference list of ADE ICFP 2023 (a PDF I read), marked
`% bib from ADE ICFP'23 reference list`. Crossref/dblp were unreachable.

---

## 1. EPTS — Mishra-Linger & Sheard 2008 (NOT READ)
```bibtex
@inproceedings{mishralinger2008erasure,
  author    = {Nathan Mishra-Linger and Tim Sheard},
  title     = {Erasure and Polymorphism in Pure Type Systems},
  booktitle = {Foundations of Software Science and Computational Structures, 11th International Conference, FOSSACS 2008},
  series    = {LNCS}, volume = {4962}, pages = {350--364}, publisher = {Springer}, year = {2008},
  doi       = {10.1007/978-3-540-78499-9_25}}  % bib from ADE ICFP'23 reference list
@phdthesis{mishralinger2008thesis,
  author = {Richard Nathan Mishra-Linger}, title = {Irrelevance, Polymorphism, and Erasure in Type Theory},
  school = {Portland State University}, year = {2008}, doi = {10.15760/etd.2669}} % bib from ADE arXiv'26 refs
```
Secondary descriptions only:
- DDC §5.1: the key idea adapted from EPTS is "to use a judgment of the form C ∧ Ω ⊢ a :C A instead of ...
  Ω ⊢ a :⊤ A" (truncation/resurrection making irrelevant variables available in types). DDC §5.2: "When C equals ⊥,
  DDC degenerates to EPTS•, that identifies compile-time and run-time irrelevance."
- DDC §7.1: EPTS• "cannot define the projections for pairs having such Σ-types ... EPTS• is hard-wired to work with
  a two-element lattice which identifies compile-time and run-time irrelevance." Also listed among systems with
  "an untyped equality relation" (Miquel; Barras–Bernardo; Mishra-Linger; Tejiščák).
- GraD §10.4: "Barras and Bernardo [2008] ... irrelevant arguments must not be free in the erasure of the body of
  their abstractions. Mishra-Linger and Sheard [2008] extended this approach to pure type systems."
- ADE §2.6: correctness of erasure by "the syntactic path ... showing that reduction is simulated in the target
  language [Letouzey 2003; Mishra-Linger and Sheard 2008; McBride 2016; Tejiščák 2020]."
Classification (from secondary sources): erasure AND definitional irrelevance (conversion compares erasures,
untyped), one modality for both. UIP: no identity types reported (PTS). Not verified first-hand.

## 2. McBride 2016 (NOT READ)
```bibtex
@inproceedings{mcbride2016plenty,
  author = {Conor McBride}, title = {I Got Plenty o' Nuttin'},
  booktitle = {A List of Successes That Can Change the World: Essays Dedicated to Philip Wadler on the Occasion of His 60th Birthday},
  series = {LNCS}, volume = {9600}, pages = {207--233}, publisher = {Springer}, year = {2016},
  doi = {10.1007/978-3-319-30936-1_12}}  % bib from ADE ICFP'23 reference list (booktitle subtitle from memory: check)
```
Secondary: Atkey §1: McBride's "insight is to use the 0 of the semiring to represent information that is erased at
runtime, but is still available for use in types (i.e., extensionally). McBride presented a syntax and typing rules
for the system, as well as an erasure property ..."; Atkey contribution 1: "fix a bug in the original system that
caused substitution to be inadmissible." ADE §2.4: "the substitution property failed in the work of McBride [2016]."
Classification: erasure only (0-usage); conversion unaffected.

## 3. Atkey, QTT, LICS 2018 (READ)
```bibtex
@inproceedings{atkey2018qtt,
  author = {Robert Atkey}, title = {Syntax and Semantics of Quantitative Type Theory},
  booktitle = {Proceedings of the 33rd Annual ACM/IEEE Symposium on Logic in Computer Science, LICS 2018},
  pages = {56--65}, publisher = {ACM}, year = {2018}, doi = {10.1145/3209108.3209189}}
% DOI and "LICS '18, July 9–12, 2018, Oxford" read on p.1; pages from ADE reference list.
```
- Enforcement: usage annotations ρ ∈ semiring on every context variable and π on Π/⊗ binders; judgement
  Γ ⊢^σ M : S with σ ∈ {0,1}. "When σ = 0 ... a term with no need for computational content" (§2.1.2).
  Lemma 2.3 "Zero needs nothing. If Γ ⊢^0 M : S, then 0Γ = Γ."
- Conversion: **standard, not usage-aware.** Rule Conv uses 0Γ ⊢ S ≡ T: "almost identical to that in standard MLTT,
  except that the type equality judgement 0Γ ⊢ S ≡ T explicitly stipulates that types are always judged equal in a
  context with no resources" (§2.1.2). Equality judgements otherwise "omitted for space"; "usual βη equality rules in
  the erased fragment". So 0 is erasure only; erased arguments are NOT ignored by conversion.
- Semantics: Quantitative CwFs; realisability models over R-linear combinatory algebras; types are "families of
  assemblies indexed over a set" (§4.2). Not mechanised.
- Type formers: Π, ⊗ (dependent tensor), I, Bool, universe-like El; **no identity type**. UIP: not addressed in syntax;
  the model is set-indexed (sets and functions), so the intended semantics is set-level (would validate UIP if Id were added) — my inference, not stated.
- DCOI'24 §8.3 critique: "QTT only tracks usage at the term level: in types, all tracking is effectively disabled.
  As a result, QTT's definitional equality cannot rely on usage information."
- vs SepTT: SepTT's ∀ is closer to QTT's 0-Π in being erased, but unlike QTT the argument is ignored by conversion
  (∀-Irr). QTT's σ=0 fragment ~ SepTT's ¶/locked fragment only superficially: QTT's 0Γ makes all variables usable
  (like Pfenning resurrection), SepTT's 🔒♯ makes variables crisp-usable but also changes equality (¶ collapses Prop).

## 4. Weirich–Voizard–de Amorim–Eisenberg, System D/DC, ICFP 2017 (NOT READ)
```bibtex
@article{weirich2017specification,
  author = {Stephanie Weirich and Antoine Voizard and Pedro Henrique Azevedo de Amorim and Richard A. Eisenberg},
  title = {A Specification for Dependent Types in {Haskell}}, journal = {Proc. ACM Program. Lang.},
  volume = {1}, number = {ICFP}, articleno = {31}, numpages = {29}, year = {2017}, doi = {10.1145/3110275}}
% bib from reference lists of GraD and System DR (both read)
@article{weirich2019role,
  author = {Stephanie Weirich and Pritam Choudhury and Antoine Voizard and Richard A. Eisenberg},
  title = {A Role for Dependent Types in {Haskell}}, journal = {Proc. ACM Program. Lang.}, volume = {3},
  number = {ICFP}, articleno = {101}, year = {2019}, doi = {10.1145/3341705}}  % from GraD reference list
```
Secondary (System DR, arXiv 1905.13706, §4.2, read): "In (Curry-style) System DR, irrelevant arguments are therefore
elided from the abstract syntax ... The typing rules for the introduction of an irrelevant abstraction requires that
the bound variable not actually appear in the body of the term ... the argument is only elided from the term
however—it is still substituted in the result type." Footnote 9: "In System DC, the annotated version ... the
argument does appear in term but is eliminated via an erasure operation, following Barras and Bernardo [2008]."
Rule E-IAppCong: "an equality between two irrelevant applications only need compare the function components—the
arguments are always trivially equal."
**Key quote for SepTT** (System DR, footnote 32): "because our equality judgment is not type directed, our system
does not need to distinguish between irrelevant [Abel and Scherer 2012] and shape-irrelevant [Abel et al. 2017]
quantification."  ("Abel et al. 2017" = Abel, Vezzosi, Winterhalter, NbE for sized dependent types, ICFP 2017.)
GraD §10.4: "We have followed their design in making the usage of irrelevant variables in the co-domain of Π-types
unrestricted." Classification: erasure + definitional irrelevance via untyped erased equality; Type:Type,
nonterminating, Coq-mechanised type safety (per web-search abstract only). UIP: Haskell-style coercions; not checked.
vs SepTT: D's ∀/Π⁻ is exactly "erased + ignored by conversion" but with *untyped* equality, where the codomain may
use x freely; SepTT, with *typed* conversion, needs the explicit shape-constancy premise for formation — the typed
counterpart of what DR says is unnecessary in the untyped setting.

## 5a. GraD — Choudhury, Eades, Eisenberg, Weirich, POPL 2021 (READ, arXiv ext. version)
```bibtex
@article{choudhury2021graded,
  author = {Pritam Choudhury and Harley Eades III and Richard A. Eisenberg and Stephanie Weirich},
  title = {A Graded Dependent Type System with a Usage-Aware Semantics}, journal = {Proc. ACM Program. Lang.},
  volume = {5}, number = {POPL}, articleno = {50}, numpages = {32}, year = {2021}, doi = {10.1145/3434331}}
% bib from ADE ICFP'23 reference list; arXiv 2011.04070 read
```
- Enforcement: grades on context (Δ; Γ ⊢ a : A), Π^q x:A.B; type checked with usage multiplied by 0; "the
  analogue of ... ∀α.α → α, can be expressed ... as Πx:0 Type.x → x ... even though the annotation on the variable
  x is 0, that rule allows x to be used any number of times in the body of the type" (§7.1).
- Conversion: abstract "sound" relation (Def. 9.1); β-conversion is the instance used. §9.1: "In future work, we
  hope to show that any sound definition of equivalence can be coarsened by ignoring irrelevant components". So
  erasure only (as presented).
- Metatheory: Type : Type (§7, line "a single axiom Type : Type"); heap-based usage-aware semantics; Coq-mechanised
  substitution, weakening, preservation, progress. Non-normalising. No identity types.
- Remarks on Abel–Scherer: "Some versions of irrelevant quantifiers ... constrain r to be equal to q [Abel and
  Scherer 2012] ... these systems rule out the representation of polymorphic types" — relevant to SepTT's ∀ whose
  family T may depend on i (in proofs) as long as its shape doesn't.

## 5b. DDC — Choudhury, Eades, Weirich, ESOP 2022 (READ, arXiv extended version)
```bibtex
@inproceedings{choudhury2022ddc,
  author = {Pritam Choudhury and Harley Eades III and Stephanie Weirich}, title = {A Dependent Dependency Calculus},
  booktitle = {Programming Languages and Systems, 31st European Symposium on Programming, ESOP 2022},
  series = {LNCS}, volume = {13240}, pages = {403--430}, publisher = {Springer}, year = {2022},
  doi = {10.1007/978-3-030-99336-8_15}}  % bib from ADE ICFP'23 reference list; arXiv 2201.11040 read
```
- Enforcement: PTS with lattice-graded context variables x :^ℓ A and observer level on judgements Ω ⊢ a :^ℓ A;
  lattice extended L < C < ⊤ (C = compile-time, ⊤ = run-time irrelevant).
- Conversion: definitional equality ≡_ℓ = closure of indexed indistinguishability ∼_ℓ under β (untyped); T-ConvC
  uses ≡_C, so ⊤-marked arguments are ignored: "phantom 0^⊤ ≡_C phantom 1^⊤" (§5.1). Types are checked after
  truncation C ∧ Ω ("makes ⊤ marked variables available at C"), so ⊤-variables may be used *relevantly* in types
  (polymorphic identity Πx:⊤Type. x → x).
- Abstract claim: "track both run-time and compile-time irrelevance"; "DDC is the only system that we are aware of
  that tracks run-time and compile-time irrelevance separately and makes use of the latter in the conversion
  rule" (§7.1). Separation needed for strong Σ with erasable first component (Σx:⊤A.B has no π2 if B mentions x;
  Σx:C A.B does).
- Shape-irrelevance: **not treated** (no occurrence of "shape"). Remark (§7.1): typed-equality systems "require
  irrelevant arguments to functions appear only irrelevantly in the codomain type of the function, thus ruling out
  several examples including the polymorphic identity function." DDC sidesteps via untyped equality.
- Metatheory (Coq): non-interference, type soundness, "consistency of definitional equality" = no confusion of
  head forms (Thm 9), joinability ⇔ defeq. Normalisation: not proved in general; SN for a CC instance (fragment) via
  translation to ICC* (§6). No identity types; UIP not applicable.
- vs SepTT: DDC's C-level conversion ignoring ⊤-arguments ≈ SepTT's ∀-Irr; DDC's truncation C∧Ω ≈ SepTT's
  locked context in which ∀-bound i is available for proofs; but SepTT's equality is typed, so the analogue of
  "may appear in types" is restricted to non-shape positions (constancy premise). DDC's Σ^⊤ problem is analogous to
  SepTT's unions ∃ (no first projection; elements only have the structure of some T(a)).

## 5c. DCOI — Liu, Chan, Shi, Weirich, POPL 2024 (READ) and DCOI^ω — Liu, Chan, Weirich, POPL 2025 (artifact only)
```bibtex
@article{liu2024internalizing,
  author = {Yiyun Liu and Jonathan Chan and Jessica Shi and Stephanie Weirich},
  title = {Internalizing Indistinguishability with Dependent Types}, journal = {Proc. ACM Program. Lang.},
  volume = {8}, number = {POPL}, articleno = {44}, numpages = {28}, year = {2024}, doi = {10.1145/3632886}}
  % read on p.1
@article{liu2025consistency,
  author = {Yiyun Liu and Jonathan Chan and Stephanie Weirich},
  title = {Consistency of a Dependent Calculus of Indistinguishability}, journal = {Proc. ACM Program. Lang.},
  volume = {9}, number = {POPL}, articleno = {7}, year = {2025}, doi = {10.1145/3704843}}
  % NOT verified from a PDF: from web search snippet (Crossref record). Paper not read.
```
DCOI'24:
- "a system that adopts indistinguishability as the definition of equality used by the type checker. DCOI also
  internalizes that relation as an observer-indexed propositional equality type" (abstract). Untyped,
  observer-indexed indistinguishability; guarded rule CGE-NLeq equates arbitrary terms at levels the observer cannot
  see. §5.3 "Irrelevance, Relatively": "irrelevance in DCOI is relative".
- Equality type a ∼^{ℓ0} b ∈^{ℓ1} A with refl and transport (T-Transp), constraint ℓ1 ≤ ℓ0. Counterexample motivating
  it (equality-type section, p.44:12–13): from x:L ⊢ unbox_H x ≡_H unbox_H x and · ⊢ box_H false ≡_L box_H true one must not derive false ≡_H true.
- Metatheory (Coq): type soundness, noninterference, defeq consistency (head forms). §5.4: "We have not proven
  normalization for any instance of DCOI". Implementation has Type:Type. UIP: not discussed.
- §8.3 on GrTT: "Despite GRTT's fine-grained usage tracking, its conversion rule is β-equivalence."
- §8.2: Squash/SProp comparison: in DCOI the choice function 𝑇^H (B^H → B) is definable as box_H (λx:H B. x).
DCOI^ω (POPL 2025), from the artifact README (github.com/yiyunliu/DCOI): "All results are proved about DCOI^ω";
Coq results include "Corollary 5.23 (Weak normalization for well-typed terms)", "Corollary 5.24 (Logical
consistency)", "Theorem 5.29 (Decidability of type conversion with bottom)", "Theorem 5.30 (Decidability of indexed
type conversion)"; method: parallel reduction + confluence, a logical *predicate* InterpUnivN defined by recursion on
universe levels (predicative hierarchy, per search snippet "infinite predicative universe hierarchy"), standardisation.
Axioms: functional and propositional extensionality (meta-level). From conv.v:
`Definition conv Ξ a b := exists ℓ, iconv Ξ ℓ a b` with `iconv Ξ ℓ a b := ∃ c0 c1, a ⇒* c0 ∧ b ⇒* c1 ∧ IEq Ξ ℓ c0 c1`
(untyped). Syntax has Π, Σ, Nat, Void, Unit, Eq with J (tJ), universes (syntax.sig). GI_InDist: arguments at levels
not ⊆ observer are equated unconditionally.
- vs SepTT: closest conceptual relative. DCOI's observer level ≈ SepTT's ¶ phase ("under ¶ only shape is observed");
  both make irrelevance relative to an observer. Difference: DCOI is untyped-equality, lattice-graded, PTS-style;
  SepTT is typed (Kripke LR à la AOV), uses a single phase proposition + cohesive ♯, and has Prop with Prop-Collapse.
  DCOI's transport side-condition and SepTT's Eq-Contracted (¶-equations escape only at equal types) address the
  same danger (coarse equalities leaking to fine observers) — my analogy.

## 6. Abel, Danielsson, Eriksson, ICFP 2023 (READ) + 2026 journal/arXiv version (READ)
```bibtex
@article{abel2023graded,
  author = {Andreas Abel and Nils Anders Danielsson and Oskar Eriksson},
  title = {A Graded Modal Dependent Type Theory with a Universe and Erasure, Formalized},
  journal = {Proc. ACM Program. Lang.}, volume = {7}, number = {ICFP}, articleno = {220}, numpages = {35},
  year = {2023}, doi = {10.1145/3607862}}  % read on p.1
% later version: arXiv:2603.29716 (v2, 30 Apr 2026) "A graded modal dependent type theory with erasure, formalized"
```
- What: Π, weak/strong Σ, ℕ with large elimination, ⊥, one universe (+unit, graded Σ); grades from a "modality"
  (ordered semiring); separate usage relation γ ▸ t; Π annotated with two grades (Abel 2018 / Moon et al.).
- Definitional irrelevance: **NO.** §1: "it does not support instances that affect the definitional equality, like
  (compile-time) irrelevance." §2.3: "We maintain the standard definitional equality judgement ... it cannot model
  proof irrelevance [Pfenning 2001; Abel and Scherer 2012; Choudhury et al. 2022]".
- Mechanised in Agda (fork of AOV): "subject reduction, consistency, normalization, and decidability of definitional
  equality", via "a syntactic Kripke logical relation"; erasure soundness via an erasure logical relation to untyped
  λ-calculus, for open programs in consistent erasable contexts, without erased matches for weak Σ.
- UIP: ICFP'23 object theory has no identity type ("Add an equality (identity) type" is future work, §9).
  The current formalisation (graded-type-theory repo, master) has Id types with configurable `K-allowed` and
  `Equality-reflection` flags (Configuration-types/Type-configuration.agda) — i.e. UIP-neutral/parametric; the
  2026 version says "The formalization also supports identity types" (added by Danielsson) but does not discuss them.
- Note §2.2: ignoring usage in types "can be unsound in extensions ... with aspects of homotopy type theory ...
  it suffices to have an erased univalence axiom" (Abel–Danielsson–Vezzosi draft) — relevant to SepTT's funext
  / non-UIP design.
- vs SepTT: same proof lineage (AOV Kripke LR) but SepTT's LR must additionally validate conversion that ignores
  ∀-arguments/Prop/Param arguments ("shape normal forms") — something ADE explicitly do not do.

## 7. Moon, Eades, Orchard, GrTT, ESOP 2021 (READ, arXiv 2010.13163)
```bibtex
@inproceedings{moon2021grtt,
  author = {Benjamin Moon and Harley Eades III and Dominic Orchard}, title = {Graded Modal Dependent Type Theory},
  booktitle = {Programming Languages and Systems, 30th European Symposium on Programming, ESOP 2021},
  series = {LNCS}, volume = {12648}, pages = {462--490}, publisher = {Springer}, year = {2021},
  doi = {10.1007/978-3-030-72019-3_17}}  % bib from ADE ICFP'23 reference list
```
Grades on both term-use and type-use ("subject-type grade"): (x :(s,r) A) → B. Equality: "full congruences as well as
βη-equality" (§2.3) — no definitional irrelevance. (x:(s,0) A) → B: x irrelevant in B (used to skip substitution in
type checking, §5). SN for a fragment Grtt{0,1} adapting Geuvers (saturated sets), not mechanised; implementation
Gerty. No identity types. vs SepTT: subject-type grade 0 is a *syntactic* "type does not depend on x", stronger than
SepTT's "shape of T does not depend on i".

## 8. Tejiščák, ICFP 2020 (NOT READ)
```bibtex
@article{tejiscak2020erasure,
  author = {Matúš Tejiščák}, title = {A Dependently Typed Calculus with Pattern Matching and Erasure Inference},
  journal = {Proc. ACM Program. Lang.}, volume = {4}, number = {ICFP}, articleno = {91}, numpages = {29},
  year = {2020}, doi = {10.1145/3408973}}  % bib from ADE ICFP'23 reference list
```
Secondary: DDC §7.1: run-time irrelevance only; "DDC⊤ ... is similar to the core language of Tejiščák (2020)";
untyped equality. ADE: erasure soundness via syntactic simulation; erased matches allowed. Repo ziman/ttstar README:
"erasure inference (fills in erasure annotations)", "a tentative implementation of irrelevance".

## 9a. Abel, Öhman, Vezzosi, POPL 2018 (READ)
```bibtex
@article{abel2018decidability,
  author = {Andreas Abel and Joakim {\"O}hman and Andrea Vezzosi},
  title = {Decidability of Conversion for Type Theory in Type Theory}, journal = {Proc. ACM Program. Lang.},
  volume = {2}, number = {POPL}, articleno = {23}, numpages = {29}, year = {2018}, doi = {10.1145/3158111}}
  % read on p.1 ("Article 23 (January 2018)")
```
Agda formalisation; one Russell universe, ℕ, Π with η; "We prove the algorithm correct via a Kripke logical relation
parameterized by a suitable notion of equivalence of terms [generic equality] ... instantiate the parameterized
fundamental lemma twice: once to obtain canonicity and injectivity of type formers, and once again to prove the
completeness of the algorithm. Our proof relies on inductive-recursive definitions, but not on the uniqueness of
identity proofs. Thus, it is valid in variants of intensional Martin-Löf Type Theory as long as they support
induction-recursion" (abstract). No Id type in the object theory. Footnote: "the development of Abel and Scherer
[2012] is slightly veiled by in addition of an irrelevance modality."

## 9b. Adjedj, Lennon-Bertrand, Maillard, Pédrot, Pujet, CPP 2024 (READ, arXiv 2310.06376)
```bibtex
@inproceedings{adjedj2024martinlof,
  author = {Arthur Adjedj and Meven Lennon-Bertrand and Kenji Maillard and Pierre-Marie P{\'e}drot and Lo{\"\i}c Pujet},
  title = {Martin-L{\"o}f {\`a} la {Coq}},
  booktitle = {Proceedings of the 13th ACM SIGPLAN International Conference on Certified Programs and Proofs, CPP 2024},
  pages = {230--245}, publisher = {ACM}, year = {2024}}
% Pages from researchr (web search), NOT from PDF; DOI not visible in arXiv PDF (likely 10.1145/3636501.3636951 — unverified).
```
"Our development builds on pre-existing work in Agda to show not only the decidability of conversion, but also the
decidability of type checking ... certified and executable type checker for ... Π, Σ, ℕ, and Id types, and one
universe. Our development does not rely on impredicativity, induction-recursion or any axiom beyond MLTT extended
with indexed inductive types and a handful of predicative universes" (abstract). Removes IR from AOV's reducibility
and validity by reformulating them as indexed inductive types (§3); ~30k lines; Id with J and large elimination, no K.
Footnote 2: Prop used only via Coq's eq, "the proofs would work just as well with a Type-valued equality." §8.2
mentions TTobs/SProp port and "uniqueness of identity proofs such as TTobs and univalence" as future multiverse work.
