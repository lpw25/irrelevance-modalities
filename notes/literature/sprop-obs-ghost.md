# sprop-obs-ghost: SProp, observational equality, ghosts

Downloads: /tmp/claude-0/-home-user-irrelevance-modalities/700dc8c8-2bb0-529a-9692-158cd68e7c62/scratchpad/lit/dl-sprop-obs-ghost/
(abel.txt, pujet22.txt, pujet23.txt, cicobs.txt, thesis.txt, wint.txt, irracc.txt, agdaprop.txt, sprop.rst)

## Access status (read this first)
- READ IN FULL / KEY SECTIONS: Abel–Coquand 2020; Pujet–Tabareau POPL 2022; Pujet–Tabareau POPL 2023;
  Pujet–Leray–Tabareau TOPLAS 2025 ("Observational Equality Meets CIC"); Pujet PhD thesis (2022, parts);
  Winterhalter ICFP 2024 (HAL hal-04163836v3); Felicissimo–Leray–Pujet–Tabareau–Tanter–Winterhalter
  "Definitional Proof Irrelevance Made Accessible" (preprint, pujet.fr, parts); Agda manual `Prop` page;
  Rocq reference manual `sprop.rst` (raw.githubusercontent.com).
- NOT OBTAINED (PDF): Gilbert–Cockx–Sozeau–Tabareau POPL 2019. HAL redirects to inria.hal.science,
  which is blocked; core.ac.uk blocked. I read ONLY the HAL landing-page metadata + abstract. Every other
  statement about it below is SECONDARY (from Abel–Coquand, Pujet thesis, Felicissimo et al., Agda/Rocq docs)
  and is marked so. Re-check against the PDF before quoting section numbers.
- NOT OBTAINED: Pédrot–Tabareau ESOP 2018 PDF (inria.hal.science / link.springer.com blocked). Bib data and
  abstract verified from HAL landing-page meta tags only. How Winterhalter uses it: read in Winterhalter §3.
- NOT OBTAINED: Altenkirch LICS 1999 and Altenkirch–McBride–Swierstra PLPV 2007 (people.cs.nott.ac.uk,
  lics.siglog.org blocked). Bib data taken from the reference lists of Pujet–Tabareau 2022/2023 (consistent
  with the repo entry); content only from secondary descriptions.

---------------------------------------------------------------------------------------------------
## 1. Gilbert, Cockx, Sozeau, Tabareau — Definitional proof-irrelevance without K (POPL 2019)

```bibtex
@article{gilbert2019definitional,
  author  = {Ga{\"e}tan Gilbert and Jesper Cockx and Matthieu Sozeau and Nicolas Tabareau},
  title   = {Definitional Proof-Irrelevance without {K}},
  journal = {Proceedings of the ACM on Programming Languages},
  volume  = {3},
  number  = {POPL},
  pages   = {3:1--3:28},
  year    = {2019},
  doi     = {10.1145/3290316}
}
```
(volume/article 3:1–3:28 from Abel–Coquand ref list [GCST19]; DOI from HAL meta `citation_doi`
and Pujet thesis ref [6]; HAL hal-01859964.)

Abstract (HAL, verbatim excerpt): "this new power comes at a price if we integrate it naively, either by
making type checking undecidable or by realizing new axioms—such as uniqueness of identity proofs (UIP)—
that are incompatible with other extensions, such as univalence. In this paper, taking inspiration from
homotopy type theory, we propose a general way to extend a type theory with definitional proof
irrelevance, in a way that keeps type checking decidable and is compatible with univalence. We provide a
new criterion to decide whether a proposition can be eliminated over a type (correcting and improving the
so-called singleton elimination of Coq) by using techniques coming from recent development on dependent
pattern matching without UIP. We show the generality of our approach by providing implementations for
both Coq and Agda".

- Enforcement: a sort SProp (Agda `Prop`); irrelevance is type-based (any two inhabitants of A : SProp
  are convertible). Relevance marks on binders: Winterhalter (§2.3) says modes follow "Gilbert et al.
  [2019, Section 4.5] ... distinguish relevant and irrelevant computations syntactically ... it allows us
  to define conversion syntactically, while handling a priori semantic rules like proof irrelevance"; the
  target of his model uses "the Relevant and Irrelevant annotations of Gilbert et al." Rocq: "Every binder
  ... caches information called the relevance mark" (sprop.rst).
- Elimination restriction (secondary): Rocq manual: "Most inductives types defined in SProp are squashed
  types, i.e. they can only be eliminated to construct proofs of other strict propositions. Empty types
  are the only exception." Agda manual: "When defining a function from a data type in Prop to a type in
  Set, pattern matching is restricted to the absurd pattern ()"; an equality `_≐_ : A → A → Prop` can be
  declared but "the corresponding eliminator cannot be defined ... this equality type is only useful for
  refuting impossible equations". Felicissimo et al. (§1): "Rocq and Agda use a weakened version of the
  subsingleton criterion for SProp, which only allows the elimination of False."
- Why Id in SProp gives UIP: Rocq's opt-in flag "Definitional UIP ... allows the declaration of
  non-squashed inductive types in SProp with 1 constructor which takes no non-parameter arguments. Since
  this includes equality types, it provides definitional uniqueness of identity proofs." (sprop.rst).
  I.e. eliminating an SProp-valued equality into Type with its J-rule makes every proof of x = x
  convertible to refl, so K/UIP is FORCED; hence it is off by default ("without K"). Felicissimo et al.:
  proof-irrelevant J "as implemented in Lean, breaks canonicity in the presence of function extensionality
  ... and proof normalization in the presence of impredicativity [Abel–Coquand]. Worse, elimination of Acc
  breaks decidability of conversion regardless of function extensionality or (im)predicativity [Gilbert et al.]".
- Metatheory (secondary): Pujet thesis §(normalisation chapter): "Gilbert et al. [6] extended the model of
  Abel et al. to add a universe of definitionally proof-irrelevant types. Contrary to the universe Ω of
  CCobs, their universe is predicative, and only contains Π-types and the false proposition. In their
  proof, Gilbert et al. extend the reduction rules to the inhabitants of proof-irrelevant types, and they
  go on to prove normalization for both relevant and irrelevant terms. From normalization, they also
  deduce a proof of consistency". Abel–Coquand: "Gilbert [Gil19, 4.3] formally proved normalization and
  decidability of type checking for the predicative case" (Agda, Abel–Öhman–Vezzosi logical relation).
  Abel–Coquand open problem (1): "Does the theory with impredicative strict Prop have normalization and
  decidability of type checking as well?" (answered yes by Pujet–Tabareau 2023 for CCobs).
- UIP stance: COMPATIBLE with univalence by design (abstract). Does the model assume UIP in the
  metatheory? Could not check (PDF unavailable). The normalisation proof is a logical relation in
  Agda/MLTT; I could not verify the paper's consistency/set model.
- SepTT comparison: SepTT's Prop is impredicative strict Prop as in Coq's SProp (not Agda's predicative
  hierarchy); Id lives in Type with J, never in Prop, so SepTT stays on the "without K" side. SepTT's
  ∀-Irr / shape-irrelevance goes beyond SProp: proof irrelevance is TYPE-based in SProp, while SepTT's
  ∀(i:I).T makes an argument of an arbitrary (relevant) type I irrelevant.

## 2. Abel, Coquand — Failure of normalization in impredicative type theory with proof-irrelevant
##    propositional equality (LMCS 2020)

```bibtex
@article{abel2020failure,
  author  = {Andreas Abel and Thierry Coquand},
  title   = {Failure of Normalization in Impredicative Type Theory with Proof-Irrelevant Propositional Equality},
  journal = {Logical Methods in Computer Science},
  volume  = {16},
  number  = {2},
  pages   = {14:1--14:5},
  year    = {2020},
  doi     = {10.23638/LMCS-16(2:14)2020}
}
```
- Exact combination (p.14:1): "Type theories with an impredicative universe Prop of propositions, such as
  the Calculus of Constructions, lose the normalization property in the presence of a proof-irrelevant
  propositional equality = : Π A : Type. A → A → Prop with the standard elimination principle. The loss
  of normalization is facilitated already by a coercion function with a reduction rule
  cast A A e x ⟶ x that does not inspect the equality proof e ... but only checks whether the endpoints
  are (definitionally) equal." Ingredients: impredicative Prop + equality in Prop whose eliminator into
  Type reduces when endpoints are convertible (Werner's rule) + a hypothesis h : Π A B:Prop. A =Prop B
  (open term) or just propext (closed term, Lean 3.4.2). Ω h = δ (ω h) ⟶ Ω h.
- "Consistency and canonicity is not at stake" — it is normalisation (and hence decide-by-normalising)
  that fails. Refutes Werner 2008, Conj. 3.14.
- Notes that Coq/Agda SProp "propositional equality can be defined, but cannot be eliminated into types
  that are not strict propositions themselves" (p.14:3–4).
- UIP: the failing theory FORCES UIP (equality in proof-irrelevant Prop).
- SepTT: impredicative strict Prop, but Id is in Type and J computes only on refl; no Werner rule. BUT
  NOTE: SepTT's Coe-Irr (paper.tex ~l.1899) + Eq-Contracted gives coe_e v ≡ v for ANY path e (even a
  variable) whenever P(a) ≡ P(b) — this is precisely a cast "that does not inspect the equality proof"
  (cf. Rocq's `transport_constant` under Definitional UIP). Since Prop-Collapse makes k ↦ El k
  shape-constant over Prop, Abel–Coquand's Ω h (with h : Π A B:Prop. Id_Prop A B) seems typable in SepTT
  and Ω h ≡ ... ≡ Ω h is an infinite unfolding of PROOF terms. This is harmless for decidability of
  conversion only if (as in Pujet–Tabareau 2023) the normaliser never reduces inhabitants of Prop.
  Suggest the paper state that normalisation is for relevant terms and cite Abel–Coquand + Pujet–Tabareau
  2023 §6 for why no relevant impredicative universe is present. (Rocq sprop.rst §"Non Termination with
  UIP" gives a concrete SProp loop: `c (top -> top) (fun x => x) c` "infinitely reduces to itself".)

## 3a. Pujet, Tabareau — Observational equality: now for good (POPL 2022)  [cited: pujet2022observational]

```bibtex
@article{pujet2022observational,
  author  = {Lo{\"\i}c Pujet and Nicolas Tabareau},
  title   = {Observational Equality: Now for Good},
  journal = {Proceedings of the ACM on Programming Languages},
  volume  = {6},
  number  = {POPL},
  pages   = {32:1--32:27},
  articleno = {32},
  year    = {2022},
  doi     = {10.1145/3498693}
}
```
(Repo entry has pages={1--27}; add article 32 + DOI.)
- System TTobs: MLTT + predicative hierarchy Ω_i of strict props (Gilbert et al.) + observational
  equality t ∼_A u : Ω, + cast(A,B,e,t). "Funext and propext are obtained by specifying the right
  computation rules for observational equality whereas UIP is obtained for free by interpreting
  observational equality in Ω" (§1, p.32:2). UIP is FORCED (definitional).
- J into relevant types is not available: "if the predicate is proof-relevant, there will be no hope for
  the eliminator to compute on reflexivity ... we restrict the use of J to proof-irrelevant predicates
  only, and note it transp" (§2.2). Relevant elimination is cast, which "reduces the types A and B in
  weak-head normal form, then reduces by pattern-matching on their head constructors. ... When applied to
  reflexivity, cast does not compute as the identity function, but this equality is propositionally
  admissible as witnessed by castrefl" (§2.2, p.32:6).
- Cast rules (Fig. 4): cast(N,N,e,0) ⇒ 0; cast(N,N,e,S n) ⇒ S cast(N,N,e,n); cast(s_i,s_i,e,A) ⇒ A;
  Cast-Π: η-expands, casting argument back and result forth. Cast between different heads / neutral
  types is neutral (Fig. 5).
- Metatheory: normalisation, canonicity, decidability of conversion and type checking via Abel–Öhman–
  Vezzosi logical relation, "formally prove[d] in Agda" (abstract; github.com/CoqHott/logrel-mltt).
  Irrelevant terms have no reduction: "we make a clear distinction between inhabitants of
  proof-irrelevant types, which have no computational behavior, and inhabitants of proof relevant types".
  Consistency via a setoid model "in a constructive set theory with induction-recursion [Aczel 1978],
  following ... Hofmann [1995]" (§3.5, Thm 3.7). Also a setoidal Swan-style Id type recovering J-on-refl
  at the cost of definitional UIP (§4).
- SepTT comparison: TTobs's cast computes STRUCTURALLY (commutes with constructors: S, λ) but is NOT
  definitionally the identity even on refl; SepTT's coe is definitionally the identity on structure in a
  shape-constant family and its β-rule on refl is derivable (Prop. coe-beta). TTobs gets funext/propext
  but forces UIP; SepTT keeps intensional Id (no UIP), funext only consistent (setoid model).

## 3b. Pujet, Tabareau — Impredicative observational equality (POPL 2023)

```bibtex
@article{pujet2023impredicative,
  author  = {Lo{\"\i}c Pujet and Nicolas Tabareau},
  title   = {Impredicative Observational Equality},
  journal = {Proceedings of the ACM on Programming Languages},
  volume  = {7},
  number  = {POPL},
  articleno = {74},
  pages   = {74:1--74:26},
  year    = {2023},
  doi     = {10.1145/3571739}
}
```
- CCobs: TTobs with a single impredicative universe Ω of strict props ("closer to the proof-irrelevant
  impredicative universe SProp of Coq", §2). Ω : U_0. UIP forced (definitional), plus funext, propext.
- Key idea (§1): "exploiting the fact that it is never necessary to compute with irrelevant proof terms";
  "inhabitants of a proof-irrelevant type are never considered as whnf, as there is no notion of
  reduction of proof-irrelevant terms" (§2.3).
- Results: normalisation + decidability of conversion, "formalized in Agda using the framework of Abel et
  al. [2018]" (branch impredicativity-SProp-POPL of CoqHott/logrel-mltt); normalisation carried out in
  plain MLTT (§4: impredicativity adds no computational power to the relevant fragment); consistency via a
  model in ZF with Grothendieck universes (§5).
- §6: adding a PROOF-RELEVANT impredicative Prop (with large elim of subsingletons) makes conversion
  undecidable, both for CCobs and for Abel–Coquand's theory: "it is possible to use a modified version
  of Abel and Coquand's argument to show undecidability of type-checking for open terms in presence of
  Prop" (§6). Divergent terms in Ω are harmless: "we have a simple way to check for convertibility of
  proof-irrelevant terms: having the same type is sufficient! For this reason, we never perform reduction
  in the proof-irrelevant layer".
- SepTT relevance: SepTT is exactly in the safe zone identified here (impredicative strict Prop, no
  relevant impredicative sort). Cite for the claim that impredicative SProp is compatible with
  normalisation/decidability; and for the design choice of not reducing proofs (see note under §2).

## 3c. Pujet, Leray, Tabareau — Observational Equality Meets CIC (TOPLAS 2025; ESOP 2024 conf. version)

```bibtex
@article{pujet2025observational,
  author  = {Lo{\"\i}c Pujet and Yann Leray and Nicolas Tabareau},
  title   = {Observational Equality Meets {CIC}},
  journal = {ACM Transactions on Programming Languages and Systems},
  volume  = {47},
  number  = {2},
  articleno = {6},
  pages   = {6:1--6:35},
  year    = {2025},
  doi     = {10.1145/3719342}
}
```
- CICobs: CIC + observational equality + indexed inductives via Fording; cast computes on refl:
  "we propose a systematic approach to reconcile observational equality with indexed inductive types,
  using a type coercion operator that computes on reflexive identity proofs" (abstract). The equation
  cast A A e t ≡ t for neutral t is decided "after reduction, in the same way that one usually decides
  η-equality" (§1), formalised in Agda; implemented in a Coq fork via rewrite rules.
- cast on lists commutes with constructors: cast (list A)(list B) e nil ≡ nil;
  cast ... (cons a l) ≡ cons (cast A B (eq-list e) a) (cast ... l) (§2.1). Forded vectors
  vecF A n with constructors carrying n ∼ 0 / n ∼ S m (§2.2) — the same "lists + propositional length
  constraint" encoding as SepTT's vectors, but there cast reaches the elements (it casts each head along
  eq-list e) whereas SepTT's coe in a shape-constant family is literally the identity on structure.
- "the principle of UIP is provable for the inductive identity type in observational type theory, in
  stark contrast to MLTT or CIC" (§2.2). FORCES UIP.
- Explicitly avoids "cast A B e t ⇒ t should fire only when A and B are convertible": "reduction rules
  that rely on conversion are still poorly understood as already noticed by Abel and Coquand, Werner"
  (§1). Relevant to SepTT's Coe-Irr, which is an equation of that shape (guarded by shape-constancy).

## 3d. Pujet PhD thesis (Nantes Université, defended 13 Dec 2022)
```bibtex
@phdthesis{pujet2022thesis,
  author = {Lo{\"\i}c Pujet},
  title  = {Computing with Extensionality Principles in Type Theory},
  school = {Nantes Universit{\'e}},
  year   = {2022}
}
```
Used here only for its description of Gilbert et al. (quoted above) and of UIP: "by virtue of being a
proof-irrelevant proposition, the observational equality validates the principle of Uniqueness of
Identity Proofs (UIP), while the equality of HoTT ..." (Ch.3 §3.1.2).

## 4. Winterhalter — Dependent Ghosts Have a Reflection for Free (ICFP 2024)  [cited: winterhalter2024dependent]

```bibtex
@article{winterhalter2024dependent,
  author  = {Th{\'e}o Winterhalter},
  title   = {Dependent Ghosts Have a Reflection for Free},
  journal = {Proceedings of the ACM on Programming Languages},
  volume  = {8},
  number  = {ICFP},
  articleno = {258},
  pages   = {630--658},
  year    = {2024},
  doi     = {10.1145/3674647}
}
```
(PDF: HAL hal-04163836v3 says "Article 258 (August 2024), 29 pages"; HAL cover gives pp. 630–658.
Repo entry is consistent; add DOI/articleno. Not on arXiv as far as I could find.)
- System GTT: MLTT + Prop (strict, Gilbert et al.) + hierarchy Ghost_i, plus Keller–Lasson split
  Kind/Type. Ghost types only via `erased A`, intro `hide`, elim `reveal` only into P or G modes; `Reveal`
  builds propositions from erased values (so hide 0 and hide 1 are distinguishable — ghosts are NOT
  proof-irrelevant: "a new universe for ghost data that can safely be erased when running a program but
  which is not proof irrelevant like with a universe of (strict) propositions", abstract).
- Enforcement: modes K/T/G/P annotated on binders and variables; syntactic `md` function and scoping
  judgement (§2.3), following Gilbert et al. §4.5.
- Ghost equality u ≈_A v : Prop for A : Ghost (Rule GhEq), so ghost equality is strict (UIP for it is
  definitional). Eliminated by cast_{A,u,v} e P t : P v (not at sort Kind).
- Conversion: "we introduce an operator |−| that removes all casts from a term ... Our conversion rule is
  then going to compare terms for which we removed all casts" (§2.2); Conv rule compares |A| ≡ |B|;
  Proof irrelevance rule: any two P-mode terms are convertible (Fig. 3).
- Model (§3): syntactic model "by adapting the proof of Pédrot and Tabareau [2018] giving a model to a
  type theory with exceptions": erasure translation (to pointed types, ghosts/proofs erased, exfalso
  raises the exception), a middle "revival" translation, and a parametricity translation (into SProp)
  ensuring exceptions are never raised. Target: MLTT + SProp "Section 4.5 of ... Gilbert et al. [2019]
  ... Coq or ... Agda with cumulativity". Relative consistency (Thm 4.1), discrimination of type formers
  (Thm 4.2), free theorems; all "formalised in Coq" (Zenodo 10.5281/zenodo.11500966).
- GRTT (§6): ghost reflection rule (e : u ≈ v, t : P u ⊢ t : P v), only in applicative positions;
  translation GRTT→GTT (Oury/Winterhalter style), conservativity (Thm 6.4), consistency (Thm 6.5).
  "show that we can eliminate its use without the need for the usual extra axioms of function
  extensionality and uniqueness of identity proofs" (abstract).
- Not proved: normalisation/decidability of GTT — "We conjecture that GTT ... [is] strongly normalising"
  (§8); GRTT type checking undecidable.
- UIP stance: target theory has no UIP (MLTT+SProp); the reflection is eliminated without UIP/funext.
  Ghost equality is a strict Prop, so UIP holds for ghost equality only; no general Id in the core
  syntax. Motivation explicitly cites UIP being "at odds with homotopy type theory" (§1). So:
  COMPATIBLE (agnostic) for the ambient equality.
- SepTT comparison: (i) both models use the Pédrot–Tabareau exceptional translation over MLTT+SProp
  (SepTT: "contraction" transformation glued). (ii) GTT's cast-removal-in-conversion ≈ SepTT's Coe-Irr
  (coe is identity on structure); but GTT erases casts everywhere in conversion, SepTT only under
  🔒♯,¶ for shape-constant families, reaching Γ via Eq-Contracted. (iii) GTT's irrelevance is type-based
  (a Ghost universe, `erased A`), like SepTT's earlier ghost sorts; current SepTT is binder/modality-based
  (∀(i:I).T, Agda-style .(x:A)→B) plus shape-irrelevance (Param). (iv) GTT's equality for ghosts is in
  Prop (UIP for it), SepTT's Id is relevant and coe along it is still allowed. (v) Winterhalter's related
  work itself contrasts GTT with shape irrelevance (Abel et al. 2017; Nuyts–Devriese 2018), QTT, ICC/ICC*,
  Cedille, F* ghost effect, Why3 ghost code (§7).

## 5. Pédrot, Tabareau — Failure is Not an Option: An Exceptional Type Theory (ESOP 2018)
```bibtex
@inproceedings{pedrot2018failure,
  author    = {Pierre-Marie P{\'e}drot and Nicolas Tabareau},
  title     = {Failure is Not an Option: An Exceptional Type Theory},
  booktitle = {Programming Languages and Systems -- 27th European Symposium on Programming, {ESOP} 2018},
  editor    = {Amal Ahmed},
  series    = {Lecture Notes in Computer Science},
  volume    = {10801},
  pages     = {245--271},
  publisher = {Springer},
  year      = {2018},
  doi       = {10.1007/978-3-319-89884-1_9}
}
```
(Verified from HAL hal-01840643 meta tags: volume 10801, pages 245–271, DOI 10.1007/978-3-319-89884-1_9;
editor from web search/dblp listing, not from the PDF. Repo entry lacks series/volume/DOI/editor.)
- Abstract (HAL): "We define the exceptional translation, a syntactic translation of the Calculus of
  Inductive Constructions (CIC) into itself, that covers full dependent elimination. The new resulting
  type theory features call-by-name exceptions with decidable type-checking and canonicity, but at the
  price of inconsistency. Then, noticing parametricity amounts to Kreisel's realizability in this setting,
  we provide an additional layer ... the parametric exceptional translation which fully preserves
  consistency. ... consistently extend ... CIC with independence of premises, Markov's rule, and the
  negation of function extensionality ... Both translations have been implemented in a Coq plugin".
- Use in SepTT: model glues MLTT+SProp along an exceptional "contraction" transformation — same pattern
  as Winterhalter (erasure = exceptional translation + parametricity layer). Note the parametric
  exceptional translation refutes funext in its target extension; SepTT gets funext-consistency from a
  separate setoid model, so cite both.

## 6. Altenkirch — Extensional equality in intensional type theory (LICS 1999)  [cited: altenkirch1999extensional]
Bib in repo matches Pujet–Tabareau's reference list: LICS 1999, pp. 412–420, DOI 10.1109/LICS.1999.782636.
PDF NOT read (host blocked). Secondary: a setoid model of type theory with a proof-irrelevant universe of
propositions (Felicissimo et al. list "the setoid model of Altenkirch [8]" among constructions that need
strict propositions); Pujet–Tabareau: observational equality "originated from the study of the setoid model
of type theory [Altenkirch 1999; Hofmann 1995]". Setoid equality is proof-irrelevant ⇒ UIP holds in the
model (FORCED for the setoid equality). Search snippet of the abstract (not verified from PDF): sound
intensional setoid model with a proof-irrelevant universe of propositions and η for Π and Σ; decidable,
no irreducible constants, large eliminations.

## 7. Altenkirch, McBride, Swierstra — Observational equality, now! (PLPV 2007)
```bibtex
@inproceedings{altenkirch2007observational,
  author    = {Thorsten Altenkirch and Conor McBride and Wouter Swierstra},
  title     = {Observational Equality, Now!},
  booktitle = {Proceedings of the Workshop on Programming Languages meets Program Verification (PLPV 2007)},
  pages     = {57--68},
  year      = {2007},
  doi       = {10.1145/1292597.1292608}
}
```
(From Pujet–Tabareau 2022/2023 reference lists; PDF not read.) Secondary (Pujet–Tabareau 2023 §1): "defined
the observational equality as a proof-irrelevant proposition that lives in an impredicative sort ... justified
their system with an interpretation in a type theory with induction-recursion and proof-irrelevant
impredicative propositions, which they conjecture to be normalizing". UIP FORCED.

## 8. SProp and univalence in practice
- Gilbert et al. claim compatibility with univalence (abstract, above).
- Agda: `Prop` is experimental under `--prop`; can be combined with `--cubical` — agda/agda issue #5893
  (open since 2022-05-07) "Support Propositional Extensionality when combining --cubical and --prop"
  proposes `primGlueProp`, i.e. the combination is accepted but propext for Prop is not derivable there.
  Agda manual `Prop` page says nothing about Cubical. (Did not find an official statement that --prop
  is "cubical-compatible".)
- Rocq: SProp enabled by default; `Definitional UIP` is a separate off-by-default flag; Rocq manual
  warns that "The special reduction rule of UIP combined with an impredicative proof relevant sort (i.e.,
  Prop) breaks termination of reduction [Abel–Coquand]".
- Felicissimo et al. (preprint "Definitional Proof Irrelevance Made Accessible", 2025/26, pujet.fr) —
  Lean has full subsingleton elimination for its strict Prop, hence undecidable conversion.
