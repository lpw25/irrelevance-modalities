# primary-gaps: primary-source checks of papers earlier agents only knew second-hand

Downloads (PDF + pdftotext output): `scratchpad/lit/dl-primary-gaps/`
(gilbert.*, pedrot.*, mz.* / mz-raw.txt, iccstar.*, tlca01.*, these.* (Miquel PhD), epts.*, icfp17.* (+ icfp17b = extended
submission version), popl25.*).

Access notes:
- inria.hal.science serves an Anubis proof-of-work page to curl. **hal.science/<id>/document works** (same PDFs).
- core.ac.uk: Cloudflare challenge. people.cs.nott.ac.uk: connection reset ("tunnel closed"); www.cs.nott.ac.uk: 403.
  strathprints / personal.cis.strath.ac.uk / St Andrews repository + research portal: 403 or not resolvable.
  pdxscholar/pdx.edu: unreachable. Plain `http://` URLs do not go through the proxy at all.
- NOT OBTAINED: Altenkirch LICS'99; Altenkirch–McBride–Swierstra PLPV'07; McBride 2016; Tejiščák ICFP'20;
  Mishra-Linger PhD thesis. Nothing about them below is first-hand unless stated.

---------------------------------------------------------------------------------------------------
## 1. Gilbert, Cockx, Sozeau, Tabareau — Definitional Proof-Irrelevance without K (POPL 2019) — READ (HAL v2, CC-BY)

```bibtex
@article{gilbert2019definitional,
  author  = {Ga{\"e}tan Gilbert and Jesper Cockx and Matthieu Sozeau and Nicolas Tabareau},
  title   = {Definitional Proof-Irrelevance without {K}},
  journal = {Proceedings of the ACM on Programming Languages},
  volume  = {3}, number = {POPL}, articleno = {3}, numpages = {28},
  year    = {2019}, doi = {10.1145/3290316}}
```
HAL cover page: "Proceedings of the ACM on Programming Languages, 2019, POPL'19, pp.1-28. ⟨10.1145/3290316⟩. ⟨hal-01859964v2⟩".
The HAL PDF is the pre-publication version (header placeholder "Vol. 1, No. POPL, Article 1"), so **volume 3 / article 3
are not visible in the PDF** (they come from Abel–Coquand's reference list; consistent with the DOI). 28 pages confirmed.

**System.** sMLTT = MLTT (Π, negative Σ, predicative Type_i — Fig. 1 has **no identity type**) + sProp_i with the
conversion rule "Γ ⊢ A : sProp_i, Γ ⊢ x : A, Γ ⊢ y : A ⟹ Γ ⊢ x ≡ y : A" (§3.2), plus sEmpty, squash ∥A∥, box □A
(sProp→Type inclusion with unbox), Σ_s in sProp (§3.3–3.6). Relevance marks on λ/Π binders and context entries (§4.5,
Fig. 6) make irrelevance decidable syntactically (Prop. 4.4).

**Impredicative sProp: covered.** §3.2: "An impredicative variant. We will see in section 4 that we can also allow an
impredicative version of sProp, which amounts to just ignoring the indices on sProp throughout." Squash and Σ_s are then
impredicative encodings (§3.4, §3.6). Coq's SProp (§6.1) is impredicative; Agda's Prop is a predicative hierarchy (§6.5).

**Elimination restriction.**
- Core: only sEmpty eliminates into arbitrary types: "We add an empty type in sProp, eliminable to any type (including
  those in Type which are proof relevant)" (§3.3); ∥A∥ eliminates only into sProp (§3.4); □A/unbox is the way back.
- General criterion (§2.4, formal §5): an inductive in sProp may be eliminated into Type iff "(1) Every non-forced
  argument must be in sProp. (2) The return types of constructors must be pairwise orthogonal. (3) Every recursive call
  must satisfy a syntactic guard condition." Justified by translating such inductives to fixpoints built from sEmpty,
  sUnit, Σ_s (case tree via proof-relevant unification, §5.1).
- Coq kernel as implemented (§6.1.2): "any inductive type may be defined in sProp but its elimination is restricted to
  sProp when it is not the empty type"; the §5 criterion is available only via the Equations encoding (§6.4).
- Counterexamples: singleton types Sing A a (§2.2: elimination would yield an extensional theory: "This would thus add
  UIP and undecidability of type checking"), Acc (§2.3: infinite unfolding, undecidable conversion), ≤bad (§2.3:
  non-orthogonal constructors).

**Why an identity type in sProp forces UIP (quotes).**
- §1 p.3: "But, singleton elimination does not work for indexed datatypes, as for instance it applies to the equality
  type of Coq ... If proof irrelevance holds for the equality type, every equality has at most one proof, which is known
  as Uniqueness of Identity Proofs (UIP). Therefore, assuming proof irrelevance together with the singleton elimination
  enforces a new axiom in the theory, which is for instance incompatible with the univalence axiom from HoTT."
- §4 intro p.12: "We further show that sMLTT is either compatible with the univalence axiom or supports a computational
  version of UIP, depending on whether we authorize elimination of equality in sProp or not."
- §4.4 "Strict Identity and UIP" p.16: "We now consider an optional extension, adding propositional equality in sProp.
  Since this implies uniqueness of identity proofs, this extension is not always desired, in particular if we want to
  stay compatible with univalence". Fig. 5: x =s_A y : sProp_i with J_s eliminating into Type_i; "the computation rule
  ... can equivalently be stated as Γ ⊢ J(x.q.P, e, u) ≡ u when e : x =s x, as already noted by Benjamin Werner".
  Consistency of this extension via [x =s_A y] := ([x] =_{⟦A⟧} [y], uip ⟦A⟧ [x] [y]) in ETT.

**Metatheory (all on paper; none mechanised in this paper).**
- Consistency (§4.2, Fig. 3, Lemma 4.1, Thm 4.2): syntactic translation into **ETT**; [sProp_i] := Σ A:Type_i. Π x y:A. x = y;
  definitional irrelevance is modelled by the h-prop witness + reflection. ETT "is consistent as it is conservative over
  MLTT with an identity type (plus UIP and functional extensionality), as shown by Martin Hofmann" (§4.1). ⇒ **the
  consistency model assumes UIP and funext in the target** (ETT). §4.1: "We show in this section that for sMLTT, UIP can
  be safely added, but is independent from the theory".
- Impredicative case (§4.2 "About impredicativity and resizing rules"): ETT alone does not suffice; uses Voevodsky's
  propositional resizing rule, "justified by any classical model of ETT, that is a model which satisfies the law of
  excluded middle, because in such a model, every mere proposition is either sEmpty or Unit". ⇒ consistency of impredicative
  sProp rests on a classical (LEM) model of ETT.
- Compatibility with univalence (§4.3, Fig. 4, Cor. 4.3): same translation into the **fibrant fragment of HTS**
  (Voevodsky; or extensional 2LTT), [Type_i] := Σ A:FType_i. Unit, [sProp_i] := Σ A:FType_i. Π x y:A. x = y; needs
  "[sProp_i] : FType_i", which "is admissible as has been proven by Thierry Coquand in his note on the universes of Bishop
  sets and strict propositions [Coquand 2016] ... using the cubical model ... the universe of strict propositions is
  fibrant (Theorem 6.2)". Cor. 4.3 proof: "we can add a univalent fibrant equality in Type_i in sMLTT which is simply
  translated as the univalent equality in FType_i." Fig. 4 is stated with indexed (predicative) sProp_i; the paper does
  not separately discuss impredicative sProp + univalence (its resizing argument is via classical ETT models).
- Decidability (§4.5, Thm 4.5 "From Theorem 6.7, [Abel and Scherer 2012]"): "Using relevance marks, we can replay the proof
  of decidability of type checking of Andreas Abel and Gabriel Scherer ... —for sMLTT without a strict equality, as the work
  of Abel et al. does not deal with identity types." Only the neutral-equality rule changes. Abel–Scherer is **predicative**,
  so the decidability result covers the predicative system without Id; the conclusion's claim "(or an impredicative
  universe) ... while keeping decidability of type checking" is not backed by a separate proof (cf. Abel–Coquand's later
  open problem). The mechanised proof Abel–Coquand cite as "[Gil19, 4.3]" is Gilbert's thesis, not this paper.
- What IS formalised: §6.3 the **setoid model** of Altenkirch 1999 in Coq using SProp ("eq : carrier → carrier → SProp");
  "This CwF features dependent products Π, a universe, and identity types Eq. We can then prove that this CwF satisfies
  functional extensionality, thus providing a formal proof that functional extensionality is admissible in sMLTT."

**Stance:** COMPATIBLE with univalence (Cor. 4.3) as long as Id is not put in sProp; Id in sProp with J into Type FORCES
UIP (§4.4). The models used (ETT, classical ETT for impredicativity) assume UIP; univalence compatibility goes through
HTS/cubical + Coquand's fibrancy of the universe of strict props.

**SepTT:** (a) SepTT keeps Id in Type with J — exactly the "without K" option of §4.4. (b) SepTT's impredicative Prop is
covered by Gilbert et al. only via resizing in a classical ETT model; if SepTT claims compatibility with univalence for
impredicative Prop it should not cite Cor. 4.3 alone. (c) SepTT's funext setoid model follows §6.3 (Altenkirch's setoid
model built with SProp). (d) Gilbert et al. §6.5 relate SProp to Agda's irrelevant arguments: ".A" can be encoded as
Squash A — the type-based (SProp) vs binder-based (∀) irrelevance contrast SepTT also draws.

---------------------------------------------------------------------------------------------------
## 2. Miquel — The Implicit Calculus of Constructions (TLCA 2001) — READ (author PDF, 15 pp., no page numbers)

```bibtex
@inproceedings{miquel2001implicit,
  author    = {Alexandre Miquel},
  title     = {The Implicit Calculus of Constructions: Extending Pure Type Systems with an Intersection Type Binder
               and Subtyping},
  booktitle = {Typed Lambda Calculi and Applications, 5th International Conference, {TLCA} 2001},
  editor    = {Samson Abramsky}, series = {Lecture Notes in Computer Science}, volume = {2044},
  pages     = {344--359}, publisher = {Springer}, year = {2001}, doi = {10.1007/3-540-45413-6_27}}
```
Title/subtitle verified from the PDF. Volume 2044, pages 344–359, editor and DOI: from dblp/search results (author PDF has
no running heads) — not seen in the PDF.

- Syntax (Fig. 1): Curry-style; terms x | s | Πx:T.U | ∀x:T.U | λx.M | M N. Sorts Prop, Set (impredicative), Type_i.
  "the implicit product ... ∀x : T . U" (§1). No implicit λ or application in the syntax.
- Rules (Fig. 2): (ImpProd) has the same premises as (ExpProd) — **no restriction on the codomain** U. (Gen):
  Γ;[x:T] ⊢ M : U, Γ ⊢ ∀x:T.U : s, **x ∉ FV(M)** ⟹ Γ ⊢ M : ∀x:T.U. (Inst): Γ ⊢ M : ∀x:T.U, Γ ⊢ N : T ⟹ Γ ⊢ M : U{x:=N}.
  "In contrast to the rules (Lam) and (App), the rules (Gen) and (Inst) have no associated constructors." Plus (Ext)
  (η-subject reduction) and (Str) (strengthening: a non-dependent ∀ has the same inhabitants as its body, Lemma 2).
- Conversion: (Conv) uses T ≅βη T′ on Curry-style terms — there is no separate erasure function, because terms never
  contain the implicit argument ("the convertibility rule (Conv) now identifies types up to βη-convertibility", §2.3).
  So "conversion on erased terms" holds in the sense that terms are erased by construction.
- Intersection reading: title; §3.3 "a proof of implicit falsity is a proof of any proposition—since implicit falsity
  is the intersection of all propositional types". Subtyping Γ ⊢ T ⩽ T′ := Γ;x:T ⊢ x : T′ (§3.2), contravariant/
  covariant in ∀ and Π (Lemma 4).
- Vectors (§4): nil and cons are shared between list and vect; "cons : ∀A : Set . ∀n : nat . A → vect A n → vect A (S n)",
  Prop. 6 "Γ ⊢ vect A n ⩽ list A". (Direct precursor of SepTT's vectors-as-lists with coe = identity on structure.)
- Metatheory: βη-subject reduction (§3.1); "the strong normalization of the implicit calculus is still an open problem"
  (§3.3); Prop. 3 consistency if SN; consistency of the restricted calculus (without (Str)) via the LICS'00
  coherence-space model (§5). **Undecidability is only conjectured**: §6 "The decidability of type-checking in the implicit
  calculus is still an open problem. However, we strongly conjecture that type-checking is undecidable, at least because
  it contains the Curry-style system F." (Miquel's thesis, p.52: "la vérification de type est (sans doute très fortement)
  indécidable" — still a conjecture.) Barras–Bernardo state flatly "this system has an undecidable type-checking".
- Equality/UIP: no identity type; only Leibniz equality encoded impredicatively (§4). Not discussed. (Thesis ch. on
  the classical model: proof-equality ΠA:Prop. Πx,y:A. x =_A y is "vraie dans le modèle classique — mais non prouvable".)

**Correction to earlier notes:** ICC's undecidability is a conjecture in Miquel's own paper/thesis, not a theorem.

---------------------------------------------------------------------------------------------------
## 3. Barras, Bernardo — ICC as a Programming Language with Dependent Types (FoSSaCS 2008) — READ (HAL author manuscript)

```bibtex
@inproceedings{barras2008implicit,
  author    = {Bruno Barras and Bruno Bernardo},
  title     = {The Implicit Calculus of Constructions as a Programming Language with Dependent Types},
  booktitle = {Foundations of Software Science and Computational Structures, 11th International Conference,
               {FoSSaCS} 2008},
  editor    = {Roberto M. Amadio}, series = {Lecture Notes in Computer Science}, volume = {4962},
  pages     = {365--379}, publisher = {Springer}, year = {2008}, doi = {10.1007/978-3-540-78499-9_26}}
```
Pages 365–379 from the HAL cover ("FoSSaCS, Mar 2008, Budapest, Hungary. pp.365-379"); LNCS 4962 + editor Amadio confirmed
by the EPTS PDF footer for the same volume; DOI from Springer link in search results (consistent with EPTS = _25).

- Syntax (Def. 2): Church-style, every construct duplicated: Π(x:M1).M2, λ(x:M1).M2, M1 M2 and Π{x:M1}.M2,
  λ{x:M1}.M2, M1{M2}. Single impredicative Prop + Type_i.
- Extraction (Def. 5): (Π{x:T}.U)* = ∀(x:T*).U*, (λ{x:T}.U)* = U*, (M{N})* = M*, (λ(x:T).U)* = λx.U*.
- **(I-Lam)** (Fig. 1): Γ;x:T ⊢ M : U, Γ ⊢ Π{x:T}.U : s, **x ∉ FV(M*)** ⟹ Γ ⊢ λ{x:T}.M : Π{x:T}.U. Text: "variables
  introduced by an implicit abstraction cannot appear in the extraction of the body), so x is not used during the
  computation. This excludes terms like λ{x : T}. x." (I-Prod) has the same premises as (E-Prod): **codomain unrestricted**.
- **(Conv)**: Γ ⊢ M : T, Γ ⊢ T′ : s, **T* ≅β T′*** ⟹ Γ ⊢ M : T′. "In the (CONV) rule we replace the usual conversion
  (it would be ≅βie) by the conversion of extracted terms. This last modification completely changes the semantics ...
  (usual models of CC do not validate the (CONV) rule)." β only (η, Cum, Ext, Str dropped; Str dropped on purpose).
- Metatheory (paper proofs, not mechanised): soundness/completeness of extraction w.r.t. ICC− (ICC without η, Cum, Ext,
  Str); consistency (Prop. 3) from consistency of ICC− (Miquel's thesis); subject reduction for βie; existence of βie-WHNF
  using "ICC is strongly normalizing cf [10]" (Miquel thesis); **Prop. 6 "There exists a sound, complete and terminating
  type inference algorithm."**
- Equality/UIP: no primitive identity type; impredicative Leibniz eq (Fig. 4). §4.2: making the equality proof implicit
  (eq_ind2) "is problematic since it is equivalent to ∀x y, x = y, which is not inconsistent per se, but it is incompatible
  with most useful extensions, e.g. assuming 0 ≠ 1. Anyway, in the restricted calculus (ICC−), this axiom is validated by
  the model of ICC− in Miquel's thesis." No UIP statement; footnote 4: "Proof-irrelevance is not provable in CC, nor in Coq".
  Classification: UIP not addressed; models are proof-irrelevant (classical/coherence-space), so they would validate UIP
  for Leibniz equality — inference, not stated.
- Comparison with SepTT ∀-Intro (u ≡ u[j/i] under 🔒♯,¶): ICC*'s condition is a *syntactic* free-variable check on the
  extracted term, with all of i's legitimate uses pushed into syntactically marked implicit positions (λ{}, {N}, type
  annotations). SepTT's premise is *judgemental*: the body may mention i anywhere, provided the occurrence vanishes up to
  SepTT's structural equality (propositions collapsed by ¶, Param arguments ignored). SepTT's version is invariant under
  conversion; ICC*'s is not ("extraction does not preserve α-conversion for any term", only for well-typed ones).
  ICC* puts no restriction on the codomain U, while SepTT requires shape-constancy of T(i); ICC* conversion is untyped
  (on extracted terms), SepTT's is typed. Predicate subtyping example (§4.3, "Even") ≈ SepTT unions/Prop fields.

---------------------------------------------------------------------------------------------------
## 4. Mishra-Linger, Sheard — Erasure and Polymorphism in Pure Type Systems (FoSSaCS 2008) — READ (Sheard's page)

```bibtex
@inproceedings{mishralinger2008erasure,
  author    = {Nathan Mishra-Linger and Tim Sheard},
  title     = {Erasure and Polymorphism in Pure Type Systems},
  booktitle = {Foundations of Software Science and Computational Structures, 11th International Conference,
               {FoSSaCS} 2008},
  editor    = {Roberto M. Amadio}, series = {Lecture Notes in Computer Science}, volume = {4962},
  pages     = {350--364}, publisher = {Springer}, year = {2008}, doi = {10.1007/978-3-540-78499-9_25}}
```
Footer of p.1 verified: "R. Amadio (Ed.): FOSSACS 2008, LNCS 4962, pp. 350–364, 2008. © Springer". DOI from Sheard's bib page.

- Enforcement (§3, Fig. 2): annotations τ ∈ {r, c} on every Π, λ, @ and context entry; two judgements Γ ⊢ M :r A and
  Γ ⊢ M :c A. Technique "due to Pfenning [17]": λc marks x with c; reset Γ° (all marks → r) when checking type annotations
  and @c-arguments (rule Reset: Γ° ⊢ M :r A ⟹ Γ ⊢ M :c A); Var requires the mark r. "for each λc x:A. M in the program, all
  free occurrences of x in M must appear either inside a type annotation or inside an @c argument." Π-Form puts x:r A
  in the context of B: **codomain unrestricted**.
- **Conversion (correction):** the EPTS Conv rule is "Γ ⊢ M :r A, Γ ⊢ B :c s, A =β B ⟹ Γ ⊢ M :r B" on the
  *annotated, unerased* terms (Fig. 2). Erased conversion Conv• (A• =β B•) is only proposed as **future work**, §8.1:
  "The Conv rule of EPTS reflects the default semantics rather than the erasure semantics. We may attempt to remedy this by
  modifying the Conv rule ... Conv• ... seems to yield a generalized form of irrelevance, including proof irrelevance as a
  special case." So the FoSSaCS'08 EPTS is **erasure-only (run-time irrelevance), not definitional irrelevance**. Claims in
  secondary sources (Nuyts et al. 2017 "Both propose a conversion rule that erases at type-checking time"; DDC listing EPTS
  among untyped-equality systems) fit at most the thesis/Conv• variant, which I could not check.
- Target IPTS (Fig. 3): Curry-style, ∀-Intro with x ∉ FV(M), modelled on Miquel's ICC; erasure Def. §5:
  (Πc x:A.B)• = ∀x:A•.B•, (λc x:A.M)• = M•, (M @c N)• = M•.
- Metatheory (paper proofs): subject reduction, substitution, erasure preserves typing (Thm 15), erasure preserves/reflects
  reduction (Thms 10, 13), "Erasure Preserves Strong Normalization" (§6). Not mechanised.
- UIP: PTS, no identity types; not discussed.
- Thesis (Mishra-Linger 2008, PSU): NOT obtained.

---------------------------------------------------------------------------------------------------
## 5. Weirich, Voizard, Azevedo de Amorim, Eisenberg — A Specification for Dependent Types in Haskell (ICFP 2017) — READ

```bibtex
@article{weirich2017specification,
  author  = {Stephanie Weirich and Antoine Voizard and Pedro Henrique {Azevedo de Amorim} and Richard A. Eisenberg},
  title   = {A Specification for Dependent Types in {Haskell}},
  journal = {Proceedings of the ACM on Programming Languages},
  volume  = {1}, number = {ICFP}, articleno = {31}, numpages = {29}, month = sep, year = {2017},
  doi     = {10.1145/3110275}}
```
Verified from p.1 ACM reference format ("Proc. ACM Program. Lang. 1, ICFP, Article 31 (September 2017), 29 pages").
(Weirich's publication list says "August 2017"; the PDF says September.)

- Systems: D (Curry-style, ⋆:⋆, nonterminating) and DC (explicitly annotated, decidable). Coq-mechanised: type soundness
  (preservation, progress), consistency of definitional equality (no conflicting head forms), erasure DC→D and annotation
  D→DC (Lemma 5.4 etc.), DC decidable type checking (fc_dec.v). Logically inconsistent by design (⋆:⋆, Fix).
- Irrelevant quantification (Fig. 3): E-Pi forms Π^ρ x:A → B with **no restriction on B**; E-Abs:
  Γ, x:A ⊨ a : B, **(ρ = +) ∨ (x ∉ fv a)** ⟹ Γ ⊨ λ^ρ x.a : Π^ρ x:A → B; E-IApp: b : Π⁻x:A → B, a : A ⟹ b □⁻ : B{a/x}.
  §3.2: "irrelevant arguments are not present in terms though they may appear in an abstraction's (dependent) type ...
  This approach to irrelevant abstractions is directly inspired by ICC [Miquel 2001]." DC An-Abs uses x ∉ fv |a|:
  "irrelevant abstractions check relevance against the body after erasure, following ICC* [Barras and Bernardo 2008]".
- Definitional equality (Fig. 4): **typed and homogeneous** in D (Lemma 3.2 DefEq regularity; "this relation is
  (homogeneously) typed"), but over Curry-style terms where irrelevant arguments are already □: E-IAppCong:
  Γ;∆ ⊨ a1 ≡ b1 : Π⁻x:A → B, Γ ⊨ a : A ⟹ Γ;∆ ⊨ a1 □⁻ ≡ b1 □⁻ : B{a/x} (any a). E-AbsCong repeats the fv side condition.
  Injectivity rules E-PiFst/E-PiSnd (B1{a1/x} ≡ B2{a2/x}) are added as axioms ("syntactic type theory", §8.3).
  DC compares annotated terms through coercions; rule An-EraseEq (|a| = |b| plus a coercion between their types) gives
  "coherence". Codomain: never restricted; the problem Abel–Scherer point out does not arise because conversion has no
  type-directed η and D-terms carry no irrelevant arguments. (The footnote "our system does not need to distinguish between
  irrelevant and shape-irrelevant quantification" is from the 2019 System DR paper, not this one.)
- Equality: equality propositions a ∼_A b are **not types** (§3.4 "Equality Propositions Are Not Types"); coercion
  abstraction Λc.a / ∀c:ϕ.A; E-Assn reflects assumed equalities into definitional equality ("it reflects the equality
  propositions into the definitional equality, as in extensional type theory", §3.3). Coercion proofs are erased:
  "Because coercions do not appear in D, they should never play a role in equality. As a result, we have a form of
  'propositional irrelevance' for them. Therefore, we never need to show that two coercions γ1 and γ2 that appear in terms
  are equal to each other" (§5.2). §8.3: "DC's form of propositional equality has a flavor of extensional type theory".
  UIP: not discussed as such; equality evidence is irrelevant/erased (UIP-like by construction), and the system includes
  injectivity axioms "known to be inconsistent with classical type theory" (§8.3). Not a HoTT-compatible design.
- SepTT: D's ∀ = erased + ignored by conversion, as in SepTT, but with no shape condition on the codomain (SepTT needs
  shape-constancy because its conversion is typed with η and type-directed comparison of shapes).

---------------------------------------------------------------------------------------------------
## 6. Pédrot, Tabareau — Failure is Not an Option: An Exceptional Type Theory (ESOP 2018) — READ (HAL)

```bibtex
@inproceedings{pedrot2018failure,
  author    = {Pierre-Marie P{\'e}drot and Nicolas Tabareau},
  title     = {Failure is Not an Option: An Exceptional Type Theory},
  booktitle = {Programming Languages and Systems, 27th European Symposium on Programming, {ESOP} 2018},
  editor    = {Amal Ahmed}, series = {Lecture Notes in Computer Science}, volume = {10801},
  pages     = {245--271}, publisher = {Springer}, year = {2018}, doi = {10.1007/978-3-319-89884-1_9}}
```
HAL cover verified: "ESOP 2018 - 27th European Symposium on Programming, Apr 2018, Thessaloniki, Greece. pp.245-271,
⟨10.1007/978-3-319-89884-1_9⟩". Volume 10801 and editor are not printed in the HAL PDF (HAL metadata / dblp).

- Exceptional translation T_E: syntactic model of CIC (Thm 4) with full dependent elimination; Thm 5: "If E is inhabited,
  then T_E is logically inconsistent" (empty type gets a default constructor); weak "exceptional canonicity" (Lemma 5).
- Parametric exceptional translation T_Ep (§3): adds a parametricity/realizability layer ruling out uncaught exceptions;
  Thm 8 syntactic model of CIC; **Thm 9 "If T is consistent, then so is T_Ep."**; Thm 10 canonicity preserved.
- Funext: §4.2 "Function Intensionality with η-expansion": T_Ep preserves definitional η (Lemma 7) and Thm 12 derives
  ⊢ Πu:unit. id⊥ u = id⊤ u and ⊢ id⊥ = id⊤ → empty — i.e. **the parametric exceptional model refutes funext**, consistently
  with η ("a consistent type theory that enjoys definitional η-expansion while negating internally function
  extensionality"). Also: Markov's rule admissible (Thm 11), independence of premises valid (§4.3), Markov's principle not
  provable in CIC (§4.4). Impredicative universe handled if the target has one (§5.2, App. A.2).
- No UIP assumed; target T is any theory "contain[ing] at least CCω". Implemented as a Coq plugin; no mechanised metatheory.
- SepTT: confirmed — a model built literally on the parametric exceptional translation cannot validate funext, so SepTT's
  separate setoid model for funext is necessary, and the paper should say the glued/exceptional model is for consistency
  and the setoid model for funext.

---------------------------------------------------------------------------------------------------
## 7. Altenkirch LICS 1999; Altenkirch–McBride–Swierstra PLPV 2007 — NOT OBTAINED

people.cs.nott.ac.uk (connection reset), www.cs.nott.ac.uk (403); no mirror found (search finds only the Nottingham copy).
First-hand only via other PDFs read here:
- Gilbert et al. reference list: "T. Altenkirch. 1999. Extensional equality in intensional type theory. In Proceedings.
  14th Symposium on Logic in Computer Science (Cat. No. PR00158). 412–420. DOI 10.1109/LICS.1999.782636".
- Gilbert et al. §6.3: "we can formally define in Coq the setoid translation presented on paper twenty years ago by
  Thorsten Altenkirch [Altenkirch 1999]. We define a setoid as a type carrier together with a notion of equality which is
  reflexive, symmetric, transitive, and definitionally proof irrelevant." ⇒ setoid equality lives in strict Prop, so UIP
  holds for it (FORCED for the setoid/observational equality) — secondary.
- PLPV 2007 bib (search result, not PDF): PLPV '07, Freiburg, pp. 57–68, DOI 10.1145/1292597.1292608.
UIP stance and the exact status of Prop in both papers remain unverified first-hand.

---------------------------------------------------------------------------------------------------
## 8. Melliès, Zeilberger — Functors are Type Refinement Systems (POPL 2015) — READ (HAL)

```bibtex
@inproceedings{mellies2015functors,
  author    = {Paul-Andr{\'e} Melli{\`e}s and Noam Zeilberger},
  title     = {Functors are Type Refinement Systems},
  booktitle = {Proceedings of the 42nd Annual {ACM} {SIGPLAN-SIGACT} Symposium on Principles of Programming Languages,
               {POPL} 2015, Mumbai, India, January 15--17, 2015},
  pages     = {3--16}, publisher = {ACM}, year = {2015}, isbn = {978-1-4503-3300-9}, doi = {10.1145/2676726.2676970}}
```
p.1 of the PDF: "POPL '15, January 15–17, 2015, Mumbai, India ... ACM 978-1-4503-3300-9/15/01 ...
http://dx.doi.org/10.1145/2676726.2676970". Pages 3–16: from dblp/bibtex.github.io via search; NOT printed in the PDF.

- Notation: a functor U : D → T (D = typing derivations / refinement types, T = terms / types). Def. 3 "S ∈ D refines
  A ∈ T if U(S) = A" (S ⊏ A); Def. 4 typing judgment (S, f, T) with S, T refining dom/cod of f, "In the special case where
  f = id ... we also call this a subtyping judgment"; Def. 5 derivation α with U(α) = f.
- Sections: 2 Reading a functor as a refinement system; 3 Monoidal and logical refinement systems; 4 Reading Grothendieck
  in translation (pullback f*T and pushforward f_!S; fibrations/opfibrations, Props. 22–28); 5 Separation logic and the
  frame rule; 6 Reynolds' "The Meaning of Types" revisited; 7 Related work.
- **Correction:** the POPL paper contains **no definition of intersections or unions**. Intersection appears only as
  motivation (§1): "type systems including a notion of intersection or subtyping ... involve making multiple judgments
  about the same expression, but in a category, it is not even grammatical to write the same morphism between a different
  pair of objects". The weighted intersection/union definitions in modal-degrees.md §5 are from the arXiv precursor
  1310.0263 §2.4 only; cite that (not POPL'15) for ⋂/⋃. POPL'15 supports only the general "refinement = functor,
  subtyping = derivation over id, pullback/pushforward" reading.

---------------------------------------------------------------------------------------------------
## 9. Liu, Chan, Weirich — Consistency of a Dependent Calculus of Indistinguishability (POPL 2025) — READ (Weirich's page)

```bibtex
@article{liu2025consistency,
  author  = {Yiyun Liu and Jonathan Chan and Stephanie Weirich},
  title   = {Consistency of a Dependent Calculus of Indistinguishability},
  journal = {Proceedings of the ACM on Programming Languages},
  volume  = {9}, number = {POPL}, articleno = {7}, numpages = {27}, month = jan, year = {2025},
  doi     = {10.1145/3704843}}
```
Verified from p.1 ("Proc. ACM Program. Lang. 9, POPL, Article 7 (January 2025), 27 pages").
PDF: https://www.cis.upenn.edu/~sweirich/papers/popl25.pdf

- System DCOI^ω: PTS instance of DCOI with a predicative hierarchy U_i, large eliminations, level-indexed Π/Σ, ⊥,
  equality a =^{ℓ0} b with refl and a label-aware J (§3.4).
- Conversion (§3.2, Fig. 3): **untyped**: E-Conv "terms are equal when they reduce to terms that are indistinguishable by
  some observer ℓ"; GI-Indist ignores arguments whose level ℓ0 ≰ ℓ. "Our definitional equality is untyped, but eventually
  relies on the levels of variables". Codomain unrestricted: §6.2 "DCOI^ω does not prohibit the type B from depending on
  the variable x ... there is no guarantee that B[a0/x] and B[a1/x] are indistinguishable types"; a typed congruence rule
  I-AppTy "breaks the type correctness property"; "Abel and Scherer [2012] observed a similar issue ... Their workaround is
  to simply reject programs whose types depend on irrelevant arguments." (Very relevant for SepTT's typed conversion +
  shape-constancy.)
- Metatheory (§§4–5), **all mechanised in Coq**: syntactic metatheory/subject reduction; a syntactic logical predicate
  (inductive, à la Adjedj et al.) giving weak normalisation and logical consistency; standardisation ⇒ decidable type
  conversion, with an extracted OCaml decision procedure. Full decidable type checking left to future work (§8).
- Equality/UIP: no statement about UIP/K anywhere in the paper. Equality proofs are treated as observable: "We treat the
  equality proof as observable to retain decidable type conversion (Section 6.3)"; §6.3: replacing J by J c p ⇒ c
  (irrelevant equality) keeps consistency but "we lose decidable type conversion" and violates preservation; "DCOI does not
  allow casting a relevant term using an irrelevant proof". Classification: UIP neither assumed nor derived (not discussed).
  (Earlier notes' artifact reading: funext/propext used only as meta-level Coq axioms — not restated in the paper.)

---------------------------------------------------------------------------------------------------
## 10. McBride 2016; Tejiščák ICFP 2020 — NOT OBTAINED

McBride: no copy reachable (strathprints, personal.cis.strath.ac.uk 403; search found no other mirror). Tejiščák: no arXiv
version; St Andrews research portal/repository not reachable (ENOTFOUND / 403). Search results only: Tejiščák, PACMPL 4
(ICFP), DOI 10.1145/3408973, 29 pages, ICFP'20 Distinguished Paper; erasure inference "sound, complete and optimal";
implementation github.com/ziman/ttstar; content also in his St Andrews PhD thesis "Erasure in dependently typed
programming". Keep the earlier secondary descriptions marked as secondary.
