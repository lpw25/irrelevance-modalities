# modal-degrees: literature notes for SepTT related work

Downloads: /tmp/claude-0/-home-user-irrelevance-modalities/700dc8c8-2bb0-529a-9692-158cd68e7c62/scratchpad/lit/dl-modal-degrees/
(`*.txt` = pdftotext output; `reldtt-raw.txt` = non-layout text of the Degrees paper, which is easier to read.)

Availability:
- READ: ParamDTT (ICFP'17 paper, author copy, plus its arXiv model tech report 1706.04383), Degrees of
  Relatedness (extended version = official LICS text + appendices, author copy, plus tech report 1805.08684),
  Abel–Bernardy ICFP'20 (Abel's homepage), Sterling–Harper (arXiv 2010.08599v3), Pfenning–Davies (CMU copy).
- PARTIAL: Melliès–Zeilberger POPL'15. The POPL PDF is only on inria.hal.science, which is blocked. I read the
  arXiv precursor "Type refinement and monoidal closed bifibrations" (arXiv 1310.0263, Oct 2013). It has the
  same core definitions (refinement system = functor, typing judgement, derivation; §2.4 weighted
  intersections and unions). POPL bib data comes from the HAL metadata page hal.science/hal-01096910.
- NOT OBTAINED: Nuyts PhD thesis (only on Lirias, which is blocked). I read only the "PhD overview" note
  (2022, author's GitHub). Miquel TLCA'01 and Barras–Bernardo FoSSaCS'08 are not obtainable either: the PDFs
  are on fing.edu.uy, inria.hal.science and Springer, all blocked. For ICC* I have only the HAL metadata
  (abstract, pages), plus what the Nuyts papers say about ICC/ICC*/EPTS. I did NOT fill in their rules from
  memory.

---------------------------------------------------------------------------------------------------
## 1. Nuyts, Vezzosi, Devriese — Parametric quantifiers for dependent type theory (ParamDTT), ICFP 2017

```bibtex
@article{NuytsVezzosiDevriese17,
  author  = {Andreas Nuyts and Andrea Vezzosi and Dominique Devriese},
  title   = {Parametric Quantifiers for Dependent Type Theory},
  journal = {Proc. ACM Program. Lang.},
  volume  = {1}, number = {ICFP}, pages = {32:1--32:29}, articleno = {32},
  year    = {2017}, doi = {10.1145/3110276}}
```
(The model is in a separate tech report: A. Nuyts, "A Model of Parametric Dependent Type Theory in
Bridge/Path Cubical Sets", arXiv:1706.04383, 2017.)

**Modalities and symbols.** There are three modalities: pointwise **¶**, continuous **id**, and parametric **♯**.
Their order is ¶ ≤ id ≤ ♯ (Fig. 1). So in ParamDTT ¶ means "pointwise" and ♯ means "parametric".
- "every dependency is equipped with a modality: either pointwise (¶), continuous (id) or parametric (♯) …
  Functions of all three modalities respect paths. Continuous functions moreover respect bridges, while
  parametric functions strengthen them to paths, and pointwise functions do not act on bridges whatsoever." (§3, p.32:7)
- Notation: ∀ = Π^♯ and ∃ = Σ^♯ ("we abbreviate the continuous ones as Π and Σ and the parametric ones as ∀
  and ∃", p.32:7). Variables are annotated x : A, x^♯ : A, x^¶ : A.
- Enforcement follows Pfenning/Abel: modal annotations on context variables, and **left division** of the
  context for modal premises. "♯-modal subterms like our X are checked in modified contexts, defined by
  formally left-dividing the current context … (♯ \ (X^♯ : U)) = (X : U)" (§2, p.32:5). Left division is left
  adjoint to post-composition (p.32:7). t-var requires µ ≤ id. The type judgement is parametric: rule `ty`
  has premise ♯\Γ ⊢ T : U_ℓ.
- Codomain modality. In Π^µ(x:A).B, B lives in Γ, x^{♯\µ}:A. For µ = id or ♯, B is continuous in x; for
  µ = ¶ it may be pointwise (♯\¶ = ¶). So the codomain of a parametric ∀ is only *continuous* in x, not
  parametric (p.32:7–8).
- ¶ exists because Glue/Weld (the internal-parametricity type formers) have dependencies "that have no action
  on bridges" (p.32:6).

**Cohesion.** Cohesion appears in the MODEL, not as syntax. "A bridge/path cubical set … equipped with a
notion of cohesion in the sense of Licata and Shulman [2016] expressed by its paths" (§5.3, p.32:22).
There is an adjoint chain ⊓ ⊣ △ ⊣ ⊔ ⊣ ▽ ⊣ ⊟, giving endofunctors on BPCube
**ʃ ⊣ ♭ ⊣ ♯ ⊣ ¶** (the shape monad is printed as a special glyph, which pdftotext renders "+"):
"The shape monad … identifies path-connected objects … The flat co-monad ♭ = △⊔ redefines the path relation
discretely as the equality relation. The sharp monad ♯ = ▽⊔ redefines the path relation codiscretely as the
bridge relation, and the pointwise co-monad ¶ = ▽⊟ redefines the bridge relation as the path relation."
(p.32:23). So the parametric modality IS cohesive sharp, and ¶ is a FURTHER right adjoint of ♯ (a
fourth adjoint, beyond Licata–Shulman's three). Left division by a modality is interpreted by its left adjoint:
⟦♯\Γ⟧ ≅ ♭⟦Γ⟧ and ⟦¶\Γ⟧ = ♯⟦Γ⟧ (p.32:23). Types are interpreted over ♯⟦Γ⟧ and are required to be
"discrete" (they satisfy path degeneracy). The universe is U = ♭¶U_NDD. ∃ needs a type-level shape operator
(quotient by paths) to stay discrete (p.32:24).
→ NOTATION CLASH WITH SepTT: SepTT's ¶ is a phase proposition (Sterling–Harper style) and its ♯ is
Shulman's cohesive sharp. In ParamDTT, ¶ is a comonad right adjoint to ♯, and ♯ is parametricity. Say this
explicitly in the paper.

**UIP / identity.** UIP holds in the model. "Our model supports the reflection rule (t=-rflct), which we will
often not want to include as it breaks decidability of type-checking. Instead, we can take some of its
consequences as axioms, such as function extensionality … The model also supports definitional uniqueness of
identity proofs (t=-UIP)" (§3.1, p.32:8–9). The presheaf identity type "represents definitional,
proof-irrelevant equality" (§5.5, p.32:24). The path degeneracy axiom `degax` (identity extension) is
postulated and blocks J. The paper expects ParamDTT can be merged with cubical TT for "parametric HoTT"
(§6), but as presented the model forces UIP and extensionality. Stance: model ASSUMES/validates UIP (and
reflection); UIP can be added as a rule.

**Metatheory.** Soundness via a presheaf model over bridge/path cubes (paper proof, tech report). There is an
Agda implementation (the 'parametric' branch of Agda) that type-checks ParamDTT, and the internal proofs
(Church encodings, sized types) are mechanised in it. No normalisation or decidability proof.

**Irrelevance.** ParamDTT has no irrelevance modality. §6 distinguishes the concepts: "By an irrelevant
dependency, we mean a dependency that can be erased already during type-checking, implying that terms can be
converted between types that are equal up to their irrelevant parts … irrelevance is stronger than
erasability, which in turn is stronger than parametricity" (p.32:26). Its critique of ICC*/EPTS:
"if a function is to be irrelevant, then surely it must map any pair of inputs to equal outputs. However, both
type systems consider irrelevant functions f : Π^irr(x:A).B with merely 'continuous' codomain B : A → U …
we would require a path between any two values f a1 and f a2 without necessarily providing a notion of paths
between B a1 and B a2. The result is unclarity about how to check cross-type equality." (p.32:27)
→ This is exactly the problem that SepTT's ∀ formation premise (shape-constancy T ≅ T[j/i] under 🔒♯,¶) solves.
The premise supplies the "notion of equality between B a1 and B a2" needed to state ∀-Irr (g@a ≡ g@b).

**Comparison points with SepTT.**
- ParamDTT's ∀ is *parametric*, not irrelevant: g@a and g@b are only path-related, not judgementally equal,
  and pattern matching is allowed (e.g. ♯Nat → Nat identity). SepTT's ∀ has judgemental ∀-Irr.
- ParamDTT ∀ over Size, `∀(i:Size).Vec_i A`, gives streams (p.32:3). This is an intersection over a codiscrete
  index, like SepTT's ∀ intersection of a shape-constant family.
- SepTT's ♭/♯ come from Shulman's spatial TT (syntax), whereas in ParamDTT cohesion is semantic. SepTT's
  "under 🔒♯ every variable is usable crisply" resembles ParamDTT's left division by ♯ (♯\Γ turns parametric
  variables continuous), which semantically is ♭ applied to the context.

---------------------------------------------------------------------------------------------------
## 2. Nuyts, Devriese — Degrees of Relatedness (RelDTT), LICS 2018

```bibtex
@inproceedings{NuytsDevriese18,
  author    = {Andreas Nuyts and Dominique Devriese},
  title     = {Degrees of Relatedness: A Unified Framework for Parametricity, Irrelevance, Ad Hoc
               Polymorphism, Intersections, Unions and Algebra in Dependent Type Theory},
  booktitle = {Proceedings of the 33rd Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2018)},
  publisher = {ACM}, year = {2018}, doi = {10.1145/3209108.3209119}}
```
(DOI checked on the author's page and in the paper's own reference [28]. Page numbers are not visible in the
extended version, so I left them out. Tech report: A. Nuyts, "Presheaf Models of Relational Modalities in
Dependent Type Theory", arXiv:1805.08684.)

**Framework.** Every type has a *depth* n and comes with proof-relevant relations ⌢0 ≤ … ≤ ⌢n ≤ ⌢⊤. ⌢0 is
equality (a generalised identity extension) and ⌢⊤ is trivial. Depth −1 types are proof-irrelevant
propositions. A modality µ : m → n is a monotone map i ↦ i·µ giving "the minimal degree of relatedness i·µ
that is required of x and y in order to conclude f x ⌢i f y" (§2.2). The modalities (Fig. 1) are:
hoc = ⟨0,…,0⟩ (ad hoc, ParamDTT's ¶ "pointwise"), str = ⟨0,0,1,…⟩ (structurality, new), con = ⟨0,1,…,n⟩
(continuous), par = ⟨1,2,…⟩ (parametric), **shi = ⟨0,⊤,…,⊤⟩ (shape-irrelevance)**, **irr = ⟨⊤,…,⊤⟩
(irrelevance)**, plus up/dn. Composition is i·(ν∘µ) = (i·ν)·µ. Key law: **par ∘ shi = irr** (Ex. 1.6, §2.4).

**Shape-irrelevance.** It arises as the modality of an irrelevant function's codomain. For a µ-modal function
type, B : (ν x : A) → U with ν = ⟨0, 0·µ, …, n·µ⟩, "the modality of a function's codomain is obtained by
inserting a 0 in front of the modality of the function itself. Applying this reasoning to the signature of
irrelevance, we obtain the signature of shape-irrelevance … This signature in turn shows that we can ignore
shape-irrelevant subterms when checking for 1-relatedness." (§2.3). Informally (Ex. 1.4):
"The type List_n X is shape-irrelevant in n: regardless of n, it is always a type of lists with constructors
nil and cons." Also: "List_n X cannot be irrelevant in n; otherwise, list types of different size bound would
be judgementally equal". It credits Abel: "the argument x may appear in B x but should be irrelevant to the
shape of B x, e.g. x does not get to decide whether or not B x is a record type, hence it cannot trigger
η-expansion of records. Shape-irrelevance is currently only formally understood in the context of sized types
[Abel–Vezzosi–Winterhalter ICFP'17] … but is available in general in … Agda." RelDTT claims "the first
account of shape-irrelevance in which all function types, and not just those with the special domain Size,
can be annotated shape-irrelevant". Shape-irrelevant f gives f x ⌢0 f y only when x = y, but f x ⌢1 f y
always. For B x, B y types this means they are not equal but are canonically 1-related (there is a default
0-relation between their elements).
→ SepTT analogue: Param(I) / shape-constancy says F a ≅ F b under ¶ (equal once validity is forgotten), but not
F a ≅ F b in general. The phase ¶ plays the role of "erase to degree 1". SepTT's "shape normal forms ignoring
propositions and Param arguments" corresponds to RelDTT's 1-erasure ⌊–⌋₁.

**Enforcement.** Modal annotations on binders and context variables (µ ¶ x : A in the paper's notation; the
"p" in pdftotext is a pipe-like separator). Left division by computing a left-adjoint
*contramodality*: "left division by ν can be computed as postcomposition with a left adjoint contramodality
κ ⊣ ν" (Prop. 2.10). Examples: "The left adjoint to irrelevance is ⟨⊥,…,⊥⟩. Hence irr\µ = hoc for all µ"
(Ex. 2.13), meaning irrelevant positions see all variables. par\µ = µ with a 0 inserted, i.e. the codomain
modality (Ex. 2.12). t-var requires µ ≤ con. Type formation `ty` is parametric: par\Γ ⊢ T : U.

**Conversion / erasure (§3.2).** Judgemental equality is modulo i-erasure functions:
⌊f⟨µ⟩a⌋_i := ⌊f⌋_i⟨µ⟩⌊a⌋_{i·µ}, ⌊t⌋_⊤ := •, and rule t-eq-erase: ⌊t⌋₀ ⊜ ⌊t'⌋₀ ⟹ Γ ⊢ t ≡ t' : T. Comparing
pairs (µ a, b) ≡ (µ a', b') compares b : B[a] with b' : B[a'] in different types; this is fine because "the
modality of B guarantees that ⌊B[a]⌋₁ ⊜ ⌊B[a′]⌋₁, i.e. the types are 1-related so that 0-relatedness of the terms
is meaningful." Erasure is not modelled directly. Instead "we synthesize a proof of a ⌢i b whenever
⌊a⌋_i ⊜ ⌊b⌋_i in a slightly extended but erasure-free type system" (§5).
→ This is the same issue as SepTT's admissible Eq-Contracted: g@a ≡ g@b reaches the unlocked context only
when both sides have the same type.

**Intersections and unions (§4).** These are encoded via irrelevant quantification over Bool. The key
assumption is a dependent if with an irrelevant condition: "we can create a function λb.(if^ν b then c_true
else c_false) : (ν b : Bool) → C b by giving terms c_true : C true and c_false : C false such that
⌊c_true⌋_i ⊜ ⌊c_false⌋_i whenever i·ν = ⊤." Then
  S ∩ T :≡ (irr b : Bool) → (if^shi b then S else T),  (s,t) :≡ λ(irr b).(if^irr b then s else t),
  S ∪ T :≡ (irr b : Bool) × (if^shi b then S else T),  inl s :≡ (irr true, s), inr t :≡ (irr false, t).
"Clearly then, ∩ and ∪ do not satisfy any definitional commutativity, associativity, distributivity or
idempotency laws. Moreover, types need to have equal 1-erasure before we can take their intersection or union,
e.g. we cannot consider N∪Bool … but we can take the union of List4 A → List4 A and List6 A → List6 A … if
⌊s⌋₀ ⊜ ⌊t⌋₀, then inl s ≡ inr t … Unfortunately ⌊S ∪ T⌋₁ ≠ ⌊S⌋₁ and ⌊inl s⌋₀ ≠ ⌊s⌋₀, i.e. comparison between
unions and non-unions is not presently supported". Also, for ν-modal Nat elimination with i·ν = ⊤, "we need
to make sure that the clauses for 0 and s a have a common erasure" (App. B.5).
→ VERY close to SepTT:
  (a) the "equal 1-erasure" premise on the family = SepTT's shape-constancy formation premise T ≅ T[j/i] under ¶;
  (b) "c_true, c_false have equal 0-erasure" = SepTT's intro premise u ≡ u[j/i];
  (c) RelDTT's ∩/∪ are binary, derived from Bool, and do not commute with their components definitionally,
  whereas SepTT has primitive ∀(i:I)/∃(i:I) over arbitrary I, and coe in a shape-constant family is identity
  on structure.
  The paper's sized types use "∃ and ∀ for irrelevant quantification over the naturals" with shape-irrelevant
  T : (shi σ : N) → U, so it already has the irrelevant-∀ plus shape-irrelevant-codomain pattern of SepTT.

**ICC.** "Church-style versions of the implicit calculus of constructions [7,23,24] do not embed into our
system if we want to map the implicit modality to irrelevance, as the type may not be shape-irrelevant, but we
may map implicitness to parametricity if we disable the special conversion rule which allows type-checking time
erasure." (§6). "Pfenning's notion of irrelevance [30] does map to irrelevance in our system, but we do not
support intensionality." On types-vs-functions: irrelevance can be a property of types (Prop as in Coq)
"this corresponds to our types of depth −1. Note that there is no analogue of shape-irrelevance for the latter
approach." (§6)
→ SepTT combines both: strict Prop (depth −1) AND ∀/Param (modal irrelevance and shape-irrelevance).

**UIP / model.** The model uses presheaves over depth-n cubes (iterated reflexive graphs) with discrete types.
The identity type is omitted from the core rules ("For space reasons, we also omit inductive types, including
the identity type", §3), but App. B.4 gives `t-eq-rflct`, `t-funext`, `t-eq-uip`: "Our model supports the
reflection rule under modification of the context. … Function extensionality … can be derived from the
reflection rule. … In our model, proofs of equality are all equal, contradicting univalence (our model is
non-univalent)." The tech report (Prop. 1.5.2) says the presheaf identity type "supports the reflection rule
and axiom K, and not the univalence axiom". Also notable: a =^{irr}_A b is shape-irrelevant, not irrelevant, in
a and b, and Id is not depth −1 even though it has at most one element (App. B.4). Stance: the model forces
UIP and reflection, and the system can include them as rules. The degeneracy axiom (identity extension) blocks J,
so there is no canonicity. Metatheory: soundness in the presheaf model, paper proof only, not mechanised; no
decidability or normalisation result.

---------------------------------------------------------------------------------------------------
## 3. Nuyts PhD thesis (KU Leuven 2020), "Contributions to Multimode and Presheaf Type Theory"
NOT OBTAINED: the thesis is only on lirias.kuleuven.be, which is blocked. The author's 2022 overview note says
Ch. 9 discusses RelDTT at a high level, but "The original paper on this type system RelDTT [ND18a] is not
subsumed in this thesis". It also says Sec. 9.5 is superseded by arXiv:2111.09822, and lists irrelevance and
shape-irrelevance as MTT applications ("shape-irrelevance [AVW17, ND18a]"). So, as far as I can tell, citing the
LICS paper is enough for (shape-)irrelevance. Bib (author homepage): A. Nuyts, Contributions to Multimode and
Presheaf Type Theory, PhD thesis, KU Leuven, 2020 (advisors Devriese, Piessens).

---------------------------------------------------------------------------------------------------
## 4. Abel, Bernardy — A Unified View of Modalities in Type Systems, ICFP 2020

```bibtex
@article{AbelBernardy20,
  author  = {Andreas Abel and Jean-Philippe Bernardy},
  title   = {A Unified View of Modalities in Type Systems},
  journal = {Proc. ACM Program. Lang.}, volume = {4}, number = {ICFP},
  pages   = {90:1--90:28}, articleno = {90}, year = {2020}, doi = {10.1145/3408972}}
```
- Modalities form a *ringoid* (+, ·, ∧, 0, 1) that parameterises Λp, a predicative polymorphic λ-calculus (NOT
  dependent) with p A → B, p⟨A⟩ and modality polymorphism. Enforcement is by usage maps (a modality per
  variable, scaled and added, as in QTT/McBride) with a meet for branching.
- Irrelevance: "0 represents no usage of a variable … in this system the modality 0 represents irrelevance, in
  the sense of Pfenning [2001]" (§4.3.1). Inside a 0-box, variables are "resurrected" (Pfenning's metaphor).
  Theorem 7.10 (irrelevance / non-interference) is semantic (relational model with !_0 R = ⊤). There is no
  judgemental conversion that ignores irrelevant parts, because there are no dependent types.
- "Extending to dependent types … An open question is whether McBride's idea (allow arbitrary occurrences of
  variables in types) is fully compatible with our development." (§9)
- Metatheory: substitution lemma, abstract machine, parametric relational semantics; proofs on paper (extended
  version). No identity types, so UIP is not applicable.
→ For SepTT: an example of irrelevance-as-usage (0), the alternative to irrelevance-as-a-phase. Irrelevance
  of ∀ in SepTT is judgemental (∀-Irr), not a semantic non-interference theorem.

---------------------------------------------------------------------------------------------------
## 5. Melliès, Zeilberger — Functors are Type Refinement Systems, POPL 2015
POPL PDF NOT OBTAINED (inria.hal.science is blocked). Notes are from the arXiv precursor 1310.0263, whose
§2 gives the same definitions.
```bibtex
@inproceedings{MelliesZeilberger15,
  author    = {Paul-Andr{\'e} Melli{\`e}s and Noam Zeilberger},
  title     = {Functors are Type Refinement Systems},
  booktitle = {Proceedings of the 42nd Annual ACM SIGPLAN-SIGACT Symposium on Principles of Programming
               Languages (POPL 2015)},
  publisher = {ACM}, year = {2015}, doi = {10.1145/2676726.2676970}}
```
(Title, authors, conference and DOI come from the HAL metadata page hal.science/hal-01096910. Pages not verified.)
Precursor: P.-A. Melliès, N. Zeilberger, "Type refinement and monoidal closed bifibrations", arXiv:1310.0263, 2013.
- Definitions (1310.0263 §2.1): a type refinement system is a functor p : E → I. Objects of I are "i-types"
  (intrinsic, à la Church) and morphisms are *expressions*. Objects of E are "e-types" (extrinsic, à la Curry)
  and morphisms are *derivations*. S ⊏ A ("S refines A") iff p(S) = A. A *typing judgement* S →_f T is an
  expression f : A → B together with S ⊏ A, T ⊏ B. A typing derivation is α : S → T with p(α) = f. A subtyping
  judgement is the case f = id. Pullback f*T (fibration) and pushforward f_!S (opfibration) are characterised by
  admissible rules.
- Motivation: "the most natural and direct reading of the intersection introduction rule
  Γ⊢e:A  Γ⊢e:B / Γ⊢e:A∩B makes different typing judgments about the same expression" (§1).
- §2.4 Weighted intersections and unions: ⋂_i f_i* T_i ⊏ A and ⋃_i f_i! S_i ⊏ B, defined by universal admissible
  rules. "Pullbacks and pushforwards … correspond to the weighted intersection/union of a singleton, while the
  usual 'unweighted' notion of intersection and union can be seen as weighting by the identity". Formation of
  T1 ∩ T2 requires **T1 ⊏ A and T2 ⊏ A** (refinements of the SAME i-type). The rules are ∩-elim projections, and
  ∩-intro from S →_g T1, S →_g T2 with the SAME expression g. Dually for ∪. "Weighted intersections and unions
  … may be seen as an abstraction of … variant record and tagged union."
→ SepTT reading: the ¶-image (structure) is the base I, a SepTT type/term is an e-type/derivation over its
  structure, and ∀(i:I).T is an I-indexed (unweighted) intersection of refinements of ONE structural type. The
  shape-constancy formation premise corresponds to T(i) ⊏ A for all i. The intro premise u ≡ u[j/i] says the same
  expression (structure) is typed at every T(i). ∃ corresponds to the union, and coe being the identity on
  structure corresponds to a subtyping judgement (p(α) = id). The analogy is loose: in MZ, refinements are
  proof-irrelevant only when p is faithful. Also, MZ is not a dependent type theory and has no UIP stance.

---------------------------------------------------------------------------------------------------
## 6. Sterling, Harper — Logical Relations as Types: Proof-Relevant Parametricity for Program Modules, JACM 2021

```bibtex
@article{SterlingHarper21,
  author  = {Jonathan Sterling and Robert Harper},
  title   = {Logical Relations as Types: Proof-Relevant Parametricity for Program Modules},
  journal = {J. ACM}, volume = {68}, number = {6}, pages = {41:1--41:47}, articleno = {41},
  year    = {2021}, doi = {10.1145/3474834}, eprint = {2010.08599}, archivePrefix = {arXiv}}
```
(Journal reference and DOI are from the arXiv abstract page.)
- The phase is a proof-irrelevant proposition in the context. In ModTT: the **static open** (written with an
  open-padlock glyph, not ¶, in this paper), with context former "Γ, [static open]". "the exponentiation by [the static
  open] defines an open modality ○st = ([open] → −) in the sense of topos theory" (§1.2.3). A signature is a kind iff it is
  ○st-modal. "static equivalence … is then reconstructed as ordinary judgmental equality in the context of
  [the static open]". Static connectivity rules: under the static open, a dynamic type is collapsed
  (Γ ⊢ e ≡ ∗ : t), i.e. dynamic parts become trivial.
- In ParamTT: propositions syn/l, syn/r, syn, st : Ω. Open modalities ○syn(A) = (syn-open → A) and
  ○st(A) = (st-open → A). Closed modalities ●syn(A) = A ⊔_{A×φ} φ and ●st likewise, a pushout (Construction 3.5).
  "the 'semantic modality' ●syn is the universal way to trivialize the syntactic part … the 'dynamic modality'
  ●st is the universal way to trivialize the static part" (§1.4). The open modality is a lex idempotent monad
  commuting with Π. The closed modality is lex, idempotent and monadic "but it does not usually commute with
  exponentials". Lemma 3.6: A is Closed_φ-modal iff Open_φ-connected (○φ(●φ A) ≅ 1).
- UIP: ParamTT is "an extension of the internal dependent type theory of a presheaf topos … extensional
  equality types, a strictly univalent universe Ω of proof irrelevant propositions" (§3). So equality is
  extensional and UIP holds. The model is a topos built by Artin gluing (Sierpiński-topos phase separation).
  Proofs are on paper.
→ SepTT: ¶ = SepTT's "contracted phase" in the role of the static open. Under ¶, validity is forgotten and
  only shape is kept, as "everything except the static part" is forgotten under the open. Prop-Collapse under ¶
  is the analogue of static connectivity (dynamic types become ≅ 1). Sterling–Harper is about phase separation
  of syntax/semantics and static/dynamic, not irrelevance, and has extensional equality (UIP). SepTT uses the
  same open/closed machinery with intensional Id and no UIP.

---------------------------------------------------------------------------------------------------
## 7. Pfenning, Davies — A Judgmental Reconstruction of Modal Logic, MSCS 2001

```bibtex
@article{PfenningDavies01,
  author  = {Frank Pfenning and Rowan Davies},
  title   = {A Judgmental Reconstruction of Modal Logic},
  journal = {Mathematical Structures in Computer Science},
  volume  = {11}, number = {4}, pages = {511--540}, year = {2001},
  doi     = {10.1017/S0960129501003322}}
```
(The PDF read is the CMU preprint "Received May 2000". Volume, pages and DOI are from the reference list of
Nuyts–Devriese 2018.)
- Dual-context judgement Δ; Γ ⊢ A true, where Δ holds "A valid" hypotheses (§4). Rules:
  □I: Δ; · ⊢ A true ⟹ Δ; Γ ⊢ □A true.
  □E: Δ; Γ ⊢ □A true and Δ, A valid; Γ ⊢ C true ⟹ Δ; Γ ⊢ C true.
  Valid hypothesis rule: Δ, B valid, Δ'; Γ ⊢ B true.
  Substitution principle for validity: "If Δ; · ⊢ B true and Δ, B valid; Γ ⊢ J then Δ; Γ ⊢ J."
- Propositional/simply typed. No identity types, so UIP is not applicable.
→ SepTT: ♭ with crisp variables (Shulman) follows this dual-context □ pattern (□I clears Γ, the analogue of the
  ♭-intro requiring a crisp context). "Validity" here (categorical truth) differs from SepTT's informal "validity"
  (= the propositional part forgotten under ¶). Avoid the clash or say so explicitly.

---------------------------------------------------------------------------------------------------
## 8. Miquel, ICC (TLCA 2001); Barras, Bernardo, ICC* (FoSSaCS 2008)
PRIMARY PDFs NOT OBTAINED (fing.edu.uy, inria.hal.science and Springer are blocked). Below: verified metadata
plus what the papers I did read say about them. I did not reconstruct the rules from memory.

```bibtex
@inproceedings{Miquel01,
  author    = {Alexandre Miquel},
  title     = {The Implicit Calculus of Constructions: Extending Pure Type Systems with an Intersection
               Type Binder and Subtyping},
  booktitle = {Typed Lambda Calculi and Applications (TLCA 2001)},
  series    = {LNCS}, volume = {2044}, publisher = {Springer}, year = {2001},
  doi       = {10.1007/3-540-45413-6_27}}
% DOI seen in a search result (unpaywall link). Subtitle, volume and pages are UNVERIFIED (not seen in a PDF).

@inproceedings{BarrasBernardo08,
  author    = {Bruno Barras and Bruno Bernardo},
  title     = {The Implicit Calculus of Constructions as a Programming Language with Dependent Types},
  booktitle = {Foundations of Software Science and Computational Structures (FoSSaCS 2008)},
  series    = {LNCS}, volume = {4962}, pages = {365--379}, publisher = {Springer}, year = {2008},
  doi       = {10.1007/978-3-540-78499-9_26}}
% Pages from HAL inria-00429543 metadata. DOI from the Nuyts–Devriese reference [7]. Volume 4962 from a search
% result only.
```
- ICC* abstract (HAL): "Since this system [ICC] has an undecidable type-checking, we introduce a more verbose
  variant, called ICC* which fixes this issue … all of the static information (types and proof objects) is
  transparent, in the sense that it does not affect the computational behavior. This is concretized by a
  built-in extraction procedure that removes this static information."
- Nuyts et al. 2017 §6: "Mishra-Linger and Sheard's EPTS [2008] and Barras and Bernardo's ICC* [2008] are type
  systems with quantifiers for erasable dependencies based on Miquel's implicit calculus of constructions …
  Both propose a conversion rule that erases at type-checking time, making their quantifiers irrelevant. If we
  allow conversion only between β-equal types … both systems embed into ours. Abel and Scherer [2012] show that
  it is problematic to view the quantifiers of EPTS and ICC* as irrelevant." The problem is the "merely
  continuous codomain" quoted in §1 above.
- Nuyts–Devriese 2018 Ex. 1.4: "Mishra-Linger and Sheard [24] and Barras and Bernardo [7] do not impose any
  restrictions on the behaviour of B, however Abel and Scherer [3, example 2.8] show that this is problematic
  in the presence of type-aware computation (such as η-expansion for record types or the unit type): if
  η-expansion of f a is triggered by its type B a, which in turn depends on a, then computation may depend on a
  even if f uses its argument only in type annotations."
- Comparison with SepTT that is safe to state from these sources:
  - ICC/ICC*'s implicit ∀ is an intersection-type binder (Miquel's title). Erasure-based conversion compares
    extracted terms.
  - SepTT's intro premise u ≡ u[j/i] (structure of the body is independent of i) is a judgemental analogue of
    ICC's "x does not occur in the erasure of the body". I could not quote this condition from the primary
    source, so check it against Miquel/Barras–Bernardo.
  - Unlike ICC*/EPTS, SepTT also restricts the codomain (shape-constancy of T in i), which is the fix demanded
    by Abel–Scherer and ParamDTT/RelDTT (shape-irrelevant codomain).
  - Decidability: ICC is undecidable (HAL abstract); ICC* restores it by extra annotations. SepTT proves
    decidability of conversion in Coq.
  - UIP stance of ICC/ICC*: could not be verified from the primary sources. They are PTS-style CC extensions
    without primitive identity types; any Id would be Church/Leibniz encoded. Mark as unverified.
