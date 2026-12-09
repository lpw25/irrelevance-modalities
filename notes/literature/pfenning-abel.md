# pfenning-abel: Pfenning 2001, Reed 2003, Abel 2011, Abel–Scherer 2012, Abel–Vezzosi–Winterhalter 2017, Agda docs

Downloads: .../scratchpad/lit/dl-pfenning-abel/ (pfenning.pdf, reed.ps->reed.pdf, fossacs11.pdf,
abel-scherer.pdf, icfp17-long.pdf, agda-*.html). All six sources obtained and read.

## BibTeX

```bibtex
@inproceedings{Pfenning01,
  author    = {Frank Pfenning},
  title     = {Intensionality, Extensionality, and Proof Irrelevance in Modal Type Theory},
  booktitle = {16th Annual IEEE Symposium on Logic in Computer Science (LICS 2001), 16--19 June 2001, Boston University},
  publisher = {IEEE Computer Society},
  year      = {2001},
  pages     = {221--230},          % NOT visible in author PDF; from memory -- verify
  doi       = {10.1109/LICS.2001.932499} % NOT visible in author PDF; from memory -- verify
}
% Full proofs: F. Pfenning, same title, Tech. Rep. CMU-CS-01-116, CMU, Apr 2001 (ref [19] in the paper).

@inproceedings{Reed03,
  author    = {Jason Reed},
  title     = {Extending Higher-Order Unification to Support Proof Irrelevance},
  booktitle = {Theorem Proving in Higher Order Logics, 16th International Conference, TPHOLs 2003, Rome, Italy, September 8-12, 2003, Proceedings},
  editor    = {David A. Basin and Burkhart Wolff},
  series    = {Lecture Notes in Computer Science},
  volume    = {2758},
  pages     = {238--252},   % from Abel–Scherer's reference list; volume also on Reed's homepage bib
  publisher = {Springer},
  year      = {2003}
}

@inproceedings{Abel11,
  author    = {Andreas Abel},
  title     = {Irrelevance in Type Theory with a Heterogeneous Equality Judgement},
  booktitle = {Foundations of Software Science and Computational Structures, 14th International Conference, FOSSACS 2011},
  editor    = {Martin Hofmann},
  series    = {Lecture Notes in Computer Science},
  volume    = {6604},
  pages     = {57--71},     % from Abel–Scherer reference [Abe11]
  publisher = {Springer},
  year      = {2011},
  doi       = {10.1007/978-3-642-19805-2_5} % from memory; Springer page blocked -- verify
}

@article{AbelScherer12,
  author  = {Andreas Abel and Gabriel Scherer},
  title   = {On Irrelevance and Algorithmic Equality in Predicative Type Theory},
  journal = {Logical Methods in Computer Science},
  volume  = {8},
  number  = {1:29},
  pages   = {1--36},
  year    = {2012},
  doi     = {10.2168/LMCS-8(1:29)2012}   % visible in PDF ("DOI:10.2168/LMCS-8 (1:29) 2012"); arXiv:1203.4716
}

@article{AbelVezzosiWinterhalter17,
  author  = {Andreas Abel and Andrea Vezzosi and Th{\'e}o Winterhalter},
  title   = {Normalization by Evaluation for Sized Dependent Types},
  journal = {Proceedings of the ACM on Programming Languages},
  volume  = {1},
  number  = {ICFP},
  pages   = {33:1--33:30},      % author long version shows placeholder "Vol 1, No 1, Article 1"; article no./DOI from memory -- verify
  year    = {2017},
  doi     = {10.1145/3110277}   % verify
}
```
(Author copy used: https://www.cse.chalmers.se/~abela/icfp17-long.pdf, 36pp long version; note the author
list in the PDF spells "ANDREAS VEZZOSI" in the header – the person is Andrea Vezzosi.)

---------------------------------------------------------------------------------------------------

## 1. Pfenning, LICS 2001

**System.** LF extended with three hypothetical judgements / three Π's: `M :: A` (expression,
intensional, only α), `M : A` (term, βη), `M ÷ A` (proof, irrelevant). Contexts `x::A | x:A | x÷A`;
Πx::A.B, Πx:A.B, Πx÷A.B with applications `M • N`, `M N`, `M ◦ N`. No Σ, no identity, no universes,
no data types ("A proper treatment of the fully dependent version … would seem to require an
equational theory with commuting conversions and is therefore left to future work", §1).

**Enforcement = variable annotations + two context operations** (§2.2):
- `Γ⊖` ("hides all term variables x:A by converting them to proof variables x÷A") – used for
  expressions: `Γ ⊢ M :: A  :=  Γ⊖ ⊢ M : A`.
- `Γ⊕` ("resurrects all proof variables x÷A by converting them to term variables x:A"):
  `Γ ⊢ M ÷ A  :=  Γ⊕ ⊢ M : A`, and irrelevant equality
  `Γ ⊢ M = N ÷ A  :=  Γ⊕ ⊢ M = M : A  and  Γ⊕ ⊢ N = N : A` – "equality between proofs implements
  proof irrelevance in the classical sense".
- "no rule for x÷A" in the variable rule; "x÷A ⊬ x : A. In other words, terms can not depend on
  proof variables, but other proofs can." Rules have "variable monotonicity": bottom-up, every
  variable is preserved, only its status changes.
- Π formation (Fig. 1): `Γ ⊢ A1 ? type`, `Γ, x?A1 ⊢ A2 : type` ⊢ `Πx?A1.A2 : type`. For ? = ÷ the
  domain is checked in Γ⊕ and **x is only available irrelevantly in the codomain** ("Valid function
  types restrict occurrences of the dependent variable … necessary to guarantee that the type of an
  application, which is obtained by substitution, is valid"). So irrelevant variables may appear in
  types only inside irrelevant arguments (e.g. `linterm : ΠE:rawterm. ΠL÷linear E. type`).
  "expression types can not depend on term variables directly."
- Intensional equality ignores proofs: "irrelevance takes precedence over intensionality" (§2.4).

**Conversion.** Congruence for `M1 ◦ M2 = N1 ◦ N2` only checks both arguments well-typed in Γ⊕.
Algorithm (§3): type-directed, η at function type, whnf + head comparison; for irrelevant
arguments "we always treat them as equal" (structural rule for ◦ has no premise on arguments).
Directed by *simple approximate types* obtained by erasing dependencies (Harper–Pfenning).

**Metatheory.** Substitution, validity, functionality; completeness of algorithm via Kripke
logical relation on erased simple types; soundness via subject reduction; decidability of
equality and typing (Thms 4, 6, 7); conservative over LF. Proofs in TR CMU-CS-01-116; not mechanised.

**Modalities.** §7.2 sketches internal modalities `□A` (intro: `Γ⊖ ⊢ M : A`) and `△A`
(intro: `Γ⊕ ⊢ M : A`, `tri M : △A`), subset type `{x:A | B} = Σx:A.△B`; "The elimination rules
(especially for the △ modality) are unfortunately quite complex" – not given. △ "appears to serve
the same purpose as the squash type". §7.3 reads Π÷ in a Kripke semantics: "Πx÷A.B quantifies
over all elements of the current world and also elements that existed in some past world".

**Limitations stated.** Conclusion: first-class modalities are the "most pressing" future work;
default term equality fully extensional "will not be tenable" for FP; "some type theoretic
constructs such as universes may require generalizations of our proof techniques". (Abel–Scherer
§7 adds: Pfenning's model "erase[s] dependencies", so large eliminations are not covered.)

**UIP.** Not applicable: LF fragment without identity types; no stance.

**vs SepTT.** Γ⊕ is the ancestor of SepTT's lock: checking an irrelevant argument in Γ⊕ makes
*every* variable available, as everything is usable under 🔒♯. But Pfenning's irrelevance is
*negative* (marks forbid relevant use; irrelevant equality is "both sides typecheck in Γ⊕"),
whereas SepTT keeps i an ordinary variable and asks for a *positive* constancy equation
`u ≡ u[j/i]` under 🔒♯,¶. Pfenning's derived judgement `Γ ⊢ M = N ÷ A` is the analogue of ∀-Irr
(g@a ≡ g@b), but holds in the ordinary context, not only under 🔒♯,¶; Pfenning has no analogue of
"shape" (codomain must be irrelevant in x, i.e. T[a] = T[b] on the nose). Pfenning's Π÷ domain
may itself use irrelevant variables (checked in Γ⊕) – Abel–Scherer find the matching type-equality
rule "problematic" (see §4 below).

## 2. Reed, TPHOLs 2003 (read in full, briefly)

LF + proof irrelevance (status µ ∈ {r,i} on binders, applications `⋄µ`, contexts, substitution
conses `M ·µ σ`) + Nanevski–Pfenning–Pientka-style modal (contextual) metavariables `u :: (Ψ ⊢ A)`.
Promotion `(Γ ·µ A)⊕ = Γ⊕ ·r A`. **Key difference from Pfenning:** the sole irrelevant-typing rule
is `∆;Γ⊕ ⊢ M : A` and `∆;Γ ⊢ A : type` ⟹ `∆;Γ ⊢ M ÷ A` – the type must be valid in the
*unpromoted* context ("[11] treats why this second premise is necessary", [11] = Reed's senior
thesis CMU-CS-02-153). Irrelevant equality: `M = M′ ÷ A` iff both typecheck in Γ⊕ and Γ ⊢ A.
Contribution: higher-order pattern unification with irrelevance – pattern substitutions may have
"arbitrary terms … at irrelevant positions"; irrelevant arguments never need to be preserved,
since "the equational theory permits them to be replaced by fresh modal variables". No
metatheory beyond correctness of the transformation steps; future: mode/termination/coverage.
UIP: not applicable (LF).

## 3. Abel, FoSSaCS 2011 (superseded by 4)

IITT = Reed's "extensionality and proof irrelevance" fragment of Pfenning + predicative,
non-cumulative universes Set_k, as a PTS. Novelty: a *heterogeneous* equality judgement
`Γ ⊢ t : T = Γ′ ⊢ t′ : T′` and a heterogeneous algorithmic equality, with one "universal Kripke
model" giving normalization, subject reduction, completeness/soundness/termination of algorithmic
equality, homogeneity (Thm 7), consistency (`X : Set0 ⊬ t : X`) and decidability.
Notable quotes:
- Abstract: "Pfenning's type theory with irrelevant quantification … is extended to universes and
  large eliminations."
- Example 2: ICC*/EPTS-style `(x÷A) → B` with x relevant in B breaks a type-directed algorithm in
  presence of large eliminations + η for unit ("a type-directed algorithm would end up checking
  x : Bool for equality with () : 1. This can never work") – "IITT does this because it forbids the
  irrelevant b in relevant positions such as T b".
- §6 "Internal erasure … If Γ.x÷U ⊢ T and Γ ⊢ u,u′ ÷ U, then Γ ⊢ T[u/x] = T[u′/x]; the type T has
  the same shape regardless of u, u′." Rule `Γ ⊢ t ÷ T ⟹ Γ ⊢ • ÷ T`.
- Footnote 3 (on η for at-most-one-inhabitant types): "Some care is necessary for the type of
  Leibniz equality [1, 25]" ([25] = Werner, On the strength of proof-irrelevant type theories).
**Stated limitation (from the LMCS version):** "the conference version has inherited the
above-mentioned gap [ACD08] in the proof of transitivity of the Kripke logical relation"; the
heterogeneous equality was then dropped as "not necessary for the style of irrelevance we are
embracing here." So cite FoSSaCS'11 only together with the LMCS revision.

## 4. Abel & Scherer, LMCS 8(1:29) 2012

**System (§2).** IITT: PTS with Set_0 : Set_1 : … (predicative, non-cumulative, functional, sort
annotations on Π for the transitivity proof), `(x:U)→T`, `(x÷U)→T`, λx⋆U.t, `t u`, `t ÷ u`.
Derived: `Γ ⊢ t ÷ T iff Γ÷ ⊢ t : T` (Γ÷ = resurrection). Six typing rules:
- Var: only `(x:U) ∈ Γ`; "There is no variable rule for irrelevant bindings".
- App: for irrelevant application "we resurrect the context before checking the function argument"
  `Γ ⊢ t : (x÷U)→T, Γ÷ ⊢ u : U ⟹ Γ ⊢ t ÷ u : T[u/x]`.
- **Π÷ formation (following Reed):** `Γ ⊢ U : s1`, `Γ.x÷U ⊢ T : s2`. "It states that the codomain
  of an irrelevant function cannot depend relevantly on the function argument. This fact is
  crucial for the construction of our semantics in Section 4." It "rules out polymorphism in the
  sense of … ICC* and … EPTS; the type (X÷Set0) → (x : X) → X is ill-formed in IITT".
- Pfenning's variant `Γ ⊢ U ÷ s1` (domain may use irrelevant variables) gives
  `(X÷Set0)→(x÷X)→X` well-formed, but "It is unclear how the equality rule for irrelevant function
  types would look like—it is not given by Pfenning"; a rule ignoring domains "is not compatible
  with our typed semantics and seems a bit problematic in general" (footnote: "This is why Reed
  differs from Pfenning").

So: **irrelevant variables may appear in types only inside irrelevant arguments** (e.g. `T` may
contain `f ÷ x`), never relevantly. Consequence (§7): T[u/x] = T[u′/x] for any two proofs.

**Conversion.** Declarative: `Γ ⊢ t = t′ : (x÷U)→T, Γ÷ ⊢ u : U, Γ÷ ⊢ u′ : U ⟹ Γ ⊢ t÷u = t′÷u′ : T[u/x]`
– "the arguments u and u′ … need to be well-typed but not related to each other".
Algorithmic (§3, Harper–Pfenning style but on full dependent types, no erasure): weak head
reduction; type equality; structural equality on neutrals inferring types; type-directed equality
doing η. Irrelevant application rule has **no premise on arguments**:
`∆ ⊢ n ←→ n′ : (x÷U)→T ⟹ ∆ ⊢ n ÷ u ←→ n′ ÷ u′ : T[u/x]`. The relation is extended to
irrelevance by `∆÷ ⊢ n ←→ n : A, ∆÷ ⊢ n′ ←→ n′ : A ⟹ ∆ ⊢ n ←→ n′ ÷ A`. Transitivity/symmetry
need soundness first (inferred types T[u/x] vs T[u′/x]) – hence two Kripke models: one for
soundness (§4: WHN, Π-injectivity, subject reduction, substitution, validity, consistency §5.5),
a second for completeness (§6), giving decidability.

**Why "predicative".** The paper does not argue it explicitly; its method needs it: §4.1 defines a
semantic universe hierarchy U_i by recursion on i as induction measure ("due to universe
stratification, A ∈ Set_i is smaller than Set_i ∈ Set_j"), and the Kripke relations are defined
by induction on that measure. Also, irrelevant quantification over types is excluded for a
semantic reason (Ex. 2.3): with η for 1, Church numerals over 1 coincide but not over Bool, so
"in IITT, types are relevant, and we need to reject irrelevant quantification over types like in
(X÷Set0) → (X → X) → X → X".

**Extensions / examples.** Weak Σ `(x⋆U)×T`; **strong irrelevant Σ is inconsistent**: first
projection `Γ ⊢ fst p ÷ U` "would give us an identity function of type (x÷U) → U which magically
makes irrelevant things relevant and IITT inconsistent" (Ex. 2.4; cf. Agda's irrelevant
projections, below). Squash `||T||` = `(_÷T) × 1` or primitive with η (Ex. 2.5, "as already
suggested by Pfenning"); subset type; Leibniz equality `a ≡ b` as an example extension (Ex. 2.7);
Ex. 2.8 = the large-elimination counterexample against ICC*-style irrelevance (as in FoSSaCS).
§7: data types and large eliminations "accounted for"; η for at-most-one-inhabitant types gives
additional proof irrelevance "not covered by Pfenning's irrelevant quantification"; footnote 6:
"Some care is necessary for the type of Leibniz equality [Abe09, Wer08]".

**Limitations stated (§8).** "our proof does not scale directly to parametric function types …
implicit quantification by Miquel"; ICC*/EPTS lack "a satisfying account of large eliminations";
"For irrelevant, parametric, and recursive functions to coexist it seems like three different
function types are necessary". Footnote 7: "A function argument is parametric if it is irrelevant
for computing the function result while the type of the result may depend on it. In Pfenning's
notion, the argument must also be irrelevant in the type." Strong irrelevant Σ left open.
Not mechanised (paper proofs).

**UIP.** IITT has no identity type; neutral. Only remark: η-style definitional proof irrelevance
for Leibniz equality needs "care" (citing Werner 2008, where definitionally irrelevant equality
proofs interact with K/decidability). Irrelevant arguments cannot be eliminated, so `x÷(a≡b)`
gives no UIP. No stance on univalence.

## 5. Abel, Vezzosi, Winterhalter, ICFP 2017 – shape-irrelevance

**Problem.** Sizes in constructors/term applications block equality proofs (monus-diag example, §2);
want Curry-style equality ignoring sizes in terms while respecting them in types (Nat i).
**System (§3).** MLTT à la PTS with predicative cumulative Set_ℓ, subtyping, η, sized Nat,
`Size` (not first-class), two quantifiers: relevant `Π Size T` and irrelevant `∀T = Π÷ Size T`.
Contexts carry `:`/`÷`; resurrection `Γ⊕` "coined … by Pfenning [2001]". Crucially (§3):
"In the typing judgement Γ ⊢ t : T, the term t is in scope of Γ … However, **the type T is in scope
of the resurrected context Γ⊕**, hence, can mention all variables declared in Γ." Example: if
`z ÷ Size ⊢ Nat z` were Pfenning-irrelevant then `Nat a = Nat a′` "But this is exactly wrong!",
whereas `z ÷ Size ⊢ zero⟨z⟩ : Nat(z+1)` is fine. ∀-formation: `Γ.Size ⊢ T : s ⟹ Γ ⊢ Π⋆ Size T : s`
(T formed with z *relevant*). Rules (Fig. 3, §1):
`Γ ⊢ t : ∀T, Γ⊕ ⊢ a, b : Size ⟹ Γ ⊢ t⟨a⟩ : T[b]` and `Γ ⊢ t = t′ : ∀i.T ⟹ Γ ⊢ t a = t′ a′ : T[b/i]`
(arbitrary a, a′, b). Consequently "we have neither type unicity nor principal types".

**What shape-irrelevance is.** §1: "We call the enabling property of F shape irrelevance, meaning
that for any pair i, j of legal arguments, F i and F j have the same shape. Whenever we form a
irrelevant function type ∀x:U.T[x], we require T[x] to be shape-irrelevant in x. This is the
middle ground between ICC*, where no restriction is placed on T but η for unit types is out of
reach …, and Pfenning's [2001] irrelevance modality, adapted to full dependent types by Abel and
Scherer [2012], which requires T to be irrelevant in x and, thus, has type equality T[i] = T[j]."
It is *not* a judgement in the system: "For the time being, we do not (and cannot) develop a
general theory of shape irrelevance. We confine ourselves to size-irrelevant function types ∀i.T[i].
This relieves us from defining a special shape-irrelevance modality, since all size-indexed types
T[i] are shape irrelevant in i, simply because there is no case distinction on size, and sizes
appear relevantly only under a sized type constructor such as Nat." Fails for System F
`∀X.B[X]` (B[X] = X → X: B[1] and B[A→A] have different shapes).
**Why needed.** NbE reflection/reification only need the *shape* to drive η-expansion (cf.
Harper–Pfenning's simple types, unavailable with large eliminations). Semantic relation `T ⊏∼ S`
("S is a possible shape of T", §4.6, Fig. 8): Set_ℓ ⊏∼ Set_ℓ; neutral ⊏∼ neutral; `Nat α ⊏∼ Nat β`
for any sizes; Π A B ⊏∼ Π A′ B′ if A ⊏∼ A′ and B[u] ⊏∼ B′[u′] for all u = u′ ∈ A (asymmetric:
"we take S to be a family over domain A"); Π Size: B[α] ⊏∼ B′[α]; ∀: B[α] ⊏∼ B′[α′] for all α, α′.
Thm 4.9: reflection/reification agree for any two shapes of T. Shapes need not be well-formed
types; "equal types [do not] make equally good shapes".
**Metatheory.** PER model + NbE completeness (§4), Kripke soundness relation (§5), decidable
equality and subtyping, bidirectional checking complete for normal forms (§6–7); prototype "Sit".
No mechanisation mentioned.
**Limitations (§8).** Interleaved (Agda-style) algorithmic equality "does not seem to go through as
we lack uniqueness of types (and even principal types)"; future: levels as shape-irrelevant
(`Set_ℓ1 ⊏∼ Set_ℓ2`); "we would like a general theory of shape-irrelevance … any data type
constructor could be considered shape-irrelevant in all its indices … However, our notion of
judgmental equality does not support irrelevant arguments of dependent type. It works for the
non-dependent type Size, but we also relied on having a closed inhabitant ∞ in Size. More research
is needed to tell a more general story of shape-irrelevance."
**Agda link (§2).** Under `--experimental-irrelevance`: `data Nat : ..(i : Size) → Set` ("We mark
the size argument of Nat as shape irrelevant by preceding the binder with two dots"),
`zero : ∀ .i → Nat (i+1)`: "This is sound because i occurs in subsequent parts of the type only in
shape-irrelevant positions." / "Agda checks that it only occurs shape-irrelevantly in the type and
irrelevantly in the term."
**UIP.** No identity type in the core; neutral.

## 6. Agda documentation (latest, read 2026-12-09) + issues

**irrelevance.html.** "anything prepended by a dot (.) is marked irrelevant, which means that it
will only be typechecked but never evaluated or compared for equality." "The type-checker ignores
irrelevant arguments when checking equality." Restrictions: no relevant use, return type cannot be
dotted, no pattern matching on irrelevant arguments except absurd `()`, no matching on irrelevant
records. Dependent: "f : .(x : A) → B[x]; f x = t[x] requires that x is irrelevant both in t[x] and
in B[x]. This is possible if, for instance, B[x] = C x, with C : .A → Set." (= Abel–Scherer.)
Irrelevant record fields; "Projections for irrelevant fields are only created if option
--irrelevant-projections is supplied". `irrAx : .A → A` postulated: "a form of non-constructive
choice", irrelevant projections "justified by the irrelevance axiom". **The page does not mention
shape-irrelevance, `..`, or --experimental-irrelevance at all.**
**modalities.html.** Lists the irrelevance system as "positional, using dot prefixes or annotations
@irr/@irrelevant, @shirr/@shape-irrelevant and @relevant" – the only doc mention of
shape-irrelevance. "you can use a relevant variable irrelevantly, but you can't use an irrelevant
variable relevantly." Irrelevance has "boxed unboxings" only with --irrelevant-projections.
**command-line-options.** `--experimental-irrelevance`: "Enable potentially unsound irrelevance
features (irrelevant levels, irrelevant data matching)". `--irrelevant-projections`: "makes Agda
inconsistent" (default off since 2.6.1). **safe-agda**: both are incompatible with --safe.
**Issues.** #8903 (open, 2026): the `..` notation "is not documented anywhere" (cf. #1114, 2014).
#8793 (closed 2026): "With --experimental-irrelevance, the variable bound by an irrelevant Pi is
shape-irrelevant in the codomain, so it may be used in a shape-irrelevant argument there." (i.e.
default = Abel–Scherer; experimental = ICFP'17 shape-irrelevance). #2595 "Shape-irrelevance breaks
constraint solving" (labels: false; open 2017 → closed 2026-11-04): with `data IsTrue : ..(x : Bool)
→ Set`, meta-solving derives ⊥; "We need either heterogeneous equality with the `..`-modality, or
double checking of meta-variable solutions." #2757: `..` (NonStrict) conflated "shape-irrelevance",
"parametricity" and "runtime-irrelevance". #7258: the ICFP'17 example with --without-K is rejected
since 2.6.2 ("working-as-intended"). #543: irrelevant projections prove ⊥ (via Squash, subst).
**prop.html.** Prop = "definitionally proof-irrelevant propositions", "based on the POPL 2019 paper
Definitional Proof-Irrelevance without K by Gilbert, Cockx, Sozeau, Tabareau", option --prop;
*predicative* hierarchy Prop_ℓ : Set_{ℓ+1}; elimination from Prop into Set only via absurd pattern;
Squash A : Prop "allows us to simulate Agda's existing irrelevant arguments … by replacing .A with
Squash A". Limitations: a Prop-valued `_≐_` with `refl` is definable but "the corresponding
eliminator cannot be defined because of the limitations on pattern matching … only useful for
refuting impossible equations."

**UIP in Agda.** Neither irrelevance nor Prop is a source of UIP by design: irrelevant arguments
cannot be matched (except absurd); Prop-valued equality has no eliminator (docs), and issue #3397
shows matching on Prop-valued paths is rejected under --without-K ("Cannot eliminate reflexive
equation … because K has been disabled"). Docs (safe-agda) do list other K-sources
(primEraseEquality + --without-K; --cubical=compatible + --with-K). `--cubical` and `--prop` can be
combined (issue #5893, open: proposes `primGlueProp` to get propext for Prop). Prop in Agda is
predicative, unlike SepTT's impredicative Prop : Type0.

---------------------------------------------------------------------------------------------------

## Points of comparison with SepTT

1. **Resurrection vs 🔒♯,¶.** Pfenning/Reed/Abel–Scherer check irrelevant arguments in Γ⊕ (every
   variable usable) and declare two such arguments equal if both typecheck. SepTT's 🔒♯ similarly
   makes every variable usable (crisply), and ¶ forgets proofs; ∀-Irr (g@a ≡ g@b under 🔒♯,¶) is
   the counterpart of the irrelevant-application congruence. Difference: SepTT has no ÷ marks on
   variables; irrelevance is a *constancy premise* (u ≡ u[j/i] under 🔒♯,¶), and the
   irrelevant equation only reaches the unlocked context when both sides have the same type
   (Eq-Contracted) – precisely the heterogeneity issue ICFP'17 faces ("neither type unicity nor
   principal types") and Abel'11 tried to solve with heterogeneous equality.
2. **Irrelevant variables in types.** Pfenning/Reed/Abel–Scherer/Agda default: only inside
   irrelevant arguments, giving T[a] = T[b] outright. ICFP'17/Agda `--experimental-irrelevance`:
   types live in Γ⊕, codomain need only be *shape*-irrelevant. SepTT's formation premise
   `Γ,i,j,🔒♯,¶ ⊢ T ≅ T[j/i]` is a judgemental, general version of the latter (shape = equality
   under ¶), while ICFP'17 states it "cannot develop a general theory of shape irrelevance" and
   only treats Size; SepTT's Param(I) internalises shape-irrelevant families for arbitrary I –
   addressing ICFP'17's open "general story" (dependent index types, no closed inhabitant needed?
   – check against SepTT's actual conditions).
3. **Shape normal forms.** SepTT's conversion algorithm (types compared by shape normal forms
   ignoring propositions and Param arguments) mirrors ICFP'17's `T ⊏∼ S` (Nat α ⊏∼ Nat β) and the
   Harper–Pfenning idea that type-directed η only needs a shape.
4. **Unsoundness pitfalls to cite.** Agda #2595 (`..`-indexed non-propositional family IsTrue gives
   ⊥ through meta-solving) shows naive shape-irrelevance of arbitrary indices is dangerous; SepTT's
   Prop-Collapse/Param discipline should be contrasted (IsTrue x is shape-constant only if
   propositional). Strong irrelevant Σ first projection ⇒ inconsistency (Abel–Scherer Ex. 2.4;
   Agda #543 irrelevant projections) – relevant to SepTT's unions ∃ (no projection of the index).
5. **Predicativity.** Abel–Scherer's Kripke models are by induction on a predicative hierarchy and
   they forbid irrelevant quantification over types; Agda's Prop is predicative. SepTT has an
   impredicative Prop and is proved normalising with an Abel–Öhman–Vezzosi-style LR – worth noting
   as a difference.
6. **UIP.** None of the five papers has an identity type in its core, so none assumes or forces
   UIP; Abel–Scherer only warn that η/definitional irrelevance for Leibniz equality needs care
   (Werner 2008). Agda's Prop follows Gilbert et al. "without K". SepTT likewise has Id with J and no
   UIP/K, consistent with funext.
