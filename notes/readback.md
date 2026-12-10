# Readback of SepTT normal forms into MLTT (WP1)

Started 9 Dec 2026, for `conservative-model.md` §29–§30. Target theory:
MLTT + SProp + funext as in `coq/theories/TTyping.v`. It has universes
`U_i`, `Ω := SProp : U_0` (impredicative), Π, Σ, unit, sums, Id with J,
`⊤`, `⊥`, `‖−‖`, and no inductive types beyond these.

## 1. Constraints found while designing

Each item is a constraint on the stand-in for `○A`. The readback is
defined on phase-0 normal forms, so it must commute with the
substitutions that occur in the typing of normal forms: argument types
`B[a/x]`, motives of stuck eliminators, and `♭`-let. Commuting may hold
judgementally, or up to Id in MLTT.

1. **Validity tests are not natural.** "`(box M)♭ ↦ inl M` if M is a
   phase-0 term, else error" flips under substitution
   (`conservative-model.md` §30.1).

2. **Every variable must carry an informative stand-in, not only crisp
   ones.** Under `🔒♯` every ordinary variable is usable crisply
   (paper §"Contexts"). Take `y : ○Bool`, ordinary. Then
   `♯in((box (not (unbox y)))♭) : ♯♭○Bool` is well typed, and so is the
   type `Id(♯♭○Bool, ♯in((box (not (unbox y)))♭), ♯in((box false)♭))`.
   Substituting `y := box true` makes the left endpoint `(box false)♭`.
   So the stand-in of an ordinary `y : ○A` must determine the readback
   of crisp boxes built from it. `○A ↦ ⊥ → A` (contractible) cannot do
   this. **`○A` needs one informative stand-in everywhere.** This also
   removes any distinction between crisp and non-crisp readback modes.

3. **Maybe (`A + 1`) is not natural at proof positions.** Take a crisp
   `x : ℙ`. The term `(box (true, •))♭ : ♭○Σ(z:Bool).El x` is a single
   element whatever `x` is (Prop-Irr under `¶`).
   - Its readback must be uniform in `x`, so it is `inr ★` (at
     `x := ⊥` there is no `inl`).
   - When a valid `π : El x` is around, H on `(box (true, π))♭` needs
     `inl`. Readback cannot test `x`.
   
   So definedness must be a **proposition** that the readback can
   state, not a bit that it must decide.

4. **`Σ(D : Ω). D → A` is not natural judgementally.** Monadic bind
   conjoins definedness, so `bind (η a) f` has definedness `Σ(_:⊤). D_{f a}`,
   not `D_{f a}`. Substitution creates such redexes (`unbox (box M)`),
   and the two sides are equal only up to propext, which the base
   lacks. Types such as `Id(♭○A, u, v)` would then differ in a way MLTT
   cannot bridge.

5. **"Agree where defined" is not an identity type.** Reading
   `Id(♭○A, u, v)` as `Π(δ : D_u)(δ' : D_v). Id(A, u δ, v δ')` breaks J.
   Take hypotheses `q : Id(♭○A, u, (box b)♭)` and
   `c : Id(♭○A, u, (box a)♭)` with `u` undefined. J and H give
   `Id(A, b, a)` in SepTT, but the readback of `q` and `c` is trivial
   data. So `Id(♭○A, −, −)` must be MLTT Id on the stand-in, and
   undefined elements must be separated from defined ones by it.

## 2. The stand-in: a continuation-passing partiality monad

```
L A := Σ(w : (A → Ω) → Ω).
       Σ(v : w (λ_. ⊤) → A).
       Mono(w) ∧ Ext(w, v)                    (an SProp)
Mono(w) := Π(R S : A → Ω). (Π a. R a → S a) → w R → w S
Ext(w, v) := Π(R : A → Ω)(ρ : w R). R (v (mono … ρ))
η a := (λR. R a, λ_. a, …)
need P k := (λR. Σ(π : P). (k π).w R, λδ. (k δ.1).v δ.2, …)   (k : P → L A)
bind m f := (λR. m.w (λa. (f a).w R), λδ. (f (m.v δ₁)).v δ₂, …)
```

Here `δ₁` and `δ₂` are obtained from `δ` by `Mono` and `Ext`. They are
proofs, so which proofs does not matter.

**Monad laws hold judgementally on values.**
- `bind (η a) f` has `w ≡ λR. (f a).w R ≡ (f a).w`, by η for Π.
- Its `v` is `λδ. (f a).v δ₂`, and `≡ (f a).v` by proof irrelevance.
- `bind m η ≡ m` likewise.

This is the point of the CPS form: definedness is a predicate
transformer, so the unit of conjunction never appears. (§1.4)

**Size.** `L A : U_i` for `A : U_i`, since `Ω : U_0`.

**H.** From `p : Id(L A, m, m')`, `δ : m.w ⊤` and `δ' : m'.w ⊤` we get
`Id(A, m.v δ, m'.v δ')`. This is J with motive
`C(n, _) := Π(ε : n.w ⊤). Id(A, m.v δ, n.v ε)`. At refl it is
`Id(A, m.v δ, m.v ε)`, which is refl by proof irrelevance. No identity
of propositions (no propext, no UIP for Ω) is used.

**Undefined elements** (`k` used outside a box) are `need ⊥ absurd`.
An Id between an undefined and a defined element gives `⊥` by the same
J, as §1.5 requires.

## 3. The readback, by mode

- **Phase 0.** MLTT formers go to themselves.
  - `○A ↦ L ⟦A⟧`, `box M ↦ N_A(M)` (§4).
  - `♭X ↦ ⟦X⟧`, `♯X ↦ ⟦X⟧`. Their intros and elims, and `let u♭ := M`,
    go to the identity and to substitution. The positive η of `♭`, with
    its commuting conversions, then holds judgementally.
  - `∀(i:I).T`, `∃(i:I).T`: the pushed types of §28.4.
  - `Param(I) ↦ I → U`.
  - `H_{a,b}(p) ↦` the J of §2, composed with adequacy (§5) for `a`
    and `b`.
- **Under `¶`, inside a box** (`N`). §4.
- **Under `¶`, elsewhere.** Every phase-0 term that is not a box sits
  at a phase-0 type. Terms under `¶` that are not inside a box do not
  occur in phase-0 normal forms of phase-0 types, except as box
  bodies. (To check against the normal-form grammar.)

## 4. Box bodies: `N_A(M) : L ⟦A⟧`

`M` is a `¶`-normal form, checked against the phase-0 type `A`. The key
observation: **N never has to read a type from a `¶`-normal form**,
except annotations. Expected types come from `A`. Synthesised types
come from the declared phase-0 types of variables, since under `¶`
every variable is usable and has its phase-0 type.

- **Checking.**
  - `λx. M` against `Π(x:B).C` gives
    `bind`-free `η(λx. …)` when the body has no obligations. Otherwise
    the obligations are floated out under `Π(x : ⟦B⟧)`.
    - This is an SProp, `w R := Π x. …`.
    - Whether floating is natural is to check.
  - `(M₁, M₂)` against `Σ`: bind.
  - Proof `•` against a proposition `P`:
    `need ⟦P⟧ (λπ. η π)`. The obligation is the expected
    proposition, read from `A`, not from the normal form.
- **Neutrals.**
  - A variable `x : X` goes to `η x`. If `X = ○B` and `x` is used at
    `B` (shape transparency under `¶`), it goes to `x` itself as an
    `L`-computation.
  - Application: bind.
  - `exfalso(•)` goes to `need ⊥ absurd`.
- **Conversion points.** A neutral synthesises a phase-0 type `X` and is
  checked against a phase-0 type `Y` with `X ≡ Y` only under `¶`. Then
  N inserts `coe_{X→Y} : ⟦X⟧ → L⟦Y⟧`, by structural recursion on the
  pair of normal types:
  - **Props.** `need ⟦Q⟧ η`, i.e. Prop-Collapse costs an obligation.
  - **`○B` against `B`.** join and η.
  - **`♭`, `♯`.** Identity.
  - **∀/∃ against an instance.** Instantiation of the pushed type.
  - **Π, Σ, Id.** Structural. For Id, apply the J of §2 to the coerced
    endpoints.
  - **Neutral types `El(n)` against `El(n')`, with `n ≡ n'` under
    `¶`.** This happens when `n` and `n'` differ in annotations (paper
    f/g) or by Param-Irr (`El(F a)` against `El(F b)`).
    - For annotations: transport along the uniformity path
      `U(n, n') : Id(U, ⟦n⟧, ⟦n'⟧)` (WP2).
    - For Param-Irr with neutral `F`: **open** (§6).
- **Annotations inside `M`** (J and case motives, exfalso types) are
  `¶`-normal. N reads them with propositions replaced by `⊤`, then
  coerces the result to the expected type as above.

## 5. Adequacy (what H needs)

For a valid (phase-0) crisp `a : A`, MLTT must prove
`δ_a : N_A(|a|).w ⊤` and `Id(⟦A⟧, N_A(|a|).v δ_a, ⟦a⟧)`, where `|a|` is
the `¶`-normal form of `a`. The proof is by induction on the phase-0
normal form of `a`, which keeps proofs:
- obligations `need P` are discharged by the readback of the proof that
  `a` has at that position;
- `need ⊥` occurs only under a genuine proof of `⊥`;
- the values differ from `⟦a⟧` only in annotations and proofs, which is
  uniformity again.

## 6. Status and open points

1. **WP1 and WP2 merge.** The uniformity path `U(n, n')` is used
   *inside* N, at conversion points. So N is natural only if U
   commutes with substitution. U should therefore be a compositional
   translation (binary parametricity on the common skeleton, relations
   = Id), not a proof by cases. The commutation of a parametricity
   translation with substitution is standard.
2. **Param-Irr at neutral `F`.** Under `¶`, a term of type `El(F a)`
   may be used at `El(F b)`, where `F : Param(I)` is a variable with
   stand-in `F' : I → U`. There is no MLTT map `El(F' a) → El(F' b)`,
   and an obligation cannot be `Id(a, b)`, which is not an SProp.
   Candidates:
   - (a) **Coercion-carrying stand-in.** Read `Param(I)` as
     `Σ(F : I → U). Π(i j : I). El(F i) → L El(F j)`. For `λi.T` the
     coercions are the structural `coe` along `T`; Param-β holds through
     the first projection. N would have to insert `F.2 a b` at *every*
     use at `El(F −)`, including `a ≡ b`, so that substitution `b := a`
     does not remove a coercion on one side only. After `F := λi.T` that
     becomes `coe_{T[a]→T[b]}` everywhere, so N needs coercions at every
     neutral (coercion everywhere). That in turn needs the coherence
     `coe_{X→Y}(N_X v) ≡ N_Y v` judgementally, and double coercions to
     compose judgementally. This does not look true for neutral `F`.
   - (b) **Erased-layer readback.** Read box bodies through the erased
     layer of the structural model (paper §"structural model"), where
     Param-Irr, Prop-Collapse and shape transparency hold strictly.
     Coerce from the erased layer to `L⟦A⟧` once, at the box. The
     erased layer is a model, so it commutes with substitution. The
     cost is that every variable needs an erased component linked to its
     stand-in. For an MLTT variable of type `U` that is the §25.2
     obstruction (a code cannot be inspected to build its erased form),
     unless the erased layer of `𝕋` is `U` itself with trivial layers.
     To check in `Translation.v`.
   
   This is the hardest open point of WP1.
3. **Floating obligations out of λ** (§4).
   - **The danger.** `box (λx. unbox (k x))` with `k : B → ○C` has
     definedness `Π x. (k' x).w ⊤`. After `k := λx. box (t x)` this is
     `Π x. ⊤`, which is not `⊤` in Ω, and `η (λx. t x)` has `⊤`.
   - **Resolution, if normal forms are η-long.** N floats at *every* λ,
     even when the body has no obligations, and a neutral of Π-type
     never sits in checking position (it is η-expanded to `λx. f x`).
     Then both sides of the substitution go through the same floating
     step: the reduct `λx. t x` is still a λ, and floats to
     `Π x. (η (t x)).w ⊤ ≡ Π x. ⊤`. The same goes for Σ (pairs) and
     unit.
   - Adequacy is unaffected: `Π x. ⊤` is provable, and H uses the J of
     §2, which never compares definedness.
4. **Normal-form grammar.** Confirm that `¶`-terms in phase-0 normal
   forms of phase-0 types occur only as box bodies and inside
   annotations (§3).
5. **Isolation check.** The readback refutes `isProp(○A)` (it has
   `η` injective). So SepTT must not prove `Π(u v : ○A). Id(u, v)`,
   which the groupoid and setoid models validate. Paths in `○A` in
   SepTT come from refl, J, ap and funext, all of which have MLTT
   counterparts in `L A`. No rule makes `○A` a proposition. So this is
   consistent, but it should be recorded: **SepTT does not prove that
   `○A` is a proposition**, and the readback is the model that shows
   it.

## 7. Coe-Irr on loops forces readback up to Id (9 Dec 2026)

**The derived rule.** For a shape-constant family `P` and a *loop*
`e : Id(T, a, a)`, SepTT has `coe_P(e, v) ≡ v` at phase 0:
- Coe-Irr gives it under `🔒♯, ¶`;
- Eq-Contracted♯ and Eq-Structural remove the lock and the phase;
- both sides have the type `P[a]` at phase 0.

This is the paper's "transport along a loop in such a family is the
identity".

**Why judgemental readback fails.** Take `F : Param(I)` λ-bound, a
loop `e₀ : Id(I, a, a)`, and `v, w : El(F a)`.
- The type `Id(El(F b), coe_{El(F−)}(e, v), w)` over `(b, e)` can be
  passed as a motive or a family to an MLTT variable of rank 2, e.g.
  `h : Π(X:𝕋)(x:X)(P : X → 𝕋). El(P x) → Bool` at
  `X := Σ(b:I). Id(I, a, b)` and `x := (a, e₀)`.
- Its fourth argument has the normal type `Id(El(F a), v, w)`, because
  `coe` on the loop `e₀` is `v`.
- Read type-directedly against `P' x'`, it must inhabit
  `Id(El(F' a), tr(F', e₀', v'), w')`.

With `Param(I) ↦ I → U`, MLTT has no path `tr(F', e₀', v') = v'` for a
variable `F'`.
- **Carrier-plus-validity stand-ins fail too.** With
  `Param(I) ↦ Σ(S:U). I → S → Ω`, loops act only on proofs, but
  Param-β `El((λi.T) a) ≡ El(T[a])` would need
  `Σ(x:S_T). V_T a x ≡ ⟦T[a]⟧`. That fails, and fails even up to Id
  without univalence when `T[a]` passes `a` through an annotation into
  an opaque `G : 𝕋 → 𝕋` (§25.2 again).
- **Validity tests fail.** "Read `coe` as `v` when the endpoints are
  equal" is not natural.

**This does not threaten conservativity.** For a concrete
shape-constant MLTT family `T`, MLTT + funext proves loop-triviality.
- Uniformity gives `w(i, j) : Id(T i, T j)`, or `Id(c i, c j)` for the
  relevant terms through which `i` enters.
- `apd` of `w(i, −)` along a loop `e` then gives `ap_c(e) = refl`.
- So transport along `e` is the identity up to Id.

Param can be applied only to concrete families in the end. A variable
`T : I → U` is not shape-constant.

**Consequence: the readback must be up to Id.** Read `Param(I)` as
```
Σ(F : I → U). Π(a : I)(e : Id(I, a, a))(v : El(F a)). Id(tr(F, e, v), v)
```
For `λi.T`, the second component is the uniformity-derived proof above.
Then readback produces, for a normal form `t : T`, a term `t' : X` and a
path `Id_U(X, ⟦T⟧)`, and transports at each mismatch.
- **Coherence.** For *inhabitation* coherence between different paths
  should never be needed. Every mismatch needs only *some* path, and
  `ap` supplies paths for dependent types. This is unlike Oury's
  ETT→ITT translation, whose source proves UIP; SepTT does not (WP0).
  Still to check.
- **WP1 and WP2 are one construction.** It is a propositional
  interpretation of SepTT normal forms in MLTT + funext, in which
  SepTT's extra judgemental equalities become MLTT paths:
  - annotations: uniformity;
  - Coe-Irr on loops: the Param witness, or uniformity for concrete
    families;
  - H: the J of §2 plus adequacy;
  - Eq-Contracted: uniformity.

**Next.** Test the up-to-Id interpretation on a toy fragment, rule by
rule. The fragment is MLTT (Π, Σ, Id, U, Ω) + `¶` with Prop-Collapse +
`○` + `♭` + H, then `Param` with Coe. The open questions are where
dependent types under `¶` need terms of `¶`-types inside types, and
whether `L` and the boundary coercions survive the up-to-Id reading.

## 8. Revised shape of the construction (9 Dec 2026)

Two observations change the plan of `conservative-model.md` §30.

**(1) At phase 0, conversion never needs proofs of propositions.**
Prop-Collapse holds only under `¶`, and `¶`-equal *types* are not equal
at phase 0: there is no type-level Eq-Contracted. So at phase 0, a
conversion `T ≡ T'` used in a derivation differs only in:
- terms embedded in the types, equal by Eq-Contracted. On N-terms these
  are related by uniformity paths, which are relevant `Id` paths, not
  proofs;
- exotic terms embedded in the types. Boxes are read from their
  `¶`-normal forms, so `¶`-equal boxes have *identical* readbacks;
- `coe` on loops, by the Param witness or uniformity (§7).

So phase-0 readback needs transports along *paths*, never proofs of
positive propositions. Obligations (`need P`) arise only inside boxes.

**(2) Phase-0 normalisation is not needed.** Readback is up to Id
anyway (§7), so phase 0 can be translated compositionally from
derivations, inserting a transport at each conversion, as in
Hofmann's and Oury's translations. Only box bodies need canonical
forms, and `¶`-normal forms already exist (`CNf.v`, `CFund*.v`).
- `⟦box M⟧ := N_A(|M|_¶)`.
- `⟦unbox u⟧` under `¶`, and `¶`-terms in general, appear only inside N.

**The link between the two: adequacy.** A phase-0 term `t` can occur
inside a box body. Then N reads `|t|_¶` while the rest of the
derivation uses `⟦t⟧`. Adequacy is the bridge, and must hold for every
phase-0 term `t : B`, not only for H:
```
δ_t : N_B(|t|_¶).w ⊤    and    Id(⟦B⟧, N_B(|t|_¶).v δ_t, ⟦t⟧)
```
It is needed wherever a box body is checked against a phase-0 type
that mentions a phase-0 term `u₀`, while the body synthesises a type
mentioning a `¶`-term `u ≡_¶ u₀`. Then `N(u) ≡ N(u₀)`, and adequacy for
`u₀` gives the path used to coerce. Expected types inside box bodies
are always phase-0: they come from the box's type and from variables'
declared types. So adequacy for phase-0 terms is enough.

**Coherence.** For inhabitation, each conversion needs some path, and
`ap` gives paths for dependent types, so no coherence between different
paths should be needed (§7). This is the main thing to check in a
write-up. Oury's translation needs UIP because ETT proves UIP; SepTT
does not (WP0).

**Revised work packages.**
- **WP1′ (paper).**
  - Define `⟦−⟧` on derivations at phase 0 and `N` on `¶`-normal forms.
  - Prove adequacy and the conversion cases: Eq-Contracted via
    uniformity, Coe-Irr on loops, H, `○`-β/η, `♭`/`♯` rules, Param-β.
  - Check coherence on the examples.
- **WP2.** Uniformity as a compositional translation (`uniformity.md`).
- **WP3** (phase-0 normalisation) is dropped.
- **WP4 (Coq).** The translation of WP1′, reusing the existing target
  syntax and the phase-c normal forms.

## 9. ∀, ∃ and the readback as a graph model (9 Dec 2026)

**∀ and ∃ over general shape-constant families.** §28.4's "pushed"
stand-ins cover families in which `i` occurs only in propositions.
Shape-constancy also allows `i` in:
- annotations of embedded terms, e.g. `T(i) := El(G(J_{Σ(z:Bool).El(P i)}(d, p)))`;
- arguments of `Param` families.

So `T(a)` and `T(b)` are *different* MLTT types, connected by a
uniformity path `w(a, b) : Id_U(⟦T(a)⟧, ⟦T(b)⟧)` (`uniformity.md`).
Candidates:
- **∀(i:I).T ↦ uniform functions,**
  `Σ(f : Π i. ⟦T(i)⟧). Π i j. Id(tr_{w(i,j)}(f i), f j)`.
  - `Λi.t ↦ (λi. ⟦t⟧, λ i j. t^r(i, j))`;
  - `u•a ↦ u.1 a`;
  - ∀-η holds judgementally (the relational part of `Λi. u•i` is
    `u.2`);
  - ∀-Irr (`u•a ≡ u•b` when `T(a) ≡ T(b)`) holds up to `u.2 a b` and
    `w(a, b) = refl`.
- **∃(i:I).T ↦ spread elements,** `pack(a, t) ↦ λi. tr_{w(a,i)}(t)`.
  - ∃-Irr, transferred to phase 0 by Eq-Contracted♯, equates
    `pack(a, t)` and `pack(b, t)`. Their readbacks are Id-equal iff
    `w(b, i) · w(a, b) = w(a, i)`.

**New obligation: coherence of uniformity paths.** For leaf-variants
`T(a), T(b), T(c)`:
- `w(b, c) · w(a, b) = w(a, c)`;
- `w(a, a) = refl`.

The second is identity extension. The first should follow because the
translation never inspects leaves (it puts `⊤` there), so `w` is one
term `W[P a, P b]`, and a *ternary* version of the translation gives the
composite. To check. It is the only place so far where
paths-between-paths appear.

**The emerging picture.** The readback interprets each SepTT type as:
- an MLTT type (its stand-in);
- a heterogeneous relation between leaf-variants (the uniformity
  relation);
- `Id` on the diagonal (identity extension).

Each term is interpreted as a value together with its relational
witness. This is a reflexive-graph (binary parametricity) model of
SepTT inside MLTT + SProp + funext:
- the phase is read through `L` on box bodies;
- MLTT types are interpreted by themselves, with `Id`.

It is the §28 picture in a different form: the graph structure plays
the role of `S` (structure, with leaf-variants as the "raw" variation),
and MLTT with `Id` plays the role of `T`. The universe condition of
§28.3 does not arise, because exotic codes are interpreted by stand-ins
(`L A`, uniform functions) and not by faithful copies.

**Open, in order of risk.**
1. Coherence of uniformity paths (above).
2. `Param(I)` stand-in with loop-triviality witness (§7) as part of the
   graph structure: `Param(I) ↦` families with a relation between
   `El(F a)` and `El(F b)` that is `Id` when `a ≡ b`. This is the same
   shape as ∀'s uniform functions, one level up.
3. Adequacy (§8), and H through the relation (`Id(♭○A₁, …)` against
   `Id(♭○A₂, …)` for leaf-variants `A₁`, `A₂`).

## 10. Param via coherent transports, and why coherence should not need UIP

**Param(I).** Read `Param(I)` as a family with transports that ignore
paths:
```
Σ(F : I → U)(c : Π a b. El(F a) → El(F b)).
  (Π a x. Id(c a a x, x)) × (Π a b d x. Id(c b d (c a b x), c a d x))
```
- `λi.T ↦ (λi. ⟦T(i)⟧, λ a b. tr_{w(a,b)}, …)`. The two witnesses come
  from identity extension and composition coherence of uniformity paths
  (§9).
- `coe_{El(F−)}(e, v) ↦ c a b v`. Coe never reads its path, which is
  what Coe-Irr says.
  - Coe-β and loop-triviality hold up to the first witness.
  - SepTT's `Id(tr_J(e, v), coe(e, v))`, by J, holds in MLTT by J and
    the first witness.
- **Param-Irr under `¶`** (conversion `El(F a) ⇝ El(F b)` in a box body)
  is coerced by `c a b`. That is total, so it adds no obligation.
  - Substituting `b := a` leaves `c a a x` on one side and `x` on the
    other.
  - These are equal up to the witness, with the same definedness, so
    the two `L`-elements are Id-equal: refl on `w`, funext on `v`.
- **Concrete shape-constant families** `P` use `tr_{w_P(a,b)}` in the
  same way.

This is descent data for `I → ‖I‖`, truncated at the first coherence.

**Coherence, compared with Oury's ETT→ITT translation.** That
translation needs UIP (and K) because ETT equates any two proofs of
`Id(a, b)`, so the translation must equate their images. Here, the
source equalities between *paths* are only:
- `H`-β (`H(refl) ≡ refl`), which holds by J-β on the readback;
- `coe` on loops at Id-families;
- uniformity at Id types;
- Eq-Contracted on paths whose subterms differ only in leaves or in box
  bodies.

Each has a canonical witness: a homotopy (`c a a ~ id`), a uniformity
path, or a box readback that is literally the same. MLTT proves
**naturality of homotopies** by J. That gives the 2-paths needed when
such a witness acts on a path, e.g. `ap_{c a a}(p)` conjugated by the
witness is `p`. So higher coherences should follow from naturality
rather than be assumed. SepTT itself proves no UIP (WP0), which is
consistent with this.

**Status of WP1′.** The design is complete at the level of stand-ins
and witnesses. What remains is a careful write-up of the translation:
- on derivations at phase 0;
- N on `¶`-normal forms;
- adequacy;

with the induction hypothesis "SepTT-equal types have readbacks joined
by a path, and SepTT-equal terms have readbacks joined by a path over
it". Then a rule-by-rule check, with these cases first:
- H;
- Eq-Contracted on exotic terms;
- Coe-Irr;
- ∃-Irr through Eq-Contracted♯;
- Param-Irr in box bodies.

## 11. Independent review: four obstructions (9 Dec 2026)

An adversarial review of §1–§10 and of `readback-translation.md` found
the following. None of them is a derivation, in SepTT, of an MLTT
statement that MLTT + SProp + funext lacks. All of them break the
readback method.

1. **○-Cong reaches phase 0 (`cong_open`).** The code `○A ≡ ○A'` holds
   at phase 0 whenever `A ≅ A'` under `¶`. So
   `refl : Id(𝕋₀, ○(Bool×El ⊥), ○(Bool×El ⊤))`, and λ-bound codes bring
   this back by β: `(λX. ○X)(Bool×El ⊥)`. The stand-in of `λX. ○X` must
   be an MLTT function `O : U → U` with
   `Id_U(O(Bool×⊥), O(Bool×⊤))`. Without univalence, an MLTT-definable
   `O` cannot inspect its argument, so it is essentially constant.
   But H needs `♭○X` to separate the crisp points of `X`, also for a
   crisp *variable* `X` that comes from `let X♭ := y` with `y : ♭𝕋₀`
   λ-bound under a rank-2 MLTT variable.
   - §6.2 of `readback-translation.md` (shape reading) only moves the
     problem: a variable code has no computable shape.
   - It also brings back propositions in *term* position (`k(○(Bool×El P))`
     is SepTT-equal to `k(○(Bool×El Q))`). So the update in
     `uniformity.md` is wrong for terms that mention `○`, and
     uniformity needs conditional relations again.
2. **Obligations are not natural under instantiation of a type
   variable.** `(λX. λx:El X. box x)(Σ(z:Bool).El P)` against
   `λx. box x` at `Σ(z:Bool).El P` gives definedness `R x` against
   `Σ(_:P). R x`, and identifying them is propext. A stuck J whose
   motive ranges over `Y : 𝕋₀` keeps this in normal forms. MLTT
   variables `X : U` cannot carry coercions. `∀`-instantiation under
   the lock causes the same problem.
3. **Shape-constant families with varying propositions.** The paper's
   `Vec_A` is one, as is `plam b. Σ(_:𝟏). ●Id(Bool, b, true)`. For such
   families the path-ignoring transports of §10 do not exist, since
   they would map an inhabited type to an empty one. And
   `w(a,b) : Id_U(⟦T a⟧, ⟦T b⟧)` fails (`Id_U(⊤, ⊥)`). Repairing with
   `‖Id(a,b)‖` obligations brings back propext under substitution.
4. **`letbox` on `●I` into relevant motives with ∀/Param-uniform
   bodies**, e.g. `(u•x)(v•x) : Bool` from `s : ●I`. The body is
   constant, but its value needs uniform data at an index that only a
   squash provides. `nfC` erases the ∀-index.

Further points:
- boxes are compared under `🔒♯, ¶`, not `¶`;
- adequacy for every phase-0 term is WP3 in another place;
- coherence of `coe` along different families with equal endpoints.

The review confirms:
- H via J (§2), with no propext and no UIP;
- loop transport via `apd`;
- that no derivation of `isProp(○A)` is visible;
- floating at λ for η-long forms.

**Diagnosis.** Items 1 and 2 are not specific to this readback. Any
method that interprets MLTT's `U` by MLTT's `U` must give each exotic
code an MLTT code as its shadow. Gluing along the inclusion of MLTT
syntax, and §28 step 3, are both of this kind. The shadow of `λX. ○X` must then be
Prop-Collapse-invariant (○-Cong), hence constant, and must still
separate crisp points (H). So:
- **(a)** either the conservativity proof must interpret `U`
  non-standardly and deal with higher-rank quantification over the
  extra codes semantically;
- **(b)** or a rule changes. ○-Cong is the obvious candidate: without
  it, `○A` is compared as a code, and item 1 disappears. Items 2–4 do
  not depend on ○-Cong;
- **(c)** or the theorem is restricted.

No counterexample to conservativity itself has been found. Every
H-based separation needs crispness, which MLTT statements cannot
express.

## 12. Answers on Open-Cong and propext, and the change of direction (9 Dec 2026)

**Open-Cong is unlike the other congruences.**
- **It is the only rule that turns a type equality under `¶` into a
  code (term) equality.** Every other type-level congruence concludes a
  type equality. Code equalities otherwise come only from code
  equalities, and Prop-Collapse is a type equality only.
- **It is load-bearing in the metatheory.** It makes type equality at
  phase 0 coincide with code equality, so phase 0 needs no type
  relation of its own (`ghost-free.md`). Uses:
  - `f_openformC` (the phase-c validity of the code `○A` goes through
    the shape of `A`);
  - `STEscape.v` (`○○A ≅ ○A`, `○♭A ≅ ○A`, `○(∀i.T) ≅ ○T[a]`);
  - `DeclAdm.v`;
  - the paper's "`○` depends only on shape" and `box a ≡ a : ○B`.
- **It holds in the groupoid model, paths included.** The code `○A` is
  the raw category of `A` with every point and path valid. Types that
  are equal under `¶` have the same raw category and the same raw
  action on paths. So `○A` and `○A'` are equal codes, and they also act
  the same on context paths. This is unlike the ghost rules of §26:
  - here the collapsed propositions sit where they contribute nothing
    (propositions have no raw paths, and `○` makes validity total);
  - there the collapse reached a relevant term's action on paths.
- **So the obstruction of §11.1 is to the readback, not to SepTT.**
  Open-Cong stays.

**Propext.**
- **Funext is needed by the statement.** SepTT proves `Id(f, g)` for
  MLTT terms `f`, `g` that MLTT cannot identify without funext (paper
  f/g).
- **The analogue for propext** would be SepTT proving `Id_Ω(P, Q)` for
  MLTT propositions that MLTT cannot identify. SepTT identifies prop
  codes only through annotation differences in embedded terms. Those
  are bridged by uniformity paths (funext) and `ap`. No instance is
  known.
- **So propext is not needed by the statement as far as we know.** In
  §1–§11 it came from the stand-in (definedness predicates compared as
  elements of Ω), which is an artefact.
- **A shape-plus-validity reading would compare validity predicates
  `S → Ω`.** Extensional equality of those is funext *plus* propext, for
  the same reason funext is needed for functions. So propext could be
  convenient for a model-following proof, without being needed by the
  theorem.

**Change of direction.** §9–§10 read a shape-constant family `T(i)` as
separate MLTT types `⟦T(a)⟧` joined by transports. That contradicts
what shape-constancy means. The readback must follow the models
(paper's structural and setoid models; `groupoid-model.md`; §28):
- a type is a **shape** (raw structure) together with **validity**;
- a shape-constant family is *one* shape with a varying validity
  predicate;
- `coe` is the identity on the shape;
- `∀` and `∃` are intersection and union of validity on the shared
  shape;
- `Param(I)` is a shape together with a family of validity
  predicates;
- `○A` is the shape of `A` with total validity, which makes Open-Cong
  hold by construction;
- `♭` keeps the shape with structural identity, and H is structural.

The open problem moves to relating an MLTT type `A`, read as itself,
to its split reading `(S_A, V_A)`, uniformly enough for higher-rank
quantification over `U`.

The working idea is to separate the two places where `○` is used:
- **Non-crisp `○`** (λ-bound codes, the setting of §11.1) never needs
  to separate points. There `○ ↦ 1`, which is constant, so Open-Cong
  holds trivially.
- **Crisp codes** (from `let X♭ := y`) can carry their shape and an
  embedding as part of the stand-in of `♭𝕋`. Then `♭○X ↦ S_X`, and H
  becomes shape-injectivity on valid elements, which is a component of
  the stand-in.

The subtle points are:
- `♯`, under whose lock ordinary variables are crisp-usable. Candidate:
  the content of `♯in` is discarded in ordinary readback, since `sel`
  needs a crisp argument;
- maps from shapes back to valid elements at negative propositions,
  which is where partiality appeared before.

## 13. Second design: ordinary reading plus a crisp displayed layer (9 Dec 2026)

Two readings of every term.

**Ordinary reading `⟦t⟧`.** MLTT types are read as themselves. Exotic
formers are read as follows:
- **`○A ↦ 1`**, `box M ↦ tt`. Terms under `¶` are read in a context with
  `k : ⊥`, and every `¶`-only conversion becomes an exfalso cast. Under
  `k : ⊥` any two terms are Id-equal, so naturality is free there. The
  code `○A` is the unit code whatever `A` is, so Open-Cong holds
  trivially. In particular `λX. ○X ↦ λ_. 1`, which resolves §11.1. No
  proposition then reaches a term position through `○`, so uniformity
  needs no conditional relations after all.
- **`♯A ↦ 1`**, `♯in a ↦ tt`. `sel` needs a crisp argument, so it is read
  in the crisp layer. So the content of `♯in` is never needed in the
  ordinary reading. In particular, an ordinary variable that is used
  crisply under `🔒♯` never needs a crisp stand-in. That is the `♯`
  problem of §1.2, resolved.
- **`♭A ↦ Σ(x : ⟦A⟧). Disp_A x`.** That is, ordinary data together with
  its crisp displayed data (below). The counit is `fst`.
- **Shape-constant structure by *pushing*,** as in the hyperdoctrine
  (§28.4), with relational data for uniformity:
  - **`∀(i:I).T ↦ Σ(f : Π i. ⟦T i⟧). Π i j. R_T i j (f i) (f j)`.**
    `R_T i j : ⟦T i⟧ → ⟦T j⟧ → U` is defined by recursion on `T`. It is
    `Id` on subterms where `i` does not occur, which is a syntactic
    test and stable under substitution of other variables. It is `⊤` at
    propositions, structural at Π/Σ, transport along the uniformity
    path at neutrals that vary only in annotations, and `R_F` at
    `El(F i)`.
    - ∀-Irr at `T(a) ≡ T(b)` follows from `R_T a b ⇒ Id`, which holds
      because at phase 0 equal fibres have equal propositions.
    - `Λi.t ↦ (λi.⟦t⟧, t^R)`, where `t^R` is the uniformity translation
      with `i`-dependent propositions as leaves. This merges WP2 into
      the readback.
  - **`∃(i:I).T ↦` the pushed union.** Examples:
    - `∃(i).Σ(x:A).B ↦ Σ(x:A). ∃i.B` for `i`-free `A`;
    - `∃(i).El P(i) ↦ ‖Σ i. P i‖`;
    - `∃(i).El X ↦ ‖I‖ × El X` for `i`-free `X`. This remembers `‖I‖`
      (review item 3);
    - neutrals that vary only in annotations go to their
      `⊤`-annotation representative, through uniformity.
  - **`Param(I) ↦ Σ(F : I → U). Struct_I(F)`.** `Struct` packages what
    pushing needs at `El(F −)`: `R_F`, the pushed `∀` and `∃` types with
    `ev`, `pack`, `incl : ‖I‖ → A∀ → E∃`, and loop-triviality.
    - For `λi.T` every component is the structural one for `T`.
    - Param-β holds judgementally on the first component.
  - **`coe` is structural:** proofs are transported along `e`, and
    annotation-varying neutrals along uniformity paths. Coe-Irr on
    loops holds by identity extension (up to Id).
- **Eliminators with a constancy premise** (`letbox` on `●`, `∃`-elim)
  use the internal partiality of §2. The `¶`-normal form of the body is
  free of the eliminated variable. Its `L`-reading is used only to
  *extract a value*, with definedness proofs obtained from the squashed
  data. `L`-elements never occur in types, so the propext problem of
  §11.2 does not arise.

**Crisp displayed layer `Disp_A : ⟦A⟧ → U`** (unary-parametricity
style). A crisp term gets its ordinary reading and a displayed
witness. Crisp variables carry both.
- **`Disp_{○A}(tt) := S_A`**, the phase-c shape of `A`: the erased and
  contracted layers of the structural model, which are pointed.
  - `(box M)♭ ↦ (tt, phase-c reading of M)`. The phase-c reading is
    compositional (it is the structural model), so it is natural.
  - Phase-c shapes collapse propositions in types, so Open-Cong holds
    in the crisp layer too.
  - Code-terms keep their propositions in the contracted layer, so
    `(box P)♭ ≠ (box Q)♭` as required.
- **`Disp_𝕋(X)`** is the crisp structure of a code:
  - its shape `S_X`;
  - `Disp_{El X}`;
  - a link `R_X : Π x. Disp x → S_X → U` that is **injective on valid
    elements**.
  
  Only *crisp* code variables need this. They come from `let X♭ := y`,
  and their stand-in is our choice. Ordinary code variables never occur
  crisply: under `🔒♭` they are hidden, and under `🔒♯` the content is
  discarded.
- **H.** It maps a path in `S_A` between the shapes of valid `a`, `b`
  to a path in `♭A`, by injectivity of the link. That is:
  - funext at Π, with negative propositions handled by irrelevance;
  - Id at code shapes, whose contracted layer is faithful;
  - the stand-in's component at crisp code variables.

**What this fixes from §11.**
- 1: Open-Cong is trivial in the ordinary reading and holds by shape
  in the crisp layer.
- 2: no `L` in types.
- 3: pushing with `R`, not path-ignoring transports.
- 4: `incl` in `Struct`. The review's example `(u•x)(v•x)` reads as
  `u'_pushed (incl |s| v')`.

**Open.**
- (a) Pushing for families where `i` occurs inside a Π *domain* (∀ over
  a function space with a varying domain becomes a function from a
  union). Check it against ∀/∃ formation, β and η.
- (b) The phase-c reading inside the crisp layer uses the structural
  model's `E`/`C` translation of crisp terms. The link between `⟦a⟧`
  and that reading for valid `a` is adequacy again, now against an
  *existing* compositional translation (`Translation.v`).
- (c) Write out `Struct_I`, and check Param-Irr, Param-β and coe on it.
- (d) Coherence of uniformity paths (§9), still unproved.

## 14. Shape-constant structure by leaf abstraction (9 Dec 2026)

This replaces the pushing and `R_T` of §13 for `∀`, `∃`, `coe` and
`Param`.

**Leaves.** In a shape-constant family `T(i)`, write
`T(i) = T̂[ℓ⃗(i)]`. Here `ℓ⃗(i)` are the maximal subterms of `T`
containing `i`. Each is in a shape-irrelevant position:
- a proposition (a term of Ω);
- a code passed to `El` as an argument of a Param family (`F i`);
- a neutral code that varies only in annotations;
- a ∀-instantiation `f•i`.

`T̂[L⃗]` is the family with the leaves abstracted. Leaves under binders
are abstracted together with those binders (`λx. R i x : El(Q i) → Ω`),
so the leaf variables form a telescope. `i` itself is never a leaf in a
relevant position, since `T` would then not be shape-constant (for
example, `Id(I, i, a)` is not).

**Readings.**
- `∀(i:I).T ↦ Π(L⃗ : Λ). ‖Σ i. Id(L⃗, ℓ⃗ i)‖ → ⟦T̂[L⃗]⟧`, where `Λ` is
  the telescope of leaf types.
  - `u•a ↦ u' (ℓ⃗ a) |a, refl|`;
  - ∀-Irr: `u•a ≡ u•b` whenever `ℓ⃗ a ≡ ℓ⃗ b`, which is what
    `T(a) ≡ T(b)` at phase 0 means. This holds *judgementally* (with
    `ap` along uniformity paths for annotation-varying leaves);
  - `Λi.t ↦ λL⃗ s. t̂[L⃗]`, where the `i`-occurrences of `t` are
    shape-irrelevant (∀-Irr makes `t(i)` and `t(j)` equal under `🔒♯, ¶`)
    and are replaced by leaf variables. Proofs come from `s` by
    `‖−‖`-elimination into SProp.
- `∃(i:I).T ↦ Σ(L⃗ : Λ). ⟦T̂[L⃗]⟧ × ‖Σ i. Id(L⃗, ℓ⃗ i)‖`.
  - `pack(a, t) ↦ (ℓ⃗ a, ⟦t⟧, |a, refl|)`;
  - ∃-Irr: `pack(a,t) ≡ pack(b,t)` whenever `ℓ⃗ a ≡ ℓ⃗ b`. This holds
    judgementally and remembers `‖I‖` (review §11.3);
  - `∃`-elim with a constant body `c(i, x)`: `ĉ[L⃗]` applied to `x`, with
    proofs from the squash.
- `Param(I) ↦ Σ(F : I → U). LoopTriv(F)`, where
  `LoopTriv(F) := Π a (e : Id(a,a)) (v : El(F a)). Id(tr_F(e, v), v)`.
  - `F a` is a code leaf, so `∀`/`∃` over `El(F i)` need nothing more
    from the stand-in.
  - For `λi.T`, `LoopTriv` is proved through the leaves:
    - transport along a loop in prop leaves is the identity by
      irrelevance;
    - in code leaves it is the identity by their own `LoopTriv`;
    - in annotation-varying leaves it is the identity by uniformity
      and `apd` (§7).
  - Param-β holds judgementally.
- `coe_P(e, v) ↦` transport in `P̂` along `ap_{ℓ⃗}(e)`, the image of `e`
  in leaf space. Coe-Irr on loops follows from loop-triviality in leaf
  space (as above).

**Naturality.** Leaves are determined syntactically, as maximal
`i`-containing subterms. That is stable under substituting `i`-free
terms for other variables. Instantiating `i := a` is handled by the
readings themselves, through `ℓ⃗ a`. The earlier objection to
abstracting leaves (`uniformity.md` §3.4, "occurrences may be required
equal") does not bite. Each leaf is used as a type or a code, and
binders are telescoped.

**What this needs from WP2.** Uniformity paths for annotation-varying
leaves, and their loop-triviality via `apd`. Coherence of those paths
(§9) is needed only where two such paths must agree. With leaf
abstraction, ∀-Irr and ∃-Irr are judgemental for prop and code leaves,
so coherence is confined to annotation-varying neutrals.

## 15. The crisp layer as a logical relation with the structural model (9 Dec 2026)

**Crisp layer.** For each type `A`, the crisp layer is a relation
```
R_A : ⟦A⟧ → ⟦A⟧_c → U
```
between the ordinary reading and the phase-c reading `⟦A⟧_c` (the
erased and contracted layers of `Translation.v`). Crisp terms carry the
three pieces `(⟦a⟧, ⟦a⟧_c, ρ_a : R_A ⟦a⟧ ⟦a⟧_c)`. Crisp variables carry
all three. Compound crisp terms get `ρ` from a fundamental lemma, which
is adequacy (§8) restated as a logical relation against an *existing*
compositional translation.

**H needs only that `R_A` is injective on its first argument:**
`R_A x s → R_A y s → Id(x, y)`.
- **Propositions.** `⟦P⟧_c` is trivial, and Id on proofs holds by
  irrelevance.
- **Π.** `R(f, s) := Π x s_x. R x s_x → R (f x) (s s_x)`. Injective by
  funext, provided every valid `x` has *some* shape `s_x`.
  - At a proposition domain `El P`, the shape is `⋆`.
  - Variables get their shape from their stand-in.
- **Σ, sums, Id.** Componentwise.
- **Codes.** Phase c compares code-*terms* without collapse, so the
  shape of a code must keep it faithfully. Take
  `⟦𝕋⟧_c := Σ(X : U). CrispStruct(X)` and `R_𝕋(X, (X', σ)) := Id_U(X, X')`.
  This is injective by `ap fst`.
  - `CrispStruct(X)` packages the collapsed shape `S_X`, with error
    point, and `R_{El X} : El X → S_X → U`, injective.
  - For constructed codes it is computed structurally. For crisp code
    variables it comes from the stand-in.
  - So `(box c)♭ : ♭○𝕋 ↦ (⟦c⟧, structure of c)`, and `El(unbox z)`
    under `¶` gets its shape from `z`'s structure.
- **Annotation representatives.** The phase-c reading puts `⊤` in
  annotations, so `R` at a code compares `⟦c⟧` with the
  `⊤`-annotation reading `⟦c⟧_⊤` through the uniformity path. So
  `R_𝕋(X, (X', σ)) := Id_U(X, X')`, with `ρ_c` built from the
  uniformity path `⟦c⟧ = ⟦c⟧_⊤`.

**H readback.**
```
H_{a,b}(e) ↦ inj_A(ρ_a, ρ_b ∘ (transport along ⟦e⟧))
```
Here `⟦e⟧ : Id(⟦A⟧_c, ⟦a⟧_c, ⟦b⟧_c)`, because `♭○A ↦ Σ(_:1). S_A` and
`S_A = ⟦A⟧_c`. Compared with §2, there is no partiality and no J
argument; injectivity does the work.

**Why ordinary code variables never need `CrispStruct`.** `⟦𝕋⟧_c` is
needed only for crisp code-terms. Their free variables are crisp,
because ordinary ones are hidden under `🔒♭` and discarded under
`🔒♯` (§13). So `CrispStruct` is demanded only of crisp variables,
whose stand-ins we choose, and of constructed codes.

**Problem found while writing §15: totality of shapes.** The
injectivity of `R_A` at Π uses "every ordinary `x` of the domain has
some shape `s_x`".
- **Where it works.** It holds at proposition domains, where the shape
  is `⋆`. It holds at crisp variables, through their stand-ins.
- **Where it fails.** It fails constructively for ordinary `x` of a
  type with a *negative* proposition, e.g. `x : El P → Bool`. Its shape
  is a function `1 → Bool`, whose value is `x π`, and that needs a proof
  of `P`. When `P` is false any shape relates to `x`. Choosing one would
  need a case split on `P`.
- **Consequence for H.** H at `A := (El P → Bool) → Bool` needs: from a
  path between the phase-c readings of crisp `a, b : A`, a path
  `⟦a⟧ = ⟦b⟧`.
  - By funext this needs `⟦a⟧ x = ⟦b⟧ x` for arbitrary ordinary `x`.
  - That follows from `¬¬(P ∨ ¬P)` when the final codomain has decidable
    equality (Bool).
  - It does not follow in general, e.g. for codomain `U`.
- **Why the models escape this.** The structural and groupoid models
  never meet it, because there every value carries its raw part
  compositionally. The MLTT reading of an ordinary variable has no raw
  part.

This is the remaining hard point of the crisp layer. Candidates:
- shapes as partial (`L`-valued) functions of ordinary values, used
  only inside the H readback;
- a Kripke structure over propositions;
- or a restriction of H. The last is a SepTT design question.

## 16. Second review, of §12–§13 (9 Dec 2026)

**Fine:**
- `○ ↦ 1` and `♯ ↦ 1` in the ordinary reading;
- crisp variables bound by `let` on scrutinees that depend on ordinary
  data (compositional through `Σ(X). Disp X`);
- `Vec_A` and `plam b. Σ(_:𝟏). ●Id(Bool, b, true)`;
- concrete propositions in Π-domains of `∃`.

**Obstructions to §13, both addressed by §14 (leaf abstraction), which
the review did not yet cover:**
1. `Struct_I(F)` does not cover types built from a variable `F`. The
   cases are:
   - (a) `El(F i)` in negative position inside `∃`;
   - (b) reindexing `plam i. F(h i)`;
   - (c) mixed polarity, as in the paper's cons.
   
   Under leaf abstraction `F i` is a code leaf `L : U`. For (a):
   `s ↦ (L, g', w)` and `v•i ↦ v' L w`. For (c):
   `pack(k, (c•k) x) ↦ (L, c' L w x', w)`.
2. `R_T` defined by syntactic recursion is not natural: substituting a
   λ-bound `G` switches the neutral clause to the structural one. Under
   leaf abstraction the leaf is `M i`, the annotation-varying argument.
   Substituting `G` does not change the leaves.

**Needs care:**
3. **Eq-Structural's premise lives in `🔒♯Γ` without `¶`**, where
   ordinary variables are crisp-usable (`(x)♭`, H on ordinary `X`).
   Readback by following derivations would need `Disp` for ordinary
   variables.
   - *Escape:* do not follow equality derivations. Prove instead that
     SepTT-equal phase-0 terms have Id-equal readings, through CONV for
     the whole of SepTT. That is uniformity extended to exotic terms:
     `○`, `♯` are trivial; `Disp` components are phase-c readings,
     which are `¶`-invariant by construction.
4. **The crisp layer at `𝕋`.** `Disp_𝕋(X)` must carry a validity PER
   for `El X` (the full shape-plus-validity structure). This is
   possible because crisp stand-ins are ours to choose. Codes with
   `¶`-subterms need `need P` partiality in their phase-c readings.
5. **Extraction in `letbox` and `∃`-elim** needs the `¶`-normal-form
   reading to agree with `⟦b[a]⟧` (adequacy).
6. **Coherence:**
   - `w(b,c) · w(a,b) = w(a,c)`;
   - a second level of identity extension for nested ∀;
   - agreement of `R`/leaf paths with conversion paths.

**Not settled by the review: §15's totality problem.** The H readback at
`A := (El P → Bool) → U` needs, for an arbitrary ordinary
`x : El P → Bool`, a shape `s` with `x = λπ. s ⋆`.
- That holds when `P` is true (`λ⋆. x π`) and when `P` is false (any
  `s`), so it is `¬¬`-provable, but it is not MLTT-provable.
- **This is a gap in uniform readbacks, not evidence against
  conservativity.** For any *finite* configuration of crisp elements
  that a statement can force, MLTT can choose the witness type by
  hand. Example: for Open-Cong-identified `♭○A = ♭○A'` with elements
  `a, b : A` and `a', b' : A'`, use `Y := A × A'` with `y_a := (a, a')`.
- That suggests choosing stand-ins for `♭○`-codes per occurrence in a
  normal form, not uniformly.

## 17. Third review, of §14–§15, and what the three reviews show (9 Dec 2026)

**Obstructions to leaf abstraction:**
- **A. ∃-Irr equates packs across different leaves.** In context
  `Q : Bool → ℙ, π : Π b. El(Q b)`, at phase 0
  `pack(true, (★, π true)) ≡ pack(false, (★, π false))`, by ST-pack,
  Prop-Irr, Eq-Contracted♯ and Eq-Structural. Storing leaves then needs
  `Id_Ω(Q true, Q false)` (propext). With code leaves it needs
  `Id_U(F a, F b)` (`pack(a, g•a) ≡ pack(b, g•b)`).
- **B. `Λi.t` needs the internal leaves of `t`.** In
  `Λi.(u•i)(v•i) : ∀(i:I).Bool`, `T` has no leaves, so `t̂` cannot
  recover `F i` from the squash. The same failure occurs for ∃-elim and
  `letbox` (§11.4 unchanged).
- **C. The leaf telescope is not natural.** Substituting
  `F := plam j. Σ(_:𝟏).El(Q j)` changes it, from a code leaf to a prop
  leaf, and the two readings are different sets. Leaves are also only
  defined on normal forms.
- **D. Universe levels.** Abstracting a code leaf `L : U_n` lifts the
  reading to `U_{n+1}`.
- **E.** Paths inside `coe` must be part of the leaf.
- **F.** `LoopTriv` for `λi.T` fails when `T` has an Id-type over a
  type that is not a set. That needs descent data for `I → ‖I‖` at
  every level.

**The common cause, across §1–§17.** SepTT's shape-constant world
(`∃`, `∀`, `Param` over abstract families) and `♭○` at types with
negative propositions behave like **quotients**:
- an element is a shape, and validity is a PER on shapes;
- ordinary `El P → Bool` is the quotient of `1 → Bool` by
  `s ~ s' ⇔ (P → s = s')`, not a subset of it (§15's totality problem);
- `∃` is an image, that is, a quotient of `Σ`.

When MLTT types are read as themselves, every exotic construction must
be read by an MLTT type, and MLTT + SProp + funext has no quotients and
no univalence to identify `T[a]` with its shape-and-validity
presentation. Each uniform stand-in tried has failed at exactly this
point:
- partiality (needs propext);
- relations (not natural);
- pushing (incomplete);
- leaves (relevant data where SepTT is irrelevant);
- shapes (not total).

**Status of conservativity itself.** No counterexample is known. For
any finite configuration that a statement can force, MLTT can choose
witnesses by hand (§16). So the gap may be in the method. But a proof
apparently needs one of the following:
1. a non-uniform readback (stand-ins chosen per normal form);
2. a semantic argument whose universe tolerates quotients, without the
   syntactic shadows that gluing requires;
3. a stronger base (quotients, or univalence);
4. a restriction of SepTT (for example, no abstract `Param` at higher
   rank) or of the theorem.

The other possibility is that full-rank conservativity over MLTT +
SProp + funext is false. The candidates are statements that use ∃-Irr
across abstract Param families, or H at types with negative
propositions. This is worth a targeted search before more proof
attempts.

**Addendum to §17: the reviewer's answers to the §14–§15 questions.**
- (a) and (b) typecheck under leaf abstraction.
- (c) fails in its real form. The paper's cons,
  `c : ∀k. El(F k) → El(F(h k))`, needs the leaf `F(h k)`, which is
  not a function of `F k` and a squashed `k`.
- Leaves *grow* under substitution. After `G := λZ. Σ b. El(H Z)`,
  the maximal leaf is `H(M i) : Ω`, not `M i`.
- Path leaves inside `coe` must be the whole `coe` term.
- The totality problem is real. Uniform total shapes need decidability
  of crisp propositions, because `¬¬` does not help when the codomain is
  `U`.
  - **Plausible repair:** partial shapes `σ_x := need P (λπ. η(x π))`,
    used only inside the crisp layer, with
    `R^L(x, σ) := Π(δ : σ.w ⊤). R(x, σ.v δ)`. This quantifies over
    definedness, so it needs no propext.
  - **It needs an unproved adequacy lemma** for inputs at error points.
- No MLTT statement forcing this H instance was found. Paths in `♭○A`
  that come from MLTT data reduce to refl or to J along constant crisp
  maps.

## 18. Step 1: search for a counterexample to full-rank conservativity (9 Dec 2026)

**What a counterexample needs.** It needs an MLTT type `Φ`, possibly of
higher rank, inhabited in SepTT + funext but not in MLTT + SProp +
funext. The extra power of SepTT is a set of judgemental laws on
exotic codes: ∃-Irr, ∀-Irr, Coe-Irr, Param-Irr, Open-Cong and H. `Φ`
can reach them only by quantifying over types,
`h : Π(Y : U). Ψ(Y) → …`. A SepTT proof then instantiates `Y` at an
exotic code and supplies the operations `Ψ` asks for. MLTT must supply
its own `Y` and operations satisfying `Ψ`.

**Candidates examined.**
1. **∃-Irr across abstract Param families, with negative propositions**
   (`mk Q := plam b. El(Q b) → Bool`, packs at different indices).
   - MLTT picks `Y₀ := Σ(F : Bool → U). (fields for ∃op, pack, ∀op, ev,
     and the Irr law)`. For each family that `Φ` lets the proof
     construct, it fills the fields by pushing:
     `∃b.(Q b → Bool) ↦ (Π b. Q b) → Bool`, with
     `pack b x := λπ. x (π b)`, equal at all `b` by irrelevance.
   - `Φ` is finite, so the record is finite.
2. **Loop-triviality of concrete shape-constant MLTT families**
   (SepTT proves `tr_T(e, v) = v` for loops `e`, by J and Coe-Irr).
   - It is MLTT-provable for:
     - proposition leaves, by J on a free endpoint (`apd` of a
       function that is constant up to its type is refl);
     - annotation leaves, by uniformity and `apd`;
     - Id-families over concrete codes, by naturality.
3. **H with Open-Cong-identified `♭○A = ♭○A'`** (shape-equal `A`, `A'`
   with incomparable negative propositions `P`, `Q`).
   - H relates only boxes of terms that are valid at *one* phase-0
     type. A path between `(box a)♭` with `a : A` and `(box a')♭` with
     `a' : A'` does not feed H.
   - Crisp elements arise only from hypotheses (`let` on `h`-supplied
     `♭`-values) or from constructions on them. So MLTT chooses the
     representations of `♭A`, `♭A'` and `♭○A` itself. Example: given a
     SepTT conversion `τ : A → A'` with `τ a ≡_¶ a`, pick `♭A' := A` with
     counit `τ`, so that `φ' ∘ t = φ` and both are injective. No
     injectivity of `τ`, which MLTT cannot prove, is required.
4. **Totality of shapes (§15).** No statement found that forces an H
   instance at a type with negative propositions beyond what refl or J
   along constant crisp maps gives. This agrees with the reviewer.
5. **Higher coherence of uniformity.** Without ghosts, propositions in
   term position are not collapsed. The §26 mechanism (a proposition as
   an argument of a relevant `x : ℙ → U` inside a J motive) is not an
   equation of SepTT.

**Conclusion of step 1.** No counterexample. The obstructions of §11–§17
are about *uniform* stand-ins. In each candidate, MLTT can meet the
demands of a given statement by choosing representations for the
exotic types it is forced to imitate, because:
- the operations a statement can reach are finitely many;
- crisp and Param data reach MLTT positions only through hypotheses,
  whose types MLTT chooses, or through concrete constructions, which
  have computable structure.

This is the idea behind step 2.

## 19. Step 2: readback by interfaces, chosen per normal form

**Idea.** Read each exotic code occurring in a normal form by an MLTT
type chosen *for that normal form*, as a record of the operations and
laws the normal form uses on its elements. Do not use one uniform
stand-in per former.

**Why this escapes §11–§17.**
- **Abstract exotic data** (variables of exotic type) occur in a phase-0
  normal form of an MLTT type in an MLTT context only as variables bound
  by λs that are passed to MLTT variables (rank ≥ 2). Their types are
  `El(c)` for codes `c` that *the normal form itself* passes. So every
  stand-in is ours to choose.
- **Laws that fail uniformly hold for a chosen interface.**
  - ∃-Irr across code leaves: choose the `Param` stand-in to carry the
    pushed operations as fields.
  - Open-Cong plus H across `A`/`A'`: choose the representation of `♭A'`
    to be `A` when the normal form only needs `τ`.
- **Concrete constructions** (`plam b. T(b)`, boxes of concrete crisp
  terms) have computable structure (shapes, pushing), so they can fill
  the fields.

**What must be made precise.**
1. **The signature of a normal form.** For each code occurrence `c`
   passed to an MLTT variable, list:
   - the exotic operations applied to variables of `El(c)` in the bodies
     passed alongside it;
   - the judgemental laws used in typing those bodies;
   - the concrete elements of `El(c)` passed in.
   
   This is finite. Codes equal in SepTT (Open-Cong, Param-β) must get
   one stand-in. That calls for a union-find over the code occurrences
   of the normal form.
2. **Interfaces as MLTT records.** For each class, an MLTT type with
   fields for the operations, and Id-fields for the laws, up to the
   coherence level the normal form uses.
3. **Satisfiability.** For each class, a choice of carrier that
   satisfies the laws and admits the concrete elements. The cases above
   are examples. A general construction is needed. Candidate: start
   from the *ordinary* reading of one representative of the class, and
   add a summand or factor per extra concrete element. Where §15 needs
   a shape, use the shape of the concrete term, which exists
   structurally.
4. **Phase-0 normalisation is back.** The signature is read off normal
   forms. Task: phase-0 normal forms of SepTT, keeping proofs, for the
   current system (the old WP3).
5. **Typing of the readback.** It is the normal form with each code
   occurrence replaced by its interface type, and each exotic operation
   replaced by a field projection. Substitution in the typing of normal
   forms (argument types, motives) must respect the choice. Since the
   choice is made per code class and laws are fields, this is
   transport along Id-fields, as in §7–§8.

**First concrete task.** Settle item 3 (satisfiability) on the cases of
§11, §16 and §17:
- packs at different indices (`Q`, `π`);
- the paper's cons with two leaves `F k` and `F(h k)`;
- `Λi.(u•i)(v•i)`;
- the H instances of §18.3.

Then extract a general construction.

### 19.1 Satisfiability on the hard cases (first pass)

1. **Packs at different indices** (`Q : Bool → ℙ`, `π : Π b. El(Q b)`).
   - The code `c := ∃(b:Bool).Σ(_:𝟏).El(Q b)` is concrete, so its
     interface carrier is the pushed `‖Bool‖ × 𝟏`. All packs coincide.
   - `unpack` with a constant body reads the body with proofs drawn from
     the squash.
2. **Abstract `F : Param(I)`, as in `Λi.(u•i)(v•i)` and the paper's cons
   with leaves `F k`, `F(h k)`.**
   - `F` is bound in a λ that the normal form passes to an MLTT variable,
     at the code `Param(I)` that the normal form itself chose. Its
     interface carrier is a record:
     - `F₀ : I → U`;
     - for each derived family the body uses (`k ↦ El(F k)`,
       `k ↦ El(F k) → El(F(h k))`, …), its ∀- and ∃-carriers;
     - the operations used: `ev`, `pack`, `unpack` with the given
       constant bodies, and the map `E_F → E_F` induced by `c` in cons;
     - Id-fields for the laws used (∀-Irr, ∃-Irr, β).
   - Elements supplied by `h` are records. So inside the λ every
     operation is a projection, and every law is an Id-field.
   - Concrete elements that the normal form passes in (`plam b. T(b)`)
     get their fields by pushing. Negative propositions go to the
     closure: `∃b.(Q b → A) ↦ (Π b. Q b) → A`, with
     `pack b x := λπ. x (π b)`.
3. **H with `♭○A = ♭○A'` (Open-Cong).**
   - The class of `♭○A` gets the carrier `Y`. The classes of `♭A` and
     `♭A'` get carriers with counits into `A`, `A'` and box maps into `Y`.
   - **Values of boxes are computed from `¶`-normal forms**, so
     `¶`-equal boxes get the same value, which Open-Cong needs:
     - a crisp variable goes to the box map applied to the variable;
     - a concrete subterm goes to its structural shape, with code-terms
       kept faithful, since phase c compares codes without collapse.
   - **H**, at endpoints `a`, `b`, decodes each endpoint as a function of
     the values of the variables in its `¶`-normal form, `a = G_a(v⃗)`,
     and uses `ap`. Example: `τ(a₁) ≡_¶ a₁` gives `(box τ a₁)♭ ↦ inl a₁`,
     and H at `A'` uses `ap τ`.
   - **Open issue: the decoders `G_a` and `G_b` of two different
     endpoints must agree along the given path.** When both endpoints
     are built from variables, injectivity of the box maps gives that.
     When they are concrete, faithful code values give it (e.g.
     `λs. X₀` against `λs. Σ(π:P). X₀` yields `Id_U(X₀, Σ(π:P). X₀)`).
     Mixed cases need a lemma, which is §15's totality problem
     restricted to the *specific* terms of the normal form.

**Assessment.** Interfaces avoid the uniformity obstructions, at the
price of a global, non-compositional construction on normal forms.
The remaining technical risks:
- (i) a general satisfiability construction (case 3's mixed decoders);
- (ii) typing of the readback through substitution;
- (iii) phase-0 normalisation for the current SepTT, which is needed
  again to read off the signature.

## 20. Toward a general satisfiability construction (9 Dec 2026)

**Framing.** The interface readback is equivalent to the following.
1. Read the normal form `t` into MLTT⁺. That is MLTT with *free*
   constants for every exotic former and operation, and Id-axioms for
   the instances of SepTT's laws that `t`'s typing uses.
2. The result uses finitely many constants and axiom instances.
3. Instantiate them in MLTT so that those instances hold.

Step 3 is per normal form. A uniform instantiation, i.e. gluing along
MLTT⁺ with all laws, is ruled out by §11–§17.

**Progress: the H decoder problem of §19.1(3) is solved.** Suppose two
crisp phase-0 terms `a, b : A` have `¶`-normal forms that are one
pattern `p` with different variable values. Then
`b ≡ a[v⃗_b/v⃗_a]` judgementally: both are phase-0 at `A` and
`¶`-equal, so Eq-Contracted applies. So H's readback is
`ap (λv⃗. a[v⃗/v⃗_a])` applied to the path between the variable values.
No injectivity of a shape map, and no totality of shapes, is needed.
Example: `(box τ x'₁)♭ ↦ inr x'₁`, and H at `A` uses `ap τ`.

**New problem: box values must be compositional, and that needs
recursive types.**
- Box values are read from `¶`-normal-form *patterns*, so that
  `¶`-equal boxes agree (Open-Cong). Abstract (`h`-supplied) elements of
  the stand-in `Y` of `♭○A` become crisp variables `z` (`let z♭ := y`),
  and boxes such as `(box (f (unbox z)))♭` have patterns with holes of
  type `Y`. So `Y` must contain summands parametrised by `Y`.
- Substitution in the typing of normal forms composes patterns.
  Example: a motive `let z♭ := w in …` instantiated at `w := (box M)♭`.
  So the encoding must satisfy `value(p ∘ q) = value(p)[value(q)]`.
- Together these make `Y` a free algebra of patterns: a W-type. The
  base (`TTyping.v`) has no inductive types beyond unit and sums.
- The alternative, computing values through ordinary meanings
  (`value(box(f(unbox z))) := f'(z')`), meets Open-Cong. Boxes of terms
  valid at a shape-equal `A'` need conversions `A' → A`, which exist
  only when the propositions allow it.
  - Using junk values for those conflicts with twins that are valid at
    `A`.
  - Per normal form this is a finite combinatorial problem, but there
    is no general solution yet.

**Assessment.** The interface approach is consistent with everything
found so far, and no counterexample to conservativity is known. A
general construction looks like a substantial research project. The
two decisions that most affect it:
- (a) **Inductive types in the base.** Paper examples already use `ℕ`
  and lists. With W-types in both MLTT and SepTT, free pattern algebras
  are available and step 3 becomes much more plausible.
- (b) **Scope for the paper.** Present conservativity as a conjecture
  with the evidence:
  - no UIP for `ℙ` (WP0);
  - uniformity without ghosts (WP2);
  - the reasons uniform readbacks fail;
  - no counterexample found.
  
  Or commit to the full proof.

## 21. W-types are not needed: a product over the Open-Cong class (9 Dec 2026)

**Where the recursion came from.** §20 encoded box values by their
syntactic `¶`-patterns, which made H's injectivity trivial. Abstract
elements of `Y` (crisp `z` from `let z♭ := y`) then occur inside
patterns, so `Y` would contain itself. The recursion is an artefact of
that encoding, not of the problem.

**Replacement.** Per normal form, let `A₁, …, A_n` be the phase-0 types
in an Open-Cong class that the normal form uses as box types or H
annotations. Then:
```
♭○A ↦ Y := L_{A₁} × … × L_{A_n}
(box M)♭ ↦ (N_{A₁}(|M|_¶), …, N_{A_n}(|M|_¶))
```
- `|M|_¶` is well typed at every `A_i` under `¶`, since they are
  `¶`-equal, so each component is defined.
- **Open-Cong.** The value depends only on `|M|_¶`.
- **Abstract elements.** An element `y` supplied by an MLTT variable is
  a tuple. `unbox z` inside a body read against `A_i` uses component
  `i`. No recursion, no W-types.
- **H at `A_i`.** Use component `i`. Adequacy gives definedness and
  `Id(N_{A_i}(|a|).v δ, ⟦a⟧)` for valid `a : A_i`. So a path between box
  values gives `Id(A_i, a, b)`. Reading through a single representative
  would lose information, e.g. when `A₀`'s negative propositions fail
  and `A_i`'s hold.
- The decoder argument of §20 (Eq-Contracted) is not needed with this
  encoding.
- **Substitution** maps the list `A_i(x⃗)` to `A_i[σ]` componentwise.

**What remains is the partiality representation `L_A`, inside the
crisp layer only.** §11.2's propext mismatch reappears here. A crisp
`x :: El X`, with `X` a crisp code variable, has `N_{El X}(x) = η x`. After
`X := Σ(z:Bool).El P` (through `let` in a motive), the `η`-long form
`(fst x, ⋆)` needs `need P`. Floating at λ wants `η`-long forms, and
this case wants `η`-short ones.
- **Candidate.** Make `L` type-directed and carried by crisp codes:
  `CrispStruct(X)` has a field `L_X`, with `L_{Π x.C} := Π x. L_C`
  computed structurally for concrete codes. That removes floating
  across λ.
- **Remaining question.** Positive propositions, in particular those
  in dependency positions, as in `Σ(x : Σ(z:Bool).El P). El(G x)`.
  Values there need proofs, or partiality whose definedness must be
  canonical under substitution.

### 21.1 Partiality is not needed either: box bodies only see crisp variables

- **Observation.** `(box M)♭` is formed in `🔒♭Γ`. So every free
  variable of `M` is crisp, and §13 already gives crisp variables a
  `Disp` component. Put their *total* `¶`-shadow there, i.e. their
  C-layer value from the structural translation (`Translation.v`).
- **Box values are then total.** Read them with the C layer:
  ```
  ♭○A ↦ ⟦A⟧_C        (box M)♭ ↦ ⟦M⟧_C
  ```
  - `⟦-⟧_C` is the structural model's C layer. Props go to `1`, and
    shape-constant families are literally constant.
  - It is sound for `¶`-equality, including Prop-Collapse and
    Open-Cong. So the whole class of `A` has a single carrier, and
    §21's product is unnecessary.
  - It commutes with substitution judgementally, since it is a
    structural translation.
  - **η-mismatch gone.** Take crisp `x :: El X` and set
    `X := Σ(z:Bool).El P`. Then `⟦x⟧_C` is `x`'s shadow, of type
    `Bool × 1`, and `⟦(fst x, ⋆)⟧_C = (fst x_C, tt)`. These agree by
    η for Σ and for `1`.
  - **Neutral applications.** `f ⋆` with crisp `f : El P → Bool` reads
    as `f_C tt`, which is total and stable under `f := λp.true`.
  - The partiality `L_A` of §19–§21 is therefore not needed. It came
    from reading box bodies with the *ordinary* meanings of their
    variables.
- **The whole remaining burden is H.** The readback of `H` needs
  injectivity of shadows on standard readings:
  `Id(⟦a⟧_C, ⟦b⟧_C) → Id(⟦a⟧, ⟦b⟧)` for crisp phase-0 `a, b : A`.
  - At a crisp *variable* of type `El P → Bool`, take
    `Disp(x) := Σ(s : 1 → Bool). Π p. Id(s tt, x p)`. Injectivity
    follows, by funext and SProp.
  - At `(El P → Bool) → Bool` it needs a shadow for every ordinary
    argument `f : P → Bool`, which is §15's totality problem.
  - In the structural model this never arises, because E-level functions
    receive their arguments' C-parts. The difficulty is exactly the gap
    between the structural reading and the standard reading of MLTT
    types.
- **Why this may still be tractable.** Per normal form:
  - crisp variables are only bound by `let z♭ := w`;
  - `w` is built from closed crisp terms and eliminations of ordinary
    variables, since `(-)♭` needs `🔒♭`;
  - paths in `♭○A` between crisp boxes are `refl` (`¶`-equality, which
    Eq-Contracted turns into judgemental equality as in §20), or
    neutrals obtained by `ap`/`J` over MLTT-typed paths, whose endpoints
    cannot mention the ordinary variables.
  
  **Next step:** classify normal forms of paths in `♭○A` and read
  `H` by cases. This would avoid any general injectivity, and hence
  totality.

### 21.2 Why the structural model validates H, and what that means for the readback

**Translation.v.** In the structural model, H's justification is
trivial. `⟦○A⟧` keeps the E and C components of `A` and sets validity
to `truePred`. `H e := e` in every layer. Identity types compare E/C
components only, because validity is SProp. So "crisp values are
determined by their shapes" is *built into* the model's carriers.

**Readback consequence.** The obligation is injectivity of the
standard-to-shape relation `R_A(x, s)` on the values of crisp terms:
`R(a,s) ∧ R(b,s) → Id(⟦A⟧, a, b)`. At Π this needs a shape for every
standard argument (totality), as §21.1 says.

**Where paths between boxes come from, in normal forms.**
- (a) **Box-trees.** Eliminators (`case`, `J`, `coe`, …) over
  *ordinary* data, whose motive endpoints are trees with canonical
  leaves `(box a_i)♭`.
  - H can be pushed into the motive. Decode each tree leafwise, and
    guard non-box leaves (`z♭` with `z :: ○A`) by a domain type
    `Dom(z♭) := ⊥`, `Dom((box a)♭) := 1`. The readback motive is
    `Π(c : Dom E(y)). Id(⟦a⟧, δ(E(y), c))`.
  - This is plain MLTT transport, with no injectivity.
  - Example: `q : Id(Bool,true,false)` with motive
    `Id(box a, if y then box a else box b)`.
- (b) **Crisp `¶`-paths.** `Id(♭○A, (box a)♭, (box b)♭) ≃ ♭○Id(A,a,b)`.
  So the path is a crisp `¶`-proof `r : Id(A, a, b)`. It can use only
  crisp data, which per normal form is let-bound to concrete terms, plus
  closed constants such as funext. Ordinary hypotheses are hidden by
  `🔒♭`. So a hypothesis `h : Π f. Id(a f, b f)` *cannot* feed H.

**Approach A: semantic injectivity via `¬¬`-totality.**
- Shapes exist under `P ∨ ¬P` for the negative propositions in
  argument positions:
  - if `P`, then `f ↦ λ_. f p`;
  - if `¬P`, the relation is vacuous and any shape works;
  - higher-order arguments are handled the same way.
- So `¬¬ Id(a f, b f)`. This gives `Id` when the codomain's identity
  types are `¬¬`-stable: Bool, sums, Σ, Π with funext, props, and Id
  over these.
- **It fails in two cases:**
  - (i) Codomain `U`, whose code equality is not stable. Shapes of
    codes are rich (the C layer of `ℙ` holds the SProp), so
    injectivity of `R_U` may still hold, but it needs its own argument.
  - (ii) Propositions quantified over infinite domains,
    e.g. `X = Π(Y:U₀). (El(Q Y) → Bool)`. That needs
    `¬¬∀Y. Q Y ∨ ¬Q Y`, i.e. a double-negation shift, which is not
    constructive.

**Approach B (next): syntactic admissibility of H on normal
`¶`-paths.** By (b), H's argument is a crisp `¶`-normal path `r`.
Lift it to a phase-0 path by recursion on `r`'s normal form:
- `refl`: Eq-Contracted gives judgemental equality.
- `funext(λf. r'(f))`: recurse with `f` a *generic* phase-0 variable.
  `a f` and `b f` are phase-0 even though `f` is not crisp, so the
  invariant is "free variables are crisp or funext-bound", not
  "crisp".
- `J`/`ap`/`coe` over crisp or closed paths: recurse.
- **Variables:** crisp path variables only, which are let-bound to
  concrete terms.

The point is that injectivity is never needed for *arbitrary* standard
arguments. The arguments are generic variables, and the `¶`-path `r'(f)`
is given uniformly in `f`.

**Open question for B.** Which `¶`-only steps can appear in `r'(f)`
between phase-0 endpoints:
- Prop-Collapse transports;
- Param-Irr;
- `unbox` of crisp `○`-variables;
- `f ⋆` (only `¶`-valid).

Each needs a phase-0 replacement, or a proof that it cannot change a
phase-0 endpoint. This is where the work is.

### 21.3 Approach B checked against CNf.v and phase-0 normal forms

**Correction to §21.2(b).** H's path argument `e` is a *phase-0* normal
form of type `Id(♭○A, (box a)♭, (box b)♭)`. It is not a `¶`-proof. The
equivalence with `♭○Id(A,a,b)` is only propositional. The phase-0
normal forms of `e` are:

| `e` | reading of `H(a, e)` |
|---|---|
| `refl` | `a ≡_¶ b` with both crisp phase-0, so Eq-Contracted gives `a ≡ b`; read as `refl` |
| box-tree: `case`/`J`/`coe` over ordinary data | push H into the motive (§21.2(a)) |
| crisp variable `z :: Id(♭○A, …)`, bound by `let z♭ := w` | `w` is a box-tree with crisp leaves `t_i`; give `z` a certificate, read from `H(a, t_i)`, smaller terms |
| `J` over a *neutral path in `♭○A`*, `e = J(e₀, d)` with arbitrary motive on `y : ♭○A` (e.g. `ap_F e₀`) | **problem** |

**The problem case.** Recursion gives `Id(⟦a₀⟧, ⟦b₀⟧)` from
`H(a₀, e₀)`. But the motive ranges over all `y : ♭○A`, not only boxes
of phase-0 terms. So transporting the decoded path requires
`e₀ = ap_box(H e₀)`.
- This holds in the structural model, where `H e := e`.
- It does not seem derivable in SepTT: based J on `e₀` would need H on
  paths to arbitrary `y`.
- Enriching `⟦Id(♭○A, s, t)⟧` with decodings breaks reading `J` as `J`.
- Enriching `⟦♭○A⟧` with fibres breaks Open-Cong, unless the fibre is
  a function of the shape alone, which is injectivity again.

**What closed crisp data can do.** This is the observation most likely
to unlock the problem:
- Crisp values are box-trees over ordinary data with *closed* leaves.
- A crisp proposition is therefore decided by the ordinary data that
  selects the leaf. Example:
  `let z♭ := case x of inl _ ↦ ⌜⊤⌝♭ | inr _ ↦ ⌜⊥⌝♭`. In such cases the
  readback can compute shapes by casing on `x`.
- For a closed proposition `P` with no closed proof, a closed crisp
  `a : (El P → Bool) → Bool` cannot apply its argument: there is no proof
  to apply it to, by normalisation of the body. So it is constant, and
  injectivity is trivial.

Totality is needed only where a crisp term *could* use the argument, and
there the proposition is available. This points to a **Kripke/forcing
logical relation** over the propositions in scope:
- shapes exist locally, under the hypotheses a crisp term can actually
  use;
- the fundamental lemma for crisp terms replaces global totality.

Injectivity then needs codomains that glue over that cover, i.e.
sheaf-like codomains. Separated codomains (§21.2, approach A) qualify.
`U` needs checking.

**Status.**
- H is the crux of conservativity.
- No counterexample: every attempt to build one, e.g. with `P` an
  undecidable closed proposition, ends at a crisp term that cannot use
  its argument.
- No proof yet.
- **Next:** formulate the forcing relation precisely on a minimal
  fragment: MLTT + ♭ + ○ + H, without ∀/∃/Param.

## 22. The obstruction, stated exactly: uniform shape-injectivity (10 Dec 2026)

### 22.1 What any readback must provide

Every candidate readback reads a crisp type `♭A` as some carrier
`⟦♭A⟧`. That carrier needs:
- the counit `ε : ⟦♭A⟧ → ⟦A⟧`, with `ε((a)♭) ≡ ⟦a⟧` *judgementally*
  (♭-β is used in conversion);
- a shape `sh : ⟦♭A⟧ → ⟦♭○A⟧` that validates Open-Cong;
- for H, an MLTT function
  `inj : Π(x y : ⟦♭A⟧). Id(sh x, sh y) → Id(ε x, ε y)`,
  **uniform** in `x` and `y`.

Uniformity is forced in at least two ways.
1. **H under binders.** For example the motive
   `C(y,q) := let y'♭ := y in Π(e : Id(♭○A,(box a)♭,(box y')♭)). D(H(a,e))`
   in `J` over a path in `♭A`. Its readback is a type family over the
   whole carrier.
2. **Ordinary polymorphic functions at exotic types.** Take
   `n : Π(X:U).(X→X)→X→X` from the MLTT context, and set
   `T := Σ(z:♭A). let z'♭ := z in Id(♭○A,(box a)♭,(box z')♭)`.
   Then `n ⌜T⌝ G' ((a)♭, refl)` can return *any* element of `⟦T⟧`.
   H on its second component needs `inj` on arbitrary carrier
   elements.

Exploiting §21.3's "crisp data is closed" is not possible here: `y` and
the output of `n` are not concrete.

### 22.2 Two ways round it, both blocked

- **Enriched readings of `Id(♭○A, (box a)♭, (box b)♭)`.** Store the
  decoded path alongside the shape path. This conflicts with substitution:
  - based `J` over `♭○A`-paths has motives `Id(♭○A, w, y)` with a
    *variable* endpoint, read plainly;
  - instantiating `y := (box b)♭` must give the enriched reading
    judgementally.
- **Decoding carriers.** Take `⟦♭A⟧ := Σ(s : shape). Dom(s)` with
  `ε := Dec`. Then `ε((a)♭) ≡ ⟦a⟧` fails judgementally. It also needs
  totality, e.g. `Dec(s)(f) := s(shape f)`.

### 22.3 When uniform `inj` holds constructively

Take carrier `Σ(x : ⟦A⟧)(s : S_A). R(x, s)`. Then uniform `inj`
holds:
- at `ℙ` and props, where shapes are faithful;
- at Bool, sums, Σ, and Π with funext;
- at `X → B` when `B` has `¬¬`-stable equality and `X` has finitely
  many negative propositions. The argument: `¬¬(P∨¬P)` gives a shape of
  the argument, and stability removes the `¬¬`.

It **fails**:
- at argument types needing a double-negation shift, such as
  `Π(Y:U₀). El(Q Y) → Bool`;
- at codomains `𝕋`. Shapes of codes do not determine standard codes in
  MLTT: the validity predicate of `⌜P → Bool⌝` is `P → ⊤`.

### 22.4 Duality

- With a structural carrier, `inj` is trivial but `ε` needs totality.
  A crisp `f :: (El P → Bool) → Bool` must be applied to an ordinary,
  shapeless `x`.
- With a standard carrier, `ε` is trivial but `inj` needs uniqueness of
  preimages at shapeless inputs.

Classically both hold (excluded middle gives shapes). Constructively,
in a model where `P` is undecided, neither does. So a readback that
reads MLTT types standardly cannot handle unrestricted H by the means
tried so far.

### 22.5 Options

- (a) **Counterexample search.** Make H's uniform use MLTT-visible
  through ordinary polymorphic functions at exotic codes, against a
  constructive MLTT model with undecided `P`, e.g. presheaves.
  - So far every attempt needs parametricity to relate `n` at `⌜T⌝`
    to `n` at MLTT types, which SepTT does not have.
- (b) **A non-readback proof.** Glue over MLTT syntax:
  - shapes of ordinary elements are *syntactic erasures*, which are
    total;
  - `♭` comes from the local-topos structure of presheaves on a
    category with a terminal object;
  - the hard parts are sums/`J` into `♭`-types (neutral case trees) and
    H at neutral paths.
- (c) **Restrict H** to types whose shape map is constructively an
  embedding, e.g. `ℙ` and other "shape-faithful" types. The paper's uses
  of H are both at `ℙ`: Theorem `funext` and (D1).
  - This weakens the story that H internalises Eq-Contracted♯ at every
    `♭`-type.
  - It is a design decision.

### 22.6 Would an extra rule for H help? (user question, 10 Dec 2026)

**One direction is derivable.** `H(ap_box ρ) = ρ` for
`ρ : Id(♭A, a♭, b♭)`, where `box' w := let w'♭ := w in (box w')♭`:
- Use `J` on `ρ` with motive
  `C(y,ρ) := El((let y'♭ := y in λr. ⌜Id(H(ap_box' r), r)⌝) ρ)`. The
  `flet` motive is `w ↦ Id(♭A,a♭,w) → U`.
- At `refl` the motive is `refl`, by H-β and `J`-β.

**The other direction is not derivable, but sound.** H-η:
`ap_box(H e) = e` for `e : Id(♭○A,(box a)♭,(box b)♭)`.
- It holds in the structural model, where `H e := e`.
- With it, `ap_box` is an equivalence
  `Id(♭A,a♭,b♭) ≃ Id(♭○A,(box a)♭,(box b)♭)`, i.e. `box` is an
  embedding on crisp terms.

**Effect on the readback.**
- It removes §21.3's problem case. `J` over a neutral path `e` in
  `♭○A` can be rewritten as `J` over `H e` in `♭A`, where crisp
  variables carry their ordinary values.
- It does **not** remove §22. Any extra rule is one more equation the
  readback must validate. H-η asks the readback of `box` to be an
  embedding of carriers, which *implies* the uniform `inj` of §22.1.
- The sources of uniformity are untouched:
  - abstract path variables under binders;
  - ordinary polymorphic functions at exotic codes.
- The duality of §22.4 is a statement about readbacks whose carriers
  are MLTT types, whatever the equations. So no added *equation* can
  resolve it.

**What could help.** Changes that remove a source of uniformity, rather
than rules that add equations:
- **No codes for `♭`-types in the universe.** This removes
  `n ⌜Σ(z:♭A)…⌝`. Is it needed anywhere? To be checked.
- **Normal forms where H never meets an abstract path.** H-η points
  this way: a path between boxes could then be *represented* by its
  `♭A`-path. That would need Id between boxes to be read as Id in `♭A`
  compatibly with substitution, which is the enriched-reading conflict
  of §22.2.

So H-η is a natural, sound addition, and worth adding for its own sake
because it completes H to an equivalence. It is not the missing piece
for conservativity.

## 23. Per-term classification, assuming conservativity holds (10 Dec 2026)

Working assumption (user, 10 Dec): conservativity holds, so look for a
per-term readback of normal forms rather than a uniform carrier for
`♭A`. Per-term means the reading of each type may depend on the term,
and only hereditary substitution into *types occurring in the term* has
to commute judgementally.

### 23.1 What H costs now

With H an eliminator (§`h-induction.md` 5), H on `refl` reduces, so in a
normal form H only meets neutral paths `e : Id(♭○A, (box a)♭, (box b)♭)`.
Reading `H(C, d, a, b, e)` as `J` over `♭A` needs:
- the old `H̄(e) : Id(♭A, a♭, b♭)`, i.e. the decoding of `e`;
- the coherence `ap_β(H̄ e) = e`, to land in `C[b, e]` rather than
  `C[b, ap_β(H̄ e)]`.

Propositional H-η is derivable in SepTT, so the coherence is produced by
the same recursion that produces `H̄(e)`. So the classification is about
`H̄` on neutral paths, as before, with no extra obligation.

### 23.2 Where exotic data can come from

Call a type *exotic* if it is not an MLTT type (it mentions `♭`, `○`,
`Id(♭○A, …)`, …). The term `t : A` has MLTT type in an MLTT context, and
is β-normal. Follow a value of exotic type back to its source:
- **Introductions in the term** (`(a)♭`, `(box M)♭`, `refl`, pairs, λ):
  the readback sees their structure and can decode by recursion.
- **Binders of the term:**
  - The term's own outer λs have MLTT domains.
  - A λ that is not outermost is an argument of a neutral application.
    Its variable receives whatever the neutral's head passes it.
  - Motive and branch variables of eliminators on neutrals of *MLTT*
    type (`case` on a Bool variable, `J` on an MLTT path):
    - branches are separate terms;
    - `J`'s obligations under the motive are proved at `refl` and
      transported, because the based path space is contractible.
    No uniform injectivity is needed for these.
- **Eliminators on neutrals of exotic type**, e.g. `J` over a neutral
  path in `♭○A` (§21.3's problem case): the neutral's source is again on
  this list.
- **Opaque MLTT-context functions at exotic codes**, e.g.
  `n ⌜T⌝ G' x` with `n : Π(X:U).(X→X)→X→X` and `T` exotic.

Every chain ends at an introduction or at an opaque function. So the
**only** source of values on which `H̄` must work without inspecting
their construction is:

> **(R)** outputs of MLTT-context functions instantiated at exotic codes,
> and variables bound (by λ in arguments, `flet`, projections, motives)
> to such outputs.

Everything else is handled by recursion on the term together with
contractibility of based path spaces.

### 23.3 Why (R) may be harmless: no parametricity

The readback of `n ⌜T⌝ G' x` is `⟦n⟧ ⟦⌜T⌝⟧ ⟦G'⟧ ⟦x⟧`. The readback chooses
`⟦⌜T⌝⟧`. The only constraints are:
- the term's own introductions at `T` (`G'`, `x`) must read into it;
- the term's own eliminations of `n`'s output must read out of it;
- the choice must respect judgemental equality of codes occurring in
  the term.

SepTT cannot relate `n` at `⌜T⌝` to `n` at an MLTT code: there is no
parametricity (§22.5(a)). So an MLTT-visible conclusion cannot depend on
*which* element of `⟦⌜T⌝⟧` `n` returns, only on what the term does with
it. This is why counterexample searches keep failing: a fabricated
output of `n` at `⌜T⌝` cannot be connected to an MLTT statement.

So the readback may read `⌜T⌝` as a type whose elements *carry* what
`H̄` needs. The natural choice uses the equivalence of §`h-induction.md`
(now derivable):
`ap_β : Id(♭A, u, v) ≃ Id(♭○A, β u, β v)`. Let `T*` be `T` with each
`Id(♭○A, β u, β v)` replaced by `Id(♭A, u, v)`. SepTT proves `T ≃ T*`.
Read `⌜T⌝` as `⟦T*⟧`. Then:
- `H̄` on a component of `n`'s output is a projection, with no
  injectivity needed;
- `G'` and `x` are read into `⟦T*⟧` by composing with the equivalence.
  The inverse direction uses H, *on the term's own data*, so recursion
  supplies it.

### 23.4 The residual question

The `T*` reading changes how `Id(♭○A, s, t)` is read, depending on
whether the endpoints are `β`-images. This is §22.2's conflict, now
localised:
- it arises only for types `Id(♭○A, w, y)` in the term whose endpoint is
  a *variable* later instantiated by a `β`-image;
- in a normal form, such a variable is a motive variable of `J` over a
  path in `♭○A`, and its instances are `β u` with `u` a variable of
  `♭A`. `β u` is the stuck `flet u'♭ := u in (box u')♭`, which is
  recognisable syntactically.

**Question for the next step:** can the reading be defined by
recognising `flet`-neutral `β`-images in endpoints (and boxes of crisp
phase-0 terms), so that it commutes with the hereditary substitutions
that actually occur? If yes, (R) is discharged and the remaining cases
are the recursive ones of §23.2.

**What would refute this route:** a normal form where a path in `♭○A`
whose endpoints are not syntactically `β`-images (e.g. boxes of
`¶`-only bodies) is later identified with one whose endpoints are, by
substitution into a type, so that plain and enriched readings must
coincide judgementally.

**Status:** not a proof. It reduces the uniform-injectivity obstruction
of §22 to a syntactic compatibility question about one kind of
substitution, using two new facts: H-η is derivable, and SepTT has no
parametricity at exotic codes.

## 24. Checking §23.4: the localisation is too narrow (10 Dec 2026)

Phase-0 normal forms are not mechanised (CNf.v is the `¶`-layer), so
this check is by hand against the phase-0 reduction rules in NRed.v
(`ph0`: β for Π/Σ/sums, J/H on `refl`, `unbox (box a)`, `flet` on
`a♭`; no stripping).

### 24.1 The `J`-motive case is fine

`T := Σ(z z' : ♭A). Id(♭○A, β z, β z')` and its eliminations only ever
put `β`-images in endpoints:
- `β z` with `z : ♭A` a variable is the stuck `flet z₀♭ := z in (box z₀)♭`;
- under `flet z₀♭ := fst w` it becomes `(box z₀)♭`, still a `β`-image.

So `T*` reads `n ⌜T⌝ G' x` with the `♭A`-path stored, and H on its
component is a projection. §23's mechanism works here.

### 24.2 Code families break it

An opaque function may take a *code family* over `♭○A`. Take, from the
MLTT context,
```
m : Π(Y : U)(F : Y → U)(y y' : Y). El(F y) → El(F y')
```
(a consistent MLTT type: transport-like). In SepTT, with `z, z'` crisp
(e.g. from `flet` on components of `n ⌜T⌝ G' x`, or closed), set
```
F  := λ(v : ♭○A). ⌜Id(♭○A, (box z)♭, v)⌝
e  := m ⌜♭○A⌝ F (box z)♭ (box z')♭ refl   :  Id(♭○A, (box z)♭, (box z')♭)
H(C, d, z, z', e)
```
- `F`'s variable `v` ranges over all of `♭○A`, so `⟦F⟧` must be a
  function of `⟦v⟧`. `v` is not a `β`-image, so `⟦F⟧ v` is the plain
  reading.
- `El(F (box z')♭) ≡ Id(♭○A, (box z)♭, (box z')♭)` judgementally. So the
  plain and the enriched readings must agree at `β`-images, or `⟦♭○A⟧`
  must record whether a point is a `β`-image.

So §23.4's "only `J` motives" is wrong: any code family passed to an
opaque function has the same effect.

### 24.3 Recording lifts in `♭○A` hits Open-Cong

To let `⟦F⟧ v` be enriched exactly at `β`-images, read
`♭○A ↦ Σ(s : ⟦A⟧_C). Lift(s)`, with `Lift((box a)♭) := ⟦a♭⟧`.
- Open-Cong: `(box M)♭ ≡ (box N)♭` whenever `M ≡_¶ N`, and `M` may be a
  `¶`-only body, e.g. `unbox z`, `f ⋆`, a stripped `Λ` applied to `errt`.
  So `Lift` must be partial, `Σ(D : Prop). D → ⟦A⟧`.
- Definedness computed from the body (`D(f ⋆) := P`, `D(f p) := ⊤`)
  gives different propositions for `¶`-equal bodies. This is §11.2's
  propext mismatch.
- Definedness computed from the shadow (the V-layer's validity of
  `s`) is invariant, but then the value needs a decoder from valid
  shadows. At function types that is §22's totality.

### 24.4 So the per-term route needs uniform injectivity after all

In §24.2 the endpoints `z, z'` can both be crisp variables bound to
components of an opaque output, and the path `e` comes from a second
opaque function through a code family. A compositional reading must
then turn a plain shadow path between two arbitrary carrier elements
into `Id(⟦A⟧, ε z, ε z')`. That is §22.1's uniform `inj`.

### 24.5 What this does and does not show

- It does **not** give a counterexample. The conclusion
  `Id(A, ε z, ε z')` is about values extracted from `n ⌜T⌝ …`, and no
  MLTT type can mention `⌜T⌝`. Without parametricity SepTT cannot tie
  these values to `n` at MLTT codes (§23.3).
- It **does** show that every *compositional* readback (one that
  translates the SepTT proof term by term, judgementally respecting
  substitution) needs uniform `inj`.
- Conservativity only asks for *some* MLTT inhabitant. So a proof that
  holds should be proof-irrelevant at H: a model or gluing argument
  in which MLTT types keep their meaning and H is justified by a
  property of the *model* rather than by a term-level decoding.

### 24.6 Next

- **Proof-irrelevant route.** Build, for an MLTT model `M`, a SepTT model
  whose MLTT fragment is `M` up to equivalence, with H valid by a
  property of the model, e.g. carriers of `♭A` restricted to elements
  that are unique over their shadow. Then:
  - H is trivial on those carriers;
  - the cost is that every closed crisp term must denote such an
    element. That is a fundamental lemma *for crisp terms only*, which
    is the forcing argument of §21.3 and approach A of §21.2.
- **Where that lemma is open:** the two cases of §22.3, i.e. argument
  types needing a double-negation shift, and codomain `U`. So the
  question becomes: are values of crisp terms unique over their shadows
  at those types? Classically yes. Constructively unknown, and this is
  now the precise thing to settle.
