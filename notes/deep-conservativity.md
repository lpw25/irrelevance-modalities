# Deep mechanised conservativity (started 11 Dec 2026)

The user asked for the conservativity proof to be mechanised against the
actual syntax of SepTT (`Syntax.v`, `Typing.v`) and the actual target `N`
(`TSyntax.v`, `TTyping.v`), not against the shallow Rocq stand-in of the
`RB*.v` files. Files: `coq/theories/RD*.v`.

## The statement

`N` is `TTyping` (MLTT + SProp + Σ, sums, unit, Id with based J, ⊤, ⊥,
truncation, cumulative universes). Function extensionality is not a rule
of `TTyping`: it enters as context hypotheses. Since funext is a closed
`N`-type, "SepTT + funext" derivations are SepTT derivations in a context
`Φ, Γ` with `Φ` a list of funext hypotheses (finitely many levels).

**Theorem.** If `Φₙ, Γ ⊢ t : S` in SepTT, with `Γ` and `S` in the MLTT
fragment (`Extension.v`: `mwf`, `misty`), then
`⟦Φₘ, Γ⟧ ⊢ t' : ⟦S⟧` in `TTyping` for some `m ≥ n` and `t'`.

`⟦-⟧` is `RDFrag.nt` (translation of the fragment, with soundness).

## Components

1. **D0** `RDFrag.v`: `nt`, `nctx`, soundness of the fragment's rules.
2. **D1** `RDNf.v`: phase-0 normal forms `nf0`/`nfne0` (syntactic,
   typed, no η; bodies under `¶` unnormalised) and the statement
   `Normalisation0`.
3. **D2** readback core: the relation for the MLTT formers, with
   conversion along `N`-paths at neutrals; soundness by construction;
   renaming and substitution.
4. **CONV / uniformity**: readings of `¶`-equal terms are related; at the
   universe, related means path-equal. Needed already for the MLTT core:
   `J_P(d, e) ≡ J_{P'}(d, e)` in SepTT when `P`, `P'` have one shape
   (propositions in type position differ), but not in `N`.
5. **D3** modal formers, unions, intersections, coercion, `Param`
   (the E68 semantic category in `N` syntax).
6. **D4** phase-0 normalisation (`Normalisation0`).
7. Assembly.

## Design decisions

- Normal forms carry no η: the readback needs only that eliminations
  have neutral principal arguments. Normalisation is then easier too.
- Proofs are normalised (the readback of a proof term needs its normal
  form: a β-redex through a non-`N` type has no reading).
- Conversions in normal forms happen only where a neutral is checked
  against a type (`nf0_ne`), and at the reduction of a type to its head
  (`redTy0`), which on `N`-syntax is `N`-β.

## Log

- 11 Dec: plan; `RDNf.v` compiles; `RDFrag.v` delegated.

## D2 status (11 Dec, later)

- `RDCore.v`: the readback relation `RTm Cv Γ Δ t R v` (MLTT formers,
  `R_sub` for judgemental conversion/cumulativity, `R_conv` for transport
  along an admissible path `Cv`), sound by construction (`RTm_sound`).
- `RDExist.v`: `exist0`. Every MLTT phase-0 normal form has a reading at
  every reading of its type, given:
  - `O_conv`: readings of phase-0-equal types are *joined* (admissible
    paths both ways);
  - `O_inv`: a reading of a type reducing to a canonical type is joined
    to a canonical reading of the reduct;
  - renaming/substitution for `RTm` (`RDCoreSubst.v`, delegated).
- Finding (agent, `RDFrag.v`): `N` has no `Id`, `J`, `‖-‖` or relevant-Σ
  first component at a proposition; the readings use `idT`/`sigT`/`R`.

## Coherence: design (the remaining core)

`O_conv` is false for arbitrary `Cv` (a reading `coe h x` along a loop
`h : Bool = Bool` from the context is not path-equal to `x`). So `Cv`
must be the paths produced by the coherence construction itself, and
coherence is a *binary* statement about readings.

**One binary relation for three purposes.**
1. CONV: `¶`-equal terms in one context (variables *linked*:
   `x₂ := cast x₁`).
2. Motive propositions: `J_P(d,e)` vs `J_{P'}(d',e)` with `P`, `P'` of
   one shape. Proof variables bound under the motives are *unlinked*
   (`x₁ : P₁`, `x₂ : P₂`, relation `⊤`).
3. Structure-constancy (the paper's `rb-fl`): the premise
   `c ≡ c[j/i]` under `♯` and `¶` is `¶`-equality of `c(i)`, `c(j)` in a
   context where the index variables are *unlinked*.
So `rb-fl` and `rb-coh` are one lemma: readings of `¶`-equal terms in a
pair context are related.

**Glued universe relation.** At `U`, relate codes by
`(p : X₁ = X₂, ρ : X₁ → X₂ → U, e : Π x₁ x₂. ρ x₁ x₂ ≃ Id(coe p x₁, x₂))`.
Then `⟦El X⟧ := ρ` is compositional: substituting a canonical code `c`
for `X` gives `π₂(c^r)`, which is `c`'s structural relation by Σ-β, so
no naturality lemma (Nat) is needed. Related codes have a path (first
projection), so identity extension at `U` holds. The cost is one
presentation equivalence per code former (Π, Σ, Id, sums, unit, props,
`U`), each a closed `N`-term checked by `RDCheck`.

**β only up to paths.** A coerced canonical value in head position
(`(coe p λx.b) a`) arises after substitution, so readings respect β only
propositionally. The binary relation absorbs paths between values
(transport of relation proofs), so the fundamental lemma uses
propositional β, with coercion along `ap`-built paths pushed inside by
`J`.

## Two-step architecture (11 Dec, later): coherence by `¶`-equality

The coherence problems above come from reading into `N`, whose judgemental
equality lacks SepTT's `¶`-equalities. Split the readback in two.

- **Step A (the modal readback).** Read phase-0 normal forms into *MLTT
  syntax typed in SepTT itself* (`typ` at phase 0, with SepTT's
  conversion). Two terms of the same type are equal at phase 0 exactly
  when they are `¶`-equal (Eq-Contracted). So every coherence question of
  Step A is a *judgemental* `¶`-equality of readings, provable in SepTT,
  with no paths, no presentations and no 2-cells.
  - Structure: a phase-0 reading `⟦t⟧` of `nf0` forms, and a `¶`-reading
    `ρ(w)` of `¶`-normal forms `w = nfC(t)` (proofs are `⋆`, which is fine
    under `¶`).
  - Key lemma (**commutation**): `⟦t⟧ ≡ ρ(ε t)` under `¶`. Then `¶`-equal
    normal forms have `¶`-equal, hence phase-0-equal, readings.
  - E68's shape reading is `ρ`, its ordinary reading is `⟦-⟧`, and its
    coherence (`ost ∘ sh = ord`) is the commutation lemma. So the bridge
    holds judgementally in the SepTT target.
  - `rb-fl` (structure-constancy): if `c(i) ≡ c(j)` under `♯` and `¶`,
    then `⟦c(i)⟧ ≡ ⟦c(j)⟧`, by commutation and Eq-Contracted. This makes
    union observations index-independent judgementally.
  - Readings must be designed so that the validity-only information
    (proofs, motive props, ♭/○/♯/∀/∃ bookkeeping, pack indices, `coe`
    paths) is `¶`-invisible. Two examples:
    - read `flet` by pack *projections*, so commuting conversions and
      ♭-η hold;
    - read `coe` by a structural cast that moves only proofs, so it is
      `¶`-equal to the identity.
- **Step B (CONV).** An MLTT-syntax term typed in SepTT, in an `N`-context,
  reads into `N`. This is `RDExist.exist_mltt` plus the coherence oracles
  for MLTT only: the uniformity theorem (`uniformity.md`), isolated from
  every modal feature.
  - The only `N`-invisible difference between `¶`-equal MLTT normal forms
    is propositions in type positions of `J`/`case` motives.
  - A "frozen motive" reading (props instantiated at the endpoint, uses
    transported by `J`/convoy) makes these differences judgemental when
    the props sit on the Π/Σ spine of the motive.
  - It fails for props inside the type argument of an `Id` in the motive,
    so Step B still needs the binary relation with funext, for MLTT alone.

Final assembly: `Normalisation0` gives `nf0`; Step A gives an MLTT-syntax
reading typed in SepTT; Step B gives an `N`-term.

## D4 finding (12 Dec): `nf0` is not closed under conversion

Agent report; mechanised in `RDN0Inj.v`, `RDN0Obstr.v` and `RDN0Nf.v`.

**The obstruction.** `coe`, `unpack` and `letbox` never compute at
phase 0, but they compute under `¶`. By Eq-Contracted, a phase-0-neutral
type can therefore equal a canonical one.
- `T2 := coe_{x.𝕋₀}(refl ⋆, 𝟏)` is neutral at phase 0, and
  `T2 ≡ 𝟏` (`T2_eq`).
- `⋆` is in `nf0` at `𝟏` but not at `T2` (`star_not_nf0`).
- In context: `T := unpack s as (i,x) in (𝟏 → R)` is neutral and `≡ 𝟏 → R`.
  With `f : T`, the term `f ⋆` is a whnf but not in `nf0`
  (`fstar_not_nf0`). Its normal form needs a cast through the `unpack`.

So a reducibility relation that analyses types by phase-0 reduction
fails its conversion lemma.

**Proposed fix** (`RDN0Nf.v`: `nf0x`, with `nf0_nf0x` and
`Normalisation0 -> Normalisation0x`):
- types are taken up to conversion (`tyTo0`), not reduction;
- `coe` is a neutral head (`ne0x_coe`).

Proved tools: phase-0 injectivity and no-confusion of type formers
(`inj0_*`, `noconf0`), and phase-0 equality decided by layer C
(`tmeq0_iff_nf`, `tyeq0_iff_nf`, `chead_invariant`).

**What is still open.**
- A "head expansion" lemma: a type whose `¶`-code normal form is headed
  by a former is convertible at phase 0 to that former applied to
  phase-0 components. This needs stuck `unpack`/`letbox`/`coe` to be
  pushed inside.
- The relation and the fundamental lemma, comparable in size to layer C.

## Coherence: analysis of the routes (12 Dec)

Every route needs some two-dimensional statement. The options:

1. **Binary relation, with a structural relation at motives and
   transport elsewhere** (§ above, and `uniformity.md` §6–§9). It needs
   presentation equivalences and (Nat). At `¶`-mismatched switches the
   unary readings need same-side paths. Those come from the diagonal, so
   it also needs identity extension (`ρ`, `π`).
2. **Transport presentation everywhere, plus propext.** Propext is in
   the target, and the user allows it. Propext derives UIP for `SProp`
   (Hedberg: `p ↦ propext(idtoiff p)` is constant, because its argument
   is a proof).
   - Prop variance in `J` motives is between logically equivalent props,
     via the contractible based path space, so motive families are
     path-equal.
   - `case` becomes `J`-like when taken over the singleton
     `Σ z. n = z` (keep `w : n = z`).
   - So there are no structural relations, no presentation switches and
     no (Nat).
   - The cost is oracles for prop pairs (SProp hypotheses) and a
     transitivity coherence (TC) lemma for the same-side switch squares.
     TC is two-dimensional, and each Id level is handled by generic path
     algebra.
   - TC fails for structural (non-transitive) relations. That is a
     further reason for route 2.
3. **Judgemental coherence** (frozen motives, readings syntactically
   equal modulo proofs). This fails:
   - `κ` at Id-shapes is `ap`, which is not judgementally functorial;
   - so `J`-β under substitution, as in inferred types `B[a]`, breaks
     judgemental equality.
4. **Read relevant content from `¶`-normal forms** (`nfC`, which is
   mechanised, unique per class, and needs no phase-0 normalisation).
   Coherence is then automatic. But:
   - proofs (`⋆` in `nfC`) must come from phase-0 validity;
   - context variables need partial shapes;
   - so this is the E68 design (D3) made deep.

## Head expansion (12 Dec): checked

The open lemma of the D4 finding was: a phase-0 type whose ¶-code normal
form is headed by a former is phase-0 equal to that former applied to
phase-0 components. It holds. The mechanism has two parts.

1. **Commuting conversions are judgemental at phase 0.**
   - Both sides compute to the same term under ¶, so Eq-Contracted equates
     them whenever both are typed at one type.
   - Mechanised as full ∃-η (`STEscape.exists_eta_full`):
     `unpack s as [i]x in d[[i]x/z] ≡ d[s/z]` for any `d` over
     `z : ∃(i:A).B`. Likewise ♭ (`flat_eta`).
   - So a ¶-transparent eliminator buried in the spine of a type can be
     commuted to the top, and the β-redexes it was blocking then fire at
     phase 0.
2. **Re-elimination per component, at a dependent motive.**
   `unpack s as [i]x in Π(y:D).E` is equal to
   `Π(y : unpack s as [i]x in D). (unpack s as [i]x in λy.E) y`.
   - The codomain is re-unpacked at the motive
     `z ↦ Π(y : unpack z as [i]x in D). U`.
   - ∃-β turns that motive at `[i]x` into `Π(y:D).U`, so `λy.E` is typed
     even though `D` depends on the witness `x` and the family `B` depends
     on `i`.
   - Mechanised as `RDHeadExp.unpack_pi_expand`. It is fully general:
     `B` depends on `i`, and `D`, `E` depend on `x`. No axioms.
   - Its hypotheses take the body's constancy componentwise, for `D` and
     `E`. Injectivity of Π-codes under ¶ gives these from the constancy of
     the Π-code; that step is not yet mechanised.

The other cases follow the same pattern:
- **Other formers (Σ, Id, sums, …):** the same re-elimination.
- **`letbox`:** the same as `unpack`, since `●A` behaves like
  `∃(a:A).⊤` (`ClosedElim.v`).
- **`flet`:** by `flat_eta`.
- **`coe` at a code type:** `coe_{z.U}(e,v) ≡ v`, since both are typed
  at `U`.
- **`coe` at a family of codes**, e.g. `coe_{z. W z → U}(e, F) a`:
  - re-coe each component;
  - for a codomain that depends on the domain, coe over the singleton
    `Σ z. x = z`, with the family
    `(z,p) ↦ Π(w : W z). (coe_p(λw.D)) w → U`;
  - this typechecks because `coe` along `refl` is the identity at
    phase 0 (Eq-Contracted).
- **`sel`, `∀`-instantiation, Param application:** a ¶-normal form
  headed by these is neutral unless the head is itself one of the above.

So head expansion is not an obstruction. The proof is an induction on
¶-reduction to weak-head form, commuting and re-eliminating as above.
Mechanised so far: the `unpack`/Π case. The `coe` construction is on
paper only.

## Route 1, B3: the switch squares do not close at a finite level (12 Dec)

Working out the binary relation against the η-long normal forms
(`RDNfL.v`) shows that the switch squares need an unbounded tower of
coherences.

**Where the 2-cells come from.**
- A switch `n ⇐ A` with `n ⇒ T` and `T ≍ A` reads as `coe_ζ(n̂)`, where
  `ζ : T̂ = Â` is a path between readings of `¶`-equal normal types. It
  can only come from the binary relation at `U`: `ζ := fund(T, A)`.
- `T ≍ A` is *term mode* (code equality under `¶`). The two types differ
  only in annotations nested inside their terms, such as the motives of
  `J` and `case`. So `ζ` is non-trivial: it is `ap` of the formers
  along `J`-built paths.
- Relating two switches `coe_ζ₁ n̂₁` and `coe_ζ₂ n̂₂` at `(A₁, A₂)`, from
  `n̂₁ ~ n̂₂` at `(T₁, T₂)`, needs the square
  `fund(T₁,T₂)·ζ₂ = ζ₁·fund(A₁,A₂)`. This is TC, a 2-cell.
  - It is needed already for *existence* (`O_conv`), not only for
    uniqueness.
  - A structural square transfer, using only `ζ` and no TC, works at
    `Π`, `Σ`, props, `U` and sums.
  - It fails at `Id_X(a, b)`. There the endpoints' relation proofs must
    be compared around the square, so it needs TC for the terms `a`.

**Why it does not stop.**
- TC is generic path algebra at every former (`ap` is functorial, and
  `J_e` commutes with composition, by `J` on `e`) except at switches.
- At a switch, TC for terms needs the switch squares of the three
  pairs to compose. That is a 3-cell, built from TC of the switch types.
  At a switch nested inside those types, it needs 4-cells, and so on.
- The dimension needed is the nesting depth of switches inside types
  inside switches, which is unbounded. A uniform proof needs coherent
  `n`-simplices of paths for all `n`, defined at the meta level: the
  semi-simplicial-types problem, done externally.

**Base points do not rescue it.**
- Fixing a representative `Z` per `¶`-class and setting
  `fund(X, Y) := c(X)·c(Y)⁻¹` makes switch squares and TC generic.
- But the fundamental lemma needs substitution naturality,
  `c(t[a]) = c(t)[a]·c(z_t[a])`. This is again TC, for the three members
  `t[a]`, `z_t[a]` and `z_{t[a]}`.
- Distinct classes merge under substitution, so the base points cannot
  commute with substitution. Choosing canonical members compositionally
  is impossible: `exfalso` branches pin the motive's propositions.
- Route 2 (transport everywhere plus propext) has the same tower at
  `U`. Propext only gives UIP for `SProp`.

**What remains sound.** B1 (normalisation into `nfL`) and B2
(`¶`-inversion) are needed by any normal-form-based coherence proof. The
uniformity theorem (`≍`-equal terms are propositionally equal) is
unaffected: it is binary with no switches inside types. Only the
*coherent* readback that conservativity needs is affected.

## Option 1 refined: cone-based coherence (12 Dec)

The tower comes from independently built relation proofs that must be
compared (TC). The fix is to build *no* relation proof between two
arbitrary members of a `≍`-class. Every relation proof factors through a
chosen base member, *by definition*, including inside the structural
recursion. Then every comparison is generic path algebra.

**Classes and bases.**
- A *term-mode class* is a set of pairs `(t, A)` of normal forms with
  `A` phase-0 equal (that is, `¶`-code-equal) and `t` phase-0 equal at
  that type. Types are terms at a sort, so types have classes too.
- Each class has a base `(z_t, Z_A)`. Its type `Z_A` is the base of
  `A`'s class. The base is any member, chosen by a function: a least
  member, using decidability of `≍` (layer C) and an enumeration of
  syntax, so no choice axiom is needed.

**Cone paths `c`.**
- For each member, `c(t) : Id_{Ẑ_A}(coe_{c(A)} t̂, ẑ_t)`. At sorts,
  `c(A) : Id_U(Â, Ẑ_A)`, and `c(U) := refl`.
- `c(t)` is defined by structural recursion on the pair `(t, z_t)`:
  - **term-mode sub-positions** use the base-form relation
    `c(s)·c(s_z)⁻¹` of the components. That is, `s` and the base's
    component `s_z` are related through their own class base, *never*
    by a recursive pair construction;
  - **annotation-mode sub-positions** (the branches and motives of
    `J`/`case`) use `rel(s, s') := transfer⁻¹_{c(s),c(s')}(R(C, C'))`.
    Here `R(C, C')` is a structural relation proof between the *bases*
    of the two classes, itself defined by structural recursion on the
    bases with sub-relations in the same form.
- Term-mode relations are transport presentations. Structural relations
  occur only in annotation mode, where props may differ on the spine.

**Why each obligation is generic.**
- **TC is definitional.** For all members,
  `rel(x, y) = c(x)·c(y)⁻¹`.
- **Switch squares.** All four types of a square lie in one term-mode
  class, with one base. So both routes are `c(T₁)·c(A₂)⁻¹` up to
  generic cancellation.
- **Substitution naturality (Nat).** The statement is
  `c(nf t[a]) = ν⁻¹ · c(t)[a] · c(nf z_t[a])`, where
  `ν : t̂[â] = (nf t[a])^` is defined by mutual induction.
  - Members of one class share a base. So the base-change path
    `δ = c(nf z[a])` is common to every component, and the `δ`s cancel
    in `c(s)[a]·c(s_z)[a]⁻¹`.
  - Merged classes need no comparison between their old bases: each
    equation reduces separately to its components.
  - At β-positions of hereditary substitution, relational β for a
    transport presentation at `Π` is a generic 2-cell (the funext
    computation rule).
- **Transfer.** Structural annotation-mode relations are transported
  along term-mode `c`-paths by induction on the skeleton.
  - `Π`: conjugation; `coe` along `ap_Π` computes by `J`.
  - `Id`: the endpoints' relations are transfers of base relations, by
    definition.
  - `El m`: base form. Props: `⊤`. `U`: `Id`.
- **Identity extension on bases.** `R(C, C)` at a type class is
  equivalent to `Id` on the base type. This is needed where `J^r`
  returns a structural relation at a term-mode pair (the `J`'s own
  type).
- **No comparison of two independently built higher cells occurs.**
  Every cell is either defined in cone form or proved by generic path
  algebra from the cells of components.

**Layers to mechanise.**
- **L0:** a generic `N` library of closed terms checked by `ckn`:
  - `coe` along a composite;
  - conjugation for `ap` of `Π`/`Σ`/`Id`;
  - funext as an equivalence;
  - the 2-cells used above.
- **L1:** classes on `nfL` (B2 inversion) and base points.
- **L2/L3:** readings, `c`, `R`, transfer, Nat and identity extension,
  as one induction on class size (the size of `nfC`).
- **L4:** assembly with `NormalisationL` (B1).

### Correction: the cone needs transport everywhere (route 2's motives)

Checking the cone design at `J`-heads found a gap.
- The cone fixes TC for *term-mode* classes.
- But `c(m)`, for a `J`-headed member `m` against its base `z`, is
  built from a *structural* relation between their motives, whose
  props differ.
- Substitution naturality at such heads then compares
  `J^r(m, z)[a]·J^r(nf z[a], z')` with `J^r(nf m[a], z')`. That needs
  structural relations to compose, which they do not at negative
  props.

**The missing observation.** Inside `J_{B}(d, a, b, e)`:
- the motive props at the source are *logically equivalent* across
  members: `P_i(a,refl) ↔ P_i(b,e) ≡ P_j(b,e) ↔ P_j(a,refl)`, by
  transport along `e`;
- more strongly, the motive *families* are path-equal over the based
  path space. Contract `(y,q)` to `(b,e)`, use the class path there,
  and go back:
  `π(B_i,B_j)(y,q) := ap_{B_i}(γ)·κ_{ij}·ap_{B_j}(γ)⁻¹`.
- `case` is the same through the convoy, with `w : inl x = n` in the
  branch context.
- `exfalso` annotations and `λ` domains are read from the class type.

So no structural relation is needed anywhere: every relation is
`Id` after transport (route 2's presentation). Propext is not needed
either, since the contraction transports whole types.

**Coherence stays generic.**
- `π(B₁,B₂)·π(B₂,B₃) = ap_{B₁}γ·κ₁₂κ₂₃·ap_{B₃}γ⁻¹`, and
  `κ₁₂κ₂₃ = κ₁₃` holds by the cone (definitional).
- `c` at `J`-heads is the generic combinator `J^r` applied to the
  components' relations. Naturality and composition then follow from
  the functoriality of `J^r` in its relation arguments. This is a
  closed lemma, proved by path induction on those arguments.
- Branch bases are related along the contextual path by recursion on
  the motive's shape, using transport in `Π`/`Σ`/`Id` families
  (generic).

**The generic library (L0) therefore needs:**
- transport in `Π`/`Σ`/`Id`/sum families along a path;
- `coe` along `ap` of the formers;
- funext as an equivalence, derived from naive funext;
- the relational combinators `λ^r`, `app^r`, `pair^r`, `J^r`, `case^r`,
  together with their functoriality 2-cells.

## B1 report (12 Dec): `NormalisationL` as stated is false

Agent result, mechanised in `RDNfLCounter.v`, `RDNfLx.v`,
`RDNfLNoconf.v`, `RDNfLGen.v`, `RDNfLRen.v` and `RDNfLMain.v`. No axioms.

**Two counterexamples.**
- Code clauses only conclude at the minimal recorded sort.
  `⊢ ⊤ : ℙ` lifted to 𝕋₁ has no normal form (`NormalisationL_false`).
- Cumulativity: `X : 𝕋₀` used at `𝕋₁` (`NormalisationL_false_cumul`).

**Corrected definition** (`nfLx`):
- (P1) code clauses conclude at any sort above the minimal one;
- (P2) the switch also allows universe cumulativity;
- (P3, optional) any typed proof of a proposition is normal, as
  `nfC_irr` at layer C.

**Normalising proofs is hard.**
- It implies the consistency of the impredicative ℙ fragment
  (`NormalisationLx_consistent`, `polyid_prop`).
- So it would need a Girard-style candidates argument.
- **Decision: adopt (P3).** Relevant terms are normalised; proofs are
  not.

**Consequence for the readback.** Proofs are read from their own
derivations.
- Coherence there is trivial, because `N` identifies proofs.
- Relevant subterms of proofs need readings at a given type (existence
  only), through the relevant readback.

**Infrastructure.** Each of these is proved:
- `neLx_not_canonical`: relevant MLTT neutrals are whnf at phase c, and
  never phase-0 equal to a canonical code;
- `normal_codes_same_head`;
- generation lemmas for every MLTT former (`gen`);
- renaming stability (`nfLx_ren`).

**Wrong premise in the old plan.** Derivations of MLTT terms *can* pass
through non-MLTT types. Examples:
- `ty_conv` via `coe`-codes;
- the families of `ty_pair`/`ty_app`, which the term does not record.

So the normalisation proof must be by induction on terms (closures)
and must compare intermediate types only by phase-0 equality.

## B2 (12 Dec): ¶-inversion of normal forms, proved

`RDSimBase.v`, `RDSim.v` and `RDSimSound.v`; no axioms.

**The relation.** `simL Δ v1 A1 v2 A2 k` and `simNe` relate pairs in a
¶-world `Δ` into which both ¶-free contexts embed.
- Same head.
- Term components are related recursively.
- Annotations are compared by `tyeq` in `Δ`, Prop-Collapse included.
- Proofs are unconstrained.
- Type equations tie inferred and instance types.

**Main results.**
- `simL_complete0` / `simL_iff0'`: at phase 0, equality of two normal
  forms is equivalent to `simL` in `Γ,¶`.
- `simNe_complete0`: for neutrals used at one normal base type, it gives
  `simNe`, plus phase-0-equal inferred types.

**Why a ¶-world is needed.** Equal neutrals can have arguments at
types, and λ-bodies in contexts, that are equal only under ¶. The
example is two J's whose motives differ in props.

**Hypotheses.** It needs normal types (`nTy`) and normal contexts
(`nctxS`).

## B1 (12 Dec): phase-0 normalisation proved

`NormalisationLx_True` is proved in `RDNfLMain2.v` (20 files, about 4.3k
lines) and is closed under the global context. It covers the MLTT
fragment with (P1)–(P3).

The proof uses:
- a Kripke relation with packs indexed by head-normal types, trivial at
  ℙ;
- closures and strong induction on term size;
- comparison of intermediate types only by phase-0 equality.

Prerequisite lemmas proved along the way:
- context conversion of `Jctx`;
- functionality of the J motive in its three variables (`func3`).
