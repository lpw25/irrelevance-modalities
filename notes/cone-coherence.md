# Cone coherence: the Step B readback without a coherence tower (12 Dec 2026)

This is option 1 of `deep-conservativity.md`, in its corrected form
("cone + transport everywhere"). Every path between two readings in a
`≍`-class goes through a chosen base, *by definition*. Annotation-mode
differences (`J`/`case` motives) are bridged by *contextual* paths
through the eliminator's own path. The aim is that every remaining
coherence obligation is either definitional or generic path algebra,
provable by `J` on the relation arguments.

## 0. Setting

- `Γ` is a `¶`-free context of normal MLTT types (`nctxLx`). `Δ := R(Γ)`
  is its reading in `N`.
- Normal forms are `nfLx` (`RDNfLx.v`) with (P1)–(P3): relevant terms
  are η-long normal, and proofs are arbitrary.
- `≡` is phase-0 equality, which is the same as `¶`-equality
  (Eq-Contracted).
- **Classes.** A class of pairs `(v, A)`: `A ≡ A'` as types, and
  `v ≡ v'` at that type. Types are terms at sorts, so types have classes
  too.
- **Bases.** `β(v, A) = (z, Z)`. Here `Z` is the base of `A`'s class,
  and `z` is a normal form at `Z` in `v`'s class. The base is the least
  member under an enumeration of syntax; this needs decidability of `≡`
  (layer C), so no choice axiom.
- `simL` (B2) gives the same head, componentwise `≡` for term
  components, and `¶`-type-equality for annotation components.

## 1. Data (one mutual induction on class size, i.e. the size of `nfC`)

| object | type (in `Δ`) | meaning |
|---|---|---|
| `R(v ⇐ A)` | `R(A)` | reading |
| `c(v)` | `Id_{R(Z)}(coe_{c(A)} R(v), R(z))` | cone path to the base; `c(A) : Id_U(R A, R Z)` |
| `σ(B; a; TB)` | `Id_U(R(B)[R a], R(TB))` and its term analogue | substitution path, by recursion on the *target* normal form `TB` (so no hereditary substitution function is needed) |
| `π(B₁,B₂; e)` | path family between motive readings | contextual path: `ap_{B₁}γ · κ · ap_{B₂}γ⁻¹`, where `γ` contracts to `(b,e)` and `κ = c(B₁[b,e])·c(B₂[b,e])⁻¹` |
| `ρ(d₁, d₂; π)` | relation along a contextual path | for branches in annotation-different classes, by recursion on their *bases*, with sub-relations in cone form |

**Readings.**
- Introductions are structural. The domain of `λ` and the annotations
  are taken from the type; `N` is Curry-style.
- **Switch** (`n ⇒ T` checked at `A`): `coe_{c(T)·c(A)⁻¹} R(n)`. Here
  `T` and `A` are in one class.
- **Instances** (`n a ⇒ TB` and so on): `coe_{σ(B;a;TB)}(R(n) R(a))`.
- `J_B(d,a,b,e) ⇒ TR`: `coe_{σ}(J_{R B}(coe_{σ⁻¹} R(d), R(e)))`.
- `case` is read the same way. The convoy is used only in the
  *relation*, not in the reading.
- Proofs are read from their derivations. Any reading works, since `N`
  identifies proofs.

## 2. Obligations

1. **Typing** of every object: by construction.
2. **Cone form of relations.** For members `x, y` of one class:
   `rel(x,y) := c(x)·c(y)⁻¹`. TC is definitional.
3. **Switch squares.** All four types lie in one class: generic
   cancellation.
4. **Construction of `c(v)`**, by recursion on `(v, z_v)` (same head by
   B2), with every sub-relation in cone form.
   - Formers: the generic relational combinators `λ^r`, `app^r`,
     `pair^r`, `inl^r` and so on, *in transport presentation*: `coe`
     along `ap` of a former computes by `J` (conjugation, funext as an
     equivalence).
   - Neutrals with instance types: via `σ` and **(Nat-arg)**.
   - `J`/`case` heads: `J^r` (resp. `case^r` through the convoy),
     applied to the components' cone relations, the contextual motive
     path `π`, and `ρ` for branches.
5. **(Nat-arg).** For a fixed base family `Z` over `x : F` and members
   `a, a'` of one class, the following holds as a 2-cell:
   `σ(Z;a;·)·c(Z[a]) · (σ(Z;a';·)·c(Z[a']))⁻¹ = ap_{R Z}(rel(a,a'))`.
   It is proved by induction on `Z`. Members of one class share their
   base, so base-change paths cancel.
6. **(Nat-subst)**, for `σ` against `c`:
   `c(TB) = σ(B;a;TB)⁻¹ · c(B)[a] · c(nf Z_B[a])`, up to the
   coercions. Proved by induction on the target, with the same
   cancellation.
7. **Composition of `ρ`.** `ρ(d₁,d₂;π₁₂)·ρ(d₂,d₃;π₂₃) = ρ(d₁,d₃;π₁₂π₂₃)`.
   Induction on the bases: the leaves are cone-form (definitional) and
   the steps are functoriality of the combinators (generic). The
   contextual paths compose by obligation 2 at the instance.
8. **Functoriality of `J^r`/`case^r`** in all relation arguments: closed
   lemmas, by `J` on the arguments.
9. **End.** At the closed statement type `S`, which is an `N`-type with
   no switches: `R(S) ≡ S` up to one path, obtained by the binary
   relation on switch-free terms (uniformity).

## 3. Why no tower

- Every statement about relation proofs is phrased as `Id` in the
  relation type of the relevant type. So it is a single uniform
  statement, whatever the `Id`-depth of that type.
- No proof compares two independently constructed cells at a leaf:
  - leaves are cone paths, whose comparisons are definitional;
  - steps are generic lemmas about combinators.
- The earlier tower came from relating `fund(t₁,t₂)` and
  `fund(t₂,t₃)` built *independently*. Here no relation between two
  non-base members is ever constructed except as a cone composite.

## 4. Risks to check

- **(a)** Is `ρ` well-defined when a branch's base and the branch lie
  in different contexts? Context classes: `Γ, x:F` and `Γ, x:F'` with
  `F ≡ F'` read to the same `N`-context only after coercion. Bases of
  classes in extended contexts must be chosen in a fixed representative
  context, and transported along the context's cone paths.
- **(b)** Does `case` through the convoy really need only contextual
  paths? The branch context gains `w : inl x = n` *in the relation
  only*.
- **(c)** Is the measure well-founded? `σ` recurses on the target;
  `c` recurses on class size; `ρ` recurses on base size. Inferred types
  can be larger than the term.
- **(d)** Proofs read from derivations: their relevant subterms need
  readings at *given* types. That is existence only, but it needs
  `σ`/`c` for types that occur in derivations, which may be non-MLTT
  (`RDNfLGen` warns of this). Plausible fix: normalise the relevant
  subterms of proofs first.

## 5. Risk (d): reading proofs, with (P3)

Under (P3), proofs are not normalised (normalising them would need
impredicative normalisation). They are read by *bidirectional recursion
on the proof term itself*, not on its derivation.
- In the MLTT fragment, every binder annotation is an MLTT type
  (`mlttS (tlam _ X b)` requires `mlttS X`).
- So types inferred bidirectionally from the term are MLTT types, even
  where the original derivation chose non-MLTT intermediate types (the
  `ty_pair`/`ty_app` families).
- A β-redex `(λ(b:X).q) a` reads to an `N`-redex `(λb. R q) (R a)`, which
  `N` types by its own β.
- Mismatches between inferred and expected prop *types* are `≍` between
  MLTT types. They need only *maps* (props are irrelevant), which are
  built from the relevant readback's paths between the relevant subterms
  of the two types.
- Relevant subterms occurring in proofs (types, `Id` endpoints,
  arguments) are normalised by B1 and read by the relevant readback.

No coherence is needed for proofs. What remains to check:
- that bidirectional typing of MLTT proof terms succeeds whenever
  phase-0 typing does. That is a generation/inversion argument, with
  `RDNfLGen.gen` and phase-0 injectivity (`RDN0Inj`);
- that the annotations' normal forms exist.

## 6. Review (12 Dec): broken as stated; repair plausible

The adversarial review found a counterexample. Its shallow Coq checks
(Type-valued Id, no axioms) are `Jr`, `piCtx`, `Jctx_rel` and
`rho_is_e_relation`.

**The gap.** Obligation 4 assumes that the components `a, b, e` of a
`J`-headed member and those of its base lie in one class. That is false.
- `cong_J` compares the `J`'s *domain annotation* `A` as a type under
  `¶`, so props collapse there too.
- Example:
  - `e_i = J_{X,C_i}(λx.refl, x0, w, f)` with
    `C_i = Id_{Σk:X.El P_i}((x,p_i),(y,p_i))`;
  - `m_i = J_{Σk:X.El P_i, B}(λx.refl_{fst x}, (x0,p_i), (w,p_i), e_i)`.
  - The `m_i` are code-equal neutrals at `Id_X(x0,w)`, so they are in
    one class.
  - But the `e_i` and the endpoint types `A_i` are in different
    classes, and `Id_U(R A₁, R A₂)` does not hold in `N` (no propext).
- So `J^r` in transport presentation cannot be applied.
- The contextual path `π` needs `ρ` at `(a,refl)`. That amounts to a
  relation between `e₁` and `e₂`, which is only structural. With
  negative props it does not compose, and the tower returns through
  Nat-subst.

**Repair (plausible).**
- Descend the principal-argument spine to the *deepest* `J`/`case`
  frame whose principal argument has a type fixed by a variable or
  application head.
- That frame exists: domain annotations can diverge only when the
  principal argument is itself a `J`/`case`. Otherwise the switch at the
  principal argument forces code-equality.
- Abstract the whole elimination context above it over that argument's
  contractible space: the based path space, or the convoy singleton
  for `case`. Then relate by `J`-β at the centre.
- In the example, the abstracted families are code-equal
  (`Id_X(x0, y)`) and the relation is trivial.

**Further obligations found.**
1. **SL**, a substitution lemma for `σ`:
   `σ(E;v)[Ra]·σ(TE;a) = ap_{RE}(σ_v(a))·σ(E; nf v[a])`.
   - At switches it compares Nat-subst 2-cells used as *data*, so it is
     a 3-cell.
   - With three substitutions, associativity needs a 4-cell.
   - Likely generic over cones, but unproved.
2. **Θ.** `ρ`'s leaves are not definitionally in cone form. They need a
   conversion `π_leaf ⇒ c(u₁)c(u₂)⁻¹` (homotopy naturality,
   contractibility).
3. **Nat-subst for `ρ`** is required, including `J`-β cases.
4. **Measure.** `nfC` size is wrong, because `nfC` erases `J`'s `A`.
   Use the size of the `nfLx` derivation, including context and
   annotation types.

**Assessment.**
- Each repair so far has added obligations. Data-level higher cells
  (SL) appear even in the cone design.
- So "avoid the tower" is not clearly cheaper than "build the tower".
- Both are being pursued.
