# The tower measure, mechanised (O4) (12 Dec 2026)

This note answers obstruction O4 of `tower.md` (§8, §10). Files:
- `coq/theories/RDNfLp.v`: the presupposition-complete normal forms, their
  sizes, and inversion with size bounds.
- `coq/theories/RDNfLpConv.v`: from `nfLx` to `nfLp`, and normalisation
  into `nfLp`.
- `coq/theories/RDNfLpMeasure.v`: the measure `D`, the call graph of
  `fund^k`, and well-foundedness.

No `Admitted`, no axioms. `Print Assumptions` is "Closed under the global
context" for `NormalisationLp_True`, `children_lt`, `tcall_wf`,
`switch_lt`, `app_sigma_lt` and `J_sigma_lt`.

## 1. The variant `nfLp` (`RDNfLp.v`)

`nfLp`/`neLp`/`ctyLp`/`nctxLp` live in `Type` and take the same `irrP`
parameter as `nfLx`. Their clauses are those of `nfLx`, with these changes:
- **(Q1) The switch carries its expected type.** `nfLp_ne` has the extra
  premise `nfLp Γ A (tsort k) (usort k)`.
- **(Q2) Every neutral carries its inferred type.**
  - `neLp_var` carries a `ctyLp Γ T k`, where `T` is the *weakened* type of
    the variable.
  - `neLp_fst` carries the derivation of `F`.
  - The other neutrals already carry `TB`, `TC`, `TR` and `B`.
  - `neLp_ty : neLp Γ n T k → ctyLp Γ T k` projects that premise out, and
    `neLp_ty_lt` shows it is strictly smaller.
- **(Q3) `ctyLp`, the type of a variable.** It is either `cty_nf`, a
  normal type derivation, or `cty_Jid`.
  - `cty_Jid` covers `Id_X(x, y)` with `x`, `y` variables of type `X`, and
    carries the derivation of `X`.
  - It is needed because the last entry `Id(A, x, y)` of `Jctx Γ A k` is
    not η-long when `A` is not a base type: variables at a `Π` type are not
    normal forms. So the type of the path variable of a `J` motive has no
    `nfLp` derivation.
- **(Q4) Contexts.** `nctxLp` has one normal type derivation per entry.
  `nctxLp_J` builds a whole `J` motive context `Jctx Γ A k` from the
  derivation of `A`.

**Sizes.** `sz_nf`, `sz_ne`, `sz_cty` and `sz_ctx` count one per node, plus
the sizes of the premises that are derivations. `Prop` premises count 0,
`cty_nf` adds nothing, and `sz_ctx` is the sum of the entries.

**Inversions with sizes.** `inv_pi`, `inv_sig`, `inv_sum`, `inv_id` and
`inv_closed` invert a type derivation. `cinv_*` do the same for a neutral's
type. `resum` and `reclosed` rebuild the scrutinee type at the sort the
context records. Each returns the sub-derivations together with a proof
that they are strictly smaller (at most as large, for `resum` and
`reclosed`).

**Canonical sort derivations.** `sortd` has size 1 (`sortd_sz`). In
general, `sz_sort` says every derivation whose subject is a sort has size
1.

## 2. `nfLx` gives `nfLp` (`RDNfLpConv.v`)

- **`nfLx_to_nfLp`.**
  - `nfLx Γ v A k → nctxLp Γ → nfLp Γ A (tsort k) (usort k) → inhabited (nfLp Γ v A k)`
  - `neLx Γ n T k → nctxLp Γ → inhabited (neLp Γ n T k)`

  The proof is by induction on `nfLx`.
  - **No substitution lemma and no hereditary substitution is needed.**
    Every instance type is already a premise of `nfLx`. Every other type
    that is used lies inside the derivation of the type of a premise:
    - `F` and `B` come from `cinv_pi` of the head's type;
    - the case branches come from `cinv_sum`;
    - the `J` domain comes from `cinv_id`, in both of its `ctyLp` forms.
  - **Variables.** `nctxLp_lookup` obtains the variable's `ctyLp` from the
    context derivation, by weakening (`nfLp_ren`, `neLp_ren`, `ctyLp_ren`:
    renaming as functions in `Type`).
- **`nctxLx_to_nctxLp`.** `nctxLx Γ → inhabited (nctxLp Γ)`.
- **`NormalisationLx_Lp`.** `NormalisationLx irrP → NormalisationLp irrP`.
  - `NormalisationLp` has the hypotheses of `NormalisationLx`.
  - It concludes that there is a `v` with `mlttS v`, `tmeq Γ t v A k` and
    `nfLx Γ v A k`, together with
    `inhabited (nctxLp Γ * nfLp Γ A (tsort k) (usort k) * nfLp Γ v A k)`.
- **`NormalisationLp_True : NormalisationLp True`.** This is the main
  theorem, and it is closed.

## 3. The measure (`RDNfLpMeasure.v`)

**Judgements.** `TJ` has three forms:
- `Jc` is checking: `v ⇐ A` with derivations of `Γ`, `A` and `v`;
- `Ji` is inference: `n ⇒ T`, where `T`'s derivation is inside `n`'s;
- `Jt` is a type: `T ⇐ U` with a `ctyLp` derivation of `T`.

**The measure of one corner, `Dm`.**
- `Dm (Jc) = sz v + sz A + sz Γ`;
- `Dm (Ji) = sz n + sz Γ`;
- `Dm (Jt) = 1 + sz T + sz Γ`. The 1 stands for `U`'s own derivation,
  which is `sortd`.

**Calls, `children`.** These are the calls `fund^k` makes on a corner, one
step down, written as functions of the derivations; inversions are made by
`inv_*`/`cinv_*`. They are the cases of tower.md §6:
- the formers' components;
- λ, pair, `inl`/`inr`, `refl`, `cbox`;
- **the switch:** the neutral, and the two corners `T ⇐ U` and `A ⇐ U` of
  the new cube `Z`;
- for every elimination:
  - the head and the arguments;
  - the motive or family, in its extended context;
  - the branches;
  - the instance type.

  The family and the instance type are the non-hereditary calls of `σ^k`.

**Results.**
- **`children_lt`** (`step c p → Dm c < Dm p`). This gives (a), (b) and (c)
  in every case.
- **(a) `switch_lt`.**
  - `sz_cty (neLp_ty dn) < sz_nf sw` and `sz_nf dA < sz_nf sw`;
  - both corners of `Z` and the neutral have strictly smaller `Dm` than the
    switch, whatever type derivation `dA'` the parent supplies.
- **(b) Structural cases.** All of them are in `children_lt`. Samples:
  `lam_lt`, `pi_lt`.
- **(c) `app_sigma_lt` and `J_sigma_lt`.**
  - The derivation of the instance type (`TB = nf B[a]`, `TR = nf B[a,b,e]`)
    is strictly inside the application or `J` node.
  - So is the derivation of the family `B` (in `Γ, x:F`, resp. `Jctx Γ A`),
    and so is the derivation of `A`.
  - The calls on all of these have smaller `Dm`.
- **`step_wf`.** `D` alone is well founded on the calls.
- **`tcall_wf`.** The lexicographic recursion on `(D, k)` is well founded.
  A call may:
  - stay at the same `k` (structural);
  - go to `k+1` on a child (a switch);
  - go to `k-1` on the same corner (case (D)).

A cube's `D` is the maximum over its corners. Each corner's child is
smaller than that corner, so the maximum decreases too. This is stated, not
formalised.

## 4. What in §8 is false, and the repairs

**(A) "derivations strictly inside those of `n_ε` and `A_ε` (or of the
context)".** The clause "or of the context" is false.
- `D` adds `|Γ|` on both sides, so a type derivation that is only inside
  the context derivation does not decrease.
- **Counterexample** (any `irrP`).
  - Let `Γ = P : ℙ, c : P, f : P → P, z : Id_P(f^m c, c)`. Consider the
    switch `z ⇐ Id_P(c, c)`. Here `T ≡ A` by proof irrelevance, and `A` is
    a base type.
  - **Under §8's design** (the type of `z` sits only in `Γ`'s derivation):
    - `D(parent) = |sw| + |A| + |Γ| = O(1) + |Γ|`;
    - the `T`-corner of `Z` has `D = |T| + 1 + |Γ| ≥ m + |Γ|`, when
      `f^m c` is derived as a neutral. With `irrP = False` that is its only
      derivation.
    - So for large `m`, `D` increases.
- **Repair (Q2).** `neLp_var` carries the weakened derivation of its type.
  `switch_lt` is then proved.

**(C) "The fund calls [of `σ^k`] are on subterms of the premise `nf C[a]`,
so `D` is smaller."** This is false at redexes. The statement the task
asked for (the derivation of `nf C[a]` is smaller than the node) is true;
it is `app_sigma_lt`/`J_sigma_lt`. But `σ^k(x b; a)` with `a = λy.e` also
needs `σ^k(b; a)`, whose endpoint is `fund^k(nf b[a])`. That intermediate
normal form is not a subterm of `nf C[a]`, of `C`, or of `a`.
- **Counterexample.** All codes are in `U₀`, and `𝟏 = tunitT`.
  - Definitions:
    - `x : Π(z:U₀). Π(w:(U₀→U₀)→U₀). U₀`;
    - `a := λz. λw. w (λq. z)`, so that `x s t ↦ t (λq. s)`;
    - `D₀ := 𝟏`, `D_{m+1} := x D_m (λh. Π(_ : h 𝟏). h 𝟏)`;
    - `b_m := λh. h D_m`;
    - `Γ := f : Π(x : …). x 𝟏 b_m`.
  - Consider the application `f a ⇒ nf (x 𝟏 b_m)[a]`.
    - Its derivation has size `O(m)`: `a` is constant, and `B = x 𝟏 b_m`
      is linear.
    - Its instance type is `nf B[a] = (λq.𝟏) D_m' ↦ 𝟏`, of size 1.
  - But `σ^k(B; a)` reaches the redex `x 𝟏 b_m`, where `w` is used (in head
    position).
    - It needs `fund^k(nf b_m[a]) = fund^k(λh. h D_m')`.
    - Here `D_m' = nf D_m[a]` satisfies `D_{m+1}' = Π(_ : D_m'). D_m'`, so
      its size is `≥ 2^m`.
  - So no bound on these calls in terms of `D(parent)` exists, and the
    nested `σ` recursion is not justified by `(D, k)`.
- **Related, in §7.** "Switch inside `C`": when `A_sw[a]` becomes a `Π`
  type, `nf sw[a]` is η-expanded. Then `fund^k(nf sw[a])` is a λ-cell, not
  a `coe^k`.
  - Example: `C = Π(w : x 𝟏). Id_{x 𝟏}(w, w)` with `x : U₀ → U₀` and
    `a = λz. Π(_:z). z`. Then
    `nf C[a] = Π(w : 𝟏→𝟏). Id(λv. w v, λv. w v)`.
  - This also breaks the claim that `σ`'s own recursion is on
    `(|type of x|, C)`. η-expansion at such a switch creates redexes whose
    types are not subterms of `x`'s type. With universes and large
    elimination, hereditary substitution has no syntactic termination
    measure.
- **Repairs.** None of these is mechanised.
  1. **Certificate-carrying derivations.** Each elimination node carries
     the σ-trace of its instance type: the `nfLp` derivations of every
     intermediate normal form σ visits. `D` then counts them, and (c) holds
     by construction.
     - Existence of traces is a hereditary-substitution theorem for `nfLp`.
     - Each intermediate's normal form comes from `NormalisationLx`, but
       the trace's *finiteness* is σ's termination, which is open (see the
       η remark above).
  2. **Recommended: a non-hereditary `σ`.** Define the readings on typing
     derivations of arbitrary MLTT terms, with substitution interpreted
     semantically, as the normalisation proof (`RDNfLSem`/`RDNfLFund*`)
     does. Then `σ^k` is the fundamental lemma at a substitution, and it
     needs no intermediate normal forms. `(D, k)` then only has to
     justify the switch and the structural calls, which are proved here.

## 5. Open gaps

- **(C), the hereditary part of `σ^k`.** Its calls are not bounded by `D`
  (§4 (C)), and the repairs are proposals.
- **`cty_Jid` corners.** The tower must read `Id_X(x, y)`, with η-short
  variable endpoints, as `ap_Id` of `fund(X)` and the two context cells.
  This is a small addition to tower.md §6.
- **Non-computational existence.** Derivations are obtained as
  `inhabited`, because `nfLx` is in `Prop`. That suffices for a meta-level
  recursion. A Coq-internal tower would need `nfLx` in `Type`, or would
  have to normalise into `nfLp` directly.
- **Not proved, and not needed here:**
  - size preservation of renaming;
  - the cube-level max lemma.
