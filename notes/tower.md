# The switch tower, built directly (12 Dec 2026)

This note answers `deep-conservativity.md` ("Route 1, B3: the switch squares
do not close at a finite level") the other way round. Instead of avoiding
the tower (`cone-coherence.md`), it builds it. The fundamental lemma is
stated for **cubes of every dimension `k` at once**, defined by meta-level
recursion on `k`. Each obligation is one of two kinds:
- a recursive call at a smaller measure;
- a *generic* operation on free cubes, defined by contracting the cube with
  `J`, or from function extensionality.

Coq files: `coq/theories/TowerSq.v`, `TowerGen.v`, `TowerPacked.v`,
`TowerN.v`, and from the second round `TowerFill.v` (the generator),
`TowerFillGen.v` (its generated output), `TowerFillN.v`,
`TowerFillCheck.v` and `TowerFun.v` (§10, §11), and from the third round
`TowerFund.v` and `TowerFundGen.v`, with the driver `coq/tools/tower_gen.sh`
(§12).

## 0. Verdict

- **The tower closes, externally.** Up to the four obstructions of §10,
  the following data can be defined by one meta-level recursion, uniform
  in `k`:
  - `fund^k`, the `k`-cells relating readings;
  - `σ^k`, the `(k+1)`-cells of substitution naturality;
  - the maps `Ẽ^k` and `Pres^k` between relation types, which are maps
    and not equivalences.
- **The measure** is the lexicographic pair `(D, k)`. Here `D` is the
  size of a derivation that carries all its presuppositions (§8).
- **No relation is ever composed.** Annotation-mode relations are
  structural families defined directly on all `2^k` corners. TC is
  therefore not a separate lemma: the square TC asks for *is* `fund²`
  of a square.
- **Boundaries are judgemental because the construction is external.** A
  cube's faces are meta-level data, and a face reached two ways is
  syntactically one `N`-term. Coq's own `Type` cannot host the
  uniform-in-`k` version: that would be the semi-cubical types problem
  (`TowerPacked.v`).
- **Mechanised by hand, `k ≤ 2`, all with judgemental boundaries:**
  - the switch transfer: the switch squares close, and so do the cubes of
    switch squares;
  - degeneracies, and the transfer computing on them;
  - structural `J^r` over unrelated corner types (`k = 1`), and the
    contraction principle at `k = 2`;
  - Reedy funext `Λ²`.
- **Second round (§11):**
  - **The generator.** One Gallina program, uniform in `k`, generates
    `Fill^k`, `Tr^d` and `CP^k` as named `N`-syntax.
  - **Shallow check.** Its output for `d, k ≤ 3`, with the computation
    laws, type-checks in Coq.
  - **Check in `N`.** `Tr^1`, `Tr^2`, `CP^1`, `CP^2` and the dimension-1
    laws are typed in `N` by the certified checker with conversion. The
    rest are listed as regression tests for that checker.
  - **`Λ³` is constructed** (`TowerFun.Lam3`), with the demanded
    judgemental boundary. Obstruction O3 is resolved at `k = 3`, and the
    recursion that gives every `k` is explicit (§11.3).
- **Third round (§12):**
  - **The fundamental lemma, generated.** `fund^k` is generated over a
    fragment (`U`, `El` of neutral codes, `Π` with a prop domain, `Σ`
    with a prop component, `Id`/`J` with domain annotations, prop codes
    with the former `‖A‖`, and switches).
  - **Shallow checks** pass for the reviewer's example (`J` domain
    annotations that differ in props) and for `Π` with a prop domain at
    `k ≤ 2`. `k = 3` is generated but too large to check as is.
  - **The switch at a degenerate `J`-headed type failed at `k = 1`.**
    Identity extension `IdExt^k` must be tower data: case (D) is not
    judgemental at `J` (§12.3).
- **Fourth round (§13):**
  - `IdExt` is generated in its "J on the context" form, and the switch
    example is accepted at `k = 1`.
  - Substituted sources are shared by `let`.
  - `k = 3` (and `E3` at `k = 2`) is blocked on checking `TrO3`.
  - §13.3 is the status table.
- **Not mechanised:**
  - `Λ^k` for `k ≥ 4` (the recursion is explicit, §11.3);
  - the cases of `fund^k` and `σ^k` in `N`;
  - the measure lemma (O4).

## 1. Setting

- **Normal forms.** We use the `nfLx`/`neLx` normal forms (`RDNfLx.v`).
  - Introductions are η-long.
  - Switches occur only at base types (`baseL`), with `T ≍ A`.
  - Instance types (`TB`, `TC`, `TR`, `TD`) appear as premises.
- **`≍`** is equality under `¶`. Proofs are irrelevant. Props in type
  positions of *annotations* collapse.
  - The annotations are the motives of `J`/`case` and, per the
    coordinator's review, the domain annotation `A` of `J` (`cong_J`).
  - Codes and props in term position are kept.
- **`N`** is MLTT + SProp + universes + `fe` (as an axiom constant), with
  no UIP. Its λ is Curry-style.
- **Readings.** `R(v) := fund⁰(v)`. The readings are the `0`-dimensional
  case of the lemma, so a cube's vertices are its readings by
  construction.

## 2. Cubes

### 2.1 Cubes of normal forms, directions, contexts

- **A `k`-cube** is a family of normal forms indexed by `{0,1}^k`:
  - terms `v_ε`;
  - their types `A_ε`;
  - their contexts `Γ_ε`.

  Every pair of corners is `≍`, and the same holds for every face.
- **Directions are ordered by creation, and a new direction is always
  last.** New directions come from:
  - the top-level comparison;
  - a switch (direction `T → A`);
  - substitution (`σ`, direction "before → after");
  - a `J`/`Id` level (the `e`-direction of `⟦Id⟧`).
- **A `k`-cube context** `Γ^{(k)}` has, for each variable `x : C`, a cell
  `x^f` for each face `f` of the `k`-cube. The type of `x^f` is
  `⟦C⟧^{dim f}` restricted to `f`, as a function of the lower cells
  `x^{∂f}`.
- **Degenerate directions.** When a switch or `σ` adds direction `k+1`,
  every variable already present gets **degenerate** cells in that
  direction (`S(x^g)`, below). Variables bound later, under binders of the
  new cube, get **free** cells.
- **No representative context.** The cone design's risk (a), contexts in
  different classes, does not arise: binders extend `Γ^{(k)}` by free
  cubes directly.

### 2.2 Reedy cells, last direction = identity direction

Fix a type `B`. The cells of a cube in `B` are defined by recursion on the
face `f`:
- for a vertex, `Fill_B(f) := B`;
- otherwise let `j` be the last direction of `f`. Then
  `Fill_B(f) := Id_{Fill(f[j:=1])}(Tr(tube_j(f), c_{f[j:=0]}), c_{f[j:=1]})`.

Here `tube_j(f)` is the set of cells of the proper faces of `f` that use
direction `j`. `Tr` transports a cell along a *vertical tube*, by `J` on
the tube's cells in order of dimension.
- At `k = 2` this is `Sq p0 p1 q0 q1 := tr2 q0 q1 p0 = p1`.
- At `k = 3` it is `Cube3 := tr3 (z's, V's) s0 = s1` (`TowerSq.v`).

**Over a `U`-cell.** For terms over types, the vertex type is the vertex
of the `U`-cell (Russell universes), and `Tr` also transports along the
vertical `U`-cells (`trO2`, `SqO`). This gives the cells of
`FillO^k(α; …)` over a `U`-cell `α`.

### 2.3 Degeneracies

- **Definition.** `S(c) := refl`, in the last direction only.
- **It is well typed judgementally:** `Tr` along a refl-tube computes to
  the identity (`Sq_deg`, `Cube3_deg`, `PO_deg`, `SqO_deg`).
- **Correction (§12.3): degeneracies in non-last directions are also
  needed.** The relation at `Id` appends the `e`-direction *after* the
  cube's directions. So a context variable `f : Id_X(a,b)` is degenerate
  in directions that are then not last. Its degenerate cell is `J` on
  `f`, which is well typed but is not `refl`.
- **Case (D) of the lemma.** Suppose a cube is degenerate in its last
  direction *in context*: the terms, the types, and the cells of all its
  free variables are degenerate there. Then `fund` of the cube is
  **defined** to be `S(fund` of the bottom face`)`.
  - This makes the context's degenerate cells agree with `fund`
    judgementally. Without it, `fund¹(C, C)` at `Π`-types would be `fe`
    of a pointwise refl, which is not `refl`.
  - Faces of a (D)-cube in old directions are (D)-cubes, so (D) is stable
    under faces.
  - A switch with `T ≡ A` then reads as `coe_refl (R n) ≡ R n`
    (`switch_trivial`, `fund1_switch_deg`).

### 2.4 Contraction principle (CP^k)

A free Reedy cube contracts to a point by `J`.
- **J-cells.** A face `f` of dimension ≥ 1 is a *J-cell* if all its
  coordinates after its last star are `0`.
- **Pairing.** `f ↦ f[j:=1]`, where `j` is the last star of `f`, is a
  bijection from J-cells to the faces other than `0…0` that are not
  J-cells.
- **The contraction.** Eliminate J-cells in order of increasing dimension.
  Each J-cell `c_f : Id(Tr(…), c_{f[j:=1]})` has, at that point, a
  canonical source and a free endpoint, so based `J` applies. Higher
  cells mentioning the endpoint go into the motive.
- **The result.** Every operation on free cubes can be *defined* by CP.
  It computes to the base case on degenerate input.
- **Instances.** `coe1`, `coe2`, `trO2`, `tr3`, `Jr1` and `CP2` are
  instances (`TowerSq.v`, `TowerGen.v`).

## 3. The generic library `G^k`

Each entry is a closed `N`-term family indexed by `k`. Its type is Reedy:
the faces of the output are the same operation at lower dimension,
applied to the faces of the input.

| op | input | output | defined by |
|---|---|---|---|
| `Tr^k` | `k`-cell, vertical tube | `k`-cell | CP |
| `coe^k_i` (switch transfer) | `(k+1)`-cell `Z` in `U` (direction `i`), `k`-cell over `Z|_{i=0}` | `k`-cell over `Z|_{i=1}`, faces `coe^{k-1}_i` of faces | CP on `Z` |
| `coe^{k,-}_i` | the same, from top to bottom | | CP |
| `ap^k_F` | cells of the arguments of a former `F ∈ {Π,Σ,Id,+,El}` | cell of `F(…)` in `U` | CP / functoriality |
| `apd^k` | function on `k`-cells, a `(k+1)`-cell | `(k+1)`-cell | CP |
| `J^r^k`, `case^r^k` | structural motive family, base cells, free `(y,q)`-tube | value at the tube | CP (`Jr1`, `CP2`) |
| `Λ^k` | pointwise `k`-cells with boundary `φ` | `k`-cell in `Π`/code families, boundary `Λ^{k-1}(φ)` | funext (below) |
| fillers | | the `(k+1)`-cell joining input and output of `coe`/`Tr` | CP (`coe1_fill`) |

**Λ^k (Reedy funext).** `Λ²` is mechanised (`TowerGen.Lam2`, and again as
`TowerFun.Lam2'`), and so is `Λ³` (`TowerFun.Lam3`). In each, the
output's boundary is *judgementally* `Λ` of the input's faces. §11.3 gives
the construction for all `k`, which replaces the 2LTT sketch below.

The general step is as follows.
- `Fill^k` of a `Π`-type, with boundary `∂`, receives a map from
  `Π a. Fill^k(happly^{<k}(∂) a)`. This is `sq_of_pointwise` at
  dimension `k`, by CP on the vertical sides and injectivity of
  `happly`.
- To get the input into that form, transport the pointwise cell along the
  tube of corrections `η^j : happly^j(Λ^j H) = H`, for `j < k`.
- This needs the `η^j` themselves to form a Reedy tube: `η^j` has
  vertical sides `η^{j-1}` on its faces.
  - At `k = 2` only `η¹` is used, and it is pointwise (`happly_fe`).
  - For all `k`, the `η^j` were first argued from the 2LTT fact that a
    levelwise equivalence of Reedy-fibrant diagrams has a Reedy-coherent
    homotopy inverse. §11.3 replaces this with an explicit recursion.

`Λ^k` is used for:
- `fund^k` at `Π`-codes, as `ap^k_Π` of the codomain family;
- `Pres^k` at `Π` (§4);
- the `λ` case of `σ^k`.

## 4. The relations: structural everywhere except at `El`-leaves and `U`

This is the presentation of `uniformity.md` §3.3 and §8, lifted to `k`:
`⟦A⟧^k(x-cells)` is defined by recursion on the common skeleton of the
`2^k` corners.

| type | `⟦·⟧^k` |
|---|---|
| prop as a type | `⊤` (corners may differ: annotation mode) |
| `Π(x:A).B` | `Π` (`x`-cells of a `k`-cube over `A`). `⟦B⟧^k(f^g(x|g))_g` |
| `Σ`, `𝟏`, `+` | componentwise; `+` is the nested `case` on corners, `⊥` on mismatched injections |
| `Id_A(a,b)` | the next level in the family `⟦A⟧^k`: `Id_{⟦A⟧^k(b-cells)}(Tr^{⟦A⟧^k}(e-tube, fund^k(a)), fund^k(b))`, a `(k+1)`-cube whose last direction is `e` |
| `U_i` | `Fill^k_U`: Id-cubes in `U` |
| `El m` (neutral code) | `FillO^k(fund^k(m-cube); x-cells)`: transport presentation |

- **Structural relations are not transitive at annotation-mode corners.**
  This does not matter, because nothing composes them. This covers the
  coordinator's example: `J` with domain annotations `Σk:X. El P_i`,
  `P ≠ Q`.
  - The principal argument's relation is `⟦Id_{Σk.El P}(a,b)⟧^k`, a
    family over all corners.
  - Its endpoints are related componentwise: `X` is term mode, so `X` has
    a `U`-cell, and `El P_i` gets `⊤`.
  - No path between the corner types is used.
- **Presentation maps** (maps, not equivalences, both Reedy):
  - `Pres^k_T : ⟦T⟧^k → FillO^k(fund^k(T))`, for term-mode cubes only.
    At `El`/`U` it is the identity, at `Id`/`+` componentwise, at `Π` it
    uses `Λ^k`.
  - `Pres'^k_A : FillO^k(fund^k(A)) → ⟦A⟧^k`, by `App^k`/CP. No funext.
  - Their composites are *never* required to be the identity. The switch
    uses one of each, and its boundary agrees because both are Reedy.
- **Substitution maps** `Ẽ^k_C : ⟦C⟧^k[x := a-cells, κ] → ⟦nf C[a]⟧^k`
  and `Ẽ^{k,-1}`, by recursion on `C` (`uniformity.md` §6, lifted):
  - at `El`-leaves: `coe^k` (resp. `coe^{k,-}`) along `σ^k(m; a)`;
  - at `Π`: contravariant in the domain;
  - at `Id`: lifted along the `e`-tube by CP;
  - the identity when `x ∉ FV(C)` (a meta-level test).
- **The homotopy** `ε^k : Ẽ^k ∘ Ẽ^{k,-1} = id` is needed only at
  variables bound after `x`, in `σ^k`. It is generic CP at `El`-leaves,
  and uses `apd^k` and `Λ^k` at `Π`.

## 5. The data and the statements

All of the following are defined at once, by recursion on `(D, k)`.

**fund^k.** For a `k`-cube `v ⇐ A` in `Γ^{(k)}`:
`fund^k(v) : ⟦A⟧^k(fund^{<k}(faces of v))`.
- The boundary is judgemental, since `⟦·⟧^k` takes the face cells as
  arguments.
- For `U`-valued cubes, `⟦U⟧^k = Fill_U^k`. So `fund^k` of a type cube is
  a `U`-cell, and `fund^{k+1}` of a cube of types is a `(k+1)`-cell
  between `U`-cells.

**σ^k (substitution naturality, as data).** For `C` in `Γ, x:F, Δ` and a
cube `a ⇐ F`, `σ^k(C; a)` is a `(k+1)`-cell whose last direction is the
substitution:
```
σ^k(C; a) : Id_{⟦nf T[a]⟧^k}( Tr(σ^{<k}(faces), Ẽ^k_T(fund^k(C)[x:=fund^k(a), κ])), fund^k(nf C[a]) )
```
At `U` this is an Id-cube in `U` from `fund^k(C)[a]` to `fund^k(nf C[a])`.
These are the "substitution lemmas as data" of the review. In the tower
they are simply the next dimension.

## 6. The cases of `fund^k`

In each case below, "boundary" means: the faces of the defined cell are
the same case at lower `k`.
- **(D)** The cube is degenerate in its last direction in context:
  `S(fund^{k-1}(bottom))` (§2.3).
- **Variable.** The context cell `x^⊤`.
- **λ.** `fund^k(λx.b) := λ(x-cells). fund^k(b)`, with free `x`-cells.
  - The boundary holds by β: `(λ x. fund^j(b|g))(x|g) ≡ fund^j(b|g)[x|g]`.
  - No funext is used.
- **Application** `n a ⇒ nf C[a]`:
  `Ẽ^k_C(fund^k(n)(fund^k(a)))`. The instance type is reconciled by
  `σ^k(C; a)` inside `Ẽ`.
- **`fst`/`snd`** go componentwise, with `Ẽ` at `snd`.
- **Pairs, `inl`/`inr`, `tt`** are componentwise.
- **`refl a`.** `S(fund^k(a))`, which is `refl` in the family `⟦X⟧^k`.
  It is well typed judgementally, since `Tr` on the refl-tube computes.
- **`J_B(d,a,b,e)`.**
  1. `J^r^k`, that is CP over the free `(y,q)`-tube, gives
     `⟦B⟧^k[b-cells, e-cells]` of the `2^k` `J`-terms. The motive family
     is the *structural* `⟦B⟧^k` in context `Γ^{(k)}, (y,q)`-cells, so
     its props may differ, and so may `J`'s domain annotations.
  2. `d` enters as `Ẽ^{k,-1}_B(fund^k(d))`, since
     `d ⇐ nf B[a, refl]`.
  3. `Ẽ^k_B` along `σ^k(B; b, e)` lands in `⟦nf B[b,e]⟧^k`.

  No contextual path `π` and no convoy are needed. Those were artefacts of
  insisting on transport presentations at motives.
- **`case_C(l, r, s)`.** `case^r^k`: nested `case` on the `2^k`
  scrutinee corners. Mismatched corner combinations are eliminated by the
  `⊥` relation on an edge. Then `Ẽ^k` along `σ^k`, as for `J`.
- **`exfalso_C(p)`.** `exfalso` inhabits any relation, since some corner
  `p_ε : ⊥` is available.
- **Props.** Proofs: `⊤`. Prop codes in term position: cells in
  `U`/SProp, by `ap^k` of the formers.
- **Codes** `Π, Σ, Id, +, 𝟏, U` at `U`:
  - `ap^k_F` of the components' cells;
  - at `Π`/`Σ`, the family's cell is `Λ^k` of the structural cell;
  - at `Id`, the endpoints go through `Pres^k`.
- **`El` of a neutral code.** The neutral case at type `U` (base type).
- **Switch** `n ⇐ A`, with `n ⇒ T` and `T ≍ A` at a base type:
  ```
  fund^k(sw) := Pres'^k_A( coe^k_{k+1}( fund^{k+1}(Z), Pres^k_T(fund^k(n)) ) )
  ```
  where `Z` is the `(k+1)`-cube of types (`T`-face, `A`-face; the new
  direction is last), in the degenerate extension of `Γ^{(k)}`.
  - **Bottom of `fund^{k+1}(Z)`.** It is `fund^k(T)` and its top is
    `fund^k(A)`, both judgementally (Reedy).
  - **Vertical edges.** They are the switch paths `ζ_ε = fund¹(T_ε, A_ε)`.
    These are judgementally the ones the readings use, because:
    - the vertical edge of `Z` at `ε` is computed in the degenerate
      1-context;
    - the readings compute `ζ_ε` in that same context;
    - (D) makes the degenerate cells agree.
  - **The output's faces** are `fund^{k-1}` of the faces of `sw`. This is
    the closing of the switch squares. It is mechanised for `k = 1, 2` as
    `fund1_switch := coe1 Z fn` and `fund2_switch := coe2 W c`: the
    output's edges are judgementally `fund1_switch` of the edge data.
- **`fe` (the constant).** In normal forms `fe` occurs as a neutral head.
  Its cell is the relation of `fe` with itself in `Γ^{(k)}`. This is a
  closed generic `k`-cell, defined by CP and `Λ^k`: `fe` commutes with
  `happly^k`. It lies in the degenerate part (a constant), so (D) applies
  to it, *except* when its arguments have non-degenerate cells. That case
  is `apd^k` of `fe` along those cells (generic).

## 7. The cases of `σ^k(C; a)`

The recursion is on `C`, and at redexes on the type of `x`, as in
hereditary substitution.
- **`x` itself.** `Ẽ_F = id`, since `x ∉ FV(F)`. The cell is
  `S(fund^k(a))`.
- **Other variables.** For `y` bound after `x`: `ε^k` (§4). Otherwise
  `S`.
- **λ, pairs, codes.** `Λ^k`/componentwise/`ap^k` of the components'
  `σ^k`.
- **Redex `x b`** with `a = λ y. e`. β is judgemental for structural `Π`
  cells: `(λ y-cells. fund^k(e)) (fund^k(b)[a]) ≡ fund^k(e)[y := …]`. So
  `σ^k(x b; a) := σ^k(e; nf b[a])` composed with `Ẽ`'s functoriality
  along `σ^k(b; a)`. That last step is `apd^k` of a family map along a
  last-direction cell (generic). The type of `y` is smaller.
- **Switch inside `C`.** `fund^k(sw)[a]` and `fund^k(nf sw[a])` are both
  `coe^k` along `fund^{k+1}(Z)[a]` and `fund^{k+1}(nf Z[a])`. These are
  related by **`σ^{k+1}(Z; a)`**, a `(k+2)`-cell. The comparison is
  `coe^{k+1}` along it, in the *switch* direction `k+1`, which is not the
  last direction. That is `coe^k_i` with `i ≠ last`, generic by CP
  (§2.4). This is where the tower goes up inside `σ`.
- **`J`/`case` inside `C`.** `J^r^k` is CP, so it commutes with `Ẽ` by
  CP on the `(y,q)`-tube.

## 8. The measure

- **`D(cube)`** is the maximum over corners of
  `|deriv(v_ε ⇐ A_ε)| + |deriv(A_ε)| + |deriv(Γ_ε)|`, in a derivation
  system that carries the derivations of every type it uses.
  - `nfLx` already carries the instance types (`TB`, `TC`, `TR`, `TD`) as
    premises.
  - Head-variable types come from the context derivation.
  - The expected type `A` of a switch comes from the parent's type
    derivation, which `D` includes.
- **Switch.** The new cube `Z` has corners `T_ε, A_ε ⇐ U`, with
  derivations strictly inside those of `n_ε` and `A_ε` (or of the
  context). So `D` decreases strictly while `k` grows by one.
- **(D).** Same `D`, and `k` decreases by one.
- **Structural cases.** Sub-derivations.
- **`σ^k` calls** happen inside one step of `fund^k` (application, `J`,
  `case`).
  - The `fund` calls they make are on subterms of the premise
    `nf C[a]`, so `D` is smaller.
  - Their own recursion is on `(|type of x|, C)`, as in hereditary
    substitution.
  - Their switch calls `σ^{k+1}`/`fund^{k+1}` are on switch types inside
    `C` or `nf C[a]`, so `D` is smaller.
- **Order.** `(D, k)` lexicographic, with the `σ` recursion nested.
  Well-founded, *given* the presupposition-complete derivations. Building
  those derivations (a variant of `nfLx` whose switch rule also carries
  `A ⇐ U`, plus context derivations) is a lemma still to prove.

## 9. The motive mismatch, checked

- Props may differ in type positions of motives and of `J`'s domain. They
  get `⊤`, and their structural relations are defined on all `2^k`
  corners.
- The relations are transported: along the switch's vertical direction,
  by `coe^k` (term mode only), and along `σ` by `Ẽ^k`, *per corner*.
- No composite `R₀₁ ∘ R₁₂` is ever formed:
  - CP replaces composition: it eliminates free cells and never glues two
    given ones.
  - `Pres'∘Pres` is never required to be the identity.
  - `ε^k` is used only for `Ẽ∘Ẽ^{-1}` on *one* corner family, which is a
    map composite, not a relation composite.
  - The `J`/`case` cases use the motive family itself, not paths between
    motive families. The convoy and the contextual paths of the cone
    design are not needed.
- One place to re-check when writing `Ẽ` at `Π` with an annotation-mode
  domain: `Ẽ^{-1}_D` must exist for structural `D`. It does, by the same
  recursion, since `D`'s leaves are `⊤` or term-mode `El`.

## 10. Status, obstructions, next steps

### Mechanised (no `Admitted`; only `fe`)

| file | lines | content |
|---|---|---|
| `TowerSq.v` | 254 | (1) Reedy `Sq`, `Cube3`, `PO`, `SqO`, with degeneracies `eq_refl` (judgementally typed). (2) `coe0`, `coe1`, `coe2`, `coe1_fill`, which compute on degenerate input (`coe1_deg`, `coe2_deg` are `eq_refl`). (3) `fund1_switch` and `fund2_switch`: the switch cases at `k = 1, 2`, whose outputs have judgementally the boundary that `fund` demands. (4) `coe1_dir1`: transfer in a non-last direction, by contraction. All closed. |
| `TowerGen.v` | 142 | (1) `Jr1`: structural `J^r` over unrelated corner types, with `Jr1_beta`. (2) `CP2`: contraction of a free 2-dimensional structural tube over four unrelated corner types. (3) `Lam2`: Reedy funext at `k = 2`, whose output sides are judgementally `fe` of the input homotopies; `fe` axiom only. |
| `TowerPacked.v` | 62 | The internal uniform-in-`k` encoding (iterated path spaces). Last-direction faces and degeneracies commute with `cmap` judgementally for variable `k`. The direction-1 face commutes only propositionally (`face1_cmap`); a `Fail` shows the judgemental version fails at `k = 2`. |
| `TowerN.v` | 64 | `tr2N` checked in `N` by `ckn`. The degenerate square is rejected by `ckn` (`sqdeg_not_checked`) and accepted by `RDACheck.ackn` (`sqdegN_ty`). |
| `TowerFill.v` | 358 | The generator (§11.1). `pairing_ok_small`: for `k ≤ 5`, J-cells are in bijection with endpoints. `cpDeep_closed`: the deep `CP^k` are closed for `k ≤ 3`. |
| `TowerFillGen.v` | 44 lines, 220 KB | Generated (DO NOT EDIT): `Tr1`–`Tr3`, `CP1`–`CP3`, and `Tr*_deg`, `CP*_beta` by `eq_refl`. |
| `TowerFillN.v` | 69 | Typed in `N` by `ackn`: `Tr^1`, `Tr^2`, `CP^1`, `CP^2`, `CP1_beta`, `Tr1_deg`. `ackn_regressions` lists the rest. |
| `TowerFillCheck.v` | 16 | `Tr1_tr2`: the generated `Tr1` is the hand-written `tr2`, up to a path. |
| `TowerFun.v` | 235 | Half-adjoint funext (`triangle`); pointwise evaluation of squares, with section and retraction (`Ev2`, `Inv2`, `sec2`, `ret2`); `Lam2'`, `eta2`, `Inv3`, `Lam3`. |

### Obstructions, precisely

- **(O1) Internal uniformity.** In Coq's `Type`, cubes indexed by a
  variable `k` with *all* faces judgemental are semi-cubical types.
  - The natural encoding fails at `k = 2` (`TowerPacked.v`).
  - The fundamental lemma needs non-last faces judgementally: the switch
    output's faces in old directions must be the lower switch cells
    (`fund2_switch`).
  - So the uniform construction must be *external*. That means a
    meta-level recursion on `k` producing `N`-syntax, which is 2LTT with
    an outer `nat`.
  - This is not a gap in the mathematics, but the prototype for `k ≥ 3`
    has to be generated, not written.
- **(O2) Checking in `N`.** `RDCheck.ck` compares types syntactically and
  cannot infer a literal `refl`. Every Reedy cell of dimension ≥ 2 needs
  `J`-β in its type: degeneracies, `coe^k`, `J^r^k`. Two ways forward:
  - a conversion-aware checker, with a verified normaliser for the `J`/β
    fragment;
  - `T_conv` derivations generated alongside the terms.
  - Status, 12 Dec, second round: the certified checker with conversion
    `RDACheck.ackn` is finished. It accepts `sqdegN` and the generated
    `Tr^1`, `Tr^2`, `CP^1`, `CP^2`. It rejected `CP^3`, `Tr^3`, `Tr2_deg`
    and `CP2_beta` (§11.2), which were recorded as regression tests.
  - Third round: with guided conversion it now accepts `Tr2_deg` and
    `CP2_beta` (`RDACheckTower.v`). `CP^3` and `Tr^3` are still pending.
- **(O3) `Λ^k` for all `k`.** It needs the funext corrections `η^j` as a
  Reedy tube. Resolved at `k = 3` by `TowerFun.Lam3`. The ingredient
  that was missing is a *half-adjoint* funext; the recursion for all `k`
  is §11.3. `Λ` is still the only generic family that is not plain CP:
  `fe` is an axiom, so it does not compute.
- **(O4) The measure** needs presupposition-complete derivations (§8):
  the switch rule `nfLx_ne` must also carry `A ⇐ U`. This is routine, but
  needs a substitution lemma for `nfLx`.

### Comparison with the cone route

- The tower needs **no bases, no choice of representatives, no context
  classes and no contextual motive paths**.
- It needs instead: external Reedy cubes, CP, `Λ^k` (O3), and checking
  with conversion (O2).
- **What the tower makes generic.** The cone design's obligations 5–8 are
  the cases `σ` and `J` here. There, each must be shown generic by
  cancellation. Here they are recursive calls one dimension up.

### Next steps

The first round's steps 1–3 (generator, checks at `k ≤ 3`, `Λ³`) are done
(§11). What remains:
1. **Extend the generator.** Add the switch transfer `coe^k_i` in any
   direction (so far `coe1_dir1` covers `k = 1`) and `J^r^k`, both by CP.
   Add the over-`U` cells `FillO^k`. All three have the same shape as
   `CP^k`: a different J-cell predicate and goal.
2. **Generate `Λ^k`** by the recursion of §11.3, and check `Λ⁴`
   shallowly.
3. **Fix the checker regressions** of §11.2. This is a task for the
   owner of the checker (annotation matching under `J`-β).
4. **Presupposition-complete `nfLx`** and the measure lemma (O4).
5. **Generate the cases of `fund^k`** over a fixed small fragment. Start
   with codes and `El` of variables and one switch, and check them
   shallowly at `k ≤ 3`.

## 11. Second round (12 Dec): generator, checks, `Λ³`

*(§12, the third round, revises §2.3 and the case (D).)*

### 11.1 The generator (`TowerFill.v`)

**One program, uniform in `k`.** It is the external construction of §2,
run inside Coq.
- **Faces** are `{0,1,*}`-vectors (`option bool`). The cell at face `f`
  is the `N`-variable `c<f>`, for example `c0x1`.
- **`fillT f`** is the type of `c<f>`.
  - A vertex has type `B`.
  - An edge has type `Id B c<f[j:=0]> c<f[j:=1]>`.
  - Otherwise it is
    `Id (fillT f[j:=1]) (Tr^{m-1} B args) c<f[j:=1]>`, where `j` is the
    last star and `m = dim f`.
  - `args` are the cells of the faces of `f`, in the standard argument
    order of `Tr^{m-1}` transported into `f` (`embed`). The order is:
    the bottom cells, then the tube telescope sorted by dimension, then
    the bottom face.
- **`Tr^d` and `CP^k`** are both one contraction routine, `go`.
  - It walks a telescope of cells and takes the first J-cell `f`. Its
    endpoint `g` comes earlier in the telescope.
  - It emits `J g f (Π later. goal) (λ later. go …) f`, applied to the
    later cells. The d-branch continues under the substitution
    `g ↦ source of f`, `f ↦ refl`.
  - The two combinators differ only in the J-cell predicate.
    - For `Tr^d`, the J-cells are the vertical cells and the endpoints
      are the top cells.
    - For `CP^k`, the J-cells are the faces with only `0`s after their
      last star (§2.4).
  - `pairing_ok_small` checks the pairing combinatorics for `k ≤ 5`.
- **Two modes.**
  - In shallow mode `Tr^d` is a global name.
  - In deep mode it is inlined as an ascription `Asc (trT d) (trB d)`, so
    the terms are closed `N`-syntax.

### 11.2 Checks

- **Shallow.** `TowerFillGen.v` is the printed output of
  `print_file 3 3`.
  - The output is printed by extraction to OCaml. Printing inside Coq
    overflows the stack at this size, about 220 KB.
  - Coq type-checks `Tr1`–`Tr3` (the `4`-cube transport is about
    36k nodes), `CP1`–`CP3`, `Tr{1,2,3}_deg` and `CP{1,2,3}_beta`. The
    laws hold by `eq_refl`: both combinators compute on degenerate input.
  - `Tr1_tr2` relates the generated `Tr1` to the hand-written `tr2`.
  - **Regenerating** `TowerFillGen.v`: extract `out := print_file 3 3`
    with `ExtrOcamlNativeString`, then run the extracted file with
    `List.iter print_string out` ("NL" is a newline).
- **In `N`** (`TowerFillN.v`, certified checker `RDACheck.ackn`, level 0):
  - **Typed:** `Tr^1`, `Tr^2`, `CP^1`, `CP^2`, `CP1_beta`, `Tr1_deg`.
  - **Rejected:** `CP^3`, `Tr^3`, `Tr2_deg` and `CP2_beta`, though they
    are accepted shallowly.
    - Each needs `J`-β of a `refl` *inside an application of `Tr^2` that
      occurs in a type*. That `refl` was elaborated against a type which
      is convertible to, but not syntactically equal to, the `J`'s
      annotation. This is the checker's stated limitation.
    - They are recorded as `ackn_regressions` (`Tr^3` takes about a
      minute to reject, so it is listed and not run).

### 11.3 `Λ³`, and `Λ^k` for all `k` (O3)

`TowerFun.Lam3` takes:
- eight functions;
- twelve pointwise homotopies;
- six pointwise squares;
- a pointwise cube.

It returns a `Cube3` whose six faces are *judgementally* `Lam2'` of the
pointwise faces, and whose edges are `fe` of the pointwise edges.

**The construction**, with `Ev_j` the pointwise evaluation of `j`-cells:
```
Λ^k(H) := Inv_k( λ a. transport of H a along the tube (η¹, …, η^{k-1}) )
η^j    := sec_j at Λ^j's input,   i.e.   Ev_j(Λ^j H) a = H a moved along η^{<j}
```
- **`Inv_k`** (`Inv3`) is `J` on the vertical tube, followed by
  injectivity of `Ev_{k-1}`. Injectivity comes from the *retraction*
  `ret_{k-1} : Inv_{k-1} ∘ Ev_{k-1} = id` (`ret2`). The retraction is
  plain `J`.
- **`η^{k-1}`** is the *section* `sec_{k-1} : Ev_{k-1} ∘ Inv_{k-1} = id`
  (`sec2`, `eta2`).
- **After `J` on the vertical tube**, `Ev_j` is `happly_Y ∘ ap Ev_{j-1}`,
  where `happly_Y` is funext one type up. So the section of `Ev_j` needs
  a section of `ap Ev_{j-1}`, and that needs `Ev_{j-1}` to be a
  *half-adjoint* equivalence.
- **At `j = 2`** this is the triangle
  `ap happly (ret₁ P) = ε'(happly P)` (`triangle`). Here `ε'` is the
  adjointified section of the standard library's
  `happly ∘ fe = id` (HoTT book 4.2.3).
- **For all `k`.** Adjointify each level's section from its retraction,
  by the same three lemmas: `eta_G`, `nat_htpy` and `solve_mid`. This
  gives `(Ev_j, Inv_j, sec_j, ret_j)` half-adjoint for every `j`, by
  recursion. No Reedy-coherence argument is needed beyond this.

So O3 is resolved at `k = 3` and reduced, for all `k`, to an explicit
recursion that uses only `J`, `fe` and adjointification. Generating it
(next step 2) would check `Λ⁴` the same way as `CP^3`.

## 12. Third round (12 Dec): the fundamental lemma, generated

### 12.1 Generator extensions (`TowerFund.v`)

All of these are uniform in the dimension and built by one contraction
routine, `go2`, over named cells.
- **`fillTy B c f`**: the cell type at face `f` of a cube in a fixed type
  `B`.
- **`fillO u c f`**: the cell type at face `f` of a cube of terms over a
  cube `u` of `U`-cells. This is the transport presentation at `El` of a
  neutral code.
- **`TrO^d`**: transport of a term cell along a vertical tube of
  `U`-cells and term cells.
- **`COE^m`**: the switch transfer.
  - It carries an `m`-cube of terms over the bottom face of an
    `(m+1)`-cube in `U` to its top face.
  - The faces of the output are `COE` of lower dimension, so its type is
    Reedy.
- **`JR`**: the relational `J` at a face.
  - It contracts the free `(y,q)`-tube.
  - The domain annotation `A` and the motive `B` are cubes whose corners
    may differ in props.
  - Their relations are structural families defined on all corners, with
    no composition.
- **Checked shallowly.** `Tr1`, `Tr2`, `TrO1`, `TrO2`, `COE1`, `COE2`
  and every `JR` of the `k ≤ 2` examples type-check in Coq
  (`TowerFundGen.v`). `Tr3` is checked in `TowerFillGen.v`. `TrO3` is
  generated but not checked.

### 12.2 The fundamental lemma over a fragment

**`fund px n C g`** is the cell at face `g` of a cube `C` of normal forms
(a function from corners to terms). **`relTy`** is the relation type at a
face, given the cells of its proper faces. **`relId`** is the relation of
`Id_A(a,b)`: the face `(g, e)` of the cube extended by the `e`-direction.

**The fragment:**
- the universe of codes `U`;
- `El` of a neutral code (a variable, or a code-valued `J`);
- `Π` with a prop domain;
- `Σ` with a prop second component;
- `Id`, `refl`, and `J` with a domain annotation;
- the prop codes `⊤` and prop variables, and the prop former `‖A‖`
  (`SSq`);
- switches.

**The relations:**
- structural at `Π`, `Σ` and props;
- the transport presentation (`fillO`) at `El` of a neutral;
- `Fill_U` at `U`.

**The context** is a single context, degenerate in every direction, as
in the readback. Binders, namely `J`'s `y`/`q` and proof `λ`s, get free
cells.

**Sharing.** With a prefix `px`, every relational `J` of an example is
emitted as a global, typed definition `px_y_face`. These definitions are
the Reedy names of §2.1. Without sharing, `k = 3` is about 100 MB;
with sharing it is 9 MB.

**Examples.** Corner `ε` uses a prop chosen among `P1`, `P2`, `⊤` and
`‖X‖`.
- **`E1`, the reviewer's example** (`cone-coherence.md` §6):
  - `m_ε = J_{Σk:X.El P_ε, y q. Id_X(x0, fst y)}(refl, (x0,p_ε), (w,p_ε), e_ε)`;
  - `e_ε = J_{X, y q. Id_{Σk:X.El P_ε}((x0,p_ε),(y,p_ε))}(refl, x0, w, f)`.

  So the corners have *different domain annotations* and principal
  arguments at unrelated types.
- **`E2`, `Π` with a prop domain in the motive:**
  `J_{X, y q. Π(_:El P_ε). Id_X(x0,y)}(λp. refl, x0, w, f) p_ε`.
- **`E3`, a switch:** `z : El c₀`, used at `El c_ε`. Here
  `c_ε = J_{Σk:X.El P_ε, y q. U}(X, (x0,p_ε), (w,p_ε), e_ε)` are
  code-valued `J`s with prop-different domain annotations.

**Results.** `sh tools/tower_gen.sh` (run from `coq/`) regenerates
`TowerFillGen.v`, and `TowerFundGen.v` at its default `2 2`; Coq checks
the latter in about 20 s.
- **`E1_k`, `E2_k` for `k = 0, 1, 2`: accepted.**
  - Each is a `k`-cell whose type is the relation demanded by the
    fundamental lemma, with the boundary given by the lower cells.
  - For `E1` this is the relational `J` over corners whose `J` domain
    annotations differ in props, with a structural relation at the
    principal argument and no composition.
- **`E1_3`, `E2_3`: generated but not checked.**
  - `sh tools/tower_gen.sh 3 3` produces them: 9 MB with sharing. The
    largest parts are `TrO3` (3.7 MB) and the `JR` at the top face
    (1.7 MB).
  - Checking that file was stopped after 41 min of CPU at 10 GB of
    memory, so `k = 3` is unverified.
  - Bringing it within reach needs sharing *inside* the combinators.
    Name the sources that `go2` substitutes instead of copying them.
- **`E3_0`: accepted.** This is the switch reading.
- **`JR` cells of `E3_1`: accepted.** These are the relational `J` at
  `U` on the 2-cube of switch types.
- **`E3_1` itself is *rejected*.** See §12.3.

### 12.3 The obstruction found: degenerate cubes and `J^r`

**What fails in `E3_1`.**
- The `T`-face of the switch cube is degenerate: `z`'s type `El c₀` is
  the same at both corners. So `z`'s cell there is `refl`.
- That `refl` must lie over the `U`-cell `fund¹(c₀, c₀)`.
- `fund¹(c₀, c₀)` is `J^r` on a degenerate cube. Its principal cells are
  `J`-terms over the variable `f`, so it does **not** compute to `refl`.

**Adding case (D) for code-valued `J`s does not help** (the
`e3_1D_file` experiment). (D) defines `fund(c₀,c₀) := refl`. The failure
then moves to the square `JR` on the switch types: its boundary at that
edge is `JR` of the edge, which is not `refl` (still the stuck-`J`
problem).

**Diagnosis.** `J^r` (CP in general) computes to the degenerate cell
only on *fully* degenerate input, where every free cell is `refl`. On
input that is degenerate in one direction it is stuck on the corner
paths of the other directions. So "fund of a degenerate cube is
judgementally degenerate", case (D) of §2.3, cannot hold at `J`-headed
codes. It holds at variables and at formers whose cells are built by
`refl`/`λ`.

**Consequence for the design.** Identity extension must be *data* in the
tower, like `σ^k`:
```
IdExt^k(C) : (k+1)-cell between fund^{k+1}(s C) and S(fund^k C)
```
It has Reedy boundary `IdExt^{k-1}` on faces. Context cells degenerate
over a `J`-headed type are transported along it.
- At `J` it is CP (J on the stuck corner paths).
- Elsewhere it is `ap` of the components' `IdExt`.
- At a switch it calls `IdExt^{k+1}` on the switch types.

So it is one more family of the same tower, with the same measure. It is
not yet generated.

**A second correction** (now in §2.3). With the `e`-direction of `⟦Id⟧`
appended last, context variables of `Id`-type need degeneracies in
non-last directions. The generator builds them as `J` on the variable
(`fund`, case `SVar` at `ctxTy = SId …`). They are well typed (`E1`,
`E2` use them), but they are not `refl`.

Prepending the `e`-direction instead makes them `refl`. It also lets CP
contract the last direction first, so that a cube degenerate in its last
direction computes *in its vertical tube*. But the same stuck-`J` problem
remains on the bottom face. So it does not remove the need for `IdExt`.

### 12.4 Not done

- **`Λ^k` generated, and `Λ⁴` checked (next step 2): not attempted this
  round.** The §11.3 recursion stands. Generating it needs the
  half-adjoint data `(Ev_j, Inv_j, sec_j, ret_j)` as generated
  combinators.
- **`IdExt^k`** (§12.3) and **`σ^k`** are not generated. Without
  `IdExt`, switches whose inferred type is a degenerate `J`-headed code
  (`E3`) cannot be checked beyond `k = 0`.

## 13. Fourth round (12 Dec): `IdExt`, sharing, status

### 13.1 `IdExt`, and the switch at `k = 1`

- **The context's cells over a `J`-headed type.** A context variable
  `x : El c` (here `z : El c₀`) gets its cell at a face `g` from the
  degenerate cube `(z, refl, …)`. That cube is carried by `COE^{dim g}`
  along the `(dim g + 1)`-cube `IdExt(c)` (`zCell`), which runs:
  - from the degenerate `U`-cube (vertices `ĉ`, `refl` above them),
  - to `fund` of the constant cube of `c`, which is stuck `JR`s;
  - with vertical sides `IdExt` of the faces.
- **Reedy typing.** The cell is Reedy by `COE`'s typing. At vertices it
  is `z`, because `IdExt` at a vertex is `refl`.
- **`IdExt(c)(h)` (`ieCell`)** is `J` on the context's path variable `f`,
  generalizing its endpoint `w`. At `f := refl` every `JR`, `J`-corner
  and degenerate cell of `f` computes, so the base case is `refl`.
- **Scope, honestly.**
  - This is `IdExt` for codes whose non-trivial structure comes from
    *one* context path variable with a variable endpoint: "J on the
    context". It is generic in `c` and in the dimension.
  - The general `IdExt` of §12.3 (CP on the generalized principal
    argument, recursive in `d`, with degenerate cells `D(t)` of
    non-variable paths) is not generated.
  - Contexts with loops `l : x = x`, or with paths whose endpoint is not
    a variable, need it.
- **Corner names.** All corners of a `J`-cube must share binder names,
  so names are taken from corner `0…0` (`jyq`). The context's `c₀` uses
  its own names; its `JR`s are emitted separately (`exDefZ`), and they
  are α-equivalent to the switch cube's.
- **Result.**
  - `E3_1` is **accepted**. The `k = 1` fundamental lemma now holds at a
    switch whose inferred type is a degenerate `J`-headed code.
  - It is in the default `TowerFundGen.v` (`E1_0..2`, `E2_0..2`,
    `E3_0..1`; 406 KB; about 15 s).
  - **`E3_2`** needs `TrO3`, because its switch cube has dimension 3.
    See §13.2.

### 13.2 Sharing in `go2`

- **How.** `go2` now binds each substituted source once, by a `let` in
  the d-branch, and refers to it by name (`LetN`, printed as Coq `let`).
  The `refl` at the J-cell is `@eq_refl _ s_g`.
- **Sizes.** `TrO3` goes from 3.7 MB to 0.9 MB. The `k = 3` file
  (`fund_file 3 3`: `E1_3`, `E2_3`, `E3_2`) goes from 9 MB to 5.8 MB.
- **Checking** (single `coqc`, `ulimit -v` 10 GB):
  - `fund_file 2 2` (default): accepted, 15 s.
  - `fund_file 3 2` (adds `TrO3` and `E3_2`): **out of memory** at
    10 GB after 45 min.
    - `TrO3` alone does not finish in 25 min (3.4 GB after 11 min). For
      comparison, `Tr3` takes 10 s, `TrO2` 4 s and `COE2` 0.4 s. So
      `TrO3` is the bottleneck.
    - Its J-chain has about 80 steps, and each step's motive is a
      Π-telescope over the remaining cells, whose types carry
      `TrO2`-applications. Coq re-checks these telescopes at every step.
  - `fund_file 3 3` (adds `E1_3`, `E2_3`): not run, since it contains
    the `3 2` file.
  - **Next idea for `TrO3`.** Factor it as `J` on the vertical `U`-cells
    followed by the plain `Tr^3`: over `refl` `U`-cells, `fillO` is
    convertible to `fillTy`. Alternatively, emit the motives' recurring
    sub-telescopes as global definitions.

### 13.3 Status of the obligations

"Hand" means written by hand in Coq. "Gen" means generated by the
uniform-in-`k` program and type-checked per instance. **No generated
family has a Coq proof of well-typedness for all `k`.** Only instances
are checked. For the pairing that underlies CP, there is a combinatorial
check for `k ≤ 5` (`pairing_ok_small`).

| obligation | hand | gen, shallow (Coq `Type`) | gen, in `N` (`ackn`) | uniform-in-`k` proof |
|---|---|---|---|---|
| Reedy cell types `Fill`, `FillO` | `k ≤ 3` (`Sq`, `Cube3`, `SqO`) | via `Tr^d` / `TrO^d` below | via `Tr^d` below | no |
| `Tr^d` | `d ≤ 2` (`tr2`, `tr3`) | `d ≤ 3` | `d ≤ 2`, with the β-law at `d ≤ 2` | no |
| `TrO^d` | `d ≤ 1` (`trO2`) | `d ≤ 2`; `d = 3` generated, check not finished (> 25 min) | not attempted | no |
| `CP^k`, with β-law | `k ≤ 2` (`CP2`) | `k ≤ 3` | `k ≤ 2` | no (pairing `k ≤ 5`) |
| switch transfer `COE^m` | `m ≤ 2` (`coe0`–`coe2`), non-last direction at `m = 1` | `m ≤ 2` | not attempted | no |
| relational `J` over prop-different annotations | `k ≤ 1` (`Jr1`, `CP2`) | `k ≤ 2` (`E1`, `E2`); `k = 3` generated, blocked on `TrO3` | no | no |
| switch case of `fund^k` | `k ≤ 2`, abstract (`fund2_switch`) | `E3`: `k ≤ 1`; `k = 2` generated, blocked on `TrO3` | no | no |
| non-last degeneracies of `Id`-typed variables | — | `k ≤ 2` | no | no |
| `IdExt` | — | "J on the context" form, checked up to `k = 1` | no | no |
| `Λ^k` (Reedy funext) | `k ≤ 3` (`Lam2`, `Lam2'`, `Lam3`) | no | no | recursion explicit (§11.3), not mechanised |
| `σ^k` (substitution naturality) | — | no | no | no |
| measure `(D, k)` | — | — | — | not proved (O4) |
| general `IdExt` (§12.3) | — | no | no | no |

### 13.4 Not done this round

`σ^k` (step 3) was not attempted.
