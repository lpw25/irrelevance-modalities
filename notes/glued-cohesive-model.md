# A glued cohesive setting for SepTT: separated objects with equivalence relations

Status: design sketch. Nothing is mechanised and the model is not
complete; §8 lists what is missing. Paper §4.6, "The setoid model"
(`sec:obs-model`), summarises the categorical part and builds the model,
M_set, with casts by shape (details in `shape-transparency.md` §3).
There, as in every model of SepTT, unlocked judgemental equality stays
structural and only Id is extensional (`equality-reflection.md`), so the
first requirement of §0 below (observational unlocked ≡) is dropped.

Companion notes: `flat-sharp.md` (rules, and the two-level reading of
§2(f)), `observational-equality.md` ("Cohesion": the PER model this
makes precise).

## 0. What we want

A model of SepTT (formerly IGTT, and IGTT♭ in older notes; see
`separated-type-theory.md`) in which

- unlocked judgemental equality is *observational*, so funext can hold;
- judgemental equality under `Γ/♯` is *structural*;
- ♭ and ♯ are non-trivial, with `♭ ⊣ ♯`;
- `¶_c` is interpreted by an object `U` with "raw data but no valid
  data", so that `○_c A ≅ (𝟎 → A)` and `○_c` is observationally trivial.

The structural model of the paper (three layers in MLTT+SProp) reads ♭
and ♯ as the identity and refutes funext. Here we separate the two
levels:

- **W_i** (intensional): morphisms are raw maps; equality of morphisms
  is equality of raw maps (structural equality).
- **W_e** (extensional): W_i quotiented by the equality that observations
  respect (§3).

## 1. The gluing category

Fix a topos `T` (think `Set`). Let `Gl := T^→`:
- objects: maps `i : V → X` in `T`;
- morphisms `(V, X, i) → (V', X', i')`: pairs `(g : V → V', f : X → X')`
  with `f ∘ i = i' ∘ g`.

`X` is the raw data (including error points), `V` the valid data. This
is the Artin gluing of `T` along the identity functor; the
subterminal `U := (0 → 1)` is open, and `Gl` restricted to `U` is `T`
(the raw part).

## 2. Separated objects: S

`S` is the full subcategory of `Gl` on objects with `i` mono. Write
objects as `(X, V ↪ X)`.
- A morphism `(X, V) → (X', V')` is a map `f : X → X'` that restricts to
  `V → V'`. The restriction is unique because `V' ↪ X'` is mono, so
  **morphisms are determined by their raw part**.
- `S` is the category of **○-separated** objects of `Gl`, i.e. those
  separated for the *open* topology determined by `U` (a quasitopos;
  Johnstone, *Elephant* A4.4). The open modality on `Gl` is the
  exponential `(−)^U`, which sends `V → X` to `X → X` (§2 below), so
  its unit is mono exactly when `V → X` is. (An earlier version of this
  note said "closed topology"; that was wrong: the closed modality sends
  `V → X` to `V → 1`, and closed-separated objects have subterminal raw
  part.) Separation is exactly **Eq-Contracted** in the structural
  reading: two maps that agree after restricting to `U` (i.e. on raw
  data) are equal. Internally: identity is ○-modal,
  `(U → a = b) → a = b`, as for L-separated types (Christensen–Opie–
  Rijke–Scoccola, *Localization in HoTT*, arXiv:1807.04155). This is
  where the name *Separated* Type Theory comes from
  (`separated-type-theory.md` §1).

### Special objects
- terminal `1 := (1, 1)`;
- `U := (1, 0)`: raw point, no valid point. It interprets `¶_c`, and
  also SepTT's `𝟎` as a *type* (no valid elements; its raw part has an
  error point).

### Functors S ↔ T
```
  L_S X        := (X, 0)
  raw_S (X, V) := X
  C_S X        := (X, X)
  val_S (X, V) := V

  L_S ⊣ raw_S ⊣ C_S ⊣ val_S
```
Checks:
- `S((X,0), (Y,W)) = T(X, Y)`: the restriction condition is vacuous.
- `S((X,V), (Y,Y)) = T(X, Y)`: every valid point lands in `Y`.
- `S((X,X), (Y,W)) = {f : X → Y | f(X) ⊆ W} = T(X, W)`, since `W ↪ Y`
  is mono.
- `L_S` and `C_S` are fully faithful.

Consequences:
- `Γ × U ≅ (raw Γ × 1, V × 0) = L_S(raw_S Γ)`: restricting by `¶_c`
  forgets validity and keeps raw data.
- **Open modality** `○_c := C_S ∘ raw_S : (X, V) ↦ (X, X)`. Every raw
  point is valid. The unit `η : (X, V) → (X, X)` is the identity on raw
  data, hence mono (that is H's structural content).
- **Closed modality** `●_c (X, V) := (1, supp V)`, where `supp V ↪ 1` is
  the image of `V → 1`. Under `U` it is trivial: `U × ●_c A ≅ U`.
- SepTT's empty type is `U` itself, and `○_c U = (1, 1)` has a valid
  point: `○_c 𝟎` is inhabited. This is why `¶_c` is "semantically
  false" and `○_c A ≅ (𝟎 → A)`.

## 3. Adding observational equality: E

Objects of `E`: triples `(X, V, R)` with `(X, V) ∈ S` and
`R ↪ V × V` an equivalence relation on `V`.

Morphisms `(X, V, R) → (X', V', R')`: maps `f : X → X'` that restrict to
`V → V'` and such that `f × f` restricts to `R → R'`.

Two notions of equality of morphisms:
- **structural**: `f = g` as maps `X → X'` (this is equality in `E`;
  this is W_i);
- **observational**: `f ≈ g` iff `(f v, g w) ∈ R'` for all `(v, w) ∈ R`.
  `≈` is a congruence (it is an equivalence relation on each hom-set
  because `R, R'` are equivalence relations, and composition preserves
  it). `E/≈` is W_e.

### Cohesion over S
```
  Π_0 (X, V, R) := (X/~, V/R)     where ~ := R ∪ Δ_X
  Δ   (X, V)    := (X, V, Δ_V)
  U_E (X, V, R) := (X, V)
  ∇   (X, V)    := (X, V, V × V)

  Π_0 ⊣ Δ ⊣ U_E ⊣ ∇
```
- `~` is an equivalence relation on `X` because `R` is one on `V`. The
  map `V/R → X/~` is mono, since `~` restricted to `V` is `R`. So
  `Π_0` lands in `S`.

Adjunction checks:
- `Π_0 ⊣ Δ`: `E((X,V,R), (Y,W,Δ_W))` = maps `X → Y` restricting to
  `V → W` and constant on `R`-classes = maps `X/~ → Y` restricting to
  `V/R → W` = `S(Π_0(X,V,R), (Y,W))`.
- `Δ ⊣ U_E`: `E((X,V,Δ_V), (Y,W,R'))` = maps restricting `V → W`; the
  relation condition is automatic since `R'` is reflexive on `W`.
- `U_E ⊣ ∇`: `E((X,V,R), (Y,W,W×W))` = maps restricting `V → W`; the
  relation condition is automatic.
- `Δ` and `∇` are fully faithful (`U_E Δ = U_E ∇ = id`).
- `Π_0 Δ ≅ id`, and the points-to-pieces map `U_E → Π_0` (the quotient)
  is epi: "pieces have points", as in Lawvere's axiomatic cohesion.

Modalities on `E`:
- `♭ := Δ ∘ U_E : (X, V, R) ↦ (X, V, Δ_V)`. Same data, structural
  equality. `Id(♭A, a♭, b♭)` is structural equality.
- `♯ := ∇ ∘ U_E : (X, V, R) ↦ (X, V, V × V)`. Same data, all valid
  elements equal. A map into `♯A` need not respect the relation on its
  domain: this is ♯-Intro checking its body in `Γ/♯`.
- `ʃ := Δ ∘ Π_0`.
- `♭ ⊣ ♯` (composite of `Δ ⊣ U_E` and `U_E ⊣ ∇`, using `U_E Δ = id`).
- Locks: `Γ/♯` is `♭Γ` (every variable crisp; on terms
  `Tm(Γ, ♯A) ≅ Tm(♭Γ, A)`), and `Γ/♭` is the crisp part.

### Over T
```
  L_E X        := (X, 0, 0)
  raw_E        : forget V and R
  C_E X        := (X, X, X × X)

  L_E ⊣ raw_E ⊣ C_E
```
- `E((X,0,0), A) = T(X, raw A)` and `E(A, (Y,Y,Y×Y)) = T(raw A, Y)`.
- `Γ × U ≅ L_E(raw_E Γ)` with `U := (1, 0, 0)`.
- `○_c := C_E ∘ raw_E : (X, V, R) ↦ (X, X, X × X)`. All elements are
  related: `○_c A` is observationally trivial, like `𝟎 → A`, but
  structurally faithful (the unit is the identity on raw data, hence
  mono in `E`).

### Extensional meaning
`Q (X, V, R) := V/R`, a functor `E → T` that factors through `E/≈`.
- `E/≈ → T` is faithful by definition of `≈` (using reflexivity of the
  relations).
- Over `Set` with choice, and with inhabited raw carriers (as they are
  once error points are chosen, §8), it is also full and essentially
  surjective (`S ↦ (S, S, Δ_S)`), so `E/≈ ≃ Set`. Without inhabited
  carriers it is not full: `(1,0,0) → (0,0,0)` has no map but both
  have `Q = 0`.
- For general `T` it is faithful but not full: lifting a map
  `V/R → V'/R'` needs the quotient `V → V/R` to split.

## 4. Neither S nor E is a topos

- In `S`, `U = (1, 0) → (1, 1)` is mono and epi (morphisms are
  determined by raw parts, and the raw part is an iso) but not an iso
  (no valid point maps into `0`). Toposes are balanced, so `S` is not
  one.
- `Δ : S → E` is a left and a right adjoint, so it preserves monos and
  epis, and it is fully faithful, so it reflects isos. Hence
  `Δ(U → 1)` is mono, epi and not iso in `E`: `E` is not balanced
  either.

This is expected: Eq-Contracted (separation) is precisely a
non-balancedness, since `○_c` must be faithful on structure while having
a valid point where `A` has none.

## 5. The ¶_e variant

To interpret both phases, take objects
```
  (X_e, X_c, V, p : X_c → X_e, V ↪ X_c)
```
with only `V ↪ X_c` required mono. `X_e` is the erased data, `X_c` the
contracted data (ghosts included), `V` the valid data, matching the
three layers of the paper's structural model.
- `U_c := (1, 1, 0)` interprets `¶_c` and `U_e := (1, 0, 0)` interprets
  `¶_e`; `U_e → U_c`, so `¶_e ⇒ ¶_c`.
- `p` is not required mono: under `¶_c` ghost data is still relevant,
  and there is no Eq-Erased.
- `E` is built on these in the same way, with `R ↪ V × V`.

## 6. How the rules are read

- Unlocked `Γ ⊢ a ≡ b : A`: `a ≈ b` (W_e). **Wrong** (later finding): unsound for ♭-Intro congruence; judgemental equality must be structural in every model. See `equality-reflection.md`.
- `Γ/♯ ⊢ a ≡ b : A`: `a = b` as raw maps out of `♭Γ` (W_i).
- **Eq-Structural**: `a = b ⇒ a ≈ b` (since `a, b` respect `Γ`'s
  relation, being morphisms out of `Γ`).
- **Eq-Contracted♯**: restricting along `L_E raw_E ♭Γ → ♭Γ` is mono on
  raw maps (both sides have the same raw object), so structural
  equality under `U` implies structural equality.
- **Eq-Contracted** (unlocked) is *not* valid: `Γ × U` has no valid
  points, so every two maps are `≈`-equal there.
- **H_c at ♭-types**: `η : A → ○_c A` is mono in `E` (W_i).
- **Extension types are crisp**: `{A | ¶_c ↪ a}` is a subobject of `A`
  cut out by a raw equation; it respects `R` only if the boundary is
  constant along `R`, which holds for crisp boundaries.
- **∀** (general index, `separated-type-theory.md` §5): the family is
  constant under `♯`, `¶` (one raw carrier `T₀`), so `∀(i:I).T` is the
  subobject of `T₀` of elements valid in every `T(i)`: the pullback of
  `Π_i η` along the diagonal `○T₀ → Π(i:I).○T`. Pointwise `≈` and
  relation-respecting coincide, because transport in `i ↦ T(i)` does not
  change raw data. (For a ghost index the raw carrier is constant because
  the codomain does not depend on ghost data.)

## 7. Why not toposes

A topos-valued semantics would make `U → 1` mono and epi into an iso,
collapsing the structural distinction that SepTT's Eq-Contracted♯ and H
need. Quasitoposes of separated objects are the natural setting.

## 8. What is missing

1. **Chosen error points.** `exfalso` needs a chosen raw point in every
   type, `𝟎` included (`U = (1, 0)` has one). Types should be pointed in
   their raw part; the point need not be invalid (sums).
2. **Fibrancy.** `J` must transport along `R`: dependent types over
   `(X, V, R)` must be families with transport along related valid
   points, coherently (as in setoid models / observational type
   theory, Pujet–Tabareau). Without this, J into arbitrary motives is
   not interpreted.
3. **Universe.** A universe of fibrant pointed families, with its own
   relation (what is `R` on codes? equivalence, or code equality?).
4. **Dependent type structure.** Comprehension, Π, Σ, Id in `E` with
   fibrancy; local cartesian closure is plausible but unchecked.
5. **Crisp identity induction** must fail (it would derive ♭-funext from
   funext), and the model must refute it; check that `♭` does not
   preserve `Id`.

If these are solved, the model would show SepTT + funext consistent and
would be the starting point for conservativity over MLTT + SProp +
funext (`conservative-model.md` §§21–22).
