# SepTT in Coq/Rocq

Separated Type Theory (SepTT; the logical path is still `IGTT`). Notation
in comments: the contracted phase is `¶` (`erestr` in the syntax), the
open and closed modalities are `○` and `●`.

The development is of SepTT itself, as in the paper (`paper.tex`):
- its syntax and typing;
- a translation into MLTT with strict propositions, with soundness and
  relative consistency;
- normalisation, and decidability of conversion.

Every main theorem is *Closed under the global context*: no axioms and no
admitted lemmas (`CheckAssumptions.v`). The removal of the earlier ghost
sorts and erased phase is recorded in `notes/ghost-free.md`.

## Build

Needs Coq 8.18 or later (tested with 8.18.0); `apt install coq` works.

```
make
```

A full build from clean takes a few minutes with `make -j8`.

## SepTT

`Syntax.v` has the sort-annotated syntax:
- sorts `kT i` (the universes `𝕋ᵢ`) and `kP` (`ℙ`, a relevant code of
  `𝕋₀`);
- one restriction `erestr` (`¶`), and `haspred G` says that `Γ` proves `¶`;
- locks `🔒♭`, `🔒♯` and crisp variables.

`SyntaxLemmas.v` has renaming and substitution lemmas.

`Typing.v` is the rule set: five mutually inductive judgements (`wf`,
`isty`, `typ`, `tyeq`, `tmeq`). It includes:
- every rule of the paper;
- a congruence rule for each term former;
- a type-level congruence for each type former. Those of `∀` and `∃`
  carry the constancy of their family, as their formation rules do.
- Prop-Collapse, and shape transparency at the type level (`○A ≅ A`,
  `♭A ≅ A`, `♯A ≅ A`, `∀(i:I).T ≅ T[a/i]`, `∃(i:I).T ≅ T[a/i]` in contexts
  proving `¶`);
- the code-level `○`-congruence (`cong_open`);
- parameterised types `Param(I)` (`tparam`, `tplam`, `tpapp`), with β,
  Param-Irr and congruences.

Weakening (by a variable or a restriction), single substitution and
cumulativity are primitive; the paper states them as admissible.

### Metatheory of the rules

- **Renaming** (`NRen.v`, `NRenC.v`): every judgement is stable under
  well-typed renamings, and under renamings that send a variable to one
  of an equal type (context conversion).
- **Substitution** (`NSubstTyp.v`, `substitution`): every judgement is
  stable under well-typed substitutions `wsub Δ σ Γ`, of any number of
  variables, through locks, restrictions and crisp variables. Instances:
  the three variables of a `J` motive, the two of the body of `unpack`,
  the substitutions of the premises of the eliminators, and context
  conversion.
- **Presupposition** (`Presup.v`, `presupposition`): `Γ ⊢ t : A` gives
  `Γ ⊢ A type`, `Γ ⊢ A ≅ B` gives both types, and `Γ ⊢ a ≡ b : A` gives
  both typings (`typ_isty`, `tyeq_isty_l`, `tyeq_isty_r`, `tmeq_typ_l`,
  `tmeq_typ_r`, `tmeq_isty`). One case, `J` computing on
  `refl x : Id(A, a, b)`, needs `refl x ≡ refl a`; it comes from the
  inversion of `refl x` at `Γ, ¶` in layer S of the normalisation proof,
  so `Presup.v` comes after `NEInv.v`.

## The translation and its soundness

The target (`TSyntax.v`, `TTyping.v`) is MLTT with:
- Russell-style universes `U_i` with cumulative subtyping;
- an impredicative universe `SProp` of definitionally proof-irrelevant
  propositions;
- Π, and Σ with η (also in `SProp`);
- a unit type with η, binary sums, identity types with based `J`;
- `⊤`, `⊥` and the truncation `‖A‖`.

`TTyping.v` is exactly what the model relies on. `TFunc.v` proves the
general substitution lemma.

The translation (`Translation.v`, `TransSubst.v`) has three layers, read
as shape, data beyond shape, and validity:

| Layer | Function | Context | Meaning |
|---|---|---|---|
| shape | `E` | `ctxE Γ` | the erased code of a type, and the shape of a term |
| contracted | `C` | `ctxC Γ` | visible under `¶` |
| validity | `V` | `ctxV Γ` | a strict proposition |

A context of phase `q` provides the layers up to `q`. A restriction
lowers the phase; no context has phase 0, which survives only as the
lowest value of `q ≤ ph Γ`.

The constructions that use these layers:
- **ℙ** is a relevant code with shape carrier `𝟏` and contracted fibre
  `SProp`.
- **`Param(I)`** has a single shape code. Its contracted component is a
  family of validity predicates over the components of `I`.
- **`∀(i:A).B`** and **`∃(i:A).B`** read `B` at the error element of `A`
  in the shape and contracted layers.
  - Their predicates quantify over, respectively exist in, the valid
    points of `A`.
  - This is sound because of the constancy premise under `🔒♯, ¶`.
- **`coe`** moves only validity.
- **`H`** (structural path induction) is `J` over `♭○A` with the motive
  and the base case at the fixed endpoint `a` only; the target `J` is
  based. Its layers are generic terms typed once in `SoundHGen.v`.

Each case of the induction is a lemma in one of `Sound.v` and
`SoundPi.v` … `SoundH.v`. `SoundMain.v` assembles them:
- `soundness`: every derivable judgement translates to derivable target
  judgements;
- `relative_consistency`: a closed proof of `𝟎` gives a closed target term
  of `⊥`.

## Normalisation and decidability of conversion

**Reduction** (`NRed.v`) has three phases:
- `ph0`: no `¶`;
- `phc`: term reduction under `¶`, where the introductions and
  eliminations of the validity-only formers compute away;
- `phs`: shape reduction of types, which also strips `○`, `♭`, `♯` and
  `∀`/`∃` (to the family at the error point) at the head.

**Layer S** (`NLRe.v` … `NFundMain.v`, `NFundParam.v`, `NEInv.v`) is a
logical relation at `¶`-worlds:
- types are analysed by shape reduction, and terms by phase-c reduction;
- propositions are collapsed;
- universe elements are codes with a pack for their decoding;
- `Param(I)` elements are families with one pack at every argument.

It gives:
- `fundamental`: every derivable judgement is valid;
- `reducible`: well-typed terms at `¶`-worlds are reducible;
- injectivity and no-confusion of shapes (`NEInv.v`).

**Layer C** (`CNf.v` … `CFundMain.v`) adds normal forms:
- `nfC`: η-long normal forms of terms. Propositions are erased, and data
  types are weak-head normalised.
- `nfT`: shape normal forms of types. Propositions are `⋆`, the
  validity-only heads are stripped, and the argument of a neutral `F a`
  is erased.

They are deterministic (`CNfDet.v`), stable under renaming (`CNfRen.v`)
and sound (`CNfSound.v`). The second relation (`CLR*.v`, `CValid.v`) gets
its packs from layer S. `fundamentalC` gives, in a context proving `¶`
(`CComplete.v`):
- `complete_c`: equal terms have a common `nfC`;
- `complete_ty_c`: equal types have a common `nfT`;
- `conv_iff_nf_c`, `tyeq_iff_nfT_c`: equality is equality of normal
  forms.

**Decidability** (`CDecide.v`, `Decide.v`). A normaliser with fuel
computes normal forms.

| Context | Terms | Types |
|---|---|---|
| proves `¶` | compared by `nfC` | compared by `nfT` |
| does not prove `¶` | compared at `Γ, ¶` | compared as codes (`tyeq_code_nopc`, using `cong_open`) |

The main theorem is `conversion_decidable`: term and type equality of
well-formed terms and types are decidable in every context.

## Derived rules

| File | Contents |
|---|---|
| `NDecl.v` | Declarative metatheory: renaming and substitution of judgements, locks, admissible rules (`eq_contracted_adm`, `coe_irr_adm`, `exists_irr_adm`, …) |
| `ShapeTransparency.v` | Shape transparency at the term level in any context proving `¶`, from the rules under `🔒♯, ¶`; `letbox_st` |
| `DeclAdm.v` | `tyeq_open` (the type-level `○`-congruence) and moving a `¶` below binders and locks |
| `STEscape.v` | Equations proved under `¶` that hold in `Γ` itself: full `♭`-η, `∃`-η, one-step `∀`-η and `Λ`-congruence; `○○A ≅ ○A` and its relatives (`open_open`, …) |
| `LocksPhase.v` | Locks under the phase (the paper's lemma) |
| `Functionality.v` | Functionality (the paper's lemma), as the paper states it |
| `ClosedElim.v` | Elimination of `●` into a proposition without the constancy premise; `●A ≅ ∃(a:A).𝟏`; descent of families over `●I` |
| `FunextDerivation.v` | SepTT refutes structural function extensionality at `♭`, using `H` |
| `Extension.v` | SepTT extends MLTT + SProp |
| `PartialShadows.v` | Conservativity groundwork (standalone, shallow): shadows with SProp-guarded partiality make the standard embedding total; `unlift (lift f)` converges to `f` at the double-negation-shift type over a universe (`lift_ok_X`, `z_conv`). Only funext is assumed |
| `PresentationPi.v` | Conservativity groundwork (standalone): the presentation equivalences of the uniformity proof at Π, Σ and Id (`E`, `ES`, `EI`), between the structural relation and transport along the Π-code path, for *arbitrary* component paths (generalise and `J`; funext as an equivalence) |
| `MonotoneShadows.v` | Conservativity groundwork (standalone, shallow; `notes/two-step.md` E30–E31, scope corrected in E33: the fragment has no ♭, where monotone carriers fail). Function shadows carry monotonicity for the definedness order, which is proof-relevant at the universe. Results: `lift` is the least shadow over its value (`defl`); the application case of the fundamental lemma needs only convergence (`app_conv`); packs over a shadow form a proposition (`pack_prop`), so the reading of ♭A embeds into shadows; E30's bad shadow is not monotone (`bad_not_mono`). Orders between codes (`CLe`: a standard path plus a heterogeneous relation) are closed under the arrow former (`CLe_arr`), and the dependent application case holds over a monotone family of codes (`app_convD`). Only funext is assumed |
| `ChainRule.v` | Conservativity groundwork (standalone; `notes/shadow-world.md` §4, (Nat♭)): the chain rule for code paths of the dependent code formers — the `Id` code path of a concatenation of argument-triple paths is the concatenation (`apF_comp`), and likewise for the Π code path through function extensionality (`PiPath_comp`, via `fe_trans`). Only funext is assumed |
| `HReadback.v` | Conservativity groundwork (standalone; `notes/shadow-world.md` §3): the readback of H through the embedding of the reading of ♭A into that of ♭○A (a Σ-projection with propositional fibres). `Hread` eliminates the path of images with the motive asked only at packs; H-β holds up to a path (`Hread_refl`); H-η is `ap β` as an equivalence (`lift_path`, `ap_lift`, `lift_ap`). No axioms |
| `RawPathGlue.v` | Conservativity groundwork (standalone; `notes/two-step.md` E40): E39's example `B := 𝟎 → ℙ`, `T := B → U` with shape-only glue, partial raw paths (pointwise family plus optional identity component) and `SProp` validity. The glues of `f`, `g` differ (`f_ne_g`); a valid `F : B → U` gives `F f = F g` from its own raw path action (`respect`); `G p := ⌜Id(♭B, p, f♭)⌝` is valid out of `♭B` (`G_valid_flat`) but not out of `B` (`G_not_valid`); the reading of `♭T` embeds into the glue (`flat_embedding`). No axioms |
| `GlueTypes.v` | Conservativity groundwork (standalone; `notes/crisp-readback.md` §1, §3, §5): a record of glue types with standard reading, `SProp` validity, `unl`/`lft`, an `L`-algebra structure, value parts of raw paths, and `Phi`/`Psi`. It is closed under data types, propositions and non-dependent function types (`Arr`), where `Psi` crosses junk through `Phi` at the codomain. `app_FL` is the application case of the fundamental lemma, with respect taken from the function's own raw action (closed). `cst_path` is E39's junk example. Funext only |
| `GlueDep.v` | Conservativity groundwork (standalone; `notes/crisp-readback.md` §1, §5): the dependent case. `U` has partial standard codes, and its raw paths are a partial identity or a value part with a definedness transfer (`VT`). `El` transport along raw paths is the identity on `rU` judgementally (`trE_r`) and moves standard values along `PhiU` (`trE_law`). For `Π(X:U). El X`, the dependent application case (`dapp_FL`) crosses junk by the function's own raw action. Composition of raw paths (`compU`) has judgemental units where claimed (`compU_rl`, `compU_rr`), preserves validity, and `PhiU` is functorial (`PhiU_comp`). With raw 2-paths (`R2`, `Phi2`, `Psi2`), an opaque valid function on `U` carrying a 2-dimensional raw action satisfies the step of the raw-path chain rule (`chain_step`, `notes/two-step.md` E42). A unary code former's raw action sends `rU` to `rU` judgementally and has `PhiU` equal to `ap K` (`PhiU_Kact`, fact 1 of the chain rule). No axioms |
| `ParamRealise.v` | Conservativity obstruction (standalone; `notes/glue-model.md` §10(C′), `notes/two-step.md` E44–E46). Realising a family `Y : T → Type` as a parameterised type means one shape carrier, per-index `SProp` validity invariant along index paths, and a `lift` with `unl ∘ lift = id`. Realising *every* family over `T` gives SProp-stability of `T`'s identity, `Squash (y = y') → y = y'` (`realise_stable`, by realising `y ↦ (y₀ = y)`). Conversely, stability gives a realisation with shape `Π y. L (Y y)` (`stable_realise_with`), and decidable equality gives stability (`dec_stable`). Stability fails for a univalent `U₀`. **This does not constrain readbacks of `Param` families**: `y ↦ (y₀ = y)` is not shape-constant, and a `Param` stand-in need only realise shape-constant families (`notes/two-step.md` E47). No axioms |
| `RBSyn.v` | Readback experiment (`notes/rocq-readback.md`): raw syntax of a SepTT fragment, with renaming and substitution lemmas. MLTT core so far: two universes of codes, `Π`, `Id` with based `J`, booleans. No axioms |
| `RBRel.v` | The readback as a relation `RTm C t T v` between raw terms and Rocq values over a semantic context, so that each occurrence of a subterm may be read differently (per-occurrence instantiation of hypotheses). Admissible: renaming (`RTm_ren`), substitution (`RTm_subst`), and the substituted type of an application (`RTy_inst1`). No axioms |
| `RBMod.v` | Readback stage 2. Crisp variables carry a pack (valid shape point of a glue code) and an ordinary reading; a shape-mode relation reads crisp terms and terms under the phase. `♭A` reads as packs, `♭○A` as shape points, `let u♭` binds a pack, and `H` is `J` over packs (`Hsem`, with H-β judgemental). `Param(I)` shape points are shape-constant (`PShape`: one common shape type, a fibre structure per index); the ordinary reading is a parameter (`ParamSI`). `∃`, `pack`, `unpack` and `Λ` (with factorization premises), `∀`, instantiation, and `coe` (with a squashed transport) are included. A crisp function out of `Param(I)` applied to an ordinary argument needs a lift (`RMTm_capp`), or observations (`ParamObs`, `RMTm_oapp`, `RS_obs`). The observational stand-in is definable, as continuations on shape points (`contSI`). `RS_code` reads an ordinary code in shape mode at any glue code with its standard type. Standard maps are guarded by validity, and fibre structures are partiality algebras (E40, E51), so lifts at function types wait for validity. `Param` shapes are indexed by partial indices (`Lp`, with the error index `lperr`), and unions have shape-mode rules by erasure (`RS_pack`, `RS_unpack`: the index of `unpack` is the error point). `RS_lift` reads an ordinary term in shape mode by lifting its value. `♯A` reads as `unit` ordinarily and by `sharpG` (A's shapes and validity) crisply, with `M_♮` the standard value of the pack (`RMTm_sel`). Every glue code is a partiality algebra (`glat`, with error point `glat sFalse _`), so junk `exfalso_A(⋆)` reads in shape mode as the error point (`RS_exfalso`); `trivG` is built over partial values. The raw path actions of E40 are not yet in. No axioms. Identity types in shape mode (`idG`, `RSTy_id`, `RS_refl`, E64): a shape is a shape equality (`refl`) or a partial proof of the equation of standard values (a raw path); `RMTm_crisp_id` uses a crisp path ordinarily at valid endpoints, with the ordinary identity type judgementally; `RS_J`: `J` in shape mode, by transport on `refl` (so `J`-β is judgemental) and by a coercion premise on raw paths; `RSTy_bool`. Shape-mode rules following erasure: `RSTy_exists`, `RSTy_forall` (the fibre's glue at an error index), `RS_gen`, `RS_inst`, `RS_coe`; a crisp `if` (`RS_if`) waits for the scrutinee's shape, non-dependent motives only; `flatG` and `RSTy_flat`, `RS_fint`, `RS_sel`, `RS_flet` (♭ and `M_♮` in shape mode); identity types of `○A` in shape mode (`idOpG`: shape equalities, partial on raw shapes), `RS_reflop`, `RS_H` (`H` in shape mode, judgemental β on `refl`, `Hsem` on raw paths), `RMTy_opS`/`RMTm_boxS` (`○A` read by its shapes, as `H`'s path needs); `codeLatP` (partial codes at any level); universe codes for `Bool`, identity types, `♭`, `○`, `♯`, unions and intersections (`RMTm_*code`) |
| `RBTest.v` | Readback test cases (`notes/two-step.md` E49), as derivations: `E46_readback` (H between crisp functions out of `Param(I)` with motive `El(y V₀)`, read observationally, no lift); `joint_readback` (an opaque crisp function on a family built from two ordinary `Param` values, by nested observation); `JH_readback` (`J` along a path in `U₀` whose base reads a crisp term at its own glue, by relabelling the motive); `JP_readback` (`J` along a path in `Param(I)` with a crisply typed base, with the continuation stand-in `contSI`: no relabelling, and several sources agree). No axioms |
| `RBTestEx.v` | Readback tests for unions and `coe` (`notes/two-step.md` E51). `funext_chain`: E47.3's chain (a funext path in `P a → Bool`, then `∃-Irr`) reads back judgementally at the polarity reading `(Π i. P i) → Bool` of `∃i. (P i → Bool)`. `unpack_q`: a structure-constant `unpack` body factors through `pack` by `eq_refl`. `coe_pack_readback`: `refl` at `Id(∃i. El(V·i), pack(a, v), pack(b, coe_e v))` for an ordinary `Param` variable `V`, against any stand-in with a union, packing and squashed transport satisfying `pack_b ∘ tr = pack_a`. `junk_unpack`: `unpack z as (i,x) in λ(y : El(F·i)). y` in shape mode reads at `F`'s fibre at the error index. `sharp_beta`: `(b♯)_♮` reads as `b`, judgementally. `junk_exfalso`: `exfalso_{U₀}(⋆)` reads as the error code. Intersections by polarity (`∀i. (P i → Bool) ↦ (∃i. P i) → Bool`): `inst_coe_readback` reads `refl` at `g@b = coe_e (g@a)` with no conversion, and `gen_readback` reads `Λi. λp. true` with its factorization by `eq_refl`. No axioms. `crisp_refl`, `crisp_refl_ordinary`: a crisp `refl` read in shape mode, then ordinarily as `eq_refl`. `crisp_if`, `crisp_if_ordinary`, `crisp_if_agrees`: a crisp `if`, used ordinarily, agrees with the ordinary `if` up to a path (a commuting conversion); `crisp_coe_inst`; `crisp_J_beta`: crisp `J` on crisp `refl` has `d`'s shape, judgementally; `crisp_flet`, `crisp_fint_ordinary`; `crisp_H_beta` |
| `RBUnion.v` | Union data for `Param` stand-ins: the polarity instance for `plam i. (P i → Bool)` (its law is `eq_refl`, since the index sits in `SProp`); functorial continuations (`FCont`) over shapes with union data, whose union data is the functor's action on the shapes' (evaluation gives the shape's own data judgementally); and `total_glue_props_inconsistent`: total standard maps with lifts (the first cut of `RBMod.GOn`) are inconsistent for `i ↦ (P i → Empty)`, so the partial glue of E40 is needed. No axioms |
| `RBPartial.v` | E40's partial glue in the readback's terms: a guarded standard map (`unl`), shapes that are algebras for partiality (`LAlg`), and the lift at function types by `later` (`arrLift_fun`, read back pointwise by `arrLift_unl`). Lifts exist at `P → Bool` and `P → Empty` for any `P : SProp` (`lift_PtoBool`, `lift_PtoEmpty`), where total glue has none. Function extensionality is a section hypothesis, used only for laws that are equations of functions. No axioms |
| `RBPol.v` | The polarity reading, a logical relation that produces the factorization premises of `unpack` and `Λ` compositionally. Polarity types (`PolTy`: intersection with instantiation, union with packing) for constants, propositions (`∀`/`∃` in `SProp`), arrows (`∀(B→D) = ∃B → ∀D`, `∃(B→D) = ∀B → ∃D`), products and `Param` families; terms read in union mode (`RdE`) or intersection mode (`RdA`); closure lemmas for variables, constants, proofs (law automatic), application, abstraction (binding the variable in the dual mode), pairs; `unpack_factE`/`unpack_factA`/`gen_fact` give the premises. An index used relevantly has no reading, which is what structure-constancy forbids. Function extensionality is a section hypothesis. No axioms |
| `RBTestPol.v` | Factorizations from `RBPol`, plugged into `RMTm_unpack`: `unpack_q_pol` (body `x (q i)`, union mode) and `unpack_h_pol` (body `h@i (λp. x p)` with `h : ∀i. ((P i → Bool) → Bool)`, intersection mode, the `λ` in union mode). No axioms |
| `RBPar.v` | Unions read by observation (E54). A parametricity relation across indices (`ParTy`, `Rel`: equality at constants, total at propositions, related-to-related at arrows, componentwise at products); parametric terms with closure lemmas (variables, constants, proofs, application, abstraction, pairs); a union occurrence read as the observations made on it, with ∃-Irr as `opk_irr` (related packs are equal) and the `unpack` premise by `eq_refl`. The correlated example `T(i) = ((P i → Bool) → Bool) × (P i → Bool)` observed by `fst x (snd x)`, with the funext chain on the same union (`corr_chain`), which the polarity reading cannot do. Function extensionality is a section hypothesis. No axioms. `Binary`: E58's binary observation `fst x (λp. fst y (λq. snd x p))`, factored as `O_x(O_y)` through the constant interface `Bool → Bool`; both parametric, related packs equal (`pkb_irr`), the body is `fst ẑ (snd ẑ')` by `eq_refl` (`binary_fact`) |
| `RBParId.v` | The identity-type clause of the parametricity relation (E56), proof-relevant as in Bernardy, Jansson and Paterson: paths over related endpoints are related when they carry the endpoints' relation witness to the given one (`IdP`). `J` with a motive over the endpoint and the path is parametric (`J_par`), and so is transport (`tr_par`). At a family that does not depend on the index the clause is ordinary path equality (`IdP_const`). The whole relation restated at `Type` (constants, propositions, the dependent `Π` clause with `parT_app`/`parT_lam`, products, observation unions), the universe clause (equality of readings, `uPT`) and the `El` clause (transport along the code's witness, `ElPT`, equality at constant codes), with `par_poly`: a code-polymorphic function of `Γ` preserves the `El` relation, by path induction. No axioms |
| `RBRaw.v` | Respect from raw path actions, for the crisp case of the readback's coherence lemma (E61): glue codes with raw paths, `Phi` (valid raw paths give equal standard values) and `Psi` (back); function glue whose shape points carry a raw action. `respect`: a valid pack gives equal standard values at two shapes with equal standard values; `respect_lift`: in particular at a shape and the lift of its standard value. `arrR_Phi`, `arrR_Psi_valid`: function glue again has `Phi`, and `Psi` at lifts. Function extensionality is a section hypothesis. No axioms |
| `RBRawL.v` | Raw-path glue closed under function types (E63). A code has partial shape points, raw paths with `SProp` validity, `Phi`, `Psi`, two partiality structures on raw paths (`rgd`, `rlat`) and a lift. `baseL` (partial values; raw paths are partial proofs) and `arrL` (shape functions with a raw action) are instances; `arrL` has `Psi` at every valid point and a `later`-lift with a valid raw action, so it iterates. `respect_higher`: respect at higher order. `respect_dep`: respect for dependent functions over a family with heterogeneous raw paths, cast along the family's own equation. Function extensionality is a section hypothesis. No axioms |
| `RBRaw2.v` | Level 2 for the lift of a dependent function type (E63). A family into the universe has heterogeneous raw paths (`HU`: a type equation, raw paths, `Phi`, `Psi`, partiality). Given level-2 data on the family (preservation of composition and identities, and invariance under parallel raw paths with equal `Phi`, i.e. `Phi₂` of its action on raw 2-paths) and raw-path composition, identities and `Phi (Psi e) = e` on the domain: `coh` (the 2-cell), `liftD` (the `later`-lift of `Π(x : A). F x`, cast along the family's lift equations), `liftD_valid` (its raw action is valid), `liftD_std` (its standard value is the given function). Function extensionality is a section hypothesis. No axioms |
| `RBRawU.v` | The universe as raw-path glue (E65). Shape points are partial codes (validity is definedness), so the partiality and lift laws hold judgementally; raw paths between codes are partial heterogeneous raw relations over a type equation (`HV`), `Phi` is the equation and `Psi` builds the induced relation, with `Phi (Psi e) = e` judgementally (`univL_PhiPsi`). `univL` is a `GL`; `respect_family`: respect for type families at higher order. Universe-polymorphic; no axioms |
| `RBRawC.v` | Constructor lifts and identity raw paths (E66). Shapes are `cS + cP0` (lifted standard values or structured shapes); families relate their code at a structured point to their code at the lift of its standard value, and are the identity relation at a lift, so the family's type equation there is `eq_refl` judgementally (`T_lift`). The lift of a dependent function type is then valid with no 2-cell (`liftD_resp`, `liftD_valid`), and its standard value is the given function judgementally (`liftD_std`); `respect_dep` from respect data along `toLift`. No axioms, no funext. Relations compose, invert and transport (`hcComp`, `hcInv`, `hcJ`). `compose`, `compose_valid`, `compose_respect`: dependent composition `x ↦ f(g x)` has respect data over the composite family relation by construction, with no coherence between relations |
| `RBMini.v` | A fundamental lemma and coherence in the E66 style, for simply typed λ-terms with crisp constants that are arbitrary valid packs of higher-order type. Codes: shapes are lifted standard values or structured shapes; a structured function shape carries respect data along `toLift`; partiality via `clat0` with its law. `app_std`: the standard value of an application is the standard function at the standard argument (respect, from the data). `sem`: the shape reading of every term, valid in valid environments, with standard value equal to the ordinary reading (`readback_coherent`); `opaque_respect`: the E61 case. Function extensionality is a section hypothesis. No axioms |
| `RBDep.v` | A dependent readback in the E66 style, as a semantic category with families (E68). A semantic type has structured shapes with validity, an ordinary type, and a bridge from valid shapes to it; its shapes are guarded ordinary values (lifts) or structured shapes, so the bridge computes on lifts. A semantic term has shapes, validity, an ordinary reading and coherence (bridge = ordinary reading). Combinators with coherence by construction: `Pi` (structured shapes carry respect data along lifts), `lam`, `app` (with `substTy`), the universe `U` (shapes: lifted types or codes), `El` (total, no partial codes), `toU`, weakening, `var`, opaque constants `cst`. `example_E63`: an opaque higher-order constant on `Π(x : A). El(u x)` applied to a syntactic λ, with an opaque type family `u` — E63's case, with no 2-cell, raw paths or levels. Function extensionality is a section hypothesis. No axioms |
| `RBDep2.v` | E69: `RBDep` with shapes as an inductive type with a generic guarded constructor `sGd D k`, whose validity carries the guard and whose bridge evaluates at it (judgementally). Lifts move to smaller contexts as guarded shapes (`cvC`), so closed opaque constants apply to arguments in any context (`appC`, `substC`). `El` over guarded universe shapes (element validity carries the guard). `example_E63`: closed opaque `u : A → U` applied to the bound variable, closed opaque higher-order `w : (Π(x : A). El(u x)) → Bool` applied to a syntactic λ, with coherence. Function extensionality is a section hypothesis. No axioms. Identity types (`IdT`: structured shapes are shape equalities), `reflT`, and transport `tr` with coherence: along a shape equality it transports the motive's shape (`tr_refl_sh`: on `refl` it keeps `d`'s shape judgementally), along a lifted path it is the lift of the ordinary transport — no coercion premise. `♭` (E70): crisp contexts `Cr D` whose ordinary environments are packs, `Flat B` (ordinary type: packs of `B`'s shapes), `fint`, `flet` (non-dependent motive) with coherence; `flet_beta`: `♭`-β on a structured shape, judgementally. `○` and `H`: `Open A` (ordinary reading is the shape), `box`, strict crisp substitution `substCr`, `Hterm` (motive over the crisp variable) with coherence; `H` transports the motive's shapes along structured and lifted paths alike, and `HS_refl` gives `H`-β on `refl` judgementally. General weakening (`wkTy`, `wkTm`, `var`) and `J` with a motive over the endpoint and the path (`Jterm`): the substituted motive uses the canonical paths of the contractible ordinary based path space (`spath`, `Sp_prop`, no UIP); `J` on a structured path is path induction on the shape equality, on a lifted or guarded path the lift of the ordinary `J`; `J_beta_ord` judgemental, `J_beta_sh` up to the motive's conversions. The conversion rule `relift`: a path between ordinary readings converts terms by re-lifting the bridge, preserving validity and coherence. Propositions in contexts (E73): ordinary environments `sSig (OE G) Q`, a primitive record with an `SProp` field, so proofs need no box; `Π` over a proposition has the body's shapes, with `lamP`, `appP` and β judgemental on ordinary readings (`appP_beta_ord`); function extensionality over strict propositions is a second section hypothesis. Unions over carriers in the dependent setting (E71, E72): a shape-constant family read as one carrier with a lawful structure per index (`ICar`), the family at an index term as a semantic type (`Tat`) whose shapes enter the carrier (`toCar`, `toCar_ost`); the union `Ex` read by observation with an index-free bridge; `pack` coherent, ordinary `unpack` with β (`unpack_beta_ord`, `unpack_beta_sh`). Intersections over carriers: `All` (a shape valid at every index), `inst` coherent, and `∀`-Irr on carrier images (`inst_irr`). Coercion over carriers (`coeT`): the shape map sees the path only through its squash, so `coe_e v` and `coe_{e'} v` have the same shapes and ordinary readings judgementally (`coeT_irr_sh`, `coeT_irr_ord`); structured shapes are kept (`coeT_sh`); coherence needs only the transport's identity law, by path induction on the ordinary path. `Param` as a semantic type (E78): `Param` shapes, continuations, evaluation as bridge; an opaque crisp `F` applied to an ordinary continuation through its lift (`F_at_cont`), and respect at a crisp shape (`F_respect`). The counit of `♭` on crisp terms (`fout`), with β on `fint` judgemental (`fout_beta`); `♯` in crisp positions has the same reading (E79). `Bool` and a crisp `if` that waits for the scrutinee (`ifT`). Dependent pairs (`SigT`, `pairT`, `fstT`, `sndT`): `snd` on a guarded pair returns the lift of the ordinary projection, guarded by the pair's validity. Sums with a dependent eliminator (`SumT`, `caseT`): `case` runs the branch on a structured shape, and is the lift of the ordinary `case` on lifted and guarded shapes |
| `RBUnionDep.v` | Unions over index-free carriers (notes E71): a shape-constant family's carrier with lifts tagged by an ordinary index, validity and bridge per index through squashed transport; union shapes are the carrier, so `∃`-Irr holds on shapes (`pack_any_index`); the union's bridge evaluates the observations' shape-mode readings on the carrier and needs no index (`ostU`), agrees with packs at every valid index (`ostU_pack`), and yields the transport case of the packs lemma (`packs_tr`); ordinary `unpack` of a crisp union element with β (`unpack_beta`); `propFam`'s transport. Second part, constructor-lift carriers with no transport (E72): one shape type with a lawful `GOn` structure per index (`LGOn`, closed under arrows by `lArrow`, with propositions and index-free types as instances); `y : T(a)` has shape `olift_a y` whatever index a pack names; the union's bridge gives `pk a y` on it (`ipack_bridge`); cross-index relatedness through the shape (`ipack_rel`) |

## Tools

- `tools/chain.sh NAME…` compiles the given theories in order and stops at
  the first error.
- `tools/recase.py` rebuilds the case list of a mutual induction over the
  typing rules.
- `tools/cutlemmas.py` removes named lemmas from a file.
- `gen_ntyping.py` regenerates `NTyping.v` (a `Type`-valued copy of the
  typing judgements) from `Typing.v`.
