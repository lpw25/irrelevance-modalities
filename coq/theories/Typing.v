(** * Typing rules of SepTT.

    A direct transcription of the rules in Section 2 of the paper. Two
    kinds of rule are not in the paper's figures and are taken as
    primitive here:
    - weakening (by a variable or by a restriction), which the paper
      states is admissible;
    - congruence rules, which the paper omits: one for each term former
      (nullary ones are reflexivity);
    - single substitution, which the paper states is admissible.

    Some rules carry premises that the paper leaves to presupposition
    (they are derivable by inversion): the arguments of [H-β] are assumed
    well typed, and so is the type of the conclusion where it is extracted
    from the type of a premise ([app], [inst], [unbox], their congruences,
    and [∀-Irr]) or where it is the domain of a binder in a premise
    ([Π-η], [∀-η], [letbox]).

    Terms carry sort annotations, and every judgement records the sort of
    its type. Cumulativity ([Type-Cumul]) comes with its
    equality version and with rules lifting the recorded sort of a
    judgement ([ty_liftT], [eq_liftT]), since a
    type of sort [𝕋ᵢ] is also of sort [𝕋ᵢ₊₁], and lowering it again
    where the type has the lower sort ([ty_lowerT],
    [eq_lowerT]): the recorded sort is a device of the
    mechanisation, and an element of a type is one at every sort of the
    type (so that, for example, it can be eliminated).

    Judgements:
    - [wf Γ]: [Γ ctx];
    - [isty Γ A k]: [Γ ⊢ A type_k];
    - [typ Γ t A]: [Γ ⊢ t : A];
    - [tyeq Γ A B]: [Γ ⊢ A ≅ B];
    - [tmeq Γ a b A]: [Γ ⊢ a ≡ b : A]. *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax.

(** The substitution [z ↦ (z, z, refl z)] used in the premise of [J]. *)
Definition reflinst (kA : kind) (B : tm) : tm :=
  subst (scons (trefl kA (tvar 0)) (scons (tvar 0) (scons (tvar 0) (fun n => tvar (S n))))) B.

(** The substitution [y ↦ box x] used in the premise of [letbox]. *)
Definition boxinst (B : tm) : tm :=
  subst (scons (tcbox (tvar 0)) (fun n => tvar (S n))) B.

(** The context [Γ, x : A, y : A, p : Id(A, x, y)] of a [J] motive. *)
Definition Jctx (G : ctx) (A : tm) (k : kind) : ctx :=
  evar (tid k (wk (wk A)) (tvar 1) (tvar 0)) (kT (lvl k)) :: evar (wk A) k :: evar A k :: G.

(** The context [Γ, y :: A, p : Id(♭○A, (box a)♭, (box y)♭)] of an [H]
    motive: a crisp variable and a structural identity from [a] to it. *)
Definition Hctx (G : ctx) (A : tm) (k : kind) (a : tm) : ctx :=
  evar (tid k (tflat k (topen k (wk A))) (tfint (tbox (wk a))) (tfint (tbox (tvar 0)))) (kT (lvl k))
    :: ecrisp A k :: G.

(** The type [Id(♭○A, (box a)♭, (box b)♭)] of the path eliminated by [H]. *)
Definition Hid (k : kind) (A a b : tm) : tm := tid k (tflat k (topen k A)) (tfint (tbox a)) (tfint (tbox b)).

(** Sums are of relevant types. *)
Definition sumsort (k : kind) : Prop := match k with kT _ => True | kP => False end.

(** [typ G t A k]: [Γ ⊢ t : A] where [A] has sort [k]. A code of sort [k]
    is a term of type [tsort k], which has sort [usort k]. *)
Inductive wf : ctx -> Prop :=
| wf_nil : wf nil
| wf_var G A k : wf G -> isty G A k -> wf (evar A k :: G)
| wf_restr G : wf G -> wf (erestr :: G)
| wf_crisp G A k : wf G -> isty (elock Mflat :: G) A k -> wf (ecrisp A k :: G)
| wf_lock G m : wf G -> wf (elock m :: G)

with isty : ctx -> tm -> kind -> Prop :=
| decode G A k : typ G A (tsort k) (usort k) -> isty G A k
| isty_wk G A k B k' : isty G A k -> isty G B k' -> isty (evar B k' :: G) (wk A) k
| isty_wkr G A k : isty G A k -> isty (erestr :: G) A k
| isty_discharge G A k : haspred G -> isty (erestr :: G) A k -> isty G A k
| isty_subst G A k B k' a : isty (evar A k :: G) B k' -> typ G a A k -> isty G (inst1 B a) k'
| isty_csubst G A k B k' a : isty (ecrisp A k :: G) B k' -> typ (elock Mflat :: G) a A k -> isty G (inst1 B a) k'

with typ : ctx -> tm -> tm -> kind -> Prop :=
(* structural *)
| ty_var G n A k : wf G -> lookup G n A k -> typ G (tvar n) A k
| ty_conv G a A B k : typ G a A k -> tyeq G A B k -> typ G a B k
| ty_wk G t A k B k' : typ G t A k -> isty G B k' -> typ (evar B k' :: G) (wk t) (wk A) k
| ty_wkr G t A k : typ G t A k -> typ (erestr :: G) t A k
| ty_discharge G t A k : haspred G -> typ (erestr :: G) t A k -> typ G t A k
(* universes *)
| ty_typeform G i : wf G -> typ G (tsort (kT i)) (tsort (kT (S i))) (usort (kT (S i)))
| ty_propform G : wf G -> typ G (tsort kP) (tsort (kT 0)) (usort (kT 0))
| ty_cumulT G A i : typ G A (tsort (kT i)) (usort (kT i)) -> typ G A (tsort (kT (S i))) (usort (kT (S i)))
| ty_liftT G t A i : typ G t A (kT i) -> typ G t A (kT (S i))
| ty_lowerT G t A i : typ G t A (kT (S i)) -> isty G A (kT i) -> typ G t A (kT i)
(* dependent products *)
| ty_piform G A B kA kB :
    typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort kB) (usort kB) ->
    typ G (tpi kA kB A B) (tsort (kpi kA kB)) (usort (kpi kA kB))
| ty_lam G A b B kA kB : isty G A kA -> typ (evar A kA :: G) b B kB ->
    typ G (tlam kB A b) (tpi kA kB A B) (kpi kA kB)
| ty_app G f a A B kA kB : typ G f (tpi kA kB A B) (kpi kA kB) -> typ G a A kA -> isty (evar A kA :: G) B kB ->
    typ G (tapp kB f a) (inst1 B a) kB
(* unit and empty *)
| ty_unitform G : wf G -> typ G tunit (tsort kP) (usort kP)
| ty_star G : wf G -> typ G tstar tunit kP
| ty_emptyform G : wf G -> typ G tempty (tsort kP) (usort kP)
| ty_exfalso G a B k : typ G a tempty kP -> isty G B k -> typ G (texfalso k B a) B k
(* identity types *)
| ty_idform G A a b k : typ G A (tsort k) (usort k) -> typ G a A k -> typ G b A k ->
    typ G (tid k A a b) (tsort (kT (lvl k))) (usort (kT (lvl k)))
| ty_refl G A a k : isty G A k -> typ G a A k -> typ G (trefl k a) (tid k A a a) (kT (lvl k))
| ty_J G A B d a b e kA kB :
    isty G A kA -> isty (Jctx G A kA) B kB -> typ (evar A kA :: G) d (reflinst kA B) kB ->
    typ G a A kA -> typ G b A kA -> typ G e (tid kA A a b) (kT (lvl kA)) ->
    typ G (tJ kA kB A B d a b e) (inst3 B a b e) kB
(* structural path induction: [J] for paths from [(box a)♭] to boxes of
   crisp terms, with a crisp motive variable *)
| ty_H G A C d a b e k kC :
    isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) b A k ->
    isty (Hctx G A k a) C kC -> typ G d (inst2 C a (trefl k (tfint (tbox a)))) kC ->
    typ G e (Hid k A a b) (kT (lvl k)) ->
    typ G (tH k kC A C d a b e) (inst2 C b e) kC
(* open modalities *)
| ty_openform G A k : typ (erestr :: G) A (tsort k) (usort k) -> typ G (topen k A) (tsort k) (usort k)
| ty_box G a A k : typ (erestr :: G) a A k -> typ G (tbox a) (topen k A) k
| ty_unbox G a A k : typ G a (topen k A) k -> haspred G -> isty G A k -> typ G (tunbox a) A k
(* closed modalities *)
| ty_closedform G A k : typ G A (tsort k) (usort k) ->
    typ G (tclosed k A) (tsort kP) (usort kP)
| ty_cbox G a A k : typ G a A k -> typ G (tcbox a) (tclosed k A) kP
(* a closed modality eliminates into any motive, provided the body is
   constant under the ♯-lock and the phase of the modality *)
| ty_letbox G A B a b k kC : isty G A k ->
    typ G a (tclosed k A) kP ->
    isty (evar (tclosed k A) kP :: G) B kC ->
    typ (evar A k :: G) b (boxinst B) kC ->
    tmeq (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst B)) kC ->
    typ G (tletbox k kC A B a b) (inst1 B a) kC
(* irrelevant functions: an intersection over a domain of any sort; the
   family is constant under the ♯-lock and the contracted phase *)
| ty_fallform G A B kA k :
    typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G (tfall kA k A B) (tsort (kpi kA k)) (usort (kpi kA k))
| ty_Lam G A b B kA k :
    isty G A kA -> typ (evar A kA :: G) b B k ->
    tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G (tLam kA k A b) (tfall kA k A B) (kpi kA k)
| ty_inst G f a A B kA k : typ G f (tfall kA k A B) (kpi kA k) -> typ G a A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G (tinst k f a) (inst1 B a) k
(* the relevant unit *)
| ty_unitTform G : wf G -> typ G tunitT (tsort (kT 0)) (usort (kT 0))
| ty_starT G : wf G -> typ G tstarT tunitT (kT 0)
(* dependent pairs *)
| ty_sigform G A B kA kB :
    typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort kB) (usort kB) ->
    typ G (tsig kA kB A B) (tsort (ksig kA kB)) (usort (ksig kA kB))
| ty_pair G A B a b kA kB : isty G A kA -> isty (evar A kA :: G) B kB -> typ G a A kA -> typ G b (inst1 B a) kB ->
    typ G (tpair kA kB a b) (tsig kA kB A B) (ksig kA kB)
| ty_fst G A B p kA kB : typ G p (tsig kA kB A B) (ksig kA kB) -> isty G A kA -> isty (evar A kA :: G) B kB ->
    typ G (tfst kA kB p) A kA
| ty_snd G A B p kA kB : typ G p (tsig kA kB A B) (ksig kA kB) -> isty G A kA -> isty (evar A kA :: G) B kB ->
    typ G (tsnd kA kB p) (inst1 B (tfst kA kB p)) kB
(* sums *)
| ty_sumform G A B k : sumsort k -> typ G A (tsort k) (usort k) -> typ G B (tsort k) (usort k) ->
    typ G (tsum k A B) (tsort k) (usort k)
| ty_inl G A B a k : sumsort k -> isty G B k -> typ G a A k -> typ G (tinl k a) (tsum k A B) k
| ty_inr G A B b k : sumsort k -> isty G A k -> typ G b B k -> typ G (tinr k b) (tsum k A B) k
| ty_case G A B C l r s k kC : sumsort k -> isty G A k -> isty G B k ->
    isty (evar (tsum k A B) k :: G) C kC ->
    typ (evar A k :: G) l (subst (sinlI k) C) kC -> typ (evar B k :: G) r (subst (sinrI k) C) kC ->
    typ G s (tsum k A B) k -> typ G (tcase k kC A B C l r s) (inst1 C s) kC
(* the cohesive modalities *)
| ty_flatform G A k : typ (elock Mflat :: G) A (tsort k) (usort k) -> typ G (tflat k A) (tsort k) (usort k)
| ty_fint G A a k : isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k -> typ G (tfint a) (tflat k A) k
| ty_flet G A C M N k kC : isty (elock Mflat :: G) A k -> isty (evar (tflat k A) k :: G) C kC ->
    typ G M (tflat k A) k -> typ (ecrisp A k :: G) N (flatinst C) kC -> typ G (tflet kC k A C M N) (inst1 C M) kC
| ty_sharpform G A k : typ G A (tsort k) (usort k) -> typ G (tsharp k A) (tsort k) (usort k)
| ty_sint G A a k : isty G A k -> typ (elock Msharp :: G) a A k -> typ G (tsint a) (tsharp k A) k
| ty_sel G A M k : isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) M (tsharp k A) k -> typ G (tsel M) A k
(* transport that moves only validity: the family is constant under the
   ♯-lock and the contracted phase *)
| ty_coe G A P x y e v kA k :
    isty G A kA -> isty (evar A kA :: G) P k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk P) (ren (upr S) P) k ->
    typ G x A kA -> typ G y A kA -> typ G e (tid kA A x y) (kT (lvl kA)) -> typ G v (inst1 P x) k ->
    typ G (tcoe kA k A P x y e v) (inst1 P y) k
(* the indexed join [∃(i : A). B]: the dual of [∀] *)
| ty_existsform G A B kA k :
    typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G (texists kA k A B) (tsort (kpi kA k)) (usort (kpi kA k))
| ty_pack G A B a t kA k :
    isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G a A kA -> typ G t (inst1 B a) k ->
    typ G (tpack kA k a t) (texists kA k A B) (kpi kA k)
| ty_unpack G A B C c s kA k kC :
    isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
    typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
    tmeq (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
    typ G s (texists kA k A B) (kpi kA k) ->
    typ G (tunpack kA k kC A B C c s) (inst1 C s) kC
(* parameterised types: families of codes whose types have one shape *)
| ty_paramform G I kI k : typ G I (tsort kI) (usort kI) ->
    typ G (tparam kI k I) (tsort (kpi kI (usort k))) (usort (kpi kI (usort k)))
| ty_plam G I T kI k : isty G I kI -> typ (evar I kI :: G) T (tsort k) (usort k) ->
    tyeq (erestr :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T) (ren (upr S) T) k ->
    typ G (tplam kI k I T) (tparam kI k I) (kpi kI (usort k))
| ty_papp G I F a kI k : isty G I kI -> typ G F (tparam kI k I) (kpi kI (usort k)) -> typ G a I kI ->
    typ G (tpapp kI k F a) (tsort k) (usort k)
(* substitution (admissible in the paper; primitive here, like weakening) *)
| ty_subst G A k t B k' a : typ (evar A k :: G) t B k' -> typ G a A k -> typ G (inst1 t a) (inst1 B a) k'
(* crisp substitution: a term typed under a ♭-lock for a crisp variable *)
| ty_csubst G A k t B k' a : typ (ecrisp A k :: G) t B k' -> typ (elock Mflat :: G) a A k ->
    typ G (inst1 t a) (inst1 B a) k'

with tyeq : ctx -> tm -> tm -> kind -> Prop :=
| tyeq_decode G A B k : tmeq G A B (tsort k) (usort k) -> tyeq G A B k
| tyeq_refl G A k : isty G A k -> tyeq G A A k
| tyeq_sym G A B k : tyeq G A B k -> tyeq G B A k
| tyeq_trans G A B C k : tyeq G A B k -> tyeq G B C k -> tyeq G A C k
| tyeq_wkr G A B k : tyeq G A B k -> tyeq (erestr :: G) A B k
| tyeq_discharge G A B k : haspred G -> tyeq (erestr :: G) A B k -> tyeq G A B k
| tyeq_wk G A B k C k' : tyeq G A B k -> isty G C k' -> tyeq (evar C k' :: G) (wk A) (wk B) k
| tyeq_subst G A k B B' k' a : tyeq (evar A k :: G) B B' k' -> typ G a A k -> tyeq G (inst1 B a) (inst1 B' a) k'
| tyeq_csubst G A k B B' k' a : tyeq (ecrisp A k :: G) B B' k' -> typ (elock Mflat :: G) a A k ->
    tyeq G (inst1 B a) (inst1 B' a) k'
| tyeq_liftT G A B i : tyeq G A B (kT i) -> tyeq G A B (kT (S i))
(* under [¶] all propositions are equal as types *)
| tyeq_prop_collapse G A B : haspred G -> isty G A kP -> isty G B kP -> tyeq G A B kP
(* type-level congruences: type arguments equal as types, term arguments as
   terms; both sides are well formed, and the family of [∀] and [∃] is
   constant, as in their formation rules. [○] has a code-level congruence
   ([cong_open]), from which its type-level one follows. *)
| tyeq_pi G A A' B B' kA kB : tyeq G A A' kA -> tyeq (evar A kA :: G) B B' kB ->
    isty G (tpi kA kB A B) (kpi kA kB) -> isty G (tpi kA kB A' B') (kpi kA kB) ->
    tyeq G (tpi kA kB A B) (tpi kA kB A' B') (kpi kA kB)
| tyeq_sig G A A' B B' kA kB : tyeq G A A' kA -> tyeq (evar A kA :: G) B B' kB ->
    isty G (tsig kA kB A B) (ksig kA kB) -> isty G (tsig kA kB A' B') (ksig kA kB) ->
    tyeq G (tsig kA kB A B) (tsig kA kB A' B') (ksig kA kB)
| tyeq_sum G A A' B B' k : tyeq G A A' k -> tyeq G B B' k ->
    isty G (tsum k A B) k -> isty G (tsum k A' B') k -> tyeq G (tsum k A B) (tsum k A' B') k
| tyeq_id G A A' a a' b b' k : tyeq G A A' k -> tmeq G a a' A k -> tmeq G b b' A k ->
    isty G (tid k A a b) (kT (lvl k)) -> isty G (tid k A' a' b') (kT (lvl k)) ->
    tyeq G (tid k A a b) (tid k A' a' b') (kT (lvl k))
| tyeq_closed G A A' k : tyeq G A A' k -> isty G (tclosed k A) kP -> isty G (tclosed k A') kP ->
    tyeq G (tclosed k A) (tclosed k A') kP
| tyeq_flat G A A' k : tyeq (elock Mflat :: G) A A' k -> isty G (tflat k A) k -> isty G (tflat k A') k ->
    tyeq G (tflat k A) (tflat k A') k
| tyeq_sharp G A A' k : tyeq G A A' k -> isty G (tsharp k A) k -> isty G (tsharp k A') k ->
    tyeq G (tsharp k A) (tsharp k A') k
| tyeq_fall G A A' B B' kA k : tyeq G A A' kA -> tyeq (evar A kA :: G) B B' k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    isty G (tfall kA k A B) (kpi kA k) -> isty G (tfall kA k A' B') (kpi kA k) ->
    tyeq G (tfall kA k A B) (tfall kA k A' B') (kpi kA k)
| tyeq_exists G A A' B B' kA k : tyeq G A A' kA -> tyeq (evar A kA :: G) B B' k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    isty G (texists kA k A B) (kpi kA k) -> isty G (texists kA k A' B') (kpi kA k) ->
    tyeq G (texists kA k A B) (texists kA k A' B') (kpi kA k)
| tyeq_param G I I' kI k : tyeq G I I' kI ->
    isty G (tparam kI k I) (kpi kI (usort k)) -> isty G (tparam kI k I') (kpi kI (usort k)) ->
    tyeq G (tparam kI k I) (tparam kI k I') (kpi kI (usort k))
(* shape transparency at the type level: under [¶] the validity-only
   formers are their arguments ([∀] and [∃] at any point of the domain) *)
| tyeq_st_open G A k : haspred G -> typ G A (tsort k) (usort k) -> tyeq G (topen k A) A k
| tyeq_st_flat G A k : haspred G -> typ (elock Mflat :: G) A (tsort k) (usort k) -> typ G A (tsort k) (usort k) ->
    tyeq G (tflat k A) A k
| tyeq_st_sharp G A k : haspred G -> typ G A (tsort k) (usort k) -> tyeq G (tsharp k A) A k
| tyeq_st_fall G A B a kA k : haspred G ->
    typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G a A kA -> tyeq G (tfall kA k A B) (inst1 B a) (kpi kA k)
| tyeq_st_exists G A B a kA k : haspred G ->
    typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G a A kA -> tyeq G (texists kA k A B) (inst1 B a) (kpi kA k)
(* the types of a parameterised type at any two arguments are equal under [¶] *)
| tyeq_param_irr G I F a b kI k : haspred G -> isty G I kI -> typ G F (tparam kI k I) (kpi kI (usort k)) ->
    typ G a I kI -> typ G b I kI -> tyeq G (tpapp kI k F a) (tpapp kI k F b) k

with tmeq : ctx -> tm -> tm -> tm -> kind -> Prop :=
(* structural *)
| eq_refl' G a A k : typ G a A k -> tmeq G a a A k
| eq_sym G a b A k : tmeq G a b A k -> tmeq G b a A k
| eq_trans G a b c A k : tmeq G a b A k -> tmeq G b c A k -> tmeq G a c A k
| eq_conv G a b A B k : tmeq G a b A k -> tyeq G A B k -> tmeq G a b B k
| eq_wk G a b A k B k' : tmeq G a b A k -> isty G B k' -> tmeq (evar B k' :: G) (wk a) (wk b) (wk A) k
| eq_wkr G a b A k : tmeq G a b A k -> tmeq (erestr :: G) a b A k
| eq_discharge G a b A k : haspred G -> tmeq (erestr :: G) a b A k -> tmeq G a b A k
(* cumulativity *)
| eq_cumulT G A B i : tmeq G A B (tsort (kT i)) (usort (kT i)) -> tmeq G A B (tsort (kT (S i))) (usort (kT (S i)))
| eq_liftT G a b A i : tmeq G a b A (kT i) -> tmeq G a b A (kT (S i))
| eq_lowerT G a b A i : tmeq G a b A (kT (S i)) -> isty G A (kT i) -> tmeq G a b A (kT i)
(* contracted equality and irrelevance *)
| eq_structural G a b A k : typ G a A k -> typ G b A k -> tmeq (elock Msharp :: G) a b A k -> tmeq G a b A k
| eq_contracted_sharp G a b A k : typ (elock Msharp :: G) a A k -> typ (elock Msharp :: G) b A k ->
    tmeq (erestr :: elock Msharp :: G) a b A k -> tmeq (elock Msharp :: G) a b A k
| prop_irr G a b A : haspred G -> isty G A kP -> typ G a A kP -> typ G b A kP -> tmeq G a b A kP
(* computation rules *)
| pi_beta G A b B a kA kB : typ (evar A kA :: G) b B kB -> typ G a A kA ->
    tmeq G (tapp kB (tlam kB A b) a) (inst1 b a) (inst1 B a) kB
| pi_eta G A B f g kA kB : isty G A kA -> typ G f (tpi kA kB A B) (kpi kA kB) -> typ G g (tpi kA kB A B) (kpi kA kB) ->
    tmeq (evar A kA :: G) (tapp kB (wk f) (tvar 0)) (tapp kB (wk g) (tvar 0)) B kB ->
    tmeq G f g (tpi kA kB A B) (kpi kA kB)
| J_beta G A B d a kA kB :
    isty G A kA -> isty (Jctx G A kA) B kB -> typ (evar A kA :: G) d (reflinst kA B) kB -> typ G a A kA ->
    tmeq G (tJ kA kB A B d a a (trefl kA a)) (inst1 d a) (inst3 B a a (trefl kA a)) kB
| J_beta_refl G A B d a b x kA kB :
    isty G A kA -> isty (Jctx G A kA) B kB -> typ (evar A kA :: G) d (reflinst kA B) kB -> typ G a A kA ->
    typ G b A kA -> typ G (trefl kA x) (tid kA A a b) (kT (lvl kA)) -> tmeq G a b A kA ->
    tmeq G (tJ kA kB A B d a b (trefl kA x)) (inst1 d a) (inst3 B a b (trefl kA x)) kB
| H_beta G A C d a b x k kC :
    isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) b A k ->
    isty (Hctx G A k a) C kC -> typ G d (inst2 C a (trefl k (tfint (tbox a)))) kC ->
    typ G (trefl k x) (Hid k A a b) (kT (lvl k)) -> tmeq (elock Mflat :: G) a b A k ->
    tmeq G (tH k kC A C d a b (trefl k x)) d (inst2 C b (trefl k x)) kC
| open_beta G a A k : typ G a A k -> haspred G -> tmeq G (tunbox (tbox a)) a A k
| open_eta G a b A k : typ G a (topen k A) k -> typ G b (topen k A) k ->
    tmeq (erestr :: G) (tunbox a) (tunbox b) A k -> tmeq G a b (topen k A) k
| closed_beta G A B a b k kC :
    typ G a A k -> isty (evar (tclosed k A) kP :: G) B kC ->
    typ (evar A k :: G) b (boxinst B) kC ->
    tmeq (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst B)) kC ->
    tmeq G (tletbox k kC A B (tcbox a) b) (inst1 b a) (inst1 B (tcbox a)) kC
| fall_beta G A b B a kA k :
    isty G A kA -> typ (evar A kA :: G) b B k ->
    tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G a A kA -> tmeq G (tinst k (tLam kA k A b) a) (inst1 b a) (inst1 B a) k
| fall_eta G A B f g kA k : isty G A kA ->
    typ G f (tfall kA k A B) (kpi kA k) -> typ G g (tfall kA k A B) (kpi kA k) ->
    tmeq (evar A kA :: G) (tinst k (wk f) (tvar 0)) (tinst k (wk g) (tvar 0)) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeq G f g (tfall kA k A B) (kpi kA k)
| fall_irr G A B f a b kA k :
    typ (erestr :: elock Msharp :: G) f (tfall kA k A B) (kpi kA k) ->
    isty (evar A kA :: erestr :: elock Msharp :: G) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G)
      (wk B) (ren (upr S) B) k ->
    typ (erestr :: elock Msharp :: G) a A kA -> typ (erestr :: elock Msharp :: G) b A kA ->
    tmeq (erestr :: elock Msharp :: G) (tinst k f a) (tinst k f b) (inst1 B a) k
(* congruence rules *)
| cong_pi G A A' B B' kA kB :
    tmeq G A A' (tsort kA) (usort kA) -> tmeq (evar A kA :: G) B B' (tsort kB) (usort kB) ->
    tmeq G (tpi kA kB A B) (tpi kA kB A' B') (tsort (kpi kA kB)) (usort (kpi kA kB))
| cong_app G f f' a a' A B kA kB :
    tmeq G f f' (tpi kA kB A B) (kpi kA kB) -> tmeq G a a' A kA -> isty (evar A kA :: G) B kB ->
    tmeq G (tapp kB f a) (tapp kB f' a') (inst1 B a) kB
| cong_id G A A' a a' b b' k :
    tmeq G A A' (tsort k) (usort k) -> tmeq G a a' A k -> tmeq G b b' A k ->
    tmeq G (tid k A a b) (tid k A' a' b') (tsort (kT (lvl k))) (usort (kT (lvl k)))
| cong_lam G A A' b b' B kA kB : tyeq G A A' kA -> tmeq (evar A kA :: G) b b' B kB ->
    tmeq G (tlam kB A b) (tlam kB A' b') (tpi kA kB A B) (kpi kA kB)
| cong_exfalso G B B' a a' k : tyeq G B B' k -> tmeq G a a' tempty kP -> tmeq G (texfalso k B a) (texfalso k B' a') B k
| cong_refl G A a a' k : isty G A k -> tmeq G a a' A k -> tmeq G (trefl k a) (trefl k a') (tid k A a a) (kT (lvl k))
| cong_J G A A' B B' d d' a a' b b' e e' kA kB :
    tyeq G A A' kA -> tyeq (Jctx G A kA) B B' kB -> tmeq (evar A kA :: G) d d' (reflinst kA B) kB ->
    tmeq G a a' A kA -> tmeq G b b' A kA -> tmeq G e e' (tid kA A a b) (kT (lvl kA)) ->
    tmeq G (tJ kA kB A B d a b e) (tJ kA kB A' B' d' a' b' e') (inst3 B a b e) kB
| cong_H G A A' C C' d d' a a' b b' e e' k kC :
    tyeq (elock Mflat :: G) A A' k -> tyeq (Hctx G A k a) C C' kC ->
    tmeq G d d' (inst2 C a (trefl k (tfint (tbox a)))) kC ->
    tmeq (elock Mflat :: G) a a' A k -> tmeq (elock Mflat :: G) b b' A k -> tmeq G e e' (Hid k A a b) (kT (lvl k)) ->
    tmeq G (tH k kC A C d a b e) (tH k kC A' C' d' a' b' e') (inst2 C b e) kC
(* the code of [○A] depends only on the type [A] under [¶] *)
| cong_open G A A' k : typ (erestr :: G) A (tsort k) (usort k) -> typ (erestr :: G) A' (tsort k) (usort k) ->
    tyeq (erestr :: G) A A' k -> tmeq G (topen k A) (topen k A') (tsort k) (usort k)
| cong_box G a a' A k : tmeq (erestr :: G) a a' A k -> tmeq G (tbox a) (tbox a') (topen k A) k
| cong_unbox G a a' A k : tmeq G a a' (topen k A) k -> haspred G -> isty G A k ->
    tmeq G (tunbox a) (tunbox a') A k
| cong_closed G A A' k : tmeq G A A' (tsort k) (usort k) ->
    tmeq G (tclosed k A) (tclosed k A') (tsort kP) (usort kP)
| cong_cbox G a a' A k : tmeq G a a' A k -> tmeq G (tcbox a) (tcbox a') (tclosed k A) kP
| cong_letbox G A A' B B' a a' b b' k kC : tyeq G A A' k ->
    tyeq (evar (tclosed k A) kP :: G) B B' kC ->
    tmeq G a a' (tclosed k A) kP ->
    tmeq (evar A k :: G) b b' (boxinst B) kC ->
    tmeq (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst B)) kC ->
    tmeq (erestr :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b') (ren (upr S) b') (wk (boxinst B)) kC ->
    tmeq G (tletbox k kC A B a b) (tletbox k kC A' B' a' b') (inst1 B a) kC
| cong_fall G A A' B B' kA k :
    tmeq G A A' (tsort kA) (usort kA) -> tmeq (evar A kA :: G) B B' (tsort k) (usort k) ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tyeq (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
    tmeq G (tfall kA k A B) (tfall kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k))
| cong_Lam G A A' b b' B kA k : tyeq G A A' kA -> tmeq (evar A kA :: G) b b' B k ->
    tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
    tmeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b') (ren (upr S) b') (wk B) k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeq G (tLam kA k A b) (tLam kA k A' b') (tfall kA k A B) (kpi kA k)
| cong_inst G f f' a a' A B kA k : tmeq G f f' (tfall kA k A B) (kpi kA k) -> tmeq G a a' A kA ->
    isty (evar A kA :: G) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeq G (tinst k f a) (tinst k f' a') (inst1 B a) k
(* the relevant unit, dependent pairs and sums *)
| unitT_eta G a : typ G a tunitT (kT 0) -> tmeq G a tstarT tunitT (kT 0)
| sig_beta1 G A B a b kA kB : isty G A kA -> isty (evar A kA :: G) B kB -> typ G a A kA -> typ G b (inst1 B a) kB ->
    tmeq G (tfst kA kB (tpair kA kB a b)) a A kA
| sig_beta2 G A B a b kA kB : isty G A kA -> isty (evar A kA :: G) B kB -> typ G a A kA -> typ G b (inst1 B a) kB ->
    tmeq G (tsnd kA kB (tpair kA kB a b)) b (inst1 B a) kB
| sig_eta G A B p kA kB : typ G p (tsig kA kB A B) (ksig kA kB) -> isty G A kA -> isty (evar A kA :: G) B kB ->
    tmeq G p (tpair kA kB (tfst kA kB p) (tsnd kA kB p)) (tsig kA kB A B) (ksig kA kB)
| sum_beta_inl G A B C l r a k kC : sumsort k -> isty G A k -> isty G B k ->
    isty (evar (tsum k A B) k :: G) C kC ->
    typ (evar A k :: G) l (subst (sinlI k) C) kC -> typ (evar B k :: G) r (subst (sinrI k) C) kC -> typ G a A k ->
    tmeq G (tcase k kC A B C l r (tinl k a)) (inst1 l a) (inst1 C (tinl k a)) kC
| sum_beta_inr G A B C l r b k kC : sumsort k -> isty G A k -> isty G B k ->
    isty (evar (tsum k A B) k :: G) C kC ->
    typ (evar A k :: G) l (subst (sinlI k) C) kC -> typ (evar B k :: G) r (subst (sinrI k) C) kC -> typ G b B k ->
    tmeq G (tcase k kC A B C l r (tinr k b)) (inst1 r b) (inst1 C (tinr k b)) kC
| cong_sig G A A' B B' kA kB :
    tmeq G A A' (tsort kA) (usort kA) -> tmeq (evar A kA :: G) B B' (tsort kB) (usort kB) ->
    tmeq G (tsig kA kB A B) (tsig kA kB A' B') (tsort (ksig kA kB)) (usort (ksig kA kB))
| cong_pair G A B a a' b b' kA kB : isty G A kA -> isty (evar A kA :: G) B kB ->
    tmeq G a a' A kA -> tmeq G b b' (inst1 B a) kB ->
    tmeq G (tpair kA kB a b) (tpair kA kB a' b') (tsig kA kB A B) (ksig kA kB)
| cong_fst G A B p p' kA kB : tmeq G p p' (tsig kA kB A B) (ksig kA kB) -> isty G A kA -> isty (evar A kA :: G) B kB ->
    tmeq G (tfst kA kB p) (tfst kA kB p') A kA
| cong_snd G A B p p' kA kB : tmeq G p p' (tsig kA kB A B) (ksig kA kB) -> isty G A kA -> isty (evar A kA :: G) B kB ->
    tmeq G (tsnd kA kB p) (tsnd kA kB p') (inst1 B (tfst kA kB p)) kB
| cong_sum G A A' B B' k : sumsort k -> tmeq G A A' (tsort k) (usort k) -> tmeq G B B' (tsort k) (usort k) ->
    tmeq G (tsum k A B) (tsum k A' B') (tsort k) (usort k)
| cong_inl G A B a a' k : sumsort k -> isty G B k -> tmeq G a a' A k -> tmeq G (tinl k a) (tinl k a') (tsum k A B) k
| cong_inr G A B b b' k : sumsort k -> isty G A k -> tmeq G b b' B k -> tmeq G (tinr k b) (tinr k b') (tsum k A B) k
| cong_case G A A' B B' C C' l l' r r' s s' k kC : sumsort k -> tyeq G A A' k -> tyeq G B B' k ->
    tyeq (evar (tsum k A B) k :: G) C C' kC ->
    tmeq (evar A k :: G) l l' (subst (sinlI k) C) kC -> tmeq (evar B k :: G) r r' (subst (sinrI k) C) kC ->
    tmeq G s s' (tsum k A B) k ->
    tmeq G (tcase k kC A B C l r s) (tcase k kC A' B' C' l' r' s') (inst1 C s) kC
(* the cohesive modalities *)
| flat_beta G A C a N k kC : isty (elock Mflat :: G) A k -> isty (evar (tflat k A) k :: G) C kC ->
    typ (elock Mflat :: G) a A k -> typ (ecrisp A k :: G) N (flatinst C) kC ->
    tmeq G (tflet kC k A C (tfint a) N) (inst1 N a) (inst1 C (tfint a)) kC
| sharp_beta G A a k : isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k -> tmeq G (tsel (tsint a)) a A k
| sharp_eta G A M k : isty G A k -> typ G M (tsharp k A) k -> tmeq G M (tsint (tsel M)) (tsharp k A) k
| cong_flat G A A' k : tmeq (elock Mflat :: G) A A' (tsort k) (usort k) ->
    tmeq G (tflat k A) (tflat k A') (tsort k) (usort k)
| cong_fint G A a a' k : isty (elock Mflat :: G) A k -> tmeq (elock Mflat :: G) a a' A k ->
    tmeq G (tfint a) (tfint a') (tflat k A) k
| cong_flet G A A' C C' M M' N N' k kC : isty (elock Mflat :: G) A k -> tyeq (elock Mflat :: G) A A' k ->
    tyeq (evar (tflat k A) k :: G) C C' kC ->
    tmeq G M M' (tflat k A) k -> tmeq (ecrisp A k :: G) N N' (flatinst C) kC ->
    tmeq G (tflet kC k A C M N) (tflet kC k A' C' M' N') (inst1 C M) kC
| cong_sharp G A A' k : tmeq G A A' (tsort k) (usort k) -> tmeq G (tsharp k A) (tsharp k A') (tsort k) (usort k)
| cong_sint G A a a' k : isty G A k -> tmeq (elock Msharp :: G) a a' A k ->
    tmeq G (tsint a) (tsint a') (tsharp k A) k
| cong_sel G A M M' k : isty (elock Mflat :: G) A k -> tmeq (elock Mflat :: G) M M' (tsharp k A) k ->
    tmeq G (tsel M) (tsel M') A k
(* transport that moves only validity, and the indexed join *)
| coe_irr G A P x y e v kA k :
    isty (erestr :: elock Msharp :: G) A kA -> isty (evar A kA :: (erestr :: elock Msharp :: G)) P k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: (erestr :: elock Msharp :: G)) (wk P) (ren (upr S) P) k ->
    typ (erestr :: elock Msharp :: G) x A kA -> typ (erestr :: elock Msharp :: G) y A kA -> typ (erestr :: elock Msharp :: G) e (tid kA A x y) (kT (lvl kA)) ->
    typ (erestr :: elock Msharp :: G) v (inst1 P x) k ->
    tmeq (erestr :: elock Msharp :: G) (tcoe kA k A P x y e v) v (inst1 P y) k
| cong_coe G A A' P P' x x' y y' e e' v v' kA k :
    tyeq G A A' kA -> tyeq (evar A kA :: G) P P' k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk P) (ren (upr S) P) k ->
    tyeq (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk P') (ren (upr S) P') k ->
    tmeq G x x' A kA -> tmeq G y y' A kA -> tmeq G e e' (tid kA A x y) (kT (lvl kA)) ->
    tmeq G v v' (inst1 P x) k ->
    tmeq G (tcoe kA k A P x y e v) (tcoe kA k A' P' x' y' e' v') (inst1 P y) k
| exists_beta G A B C c a t kA k kC :
    isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
    typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
    tmeq (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
    typ G a A kA -> typ G t (inst1 B a) k ->
    tmeq G (tunpack kA k kC A B C c (tpack kA k a t)) (inst2 c a t) (inst1 C (tpack kA k a t)) kC
| exists_irr G A B a b t kA k :
    isty (erestr :: elock Msharp :: G) A kA -> isty (evar A kA :: (erestr :: elock Msharp :: G)) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: (erestr :: elock Msharp :: G)) (wk B) (ren (upr S) B) k ->
    typ (erestr :: elock Msharp :: G) a A kA -> typ (erestr :: elock Msharp :: G) b A kA -> typ (erestr :: elock Msharp :: G) t (inst1 B a) k ->
    tmeq (erestr :: elock Msharp :: G) (tpack kA k a t) (tpack kA k b t) (texists kA k A B) (kpi kA k)
| cong_exists G A A' B B' kA k :
    tmeq G A A' (tsort kA) (usort kA) -> tmeq (evar A kA :: G) B B' (tsort k) (usort k) ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tyeq (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
    tmeq G (texists kA k A B) (texists kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k))
| cong_pack G A B a a' t t' kA k :
    isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeq G a a' A kA -> tmeq G t t' (inst1 B a) k ->
    tmeq G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k)
| cong_unpack G A A' B B' C C' c c' s s' kA k kC :
    tyeq G A A' kA -> tyeq (evar A kA :: G) B B' k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tyeq (erestr :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
    tyeq (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
    tmeq (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
    tmeq (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
    tmeq (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c') (ren (upr (upr S)) c') (ren (upr S) (subst (packI kA k) C)) kC ->
    tmeq G s s' (texists kA k A B) (kpi kA k) ->
    tmeq G (tunpack kA k kC A B C c s) (tunpack kA k kC A' B' C' c' s') (inst1 C s) kC
(* shape transparency at the term level. Under the [♯]-lock and [¶] the
   canonical map between a validity-only former and its argument is the
   identity on terms: the destructor of the negative formers [○], [♯], [∀],
   the constructor of the positive ones [♭], [∃]. The typing of the
   right-hand side is a presupposition (it follows from the type-level
   rules). *)
| st_unbox G A r k :
    isty (erestr :: elock Msharp :: G) A k -> typ (erestr :: elock Msharp :: G) r (topen k A) k ->
    typ (erestr :: elock Msharp :: G) r A k ->
    tmeq (erestr :: elock Msharp :: G) (tunbox r) r A k
| st_sel G A M k :
    isty (elock Mflat :: erestr :: elock Msharp :: G) A k ->
    typ (elock Mflat :: erestr :: elock Msharp :: G) M (tsharp k A) k ->
    typ (erestr :: elock Msharp :: G) M A k ->
    tmeq (erestr :: elock Msharp :: G) (tsel M) M A k
| st_inst G A B g a kA k :
    typ (erestr :: elock Msharp :: G) g (tfall kA k A B) (kpi kA k) ->
    typ (erestr :: elock Msharp :: G) a A kA ->
    isty (evar A kA :: erestr :: elock Msharp :: G) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr :: elock Msharp :: G)
      (wk B) (ren (upr S) B) k ->
    typ (erestr :: elock Msharp :: G) g (inst1 B a) k ->
    tmeq (erestr :: elock Msharp :: G) (tinst k g a) g (inst1 B a) k
| st_fint G A a k :
    isty (elock Mflat :: erestr :: elock Msharp :: G) A k ->
    typ (elock Mflat :: erestr :: elock Msharp :: G) a A k ->
    typ (erestr :: elock Msharp :: G) a (tflat k A) k ->
    tmeq (erestr :: elock Msharp :: G) (tfint a) a (tflat k A) k
| st_pack G A B a t kA k :
    isty (erestr :: elock Msharp :: G) A kA -> isty (evar A kA :: (erestr :: elock Msharp :: G)) B k ->
    tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: (erestr :: elock Msharp :: G)) (wk B) (ren (upr S) B) k ->
    typ (erestr :: elock Msharp :: G) a A kA -> typ (erestr :: elock Msharp :: G) t (inst1 B a) k ->
    typ (erestr :: elock Msharp :: G) t (texists kA k A B) (kpi kA k) ->
    tmeq (erestr :: elock Msharp :: G) (tpack kA k a t) t (texists kA k A B) (kpi kA k)
(* parameterised types *)
| param_beta G I T a kI k : isty G I kI -> typ (evar I kI :: G) T (tsort k) (usort k) ->
    tyeq (erestr :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T) (ren (upr S) T) k ->
    typ G a I kI -> tmeq G (tpapp kI k (tplam kI k I T) a) (inst1 T a) (tsort k) (usort k)
| cong_param G I I' kI k : tmeq G I I' (tsort kI) (usort kI) ->
    tmeq G (tparam kI k I) (tparam kI k I') (tsort (kpi kI (usort k))) (usort (kpi kI (usort k)))
| cong_plam G I I' T T' kI k : tyeq G I I' kI -> tmeq (evar I kI :: G) T T' (tsort k) (usort k) ->
    tyeq (erestr :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T) (ren (upr S) T) k ->
    tyeq (erestr :: elock Msharp :: evar (wk I) kI :: evar I kI :: G) (wk T') (ren (upr S) T') k ->
    tmeq G (tplam kI k I T) (tplam kI k I' T') (tparam kI k I) (kpi kI (usort k))
| cong_papp G I F F' a a' kI k : isty G I kI -> tmeq G F F' (tparam kI k I) (kpi kI (usort k)) ->
    tmeq G a a' I kI -> tmeq G (tpapp kI k F a) (tpapp kI k F' a') (tsort k) (usort k)
(* substitution *)
| eq_subst G A k t u B k' a : tmeq (evar A k :: G) t u B k' -> typ G a A k -> tmeq G (inst1 t a) (inst1 u a) (inst1 B a) k'
| eq_csubst G A k t u B k' a : tmeq (ecrisp A k :: G) t u B k' -> typ (elock Mflat :: G) a A k ->
    tmeq G (inst1 t a) (inst1 u a) (inst1 B a) k'.

Scheme wf_mut := Induction for wf Sort Prop
  with isty_mut := Induction for isty Sort Prop
  with typ_mut := Induction for typ Sort Prop
  with tyeq_mut := Induction for tyeq Sort Prop
  with tmeq_mut := Induction for tmeq Sort Prop.
Combined Scheme igtt_mut from wf_mut, isty_mut, typ_mut, tyeq_mut, tmeq_mut.
