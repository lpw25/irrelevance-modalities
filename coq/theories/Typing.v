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
    its type. Cumulativity ([Type-Cumul], [Ghost-Cumul]) comes with its
    equality versions and with rules lifting the recorded sort of a
    judgement ([ty_liftT], [ty_liftG], [eq_liftT], [eq_liftG]), since a
    type of sort [𝕋ᵢ] is also of sort [𝕋ᵢ₊₁], and lowering it again
    where the type has the lower sort ([ty_lowerT], [ty_lowerG],
    [eq_lowerT], [eq_lowerG]): the recorded sort is a device of the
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
Definition boxinst (P : pred) (B : tm) : tm :=
  subst (scons (tcbox P (tvar 0)) (fun n => tvar (S n))) B.

(** The context [Γ, x : A, y : A, p : Id(A, x, y)] of a [J] motive. *)
Definition Jctx (G : ctx) (A : tm) (k : kind) : ctx :=
  evar (tid k (wk (wk A)) (tvar 1) (tvar 0)) (kT (lvl k)) :: evar (wk A) k :: evar A k :: G.

(** Sums are of relevant or ghost types; a ghost sum eliminates only into
    ghost types and propositions. *)
Definition sumsort (k : kind) : Prop := match k with kT _ | kG _ => True | kP => False end.
Definition elimok (k kC : kind) : Prop :=
  match k, kC with kG _, kT _ => False | _, _ => True end.

(** [typ G t A k]: [Γ ⊢ t : A] where [A] has sort [k]. A code of sort [k]
    is a term of type [tsort k], which has sort [usort k]. *)
Inductive wf : ctx -> Prop :=
| wf_nil : wf nil
| wf_var G A k : wf G -> isty G A k -> wf (evar A k :: G)
| wf_restr G P : wf G -> wf (erestr P :: G)
| wf_crisp G A k : wf G -> isty (elock Mflat :: G) A k -> wf (ecrisp A k :: G)
| wf_lock G m : wf G -> wf (elock m :: G)

with isty : ctx -> tm -> kind -> Prop :=
| decode G A k : typ G A (tsort k) (usort k) -> isty G A k
| decode_erased G A k : haspred G Pc -> typ (erestr Pe :: G) A (tsort k) (usort k) -> isty G A k
| isty_wk G A k B k' : isty G A k -> isty G B k' -> isty (evar B k' :: G) (wk A) k
| isty_wkr G P A k : isty G A k -> isty (erestr P :: G) A k
| isty_discharge G P A k : haspred G P -> isty (erestr P :: G) A k -> isty G A k
| isty_subst G A k B k' a : isty (evar A k :: G) B k' -> typ G a A k -> isty G (inst1 B a) k'
| isty_csubst G A k B k' a : isty (ecrisp A k :: G) B k' -> typ (elock Mflat :: G) a A k -> isty G (inst1 B a) k'

with typ : ctx -> tm -> tm -> kind -> Prop :=
(* structural *)
| ty_var G n A k : wf G -> lookup G n A k -> typ G (tvar n) A k
| ty_conv G a A B k : typ G a A k -> tyeq G A B k -> typ G a B k
| ty_wk G t A k B k' : typ G t A k -> isty G B k' -> typ (evar B k' :: G) (wk t) (wk A) k
| ty_wkr G P t A k : typ G t A k -> typ (erestr P :: G) t A k
| ty_discharge G P t A k : haspred G P -> typ (erestr P :: G) t A k -> typ G t A k
(* universes *)
| ty_typeform G i : wf G -> typ G (tsort (kT i)) (tsort (kT (S i))) (usort (kT (S i)))
| ty_ghostform G i : wf G -> typ G (tsort (kG i)) (tsort (kT (S i))) (usort (kT (S i)))
| ty_propform G : wf G -> typ G (tsort kP) (tsort (kG 0)) (usort (kG 0))
| ty_cumulT G A i : typ G A (tsort (kT i)) (usort (kT i)) -> typ G A (tsort (kT (S i))) (usort (kT (S i)))
| ty_cumulG G A i : typ G A (tsort (kG i)) (usort (kG i)) -> typ G A (tsort (kG (S i))) (usort (kG (S i)))
| ty_liftT G t A i : typ G t A (kT i) -> typ G t A (kT (S i))
| ty_liftG G t A i : typ G t A (kG i) -> typ G t A (kG (S i))
| ty_lowerT G t A i : typ G t A (kT (S i)) -> isty G A (kT i) -> typ G t A (kT i)
| ty_lowerG G t A i : typ G t A (kG (S i)) -> isty G A (kG i) -> typ G t A (kG i)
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
| ty_Hc G A a b e k :
    isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) b A k ->
    typ G e (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
    typ G (tH Pc k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k))
| ty_He G A a b e k :
    haspred G Pc ->
    isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) b A k ->
    typ G e (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
    typ G (tH Pe k a e) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k))
(* open modalities *)
| ty_openform G P A k : typ (erestr P :: G) A (tsort k) (usort k) -> typ G (topen P k A) (tsort k) (usort k)
| ty_box G P a A k : typ (erestr P :: G) a A k -> typ G (tbox P a) (topen P k A) k
| ty_unbox G P a A k : typ G a (topen P k A) k -> haspred G P -> isty G A k -> typ G (tunbox P a) A k
(* closed modalities *)
| ty_closedform G P A k : typ G A (tsort k) (usort k) ->
    typ G (tclosed P k A) (tsort (kpred P (lvl k))) (usort (kpred P (lvl k)))
| ty_cbox G P a A k : typ G a A k -> typ G (tcbox P a) (tclosed P k A) (kpred P (lvl k))
| ty_letbox G A B a b k : isty G A k ->
    typ G a (tclosed Pc k A) (kpred Pc (lvl k)) ->
    isty (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B kP ->
    typ (evar A k :: G) b (boxinst Pc B) kP -> typ G (tletbox Pc k kP A B a b) (inst1 B a) kP
(* the erased closed modality eliminates into any motive, provided the body
   is constant under the ♯-lock and the erased phase *)
| ty_letboxE G A B a b k kC : isty G A k ->
    typ G a (tclosed Pe k A) (kpred Pe (lvl k)) ->
    isty (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
    typ (evar A k :: G) b (boxinst Pe B) kC ->
    tmeq (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pe B)) kC ->
    typ G (tletbox Pe k kC A B a b) (inst1 B a) kC
(* erased values *)
| ty_dummy G B i : haspred G Pe -> isty G B (kG i) -> typ G (tdummy B) B (kG i)
(* irrelevant functions: an intersection over a domain of any sort; the
   family is constant under the ♯-lock and the contracted phase *)
| ty_fallform G A B kA k :
    typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G (tfall kA k A B) (tsort (kpi kA k)) (usort (kpi kA k))
| ty_Lam G A b B kA k :
    isty G A kA -> typ (evar A kA :: G) b B k ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G (tLam kA k A b) (tfall kA k A B) (kpi kA k)
| ty_inst G f a A B kA k : typ G f (tfall kA k A B) (kpi kA k) -> typ G a A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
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
| ty_case G A B C l r s k kC : sumsort k -> elimok k kC -> isty G A k -> isty G B k ->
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
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk P) (ren (upr S) P) k ->
    typ G x A kA -> typ G y A kA -> typ G e (tid kA A x y) (kT (lvl kA)) -> typ G v (inst1 P x) k ->
    typ G (tcoe kA k A P x y e v) (inst1 P y) k
(* the indexed join [∃(i : A). B]: the dual of [∀] *)
| ty_existsform G A B kA k :
    typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G (texists kA k A B) (tsort (kpi kA k)) (usort (kpi kA k))
| ty_pack G A B a t kA k :
    isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G a A kA -> typ G t (inst1 B a) k ->
    typ G (tpack kA k a t) (texists kA k A B) (kpi kA k)
| ty_unpack G A B C c s kA k kC :
    isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
    typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
    typ G s (texists kA k A B) (kpi kA k) ->
    typ G (tunpack kA k kC A B C c s) (inst1 C s) kC
(* substitution (admissible in the paper; primitive here, like weakening) *)
| ty_subst G A k t B k' a : typ (evar A k :: G) t B k' -> typ G a A k -> typ G (inst1 t a) (inst1 B a) k'
(* crisp substitution: a term typed under a ♭-lock for a crisp variable *)
| ty_csubst G A k t B k' a : typ (ecrisp A k :: G) t B k' -> typ (elock Mflat :: G) a A k ->
    typ G (inst1 t a) (inst1 B a) k'

with tyeq : ctx -> tm -> tm -> kind -> Prop :=
| tyeq_decode G A B k : tmeq G A B (tsort k) (usort k) -> tyeq G A B k
| tyeq_decode_erased G A B k : haspred G Pc -> tmeq (erestr Pe :: G) A B (tsort k) (usort k) -> tyeq G A B k
| tyeq_refl G A k : isty G A k -> tyeq G A A k
| tyeq_sym G A B k : tyeq G A B k -> tyeq G B A k
| tyeq_trans G A B C k : tyeq G A B k -> tyeq G B C k -> tyeq G A C k
| tyeq_wkr G P A B k : tyeq G A B k -> tyeq (erestr P :: G) A B k
| tyeq_discharge G P A B k : haspred G P -> tyeq (erestr P :: G) A B k -> tyeq G A B k
| tyeq_wk G A B k C k' : tyeq G A B k -> isty G C k' -> tyeq (evar C k' :: G) (wk A) (wk B) k
| tyeq_subst G A k B B' k' a : tyeq (evar A k :: G) B B' k' -> typ G a A k -> tyeq G (inst1 B a) (inst1 B' a) k'
| tyeq_csubst G A k B B' k' a : tyeq (ecrisp A k :: G) B B' k' -> typ (elock Mflat :: G) a A k ->
    tyeq G (inst1 B a) (inst1 B' a) k'

with tmeq : ctx -> tm -> tm -> tm -> kind -> Prop :=
(* structural *)
| eq_refl' G a A k : typ G a A k -> tmeq G a a A k
| eq_sym G a b A k : tmeq G a b A k -> tmeq G b a A k
| eq_trans G a b c A k : tmeq G a b A k -> tmeq G b c A k -> tmeq G a c A k
| eq_conv G a b A B k : tmeq G a b A k -> tyeq G A B k -> tmeq G a b B k
| eq_wk G a b A k B k' : tmeq G a b A k -> isty G B k' -> tmeq (evar B k' :: G) (wk a) (wk b) (wk A) k
| eq_wkr G P a b A k : tmeq G a b A k -> tmeq (erestr P :: G) a b A k
| eq_discharge G P a b A k : haspred G P -> tmeq (erestr P :: G) a b A k -> tmeq G a b A k
(* cumulativity *)
| eq_cumulT G A B i : tmeq G A B (tsort (kT i)) (usort (kT i)) -> tmeq G A B (tsort (kT (S i))) (usort (kT (S i)))
| eq_cumulG G A B i : tmeq G A B (tsort (kG i)) (usort (kG i)) -> tmeq G A B (tsort (kG (S i))) (usort (kG (S i)))
| eq_liftT G a b A i : tmeq G a b A (kT i) -> tmeq G a b A (kT (S i))
| eq_liftG G a b A i : tmeq G a b A (kG i) -> tmeq G a b A (kG (S i))
| eq_lowerT G a b A i : tmeq G a b A (kT (S i)) -> isty G A (kT i) -> tmeq G a b A (kT i)
| eq_lowerG G a b A i : tmeq G a b A (kG (S i)) -> isty G A (kG i) -> tmeq G a b A (kG i)
(* contracted equality and irrelevance *)
| eq_structural G a b A k : typ G a A k -> typ G b A k -> tmeq (elock Msharp :: G) a b A k -> tmeq G a b A k
| eq_contracted_sharp G a b A k : typ (elock Msharp :: G) a A k -> typ (elock Msharp :: G) b A k ->
    tmeq (erestr Pc :: elock Msharp :: G) a b A k -> tmeq (elock Msharp :: G) a b A k
| prop_irr G a b A : haspred G Pc -> isty G A kP -> typ G a A kP -> typ G b A kP -> tmeq G a b A kP
| ghost_irr G a b A i : haspred G Pe -> isty G A (kG i) -> typ G a A (kG i) -> typ G b A (kG i) ->
    tmeq G a b A (kG i)
(* computation rules *)
| pi_beta G A b B a kA kB : typ (evar A kA :: G) b B kB -> typ G a A kA ->
    tmeq G (tapp kB (tlam kB A b) a) (inst1 b a) (inst1 B a) kB
| pi_eta G A B f g kA kB : isty G A kA -> typ G f (tpi kA kB A B) (kpi kA kB) -> typ G g (tpi kA kB A B) (kpi kA kB) ->
    tmeq (evar A kA :: G) (tapp kB (wk f) (tvar 0)) (tapp kB (wk g) (tvar 0)) B kB ->
    tmeq G f g (tpi kA kB A B) (kpi kA kB)
| J_beta G A B d a kA kB :
    isty G A kA -> isty (Jctx G A kA) B kB -> typ (evar A kA :: G) d (reflinst kA B) kB -> typ G a A kA ->
    tmeq G (tJ kA kB A B d a a (trefl kA a)) (inst1 d a) (inst3 B a a (trefl kA a)) kB
| H_beta G P A a k : typ (elock Mflat :: G) a A k ->
    typ G (tH P k a (trefl k (tfint (tbox P a)))) (tid k (tflat k A) (tfint a) (tfint a)) (kT (lvl k)) ->
    tmeq G (tH P k a (trefl k (tfint (tbox P a)))) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint a)) (kT (lvl k))
(* [J] and [H] compute on any reflexivity: its argument and the right
   endpoint agree with the left endpoint at [¶ₑ], which is all that the
   type of [refl] says under [¶] (types are compared at [¶ₑ]). *)
| J_beta_refl G A B d a b x kA kB :
    isty G A kA -> isty (Jctx G A kA) B kB -> typ (evar A kA :: G) d (reflinst kA B) kB -> typ G a A kA ->
    typ G b A kA -> typ G (trefl kA x) (tid kA A a b) (kT (lvl kA)) -> tmeq (erestr Pe :: G) a b A kA ->
    tmeq G (tJ kA kB A B d a b (trefl kA x)) (inst1 d a) (inst3 B a b (trefl kA x)) kB
| H_beta_refl G P A a b x k : typ (elock Mflat :: G) a A k ->
    typ G (tH P k a (trefl k x)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)) ->
    typ G (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k)) ->
    tmeq G (tH P k a (trefl k x)) (trefl k (tfint a)) (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k))
| open_beta G P a A k : typ G a A k -> haspred G P -> tmeq G (tunbox P (tbox P a)) a A k
| open_eta G P a b A k : typ G a (topen P k A) k -> typ G b (topen P k A) k ->
    tmeq (erestr P :: G) (tunbox P a) (tunbox P b) A k -> tmeq G a b (topen P k A) k
| closed_beta G A B a b k :
    typ G a A k -> isty (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B kP ->
    typ (evar A k :: G) b (boxinst Pc B) kP ->
    tmeq G (tletbox Pc k kP A B (tcbox Pc a) b) (inst1 b a) (inst1 B (tcbox Pc a)) kP
| closed_betaE G A B a b k kC :
    typ G a A k -> isty (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B kC ->
    typ (evar A k :: G) b (boxinst Pe B) kC ->
    tmeq (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pe B)) kC ->
    tmeq G (tletbox Pe k kC A B (tcbox Pe a) b) (inst1 b a) (inst1 B (tcbox Pe a)) kC
| fall_beta G A b B a kA k :
    isty G A kA -> typ (evar A kA :: G) b B k ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G a A kA -> tmeq G (tinst k (tLam kA k A b) a) (inst1 b a) (inst1 B a) k
| fall_eta G A B f g kA k : isty G A kA ->
    typ G f (tfall kA k A B) (kpi kA k) -> typ G g (tfall kA k A B) (kpi kA k) ->
    tmeq (evar A kA :: G) (tinst k (wk f) (tvar 0)) (tinst k (wk g) (tvar 0)) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeq G f g (tfall kA k A B) (kpi kA k)
| fall_irr G A B f a b kA k :
    typ (erestr Pc :: elock Msharp :: G) f (tfall kA k A B) (kpi kA k) ->
    isty (evar A kA :: erestr Pc :: elock Msharp :: G) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr Pc :: elock Msharp :: G)
      (wk B) (ren (upr S) B) k ->
    typ (erestr Pc :: elock Msharp :: G) a A kA -> typ (erestr Pc :: elock Msharp :: G) b A kA ->
    tmeq (erestr Pc :: elock Msharp :: G) (tinst k f a) (tinst k f b) (inst1 B a) k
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
| cong_Hc G A a a' b e e' k :
    isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) b A k ->
    tmeq (elock Mflat :: G) a a' A k ->
    tmeq G e e' (tid k (tflat k (topen Pc k A)) (tfint (tbox Pc a)) (tfint (tbox Pc b))) (kT (lvl k)) ->
    tmeq G (tH Pc k a e) (tH Pc k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k))
| cong_He G A a a' b e e' k : haspred G Pc ->
    isty (elock Mflat :: G) A k -> typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) b A k ->
    tmeq (elock Mflat :: G) a a' A k ->
    tmeq G e e' (tid k (tflat k (topen Pe k A)) (tfint (tbox Pe a)) (tfint (tbox Pe b))) (kT (lvl k)) ->
    tmeq G (tH Pe k a e) (tH Pe k a' e') (tid k (tflat k A) (tfint a) (tfint b)) (kT (lvl k))
| cong_open G P A A' k : tmeq (erestr P :: G) A A' (tsort k) (usort k) ->
    tmeq G (topen P k A) (topen P k A') (tsort k) (usort k)
| cong_box G P a a' A k : tmeq (erestr P :: G) a a' A k -> tmeq G (tbox P a) (tbox P a') (topen P k A) k
| cong_unbox G P a a' A k : tmeq G a a' (topen P k A) k -> haspred G P -> isty G A k ->
    tmeq G (tunbox P a) (tunbox P a') A k
| cong_closed G P A A' k : tmeq G A A' (tsort k) (usort k) ->
    tmeq G (tclosed P k A) (tclosed P k A') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k)))
| cong_cbox G P a a' A k : tmeq G a a' A k -> tmeq G (tcbox P a) (tcbox P a') (tclosed P k A) (kpred P (lvl k))
| cong_letbox G A A' B B' a a' b b' k : tyeq G A A' k ->
    tyeq (evar (tclosed Pc k A) (kpred Pc (lvl k)) :: G) B B' kP ->
    tmeq G a a' (tclosed Pc k A) (kpred Pc (lvl k)) ->
    tmeq (evar A k :: G) b b' (boxinst Pc B) kP ->
    tmeq G (tletbox Pc k kP A B a b) (tletbox Pc k kP A' B' a' b') (inst1 B a) kP
| cong_letboxE G A A' B B' a a' b b' k kC : tyeq G A A' k ->
    tyeq (evar (tclosed Pe k A) (kpred Pe (lvl k)) :: G) B B' kC ->
    tmeq G a a' (tclosed Pe k A) (kpred Pe (lvl k)) ->
    tmeq (evar A k :: G) b b' (boxinst Pe B) kC ->
    tmeq (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b) (ren (upr S) b) (wk (boxinst Pe B)) kC ->
    tmeq (erestr Pe :: elock Msharp :: evar (wk A) k :: evar A k :: G) (wk b') (ren (upr S) b') (wk (boxinst Pe B)) kC ->
    tmeq G (tletbox Pe k kC A B a b) (tletbox Pe k kC A' B' a' b') (inst1 B a) kC
| cong_dummy G B B' i : haspred G Pe -> tyeq G B B' (kG i) -> tmeq G (tdummy B) (tdummy B') B (kG i)
| cong_fall G A A' B B' kA k :
    tmeq G A A' (tsort kA) (usort kA) -> tmeq (evar A kA :: G) B B' (tsort k) (usort k) ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
    tmeq G (tfall kA k A B) (tfall kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k))
| cong_Lam G A A' b b' B kA k : tyeq G A A' kA -> tmeq (evar A kA :: G) b b' B k ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b) (ren (upr S) b) (wk B) k ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk b') (ren (upr S) b') (wk B) k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeq G (tLam kA k A b) (tLam kA k A' b') (tfall kA k A B) (kpi kA k)
| cong_inst G f f' a a' A B kA k : tmeq G f f' (tfall kA k A B) (kpi kA k) -> tmeq G a a' A kA ->
    isty (evar A kA :: G) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeq G (tinst k f a) (tinst k f' a') (inst1 B a) k
(* the relevant unit, dependent pairs and sums *)
| unitT_eta G a : typ G a tunitT (kT 0) -> tmeq G a tstarT tunitT (kT 0)
| sig_beta1 G A B a b kA kB : isty G A kA -> isty (evar A kA :: G) B kB -> typ G a A kA -> typ G b (inst1 B a) kB ->
    tmeq G (tfst kA kB (tpair kA kB a b)) a A kA
| sig_beta2 G A B a b kA kB : isty G A kA -> isty (evar A kA :: G) B kB -> typ G a A kA -> typ G b (inst1 B a) kB ->
    tmeq G (tsnd kA kB (tpair kA kB a b)) b (inst1 B a) kB
| sig_eta G A B p kA kB : typ G p (tsig kA kB A B) (ksig kA kB) -> isty G A kA -> isty (evar A kA :: G) B kB ->
    tmeq G p (tpair kA kB (tfst kA kB p) (tsnd kA kB p)) (tsig kA kB A B) (ksig kA kB)
| sum_beta_inl G A B C l r a k kC : sumsort k -> elimok k kC -> isty G A k -> isty G B k ->
    isty (evar (tsum k A B) k :: G) C kC ->
    typ (evar A k :: G) l (subst (sinlI k) C) kC -> typ (evar B k :: G) r (subst (sinrI k) C) kC -> typ G a A k ->
    tmeq G (tcase k kC A B C l r (tinl k a)) (inst1 l a) (inst1 C (tinl k a)) kC
| sum_beta_inr G A B C l r b k kC : sumsort k -> elimok k kC -> isty G A k -> isty G B k ->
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
| cong_case G A A' B B' C C' l l' r r' s s' k kC : sumsort k -> elimok k kC -> tyeq G A A' k -> tyeq G B B' k ->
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
    isty (erestr Pc :: elock Msharp :: G) A kA -> isty (evar A kA :: (erestr Pc :: elock Msharp :: G)) P k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: (erestr Pc :: elock Msharp :: G)) (wk P) (ren (upr S) P) k ->
    typ (erestr Pc :: elock Msharp :: G) x A kA -> typ (erestr Pc :: elock Msharp :: G) y A kA -> typ (erestr Pc :: elock Msharp :: G) e (tid kA A x y) (kT (lvl kA)) ->
    typ (erestr Pc :: elock Msharp :: G) v (inst1 P x) k ->
    tmeq (erestr Pc :: elock Msharp :: G) (tcoe kA k A P x y e v) v (inst1 P y) k
| cong_coe G A A' P P' x x' y y' e e' v v' kA k :
    tyeq G A A' kA -> tyeq (evar A kA :: G) P P' k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk P) (ren (upr S) P) k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk P') (ren (upr S) P') k ->
    tmeq G x x' A kA -> tmeq G y y' A kA -> tmeq G e e' (tid kA A x y) (kT (lvl kA)) ->
    tmeq G v v' (inst1 P x) k ->
    tmeq G (tcoe kA k A P x y e v) (tcoe kA k A' P' x' y' e' v') (inst1 P y) k
| exists_beta G A B C c a t kA k kC :
    isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    isty (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
    typ (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
    typ G a A kA -> typ G t (inst1 B a) k ->
    tmeq G (tunpack kA k kC A B C c (tpack kA k a t)) (inst2 c a t) (inst1 C (tpack kA k a t)) kC
| exists_irr G A B a b t kA k :
    isty (erestr Pc :: elock Msharp :: G) A kA -> isty (evar A kA :: (erestr Pc :: elock Msharp :: G)) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: (erestr Pc :: elock Msharp :: G)) (wk B) (ren (upr S) B) k ->
    typ (erestr Pc :: elock Msharp :: G) a A kA -> typ (erestr Pc :: elock Msharp :: G) b A kA -> typ (erestr Pc :: elock Msharp :: G) t (inst1 B a) k ->
    tmeq (erestr Pc :: elock Msharp :: G) (tpack kA k a t) (tpack kA k b t) (texists kA k A B) (kpi kA k)
| cong_exists G A A' B B' kA k :
    tmeq G A A' (tsort kA) (usort kA) -> tmeq (evar A kA :: G) B B' (tsort k) (usort k) ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
    tmeq G (texists kA k A B) (texists kA k A' B') (tsort (kpi kA k)) (usort (kpi kA k))
| cong_pack G A B a a' t t' kA k :
    isty G A kA -> isty (evar A kA :: G) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tmeq G a a' A kA -> tmeq G t t' (inst1 B a) k ->
    tmeq G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k)
| cong_unpack G A A' B B' C C' c c' s s' kA k kC :
    tyeq G A A' kA -> tyeq (evar A kA :: G) B B' k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A') kA :: evar A' kA :: G) (wk B') (ren (upr S) B') k ->
    tyeq (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
    tmeq (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC ->
    tmeq (erestr Pc :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
      (ren (upr S) c') (ren (upr (upr S)) c') (ren (upr S) (subst (packI kA k) C)) kC ->
    tmeq G s s' (texists kA k A B) (kpi kA k) ->
    tmeq G (tunpack kA k kC A B C c s) (tunpack kA k kC A' B' C' c' s') (inst1 C s) kC
(* shape transparency. Under [¶ₑ] the codes of [○], [♭], [♯], [∀] and [∃]
   are those of their arguments ([∀] and [∃] at any point of the domain):
   the type-level rules under [¶] follow by Decode-Eq-Erased. Under the
   [♯]-lock and [¶] the canonical map between a validity-only former and
   its argument is the identity on terms: the destructor of the negative
   formers [○], [♯], [∀], the constructor of the positive ones [♭], [∃].
   There is no code-level rule under [¶] (it is inconsistent), and none
   without a phase. The typing of the right-hand side of the term-level
   rules is a presupposition (it follows from the type-level rules). *)
| st_open G A k : haspred G Pe -> typ G A (tsort k) (usort k) ->
    tmeq G (topen Pc k A) A (tsort k) (usort k)
| st_flat G A k : haspred G Pe -> typ G A (tsort k) (usort k) ->
    tmeq G (tflat k A) A (tsort k) (usort k)
| st_sharp G A k : haspred G Pe -> typ G A (tsort k) (usort k) ->
    tmeq G (tsharp k A) A (tsort k) (usort k)
| st_fall G A B a kA k : haspred G Pe ->
    typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G a A kA ->
    tmeq G (tfall kA k A B) (inst1 B a) (tsort (kpi kA k)) (usort (kpi kA k))
| st_exists G A B a kA k : haspred G Pe ->
    typ G A (tsort kA) (usort kA) -> typ (evar A kA :: G) B (tsort k) (usort k) ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
    typ G a A kA ->
    tmeq G (texists kA k A B) (inst1 B a) (tsort (kpi kA k)) (usort (kpi kA k))
| st_unbox G A r k :
    isty (erestr Pc :: elock Msharp :: G) A k -> typ (erestr Pc :: elock Msharp :: G) r (topen Pc k A) k ->
    typ (erestr Pc :: elock Msharp :: G) r A k ->
    tmeq (erestr Pc :: elock Msharp :: G) (tunbox Pc r) r A k
| st_sel G A M k :
    isty (elock Mflat :: erestr Pc :: elock Msharp :: G) A k ->
    typ (elock Mflat :: erestr Pc :: elock Msharp :: G) M (tsharp k A) k ->
    typ (erestr Pc :: elock Msharp :: G) M A k ->
    tmeq (erestr Pc :: elock Msharp :: G) (tsel M) M A k
| st_inst G A B g a kA k :
    typ (erestr Pc :: elock Msharp :: G) g (tfall kA k A B) (kpi kA k) ->
    typ (erestr Pc :: elock Msharp :: G) a A kA ->
    isty (evar A kA :: erestr Pc :: elock Msharp :: G) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: erestr Pc :: elock Msharp :: G)
      (wk B) (ren (upr S) B) k ->
    typ (erestr Pc :: elock Msharp :: G) g (inst1 B a) k ->
    tmeq (erestr Pc :: elock Msharp :: G) (tinst k g a) g (inst1 B a) k
| st_fint G A a k :
    isty (elock Mflat :: erestr Pc :: elock Msharp :: G) A k ->
    typ (elock Mflat :: erestr Pc :: elock Msharp :: G) a A k ->
    typ (erestr Pc :: elock Msharp :: G) a (tflat k A) k ->
    tmeq (erestr Pc :: elock Msharp :: G) (tfint a) a (tflat k A) k
| st_pack G A B a t kA k :
    isty (erestr Pc :: elock Msharp :: G) A kA -> isty (evar A kA :: (erestr Pc :: elock Msharp :: G)) B k ->
    tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: (erestr Pc :: elock Msharp :: G)) (wk B) (ren (upr S) B) k ->
    typ (erestr Pc :: elock Msharp :: G) a A kA -> typ (erestr Pc :: elock Msharp :: G) t (inst1 B a) k ->
    typ (erestr Pc :: elock Msharp :: G) t (texists kA k A B) (kpi kA k) ->
    tmeq (erestr Pc :: elock Msharp :: G) (tpack kA k a t) t (texists kA k A B) (kpi kA k)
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
