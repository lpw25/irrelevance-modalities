(** * Typing rules of IGTT.

    A direct transcription of the rules in Section 2 of the paper. Two
    kinds of rule are not in the paper's figures and are taken as
    primitive here:
    - weakening (by a variable or by a restriction), which the paper
      states is admissible;
    - congruence rules, which the paper omits. Only the ones used so far
      are included.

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
Definition reflinst (B : tm) : tm :=
  subst (scons (trefl (tvar 0)) (scons (tvar 0) (scons (tvar 0) (fun n => tvar (S n))))) B.

(** The substitution [y ↦ box x] used in the premise of [letbox]. *)
Definition boxinst (P : pred) (B : tm) : tm :=
  subst (scons (tcbox P (tvar 0)) (fun n => tvar (S n))) B.

(** The context [Γ, x : A, y : A, p : Id(A, x, y)] of a [J] motive. *)
Definition Jctx (G : ctx) (A : tm) : ctx :=
  evar (tid (wk (wk A)) (tvar 1) (tvar 0)) :: evar (wk A) :: evar A :: G.

Inductive wf : ctx -> Prop :=
| wf_nil : wf nil
| wf_var G A k : wf G -> isty G A k -> wf (evar A :: G)
| wf_restr G P : wf G -> wf (erestr P :: G)

with isty : ctx -> tm -> kind -> Prop :=
| decode G A k : typ G A (tsort k) -> isty G A k
| decode_erased G A k : haspred G Pc -> typ (erestr Pe :: G) A (tsort k) -> isty G A k

with typ : ctx -> tm -> tm -> Prop :=
(* structural *)
| ty_var G n A : wf G -> lookup G n A -> typ G (tvar n) A
| ty_conv G a A B : typ G a A -> tyeq G A B -> typ G a B
| ty_wk G t A B k : typ G t A -> isty G B k -> typ (evar B :: G) (wk t) (wk A)
| ty_wkr G P t A : typ G t A -> typ (erestr P :: G) t A
| ty_discharge G P t A : haspred G P -> typ (erestr P :: G) t A -> typ G t A
(* universes *)
| ty_typeform G i : wf G -> typ G (tsort (kT i)) (tsort (kT (S i)))
| ty_typecumul G A i : typ G A (tsort (kT i)) -> typ G A (tsort (kT (S i)))
| ty_ghostform G i : wf G -> typ G (tsort (kG i)) (tsort (kT (S i)))
| ty_ghostcumul G A i : typ G A (tsort (kG i)) -> typ G A (tsort (kG (S i)))
| ty_propform G : wf G -> typ G (tsort kP) (tsort (kG 0))
(* dependent products *)
| ty_piform G A B k1 k2 :
    typ G A (tsort k1) -> typ (evar A :: G) B (tsort k2) -> typ G (tpi A B) (tsort (kpi k1 k2))
| ty_lam G A b B k : isty G A k -> typ (evar A :: G) b B -> typ G (tlam A b) (tpi A B)
| ty_app G f a A B : typ G f (tpi A B) -> typ G a A -> typ G (tapp f a) (inst1 B a)
(* unit and empty *)
| ty_unitform G : wf G -> typ G tunit (tsort kP)
| ty_star G : wf G -> typ G tstar tunit
| ty_emptyform G : wf G -> typ G tempty (tsort kP)
| ty_exfalso G a B k : typ G a tempty -> isty G B k -> typ G (texfalso B a) B
(* identity types *)
| ty_idform G A a b k : typ G A (tsort k) -> typ G a A -> typ G b A -> typ G (tid A a b) (tsort (kT (lvl k)))
| ty_refl G A a k : isty G A k -> typ G a A -> typ G (trefl a) (tid A a a)
| ty_J G A B d a b e k l :
    isty G A k -> isty (Jctx G A) B l -> typ (evar A :: G) d (reflinst B) ->
    typ G a A -> typ G b A -> typ G e (tid A a b) -> typ G (tJ B d a b e) (inst3 B a b e)
| ty_Hc G A a b e :
    typ G a A -> typ G b A -> typ G e (tid (topen Pc A) (tbox Pc a) (tbox Pc b)) ->
    typ G (tH Pc e) (tid A a b)
| ty_He G A a b e :
    haspred G Pc -> typ G a A -> typ G b A -> typ G e (tid (topen Pe A) (tbox Pe a) (tbox Pe b)) ->
    typ G (tH Pe e) (tid A a b)
(* open modalities *)
| ty_openform G P A k : typ (erestr P :: G) A (tsort k) -> typ G (topen P A) (tsort k)
| ty_box G P a A : typ (erestr P :: G) a A -> typ G (tbox P a) (topen P A)
| ty_unbox G P a A : typ G a (topen P A) -> haspred G P -> typ G (tunbox P a) A
(* closed modalities *)
| ty_closedform G P A k : typ G A (tsort k) -> typ G (tclosed P A) (tsort (kpred P (lvl k)))
| ty_cbox G P a A : typ G a A -> typ G (tcbox P a) (tclosed P A)
| ty_letbox G P A B a b i :
    typ G a (tclosed P A) -> isty (evar (tclosed P A) :: G) B (kpred P i) ->
    typ (evar A :: G) b (boxinst P B) -> typ G (tletbox P B a b) (inst1 B a)
(* extension types *)
| ty_extform G P A a k :
    typ G A (tsort k) -> typ (erestr P :: G) a A -> typ G (text P A a) (tsort (kpred P (lvl k)))
| ty_inS G P A a b : typ G a A -> tmeq (erestr P :: G) a b A -> typ G (tinS P a) (text P A b)
| ty_outS G P A a b : typ G a (text P A b) -> typ G (toutS P a) A
(* erased values *)
| ty_dummy G B i : haspred G Pe -> isty G B (kG i) -> typ G (tdummy B) B
(* irrelevant functions *)
| ty_fallform G A B i k :
    typ G A (tsort (kG i)) -> typ (evar A :: G) B (tsort k) -> typ G (tfall A B) (tsort (kpi (kG i) k))
| ty_Lam G A b B i :
    isty G A (kG i) -> typ (evar A :: G) b B ->
    tmeq (erestr Pc :: evar (wk A) :: evar A :: G) (wk b) (ren (upr S) b) (wk B) ->
    typ G (tLam A b) (tfall A B)
| ty_inst G f a A B : typ G f (tfall A B) -> typ G a A -> typ G (tinst f a) (inst1 B a)

with tyeq : ctx -> tm -> tm -> Prop :=
| tyeq_decode G A B k : tmeq G A B (tsort k) -> tyeq G A B
| tyeq_decode_erased G A B k : haspred G Pc -> tmeq (erestr Pe :: G) A B (tsort k) -> tyeq G A B
| tyeq_refl G A k : isty G A k -> tyeq G A A
| tyeq_sym G A B : tyeq G A B -> tyeq G B A
| tyeq_trans G A B C : tyeq G A B -> tyeq G B C -> tyeq G A C
| tyeq_wkr G P A B : tyeq G A B -> tyeq (erestr P :: G) A B
| tyeq_discharge G P A B : haspred G P -> tyeq (erestr P :: G) A B -> tyeq G A B

with tmeq : ctx -> tm -> tm -> tm -> Prop :=
(* structural *)
| eq_refl' G a A : typ G a A -> tmeq G a a A
| eq_sym G a b A : tmeq G a b A -> tmeq G b a A
| eq_trans G a b c A : tmeq G a b A -> tmeq G b c A -> tmeq G a c A
| eq_conv G a b A B : tmeq G a b A -> tyeq G A B -> tmeq G a b B
| eq_wk G a b A B k : tmeq G a b A -> isty G B k -> tmeq (evar B :: G) (wk a) (wk b) (wk A)
| eq_wkr G P a b A : tmeq G a b A -> tmeq (erestr P :: G) a b A
| eq_discharge G P a b A : haspred G P -> tmeq (erestr P :: G) a b A -> tmeq G a b A
(* contracted equality and irrelevance *)
| eq_contracted G a b A : typ G a A -> typ G b A -> tmeq (erestr Pc :: G) a b A -> tmeq G a b A
| prop_irr G a b A : haspred G Pc -> isty G A kP -> typ G a A -> typ G b A -> tmeq G a b A
| ghost_irr G a b A i : haspred G Pe -> isty G A (kG i) -> typ G a A -> typ G b A -> tmeq G a b A
(* computation rules *)
| pi_beta G A b B a : typ (evar A :: G) b B -> typ G a A ->
    tmeq G (tapp (tlam A b) a) (inst1 b a) (inst1 B a)
| pi_eta G A B f g : typ G f (tpi A B) -> typ G g (tpi A B) ->
    tmeq (evar A :: G) (tapp (wk f) (tvar 0)) (tapp (wk g) (tvar 0)) B -> tmeq G f g (tpi A B)
| J_beta G A B d a k l :
    isty G A k -> isty (Jctx G A) B l -> typ (evar A :: G) d (reflinst B) -> typ G a A ->
    tmeq G (tJ B d a a (trefl a)) (inst1 d a) (inst3 B a a (trefl a))
| H_beta G P A a : typ G (tH P (trefl (tbox P a))) (tid A a a) ->
    tmeq G (tH P (trefl (tbox P a))) (trefl a) (tid A a a)
| open_beta G P a A : typ G a A -> haspred G P -> tmeq G (tunbox P (tbox P a)) a A
| open_eta G P a b A : typ G a (topen P A) -> typ G b (topen P A) ->
    tmeq (erestr P :: G) (tunbox P a) (tunbox P b) A -> tmeq G a b (topen P A)
| closed_beta G P A B a b i :
    typ G a A -> isty (evar (tclosed P A) :: G) B (kpred P i) -> typ (evar A :: G) b (boxinst P B) ->
    tmeq G (tletbox P B (tcbox P a) b) (inst1 b a) (inst1 B (tcbox P a))
| ext_beta G P A a b : typ G (tinS P a) (text P A b) -> tmeq G (toutS P (tinS P a)) a A
| ext_eta G P A a b c : typ G a (text P A c) -> typ G b (text P A c) ->
    tmeq G (toutS P a) (toutS P b) A -> tmeq G a b (text P A c)
| ext_irr G P A a b : haspred G P -> typ G a (text P A b) -> tmeq G (toutS P a) b A
| fall_beta G A b B a i :
    isty G A (kG i) -> typ (evar A :: G) b B ->
    tmeq (erestr Pc :: evar (wk A) :: evar A :: G) (wk b) (ren (upr S) b) (wk B) ->
    typ G a A -> tmeq G (tinst (tLam A b) a) (inst1 b a) (inst1 B a)
| fall_eta G A B f g : typ G f (tfall A B) -> typ G g (tfall A B) ->
    tmeq (evar A :: G) (tinst (wk f) (tvar 0)) (tinst (wk g) (tvar 0)) B -> tmeq G f g (tfall A B)
| fall_irr G A B f a b : haspred G Pc -> typ G f (tfall A B) -> typ G a A -> typ G b A ->
    tmeq G (tinst f a) (tinst f b) (inst1 B a)
(* congruence rules (those used so far) *)
| cong_pi G A A' B B' k1 k2 :
    tmeq G A A' (tsort k1) -> tmeq (evar A :: G) B B' (tsort k2) ->
    tmeq G (tpi A B) (tpi A' B') (tsort (kpi k1 k2))
| cong_app G f f' a a' A B : tmeq G f f' (tpi A B) -> tmeq G a a' A ->
    tmeq G (tapp f a) (tapp f' a') (inst1 B a)
| cong_id G A A' a a' b b' k :
    tmeq G A A' (tsort k) -> tmeq G a a' A -> tmeq G b b' A ->
    tmeq G (tid A a b) (tid A' a' b') (tsort (kT (lvl k)))
| cong_outS G P A a a' b : tmeq G a a' (text P A b) -> tmeq G (toutS P a) (toutS P a') A.
