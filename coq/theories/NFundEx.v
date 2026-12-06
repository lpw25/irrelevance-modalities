(** * Fundamental lemma, layer e: the indexed join [∃].

    The type is a binder like [∀] (a constant family over a reducible
    domain), and at [¶ₑ] it is its family at the error point of the
    domain ([NFundST.v]); [pack a t] reduces to [t], and [unpack s] to the
    body at the error point and [s]. The body premise moves the body
    between witnesses. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLift ShapeTransparency NLRe NLReProps
  NLReWk NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid NFund0 NFund1 NFund2 NFund3 NFund4
  NFund5 NFund6 NFund7 NFund8 NFund9 NFundSig NFundSum NFund10 NFundCoe NFundST.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.
Ltac vstart := intros ?D ?s ?s' ?Hw ?Hp ?V.

(** ** Formation *)

Lemma f_tycong_exists G A A' B B' kA k : VTyEq G A A' kA -> VTyEq (evar A kA :: G) B B' k ->
  VCst G A B kA k -> VCst G A' B' kA k -> VTyEq G (texists kA k A B) (texists kA k A' B') (kpi kA k).
Proof. intros VA VB VC VC'. apply f_tyeq_decode, f_cong_exists; try apply VTyEq_code; assumption. Qed.


Lemma VTy_exists G A B kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTy G (texists kA k A B) (kpi kA k).
Proof.
  intros VA VB VC.
  exact (VTyEq_VTy _ _ _ _ (f_tycong_exists _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VA) (f_tyeq_refl _ _ _ VB) VC VC)).
Qed.

(** The syntactic premises at a substitution. *)
Lemma ex_syn G A B kA k D s : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  wf D -> haspred D Pe -> VSubEq D s s G ->
  isty D (subst s A) kA /\ isty (evar (subst s A) kA :: D) (subst (ups s) B) k /\
  tyeq (erestr Pc :: elock Msharp :: evar (wk (subst s A)) kA :: evar (subst s A) kA :: D)
       (wk (subst (ups s) B)) (ren (upr S) (subst (ups s) B)) k.
Proof.
  intros VA VB VC Hw Hp V.
  destruct (VA D s s Hw Hp V) as [PA (XA & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XA))) as HiA.
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as W.
  destruct (VB _ _ _ Hw1 Hp1 W) as [PB (XB & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XB))) as HiB.
  splits; [exact HiA | exact HiB | exact (tyeq_phase_sharp _ _ _ _ _ (VCst_esc _ _ _ _ _ _ _ VA VC Hw Hp V))].
Qed.


(** ** Packs *)

Lemma VTm_ren_in G a a' A k D s s' E r L P : VTmEq G a a' A k -> wf D -> haspred D Pe -> VSubEq D s s' G ->
  wren E r D -> rank k <= L -> LRl L E (ren r (subst s A)) k P -> pTmEq P (ren r (subst s a)) (ren r (subst s' a')).
Proof.
  intros Va Hw Hp V w HL X. rewrite !ren_subst in *.
  exact (VTm_in _ _ _ _ _ _ _ _ _ _ Va (wren_wf _ _ _ w) (wren_haspred _ _ _ _ w Hp) (VSubEq_wk _ _ _ _ _ _ w V) HL X).
Qed.

Lemma ren_subst_inst1 r s B a : ren r (subst s (inst1 B a)) = inst1 (ren (upr r) (subst (ups s) B)) (ren r (subst s a)).
Proof. rewrite subst_inst1, ren_inst1. reflexivity. Qed.

(** The witnesses of two valid packs (equal second components), at every world. *)

(** The constancy premise at the identity world. *)
Lemma cst_at G A B kA k D s PA a b : VTy G A kA -> VCst G A B kA k -> wf D -> haspred D Pe -> VSubEq D s s G ->
  LRl (rank kA) D (subst s A) kA PA -> pTm PA a -> pTm PA b ->
  exists Q, LRl (rank k) D (inst1 (subst (ups s) B) a) k Q /\ pEq Q (inst1 (subst (ups s) B) b).
Proof.
  intros VA VC Hw Hp V XA ha hb. pose proof (wren_id _ Hw) as wid.
  assert (XA0 : LRl (rank kA) D (ren (fun n => n) (subst s A)) kA PA) by (rewrite ren_id; exact XA).
  destruct (Cst_fam _ _ _ _ _ _ _ VA VC Hw Hp V D _ wid _ _ PA XA0 ha hb) as [Q (Y & E)].
  rewrite ren_upr_id in Y, E. exists Q. split; assumption.
Qed.

Lemma pack_typ G A B a t kA k D s : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTm G a A kA -> VTm G t (inst1 B a) k -> wf D -> haspred D Pe -> VSubEq D s s G ->
  typ D (tpack kA k (subst s a) (subst s t)) (texists kA k (subst s A) (subst (ups s) B)) (kpi kA k).
Proof.
  intros VA VB VC Va Vt Hw Hp V.
  destruct (ex_syn _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Va Hw Hp V) as (Ta & _).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vt Hw Hp V) as (Tt & _). rewrite subst_inst1 in Tt.
  exact (ty_pack _ _ _ _ _ _ _ HiA HiB Cs Ta Tt).
Qed.

(** Two packs with equal second components are equal, whatever their witnesses. *)
(** [pack a t] reduces to [t]. *)
Lemma pack_redTm D A B a t kA k : haspred D Pe -> isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
  typ D a A kA -> typ D t (inst1 B a) k -> redTm D (tpack kA k a t) t (texists kA k A B) (kpi kA k).
Proof.
  intros Hp HA HB Cs Ta Tt. pose proof (hp_erase _ Hp) as Hpc.
  apply red1; [apply r_pack_st, holds_e | exact (ty_pack _ _ _ _ _ _ _ HA HB Cs Ta Tt) |
    exact (ty_conv _ _ _ _ _ (typ_kleq _ _ _ _ _ (kleq_kpi kA k) Tt) (tyeq_sym _ _ _ _ (tyeq_st_exists _ _ _ _ _ _ Hpc HA HB Cs Ta))) |
    exact (st_pack_gen _ _ _ _ _ _ _ Hpc HA HB Cs Ta Tt)].
Qed.

Lemma f_pack_st G A B a t kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTm G a A kA -> VTm G t (inst1 B a) k -> VTmEq G (tpack kA k a t) t (texists kA k A B) (kpi kA k).
Proof.
  intros VA VB VC Va Vt. apply f_red.
  2: exact (f_ty_conv _ _ _ _ _ (f_eq_lift _ _ _ _ _ _ (kle_kpi kA k) Vt)
              (f_tyeq_sym _ _ _ _ (VTyEq_exists_st _ _ _ _ _ _ VA VB VC Va))).
  vstart. destruct (binder_esc _ _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
  pose proof (Vesc _ _ _ _ _ _ _ Va Hw Hp V) as Ta. pose proof (Vesc _ _ _ _ _ _ _ Vt Hw Hp V) as Tt.
  rewrite subst_inst1 in Tt. cbn [subst].
  exact (pack_redTm _ _ _ _ _ _ _ Hp HiA HiB Cs Ta Tt).
Qed.

(** Two packs with equal second components are equal, whatever their witnesses. *)
Lemma f_pack_irr G A B a a' t t' kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTm G a A kA -> VTm G a' A kA -> VTmEq G t t' (inst1 B a) k ->
  VTmEq G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k).
Proof.
  intros VA VB VC Va Va' Vt.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Vt) (f_cst_inst _ _ _ _ _ _ _ VA VC Va Va' VB)) as Vt'.
  pose proof (f_pack_st _ _ _ _ _ _ _ VA VB VC Va (VTmEq_refl_l _ _ _ _ _ Vt)) as E1.
  pose proof (f_pack_st _ _ _ _ _ _ _ VA VB VC Va' Vt') as E2.
  pose proof (f_eq_conv _ _ _ _ _ _ (f_eq_lift _ _ _ _ _ _ (kle_kpi kA k) Vt)
                (f_tyeq_sym _ _ _ _ (VTyEq_exists_st _ _ _ _ _ _ VA VB VC Va))) as Em.
  exact (f_eq_trans _ _ _ _ _ _ E1 (f_eq_trans _ _ _ _ _ _ Em (f_eq_sym _ _ _ _ _ E2))).
Qed.

Lemma f_cong_pack G A B a a' t t' kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTmEq G a a' A kA -> VTmEq G t t' (inst1 B a) k ->
  VTmEq G (tpack kA k a t) (tpack kA k a' t') (texists kA k A B) (kpi kA k).
Proof.
  intros VA VB VC Va Vt.
  exact (f_pack_irr _ _ _ _ _ _ _ _ _ VA VB VC (VTmEq_refl_l _ _ _ _ _ Va) (VTmEq_refl_r _ _ _ _ _ Va) Vt).
Qed.

Lemma f_pack G A B a t kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTm G a A kA -> VTm G t (inst1 B a) k -> VTm G (tpack kA k a t) (texists kA k A B) (kpi kA k).
Proof. intros VA VB VC Va Vt. exact (f_cong_pack _ _ _ _ _ _ _ _ _ VA VB VC Va Vt). Qed.

Lemma f_exists_irr G A B a b t kA k : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTm G a A kA -> VTm G b A kA -> VTm G t (inst1 B a) k ->
  VTmEq G (tpack kA k a t) (tpack kA k b t) (texists kA k A B) (kpi kA k).
Proof. intros VA VB VC Va Vb Vt. exact (f_pack_irr _ _ _ _ _ _ _ _ _ VA VB VC Va Vb Vt). Qed.

(** ** [unpack] *)

(** Validity of the body premise [Γ, i, j, x : B(i), ¶ ⊢ c(i, x) ≡ c(j, x)]
    (under a phase the [♯]-lock is invisible). *)
Definition VBody G A B C c kA k kC : Prop :=
  VTmEq (erestr Pc :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) c) (ren (upr (upr S)) c) (ren (upr S) (subst (packI kA k) C)) kC.

Lemma sub_uprS t a2 a1 s X : subst (scons t (scons a2 (scons a1 s))) (ren (upr S) X) = subst (scons t (scons a1 s)) X.
Proof. rewrite subst_ren. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma sub_uprS2 t a2 a1 s X : subst (scons t (scons a2 (scons a1 s))) (ren (upr (upr S)) X) = subst (scons t (scons a2 s)) X.
Proof. rewrite subst_ren. apply subst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma sub_packI t a s kA k C : subst (scons t (scons a s)) (subst (packI kA k) C) = inst1 (subst (ups s) C) (tpack kA k a t).
Proof. rewrite <- subst_scons, subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma sub_two s c a t : subst (scons t (scons a s)) c = inst2 (subst (ups (ups s)) c) a t.
Proof. unfold inst2. rewrite subst_subst. apply subst_ext. intros [|[|n]]; var_case. Qed.

Lemma VSubEq_two G A B kA k D s s' a a' t t' PA PB : VTy G A kA -> VTy (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  LRl (rank kA) D (subst s A) kA PA -> pTmEq PA a a' ->
  LRl (rank k) D (inst1 (subst (ups s) B) a) k PB -> pTmEq PB t t' ->
  VSubEq D (scons t (scons a s)) (scons t' (scons a' s')) (evar B k :: evar A kA :: G).
Proof.
  intros VA VB Hw Hp V XA Ha XB Ht.
  destruct (VA D s s' Hw Hp V) as [PA1 (XA1 & EA1)].
  destruct (VA D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [PA2 (XA2 & _)].
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V XA1 XA2 EA1 (pTmEq_irr _ _ _ _ _ _ _ _ XA XA1 Ha)) as V1.
  destruct (VB D _ _ Hw Hp V1) as [PB1 (XB1 & EB1)].
  destruct (VB D _ _ Hw Hp (VSubEq_refl_r _ _ _ _ V1)) as [PB2 (XB2 & _)].
  assert (XB' : LRl (rank k) D (subst (scons a s) B) k PB) by (rewrite subst_scons; exact XB).
  exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V1 XB1 XB2 EB1 (pTmEq_irr _ _ _ _ _ _ _ _ XB' XB1 Ht)).
Qed.

Lemma VSubEq_body G A B kA k D s s' a1 a1' a2 a2' t t' PA PB : VTy G A kA -> VTy (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  LRl (rank kA) D (subst s A) kA PA -> pTmEq PA a1 a1' -> pTmEq PA a2 a2' ->
  LRl (rank k) D (inst1 (subst (ups s) B) a1) k PB -> pTmEq PB t t' ->
  VSubEq D (scons t (scons a2 (scons a1 s))) (scons t' (scons a2' (scons a1' s')))
    (erestr Pc :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G).
Proof.
  intros VA VB Hw Hp V XA H1 H2 XB Ht.
  destruct (VA D s s' Hw Hp V) as [PA1 (XA1 & EA1)].
  destruct (VA D s' s' Hw Hp (VSubEq_refl_r _ _ _ _ V)) as [PA2 (XA2 & _)].
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V XA1 XA2 EA1 (pTmEq_irr _ _ _ _ _ _ _ _ XA XA1 H1)) as V1.
  assert (XA1' : LRl (rank kA) D (subst (scons a1 s) (wk A)) kA PA1) by (rewrite subst_wk1, shift_scons; exact XA1).
  assert (XA2' : LRl (rank kA) D (subst (scons a1' s') (wk A)) kA PA2) by (rewrite subst_wk1, shift_scons; exact XA2).
  assert (EA1' : pEq PA1 (subst (scons a1' s') (wk A))) by (rewrite subst_wk1, shift_scons; exact EA1).
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V1 XA1' XA2' EA1' (pTmEq_irr _ _ _ _ _ _ _ _ XA XA1 H2)) as V2.
  destruct (VB D _ _ Hw Hp V1) as [PB1 (XB1 & EB1)].
  destruct (VB D _ _ Hw Hp (VSubEq_refl_r _ _ _ _ V1)) as [PB2 (XB2 & _)].
  assert (XB' : LRl (rank k) D (subst (scons a1 s) B) k PB) by (rewrite subst_scons; exact XB).
  assert (XB1' : LRl (rank k) D (subst (scons a2 (scons a1 s)) (wk B)) k PB1)
    by (rewrite subst_wk1, shift_scons; exact XB1).
  assert (XB2' : LRl (rank k) D (subst (scons a2' (scons a1' s')) (wk B)) k PB2)
    by (rewrite subst_wk1, shift_scons; exact XB2).
  assert (EB1' : pEq PB1 (subst (scons a2' (scons a1' s')) (wk B))) by (rewrite subst_wk1, shift_scons; exact EB1).
  split; [exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V2 XB1' XB2' EB1' (pTmEq_irr _ _ _ _ _ _ _ _ XB' XB1 Ht))
         | apply hp_erase; exact Hp].
Qed.

(** The body at two witnesses: [c(a₁, t) ≡ c(a₂', t')]. *)
Lemma body_move G A B C c kA k kC D s s' a1 a1' a2 a2' t t' PA PB :
  VTy G A kA -> VTy (evar A kA :: G) B k -> VBody G A B C c kA k kC ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  LRl (rank kA) D (subst s A) kA PA -> pTmEq PA a1 a1' -> pTmEq PA a2 a2' ->
  LRl (rank k) D (inst1 (subst (ups s) B) a1) k PB -> pTmEq PB t t' ->
  exists Q, LRl (rank kC) D (inst1 (subst (ups s) C) (tpack kA k a1 t)) kC Q /\
    pTmEq Q (inst2 (subst (ups (ups s)) c) a1 t) (inst2 (subst (ups (ups s')) c) a2' t').
Proof.
  intros VA VB Vb Hw Hp V XA H1 H2 XB Ht.
  destruct (Vb D _ _ Hw Hp (VSubEq_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V XA H1 H2 XB Ht))
    as [Q (Y & _ & HQ)].
  rewrite sub_uprS, sub_packI in Y. rewrite sub_uprS, sub_uprS2, !sub_two in HQ.
  exists Q. split; assumption.
Qed.

(** The body against another body at the same arguments. *)
Lemma body_pair G A B C c c' kA k kC D s s' a a' t t' PA PB :
  VTy G A kA -> VTy (evar A kA :: G) B k -> VTmEq (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  LRl (rank kA) D (subst s A) kA PA -> pTmEq PA a a' ->
  LRl (rank k) D (inst1 (subst (ups s) B) a) k PB -> pTmEq PB t t' ->
  exists Q, LRl (rank kC) D (inst1 (subst (ups s) C) (tpack kA k a t)) kC Q /\
    pEq Q (inst1 (subst (ups s') C) (tpack kA k a' t')) /\
    pTmEq Q (inst2 (subst (ups (ups s)) c) a t) (inst2 (subst (ups (ups s')) c') a' t').
Proof.
  intros VA VB Vc Hw Hp V XA Ha XB Ht.
  destruct (Vc D _ _ Hw Hp (VSubEq_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V XA Ha XB Ht)) as [Q (Y & E & HQ)].
  rewrite sub_packI in Y, E. rewrite !sub_two in HQ.
  exists Q. splits; assumption.
Qed.

(** ** Escapes of the premises of [unpack] at a substitution *)

Lemma ren_uprS2_subst s t : ren (upr (upr S)) (subst (ups (ups s)) t) = subst (ups (ups (ups s))) (ren (upr (upr S)) t).
Proof.
  rewrite ren_subst, subst_ren. apply subst_ext. intros [|[|n]]; cbn; try reflexivity.
  unfold wk. rewrite !ren_ren. apply ren_ext. intros; reflexivity.
Qed.

Lemma VSubEq_up2 G A B kA k D s s' FA FB : VTy G A kA -> VTy (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  wf (evar FB k :: evar FA kA :: D) /\ haspred (evar FB k :: evar FA kA :: D) Pe /\
  VSubEq (evar FB k :: evar FA kA :: D) (ups (ups s)) (ups (ups s')) (evar B k :: evar A kA :: G).
Proof.
  intros VA VB Hw Hp V HFA HA HFB HB.
  destruct (ext_ok D _ _ Hw Hp HFA) as [Hw1 Hp1]. destruct (ext_ok _ _ _ Hw1 Hp1 HFB) as [Hw2 Hp2].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HFA HA) as W1.
  splits; [exact Hw2 | exact Hp2 | exact (VSubEq_up _ _ _ _ _ _ _ VB Hw1 Hp1 W1 HFB HB)].
Qed.

Lemma VSubEq_up3 G A B kA k D s s' FA FB : VTy G A kA -> VTy (evar A kA :: G) B k ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  wf (evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D) /\ haspred (evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D) Pe /\
  VSubEq (evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D) (ups (ups (ups s))) (ups (ups (ups s')))
    (erestr Pc :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G).
Proof.
  intros VA VB Hw Hp V HFA HA HFB HB.
  destruct (ext_ok D _ _ Hw Hp HFA) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HFA HA) as W1.
  pose proof (isty_wk _ _ _ _ _ HFA HFA) as HwA.
  destruct (ext_ok _ _ _ Hw1 Hp1 HwA) as [Hw2 Hp2].
  assert (HAw : tyeq (evar FA kA :: D) (subst (ups s) (wk A)) (wk FA) kA)
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up _ _ _ _ _ _ _ (f_isty_wk _ _ _ A kA VA) Hw1 Hp1 W1 HwA HAw) as W2.
  pose proof (isty_wk _ _ _ _ _ HFB HwA) as HwB.
  destruct (ext_ok _ _ _ Hw2 Hp2 HwB) as [Hw3 Hp3].
  assert (HBw : tyeq (evar (wk FA) kA :: evar FA kA :: D) (subst (ups (ups s)) (wk B)) (wk FB) k)
    by (rewrite subst_wk; apply tyeq_wk; assumption).
  pose proof (VSubEq_up _ _ _ _ _ _ _ (f_isty_wk _ _ _ (wk A) kA VB) Hw2 Hp2 W2 HwB HBw) as W3.
  splits; [exact Hw3 | exact Hp3 | split; [exact W3 | apply hp_erase; exact Hp3]].
Qed.

(** The body premise at a substitution, over domains equal to the substituted ones. *)
Lemma body_esc G A B C c kA k kC D s s' FA FB : VTy G A kA -> VTy (evar A kA :: G) B k -> VBody G A B C c kA k kC ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  tmeq (erestr Pc :: elock Msharp :: evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D)
    (ren (upr S) (subst (ups (ups s)) c)) (ren (upr (upr S)) (subst (ups (ups s')) c))
    (ren (upr S) (subst (packI kA k) (subst (ups s) C))) kC.
Proof.
  intros VA VB Vb Hw Hp V HFA HA HFB HB.
  destruct (VSubEq_up3 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HFA HA HFB HB) as (Hw3 & Hp3 & W3).
  destruct (VTm_esc _ _ _ _ _ _ _ _ Vb Hw3 Hp3 W3) as (_ & _ & T).
  rewrite <- ren_uprS_subst, <- ren_uprS2_subst, <- ren_uprS_subst, subst_packI in T.
  apply tmeq_phase_sharp. apply eq_wkr. exact T.
Qed.

(** The type of the body premise, at two substitutions. *)
Lemma body_ty_esc G A B C c kA k kC D s s' FA FB : VTy G A kA -> VTy (evar A kA :: G) B k -> VBody G A B C c kA k kC ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D)
    (ren (upr S) (subst (packI kA k) (subst (ups s) C))) (ren (upr S) (subst (packI kA k) (subst (ups s') C))) kC.
Proof.
  intros VA VB Vb Hw Hp V HFA HA HFB HB.
  destruct (VSubEq_up3 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HFA HA HFB HB) as (Hw3 & Hp3 & W3).
  destruct (VTyEq_at _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ (VTm_VTy _ _ _ _ _ Vb)) Hw3 Hp3 W3) as [_ (_ & _ & _ & _ & _ & T)].
  rewrite <- !ren_uprS_subst, !subst_packI in T.
  apply tyeq_phase_sharp. apply tyeq_wkr. exact T.
Qed.

Lemma c_esc G A B C c c' kA k kC D s s' FA FB : VTy G A kA -> VTy (evar A kA :: G) B k ->
  VTmEq (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC -> wf D -> haspred D Pe -> VSubEq D s s' G ->
  isty D FA kA -> tyeq D (subst s A) FA kA -> isty (evar FA kA :: D) FB k -> tyeq (evar FA kA :: D) (subst (ups s) B) FB k ->
  typ (evar FB k :: evar FA kA :: D) (subst (ups (ups s)) c) (subst (packI kA k) (subst (ups s) C)) kC /\
  typ (evar FB k :: evar FA kA :: D) (subst (ups (ups s')) c') (subst (packI kA k) (subst (ups s) C)) kC /\
  tmeq (evar FB k :: evar FA kA :: D) (subst (ups (ups s)) c) (subst (ups (ups s')) c') (subst (packI kA k) (subst (ups s) C)) kC.
Proof.
  intros VA VB Vc Hw Hp V HFA HA HFB HB.
  destruct (VSubEq_up2 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V HFA HA HFB HB) as (Hw2 & Hp2 & W2).
  pose proof (VTm_esc _ _ _ _ _ _ _ _ Vc Hw2 Hp2 W2) as T. rewrite subst_packI in T. exact T.
Qed.

(** The motive at a substitution. *)
Lemma C_esc G E C C' kE kC D s s' F : VTy G E kE -> VTyEq (evar E kE :: G) C C' kC ->
  wf D -> haspred D Pe -> VSubEq D s s' G -> isty D F kE -> tyeq D (subst s E) F kE ->
  isty (evar F kE :: D) (subst (ups s) C) kC /\ isty (evar F kE :: D) (subst (ups s') C') kC /\
  tyeq (evar F kE :: D) (subst (ups s) C) (subst (ups s') C') kC.
Proof.
  intros VE VC Hw Hp V HF HEF.
  destruct (ext_ok D _ _ Hw Hp HF) as [Hw1 Hp1].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VE Hw Hp V HF HEF) as W.
  destruct (VTyEq_at _ _ _ _ _ _ _ VC Hw1 Hp1 W) as [_ (_ & _ & _ & H1 & H2 & H3)]. splits; assumption.
Qed.

(** ** Semantic packs *)

(** The family at the error point, at the sort of [∃]: the pack of [∃]. *)
Lemma exists_redTy D A B kA k : haspred D Pe -> isty D A kA -> isty (evar A kA :: D) B k ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk A) kA :: evar A kA :: D) (wk B) (ren (upr S) B) k ->
  redTy D (texists kA k A B) (inst1 B (errt kA A)) (kpi kA k).
Proof.
  intros Hp HA HB Cs. pose proof (hp_erase _ Hp) as Hpc. pose proof (errt_typ _ _ _ Hp HA) as Te.
  destruct (ext_ok D _ _ (isty_wf _ _ _ HA) Hp HA) as [_ Hp1].
  pose proof (isty_code_e _ _ _ Hp HA) as TA. pose proof (isty_code_e _ _ _ Hp1 HB) as TB.
  unfold redTy. splits.
  - apply reds_one, r_exists_st, holds_e.
  - exact (decode _ _ _ (ty_existsform _ _ _ _ _ TA TB Cs)).
  - exact (decode _ _ _ (typ_cumul_kpi _ _ _ _ (ty_subst _ _ _ _ _ _ _ TB Te))).
  - exact (tyeq_st_exists _ _ _ _ _ _ Hpc HA HB Cs Te).
Qed.

(** Packs whose second components are reducibly equal are reducibly equal. *)
Lemma pack_rel G A B kA k D s s' a a' t t' PA PB : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  wf D -> haspred D Pe -> VSubEq D s s' G ->
  LRl (rank kA) D (subst s A) kA PA -> pTm PA a -> pTm PA a' ->
  LRl (rank k) D (inst1 (subst (ups s) B) a) k PB -> pTmEq PB t t' ->
  exists P, LRl (rank (kpi kA k)) D (subst s (texists kA k A B)) (kpi kA k) P /\
    pEq P (subst s' (texists kA k A B)) /\ pTmEq P (tpack kA k a t) (tpack kA k a' t').
Proof.
  intros VA VB VC Hw Hp V XA ha ha' XB Ht.
  pose proof (VTy_exists _ _ _ _ _ VA VB VC) as VE. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (VE D s s' Hw Hp V) as [P0 (X0 & E0)]. exists P0. split; [exact X0|]. split; [exact E0|].
  cbn [subst] in X0.
  destruct (ex_syn _ _ _ _ _ _ _ VA VB VC Hw Hp Vl) as (HiA & HiB & Cs).
  pose proof (LRl_escTm _ _ _ _ _ _ XA ha) as Ta. pose proof (LRl_escTm _ _ _ _ _ _ XA ha') as Ta'.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XB Ht) as [ht ht'].
  pose proof (LRl_escTm _ _ _ _ _ _ XB ht) as Tt. pose proof (LRl_escTm _ _ _ _ _ _ XB ht') as Tt0.
  destruct (cst_at _ _ _ _ _ _ _ _ _ _ VA VC Hw Hp Vl XA ha ha') as [Q (YQ & EQ)].
  pose proof (ty_conv _ _ _ _ _ Tt0 (LRl_escEq _ _ _ _ _ _ YQ EQ)) as Tt'.
  (* the family at the error point *)
  pose proof (errt_typ _ _ _ Hp HiA) as Tx0.
  pose proof (refl_ne _ _ _ _ _ _ _ XA Tx0 Tx0 (ne_exfalso _ _ _) (ne_exfalso _ _ _) (eq_refl' _ _ _ _ Tx0)) as hx0.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA hx0) as [hx _].
  destruct (VB D _ _ Hw Hp (VSubEq_ext _ _ _ _ _ _ _ _ _ _ Vl XA XA (LRl_tyrefl _ _ _ _ _ XA) hx0)) as [PBx (XBx & _)].
  rewrite subst_scons in XBx.
  destruct (cst_at _ _ _ _ _ _ _ _ _ _ VA VC Hw Hp Vl XA ha hx) as [Q1 (Y1 & EQ1)].
  pose proof (pTmEq_conv _ _ _ _ _ _ _ _ _ Y1 XBx EQ1 (pTmEq_irr _ _ _ _ _ _ _ _ XB Y1 Ht)) as Htx.
  destruct (LRl_lift _ _ _ _ _ (kle_kpi kA k) XBx) as [PBk (XBk & (_ & _ & S3))].
  destruct (LR_red_equiv _ _ _ _ _ _ XBk (exists_redTy _ _ _ _ _ Hp HiA HiB Cs)) as [Q2 (XQ2 & _ & _ & _ & HT2)].
  pose proof (pTmEq_irr _ _ _ _ _ _ _ _ XQ2 X0 (proj1 (HT2 _ _) (S3 _ _ Htx))) as Ht0.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 Ht0) as [h1 h2].
  pose proof (LRl_antired _ _ _ _ _ X0) as AR.
  destruct (AR _ _ (pack_redTm _ _ _ _ _ _ _ Hp HiA HiB Cs Ta Tt) h1) as [_ H1].
  destruct (AR _ _ (pack_redTm _ _ _ _ _ _ _ Hp HiA HiB Cs Ta' Tt') h2) as [_ H2].
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 H1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 Ht0 (LRl_tmsym _ _ _ _ _ _ _ X0 H2))).
Qed.

Lemma packI_VSubEq G A B kA k D s s' : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  wf D -> haspred D Pe -> VSubEq D s s' (evar B k :: evar A kA :: G) ->
  VSubEq D (scons (tpack kA k (s 1) (s 0)) (shift (shift s))) (scons (tpack kA k (s' 1) (s' 0)) (shift (shift s')))
    (evar (texists kA k A B) (kpi kA k) :: G).
Proof.
  intros VA VB VC Hw Hp V. destruct V as [[V0 EA] EB].
  destruct EA as [PA [PA' (XA & XA' & EA & Ha)]]. destruct EB as [PB [PB' (XB & XB' & EB & Ht)]].
  pose proof (VTy_exists _ _ _ _ _ VA VB VC) as VE.
  assert (XB0 : LRl (rank k) D (inst1 (subst (ups (shift (shift s))) B) (s 1)) k PB).
  { rewrite <- subst_scons. replace (subst (scons (s 1) (shift (shift s))) B) with (subst (shift s) B)
      by (apply subst_ext; intros [|n]; reflexivity). exact XB. }
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XA Ha) as [ha ha'].
  (* the right element is reducible in the left domain *)
  destruct (pack_rel _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB VC Hw Hp V0 XA ha ha' XB0 Ht) as [P (X & E & H)].
  destruct (VE D _ _ Hw Hp (VSubEq_refl_r _ _ _ _ V0)) as [P' (X' & _)].
  exact (VSubEq_ext _ _ _ _ _ _ _ _ _ _ V0 X X' E H).
Qed.

Lemma subst_packI_any s kA k C :
  subst s (subst (packI kA k) C) = subst (scons (tpack kA k (s 1) (s 0)) (shift (shift s))) C.
Proof. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

Lemma packI_eq G A B C C' kA k kC : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTyEq (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
  VTyEq (evar B k :: evar A kA :: G) (subst (packI kA k) C) (subst (packI kA k) C') kC.
Proof.
  intros VA VB VC VCC. vstart. rewrite !subst_packI_any.
  exact (VCC D _ _ Hw Hp (packI_VSubEq _ _ _ _ _ _ _ _ VA VB VC Hw Hp V)).
Qed.

(** [C(m)] at equal elements of [∃]. *)
Lemma ex_motive G E C kE kC D s m m' PE : VTy (evar E kE :: G) C kC ->
  wf D -> haspred D Pe -> VSubEq D s s G -> LRl (rank kE) D (subst s E) kE PE -> pTmEq PE m m' ->
  exists Pc, LRl (rank kC) D (inst1 (subst (ups s) C) m) kC Pc /\ pEq Pc (inst1 (subst (ups s) C) m').
Proof.
  intros VC Hw Hp V XE H.
  pose proof (VSubEq_ext D s s G E kE _ _ _ _ V XE XE (LRl_tyrefl _ _ _ _ _ XE) H) as Vw.
  destruct (VC D _ _ Hw Hp Vw) as [P (XP & EP)]. rewrite !subst_scons in XP, EP. exists P. split; assumption.
Qed.

Lemma inst_tyeq D X k Ch kC e e' : haspred D Pe -> isty D X k -> isty (evar X k :: D) Ch kC ->
  tmeq D e e' X k -> typ D e X k -> typ D e' X k -> tyeq D (inst1 Ch e) (inst1 Ch e') kC.
Proof. intros. apply tyeq_decode. eapply inst_cong_code; eassumption. Qed.

(** The irrelevant reduction of [unpack] is an equality. *)
Lemma tyeq_uprS D FA FB kA k X Y kC : wf D -> haspred D Pe -> isty D FA kA -> isty (evar FA kA :: D) FB k ->
  tyeq (evar FB k :: evar FA kA :: D) X Y kC ->
  tyeq (erestr Pc :: elock Msharp :: evar (wk FB) k :: evar (wk FA) kA :: evar FA kA :: D)
    (ren (upr S) X) (ren (upr S) Y) kC.
Proof.
  intros Hw Hp HFA HFB H.
  destruct (ext_ok D _ _ Hw Hp HFA) as [Hw1 Hp1].
  pose proof (isty_wk _ _ _ _ _ HFA HFA) as HwA.
  destruct (ext_ok _ _ _ Hw1 Hp1 HwA) as [Hw2 Hp2].
  pose proof (wren_wk1 _ _ _ Hw2) as w1.
  pose proof (isty_wk _ _ _ _ _ HFB HwA) as HwB.
  pose proof (wren_up_isty _ _ _ _ _ HwB w1) as w2.
  apply tyeq_phase_sharp, tyeq_wkr. exact (ren_tyeq _ _ _ _ _ _ H w2).
Qed.

(** The witness of a reducible pack, at the identity world. *)

(** ** [unpack] reduces to the body at the error point *)

Lemma inst2_packI C kA k a t : inst2 (subst (packI kA k) C) a t = inst1 C (tpack kA k a t).
Proof. unfold inst2, inst1. rewrite subst_subst. apply subst_ext. intros [|n]; reflexivity. Qed.

(** Substitution of the two variables of the body. *)
Lemma f_eq_subst2_two G A B kA k c c' T kC a t t' : VTy G A kA -> VTy (evar A kA :: G) B k ->
  VTmEq (evar B k :: evar A kA :: G) c c' T kC -> VTm G a A kA -> VTmEq G t t' (inst1 B a) k ->
  VTmEq G (inst2 c a t) (inst2 c' a t') (inst2 T a t) kC.
Proof.
  intros VA VB Vc Va Vt. pose proof (VTm_VTy _ _ _ _ _ Vc) as VT. pose proof (VTmEq_refl_l _ _ _ _ _ Vt) as Vt1.
  vstart. rewrite !subst_inst2.
  destruct (VA D s s' Hw Hp V) as [PA (XA & _)].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va Hw Hp V (le_n _) XA) as Ha.
  destruct (Vt D s s' Hw Hp V) as [PB (XB & _ & Ht)]. rewrite subst_inst1 in XB.
  destruct (Vt1 D s s' Hw Hp V) as [PB1 (XB1 & _ & Ht1)]. rewrite subst_inst1 in XB1.
  pose proof (VSubEq_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V XA Ha XB Ht) as V2.
  pose proof (VSubEq_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp V XA Ha XB1 Ht1) as V3.
  destruct (Vc D _ _ Hw Hp V2) as [Q (Y & _ & HQ)].
  destruct (VT D _ _ Hw Hp V3) as [Q1 (Y1 & EQ1)].
  rewrite !sub_two in Y. rewrite !sub_two in HQ. rewrite !sub_two in Y1. rewrite !sub_two in EQ1.
  exists Q. splits; [exact Y | exact (pEq_irr _ _ _ _ _ _ _ Y1 Y EQ1) | exact HQ].
Qed.

(** The body premise at two witnesses. *)
Lemma f_body_move G A B C c kA k kC a1 a2 t : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTy (evar (texists kA k A B) (kpi kA k) :: G) C kC -> VBody G A B C c kA k kC ->
  VTm G a1 A kA -> VTm G a2 A kA -> VTm G t (inst1 B a1) k ->
  VTmEq G (inst2 c a1 t) (inst2 c a2 t) (inst1 C (tpack kA k a1 t)) kC.
Proof.
  intros VA VB VC VCt Vb Va1 Va2 Vt.
  pose proof (f_isty_subst _ _ _ _ _ _ VCt (f_pack _ _ _ _ _ _ _ VA VB VC Va1 Vt)) as VCp.
  vstart. destruct (VCp D s s' Hw Hp V) as [P0 (X0 & E0)]. exists P0. split; [exact X0|]. split; [exact E0|].
  rewrite subst_inst1 in X0. rewrite !subst_inst2. cbn [subst] in X0.
  destruct (VA D s s' Hw Hp V) as [PA (XA & _)].
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va1 Hw Hp V (le_n _) XA) as H1.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ Va2 Hw Hp V (le_n _) XA) as H2.
  destruct (Vt D s s' Hw Hp V) as [PB (XB & _ & Ht)]. rewrite subst_inst1 in XB.
  destruct (body_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb Hw Hp V XA H1 H2 XB Ht) as [Q (Y & HQ)].
  exact (pTmEq_irr _ _ _ _ _ _ _ _ Y X0 HQ).
Qed.

Lemma f_unpack_red G A B C c e kA k kC : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTy (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  VTm (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC -> VBody G A B C c kA k kC ->
  VTm G e (texists kA k A B) (kpi kA k) ->
  VTmEq G (tunpack kA k kC A B C c e) (inst2 c (errt kA A) e) (inst1 C e) kC.
Proof.
  intros VA VB VC VCt Vc Vb Ve. pose proof (f_errt _ _ _ VA) as Vr.
  pose proof (f_eq_lower _ _ _ _ _ _ (kle_kpi kA k) (f_ty_conv _ _ _ _ _ Ve (VTyEq_exists_st _ _ _ _ _ _ VA VB VC Vr))
                (f_isty_subst _ _ _ _ _ _ VB Vr)) as Ve'.
  pose proof (f_eq_subst2_two _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Vr Ve') as VR0. rewrite inst2_packI in VR0.
  pose proof (f_tyeq_subst2 _ _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VCt) (f_pack_st _ _ _ _ _ _ _ VA VB VC Vr Ve')) as EC.
  pose proof (f_ty_conv _ _ _ _ _ VR0 EC) as VR.
  apply f_red; [| exact VR].
  vstart. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl.
  destruct (binder_esc _ _ _ _ _ _ _ _ VA VB VC Hw Hp V) as (HiA & HiB & Cs).
  pose proof (VTy_exists _ _ _ _ _ VA VB VC) as VE.
  pose proof (Vesc_ty _ _ _ _ _ _ VE Hw Hp V) as HiE.
  destruct (C_esc _ _ _ _ _ _ _ _ _ _ VE (f_tyeq_refl _ _ _ VCt) Hw Hp V HiE (tyeq_refl _ _ _ HiE)) as (HiC & _).
  cbn [subst] in HiC, HiE.
  destruct (c_esc _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp V HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as (Tc & _).
  pose proof (body_esc _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB)) as Bd.
  pose proof (Vesc _ _ _ _ _ _ _ Ve Hw Hp V) as Te. cbn [subst] in Te.
  pose proof (Vesc _ _ _ _ _ _ _ VR Hw Hp V) as Tr.
  rewrite subst_inst2, subst_errt, subst_inst1 in Tr |- *. cbn [subst].
  apply red1; [apply r_unpack_st, holds_e | exact (ty_unpack _ _ _ _ _ _ _ _ _ HiA HiB Cs HiC Tc Bd Te) | exact Tr |
    exact (unpack_st _ _ _ _ _ _ _ _ _ (hp_erase _ Hp) HiA HiB Cs HiC Tc Bd Te)].
Qed.

Lemma f_unpack G A B C c e kA k kC : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTy (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  VTm (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC -> VBody G A B C c kA k kC ->
  VTm G e (texists kA k A B) (kpi kA k) ->
  VTm G (tunpack kA k kC A B C c e) (inst1 C e) kC.
Proof.
  intros VA VB VC VCt Vc Vb Ve. exact (VTmEq_refl_l _ _ _ _ _ (f_unpack_red _ _ _ _ _ _ _ _ _ VA VB VC VCt Vc Vb Ve)).
Qed.

(** ** [unpack]: β *)

Lemma f_exists_beta G A B C c a t kA k kC : VTy G A kA -> VTy (evar A kA :: G) B k -> VCst G A B kA k ->
  VTy (evar (texists kA k A B) (kpi kA k) :: G) C kC ->
  VTm (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC -> VBody G A B C c kA k kC ->
  VTm G a A kA -> VTm G t (inst1 B a) k ->
  VTmEq G (tunpack kA k kC A B C c (tpack kA k a t)) (inst2 c a t) (inst1 C (tpack kA k a t)) kC.
Proof.
  intros VA VB VC VCt Vc Vb Va Vt. pose proof (f_errt _ _ _ VA) as Vr.
  pose proof (f_pack _ _ _ _ _ _ _ VA VB VC Va Vt) as Vp.
  pose proof (f_unpack_red _ _ _ _ _ _ _ _ _ VA VB VC VCt Vc Vb Vp) as E1.
  pose proof (f_pack_st _ _ _ _ _ _ _ VA VB VC Va Vt) as Ept.
  pose proof (f_eq_lower _ _ _ _ _ _ (kle_kpi kA k) (f_eq_conv _ _ _ _ _ _ Ept (VTyEq_exists_st _ _ _ _ _ _ VA VB VC Vr))
                (f_isty_subst _ _ _ _ _ _ VB Vr)) as Ept'.
  pose proof (f_eq_subst2_two _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Vr Ept') as E2. rewrite inst2_packI in E2.
  pose proof (f_tyeq_subst2 _ _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VCt)
                (f_pack_st _ _ _ _ _ _ _ VA VB VC Vr (VTmEq_refl_l _ _ _ _ _ Ept'))) as EC2.
  pose proof (f_body_move _ _ _ _ _ _ _ _ _ _ _ VA VB VC VCt Vb Va Vr Vt) as E3.
  exact (f_eq_trans _ _ _ _ _ _ E1 (f_eq_trans _ _ _ _ _ _ (f_eq_conv _ _ _ _ _ _ E2 EC2) (f_eq_sym _ _ _ _ _ E3))).
Qed.

(** ** [unpack]: congruence *)

Lemma f_cong_unpack G A A' B B' C C' c c' e e' kA k kC :
  VTyEq G A A' kA -> VTyEq (evar A kA :: G) B B' k -> VCst G A B kA k -> VCst G A' B' kA k ->
  VTyEq (evar (texists kA k A B) (kpi kA k) :: G) C C' kC ->
  VTmEq (evar B k :: evar A kA :: G) c c' (subst (packI kA k) C) kC ->
  VBody G A B C c kA k kC -> VBody G A B C c' kA k kC ->
  VTmEq G e e' (texists kA k A B) (kpi kA k) ->
  VTmEq G (tunpack kA k kC A B C c e) (tunpack kA k kC A' B' C' c' e') (inst1 C e) kC.
Proof.
  intros VAA VBB VC1 VC2 VCC Vc Vb Vb' Ve.
  pose proof (VTyEq_VTy _ _ _ _ VAA) as VA. pose proof (VTyEq_VTy_r _ _ _ _ VAA) as VA'.
  pose proof (VTyEq_VTy _ _ _ _ VBB) as VB.
  pose proof (f_ctxconv_ty _ _ _ _ _ _ (VTyEq_VTy_r _ _ _ _ VBB) VAA) as VB'.
  pose proof (VTy_exists _ _ _ _ _ VA VB VC1) as VE.
  pose proof (VTy_exists _ _ _ _ _ VA' VB' VC2) as VE'.
  pose proof (f_tycong_exists _ _ _ _ _ _ _ VAA VBB VC1 VC2) as VEE.
  pose proof (VTyEq_VTy _ _ _ _ VCC) as VC.
  pose proof (packI_eq _ _ _ _ _ _ _ _ VA VB VC1 VCC) as VCp.
  pose proof (f_ctxconv_tyeq _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ (VTyEq_VTy_r _ _ _ _ VCC)) VEE) as VCC'.
  pose proof (f_isty_subst _ _ _ _ _ _ VC (VTmEq_refl_l _ _ _ _ _ Ve)) as VCt.
  pose proof (f_tyeq_subst2 _ _ _ _ _ _ _ _ VCC Ve) as VCe.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Ve) VEE) as Ve2.
  pose proof (f_ty_conv _ _ _ _ _ (VTmEq_refl_r _ _ _ _ _ Vc) VCp) as Vc2.
  vstart. pose proof (VSubEq_refl_l _ _ _ _ V) as Vl. pose proof (VSubEq_refl_r _ _ _ _ V) as Vr.
  pose proof (VSubEq_sym _ _ _ _ V) as Vs.
  destruct (VCt D s s' Hw Hp V) as [P0 (X0 & E0)].
  exists P0. split; [exact X0|]. split; [exact E0|].
  rewrite subst_inst1 in X0. cbn [subst].
  (* the annotations *)
  destruct (ex_syn _ _ _ _ _ _ _ VA VB VC1 Hw Hp Vl) as (HiA & HiB & Cs1).
  destruct (ex_syn _ _ _ _ _ _ _ VA' VB' VC2 Hw Hp Vr) as (HiA' & HiB' & Cs2).
  destruct (VTyEq_at _ _ _ _ _ _ _ VAA Hw Hp V) as [_ (_ & _ & _ & _ & _ & HAA')].
  destruct (VTyEq_at _ _ _ _ _ _ _ VAA Hw Hp Vr) as [_ (_ & _ & _ & _ & _ & HAs')].
  destruct (VTyEq_at _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VA) Hw Hp Vs) as [_ (_ & _ & _ & _ & _ & HAsr)].
  destruct (ext_ok D _ _ Hw Hp HiA) as [Hw1 Hp1]. destruct (ext_ok D _ _ Hw Hp HiA') as [Hw1' Hp1'].
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp V HiA (tyeq_refl _ _ _ HiA)) as WA.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp Vr HiA' HAs') as WA'.
  pose proof (VSubEq_up _ _ _ _ _ _ _ VA Hw Hp Vs HiA HAsr) as WAs.
  destruct (VTyEq_at _ _ _ _ _ _ _ VBB Hw1 Hp1 WA) as [_ (_ & _ & _ & _ & _ & HBB')].
  destruct (VTyEq_at _ _ _ _ _ _ _ VBB Hw1' Hp1' WA') as [_ (_ & _ & _ & _ & _ & HBs')].
  destruct (VTyEq_at _ _ _ _ _ _ _ (f_tyeq_refl _ _ _ VB) Hw1 Hp1 WAs) as [_ (_ & _ & _ & _ & _ & HBsr)].
  (* the ∃ types *)
  destruct (VE D s s Hw Hp Vl) as [PE (XE & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XE))) as HiE.
  destruct (VE' D s' s' Hw Hp Vr) as [PE' (XE' & _)]. pose proof (proj2 (proj2 (LRl_wf _ _ _ _ _ XE'))) as HiE'.
  destruct (VTyEq_at _ _ _ _ _ _ _ VEE Hw Hp V) as [_ (_ & _ & _ & _ & _ & HEE')].
  (* the motives *)
  destruct (C_esc _ _ _ _ _ _ _ _ _ _ VE VCC Hw Hp V HiE (tyeq_refl _ _ _ HiE)) as (HiC & _ & HCC').
  destruct (C_esc _ _ _ _ _ _ _ _ _ _ VE' VCC' Hw Hp Vr HiE' (tyeq_refl _ _ _ HiE')) as (HiC' & _ & _).
  cbn [subst] in HiE, HiE', HEE', XE, HiC, HiC', HCC'.
  (* the bodies *)
  destruct (c_esc _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp V HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as (Tc & _ & Hcc').
  destruct (c_esc _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc2 Hw Hp Vr HiA' HAs' HiB' HBs') as (Tc' & _ & _).
  pose proof (body_esc _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb Hw Hp Vl HiA (tyeq_refl _ _ _ HiA) HiB (tyeq_refl _ _ _ HiB))
    as Bd.
  pose proof (body_esc _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp Vr HiA' HAs' HiB' HBs') as Bd0'.
  destruct (VSubEq_up2 _ _ _ _ _ _ _ _ _ _ VA VB Hw Hp Vr HiA' HAs' HiB' HBs') as (Hw2' & Hp2' & W2').
  destruct (VTyEq_at _ _ _ _ _ _ _ VCp Hw2' Hp2' W2') as [_ (_ & _ & _ & _ & _ & HCp')].
  rewrite !subst_packI in HCp'.
  pose proof (eq_conv _ _ _ _ _ _ Bd0' (tyeq_uprS _ _ _ _ _ _ _ _ Hw Hp HiA' HiB' HCp')) as Bd'.
  pose proof (body_esc _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp Vr HiA HAsr HiB HBsr) as Bdm0.
  pose proof (body_ty_esc _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp Vs HiA HAsr HiB HBsr) as Bdt.
  pose proof (eq_conv _ _ _ _ _ _ Bdm0 Bdt) as Bdm.
  (* the scrutinees *)
  destruct (VTm_esc _ _ _ _ _ _ _ _ Ve Hw Hp V) as (Te & _ & Hee'). cbn [subst] in Te, Hee'.
  destruct (VTm_esc _ _ _ _ _ _ _ _ Ve2 Hw Hp Vr) as (Te' & _). cbn [subst] in Te'.
  pose proof (ty_unpack _ _ _ _ _ _ _ _ _ HiA HiB Cs1 HiC Tc Bd Te) as TL.
  pose proof (ty_unpack _ _ _ _ _ _ _ _ _ HiA' HiB' Cs2 HiC' Tc' Bd' Te') as TR0.
  destruct (VTyEq_at _ _ _ _ _ _ _ VCe Hw Hp V) as [_ (_ & _ & _ & _ & _ & HT)]. rewrite !subst_inst1 in HT.
  pose proof (ty_conv _ _ _ _ _ TR0 (tyeq_sym _ _ _ _ HT)) as TR.
  pose proof (cong_unpack _ _ _ _ _ _ _ _ _ _ _ _ _ _ HAA' HBB' Cs1 Cs2 HCC' Hcc' Bd Bdm Hee') as Ecc.
  pose proof (LRl_antired _ _ _ _ _ X0) as AR.
  assert (HCf : forall m, pTmEq PE m (subst s e) ->
            forall Q, LRl (rank kC) D (inst1 (subst (ups s) C) m) kC Q -> PackEq Q P0).
  { intros m Hm Q YQ. destruct (ex_motive _ _ _ _ _ _ _ _ _ _ VC Hw Hp Vl XE Hm) as [Pc (XP & EP)].
    exact (LRl_conv _ _ _ _ _ _ _ YQ X0 (pEq_irr _ _ _ _ _ _ _ XP YQ EP)). }
  (* the error points of the domains *)
  pose proof (errt_typ _ _ _ Hp HiA) as Tx0. pose proof (errt_typ _ _ _ Hp HiA') as Tx1.
  pose proof (ty_conv _ _ _ _ _ Tx1 (tyeq_sym _ _ _ _ HAA')) as Tx1'.
  destruct (VA D s s Hw Hp Vl) as [PA (XA & _)].
  pose proof (refl_ne _ _ _ _ _ _ _ XA Tx0 Tx0 (ne_exfalso _ _ _) (ne_exfalso _ _ _) (eq_refl' _ _ _ _ Tx0)) as hx0.
  pose proof (refl_ne _ _ _ _ _ _ _ XA Tx1' Tx1' (ne_exfalso _ _ _) (ne_exfalso _ _ _) (eq_refl' _ _ _ _ Tx1')) as hx1.
  pose proof (VSubEq_ext _ _ _ _ _ _ _ _ _ _ Vl XA XA (LRl_tyrefl _ _ _ _ _ XA) hx0) as Vx0.
  destruct (VB D _ _ Hw Hp Vx0) as [PB (XB & _)]. rewrite subst_scons in XB.
  (* the scrutinees, in the family at the error point *)
  pose proof (f_errt _ _ _ VA) as Ver.
  pose proof (f_eq_lower _ _ _ _ _ _ (kle_kpi kA k) (f_eq_conv _ _ _ _ _ _ Ve (VTyEq_exists_st _ _ _ _ _ _ VA VB VC1 Ver))
                (f_isty_subst _ _ _ _ _ _ VB Ver)) as VeB.
  assert (XB' : LRl (rank k) D (subst s (inst1 B (errt kA A))) k PB) by (rewrite subst_inst1, subst_errt; exact XB).
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ VeB Hw Hp V (le_n _) XB') as HeB.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XB HeB) as [he _].
  destruct (body_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vc Hw Hp Vl XA hx0 XB
              (LRl_tmrefl _ _ _ _ _ _ XB he)) as [Q1 (Y1 & _ & H1)].
  destruct (body_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VA VB Vb' Hw Hp V XA hx0 hx1 XB HeB)
    as [Q2 (Y2 & H2)].
  pose proof (LRl_tmtrans _ _ _ _ _ _ _ _ Y1 H1 (pTmEq_irr _ _ _ _ _ _ _ _ Y2 Y1 H2)) as H12.
  (* the motive at the pack *)
  pose proof (LRl_escTm _ _ _ _ _ _ XB he) as TeB.
  pose proof (VTm_in _ _ _ _ _ _ _ _ _ _ (VTmEq_refl_l _ _ _ _ _ Ve) Hw Hp Vl (le_n _) XE) as Hee0.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ XE Hee0) as [hE _].
  pose proof (proj2 (LRl_antired _ _ _ _ _ XE _ _ (pack_redTm _ _ _ _ _ _ _ Hp HiA HiB Cs1 Tx0 TeB) hE)) as Hm.
  pose proof (PE_tmeq1 _ _ _ _ (HCf _ Hm _ Y1) H12) as Hmid.
  destruct (LRl_pTmEq_pTm _ _ _ _ _ _ _ X0 Hmid) as [h1 h2].
  assert (redL : redTm D (tunpack kA k kC (subst s A) (subst (ups s) B) (subst (ups s) C) (subst (ups (ups s)) c)
                            (subst s e))
                   (inst2 (subst (ups (ups s)) c) (errt kA (subst s A)) (subst s e)) (inst1 (subst (ups s) C) (subst s e)) kC).
  { apply red1; [apply r_unpack_st, holds_e | exact TL | exact (LRl_escTm _ _ _ _ _ _ X0 h1) |
      exact (unpack_st _ _ _ _ _ _ _ _ _ (hp_erase _ Hp) HiA HiB Cs1 HiC Tc Bd Te)]. }
  assert (redR : redTm D (tunpack kA k kC (subst s' A') (subst (ups s') B') (subst (ups s') C')
                            (subst (ups (ups s')) c') (subst s' e'))
                   (inst2 (subst (ups (ups s')) c') (errt kA (subst s' A')) (subst s' e'))
                   (inst1 (subst (ups s) C) (subst s e)) kC).
  { apply red1; [apply r_unpack_st, holds_e | exact TR | exact (LRl_escTm _ _ _ _ _ _ X0 h2) |].
    exact (eq_conv _ _ _ _ _ _ (unpack_st _ _ _ _ _ _ _ _ _ (hp_erase _ Hp) HiA' HiB' Cs2 HiC' Tc' Bd' Te')
             (tyeq_sym _ _ _ _ HT)). }
  pose proof (proj2 (AR _ _ redL h1)) as G1. pose proof (proj2 (AR _ _ redR h2)) as G2.
  exact (LRl_tmtrans _ _ _ _ _ _ _ _ X0 G1 (LRl_tmtrans _ _ _ _ _ _ _ _ X0 Hmid (LRl_tmsym _ _ _ _ _ _ _ X0 G2))).
Qed.
