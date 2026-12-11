(** * Renaming and substitution for the readback relation [RTm].

    [RTm_ren]: readings are stable under renamings along context
    morphisms of the target; [RTm_subst]: under simultaneous
    substitutions [sg] (of SepTT) and [tau] (of the target) whose
    components are readings of each other ([rsubst]). Both need the
    admissible conversion paths [Cv] to be stable likewise ([Cv_ren],
    [Cv_subst]).

    Both are instances of one generic lemma ([RTm_gen]), parameterised by
    a class [Q] of substitution pairs closed under lifting. For renamings
    the lifted substitution is again a renaming; for substitutions,
    lifting needs weakening ([RTm_wk]), i.e. the renaming instance.

    The SepTT context of a reading is never inspected ([RTm_ctx]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas RDFrag RDTool RDCore.
From IGTT Require SyntaxLemmas.

(** ** De Bruijn algebra *)

Lemma ren_as_subst t : forall r, ren r t = subst (fun n => tvar (r n)) t.
Proof.
  induction t; intros r; cbn [ren subst ups_n upr_n]; f_equal;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5, ?IHt6; try reflexivity;
    apply SyntaxLemmas.subst_ext; intros [|[|[|n]]]; reflexivity.
Qed.

Lemma coeS_sub sg p v : tsubst sg (coeS p v) = coeS (tsubst sg p) (tsubst sg v).
Proof. reflexivity. Qed.

Lemma coeS_ren r p v : tren r (coeS p v) = coeS (tren r p) (tren r v).
Proof. reflexivity. Qed.

Lemma s3_sub sg e b a B :
  tsubst sg (tsubst (s3 e b a) B) =
  tsubst (s3 (tsubst sg e) (tsubst sg b) (tsubst sg a)) (tsubst (ups (ups (ups sg))) B).
Proof.
  rewrite !tsubst_tsubst. apply tsubst_ext. intros [|[|[|n]]]; cbn; try reflexivity.
  tsimpl. symmetry. apply tsubst_id_ext. intros; reflexivity.
Qed.

Lemma rfs_sub sg kA B :
  tsubst (ups sg) (tsubst (rfs kA) B) = tsubst (rfs kA) (tsubst (ups (ups (ups sg))) B).
Proof.
  rewrite !tsubst_tsubst. apply tsubst_ext. intros [|[|[|n]]]; cbn; try reflexivity.
  - apply reflT_sub.
  - tsub_ext.
Qed.

Lemma bxs_sub sg B : tsubst (ups sg) (tsubst bxs B) = tsubst bxs (tsubst (ups sg) B).
Proof. rewrite !tsubst_tsubst. apply tsubst_ext. intros [|n]; cbn; try reflexivity. tsub_ext. Qed.

Lemma Jctx_t_sub tau D' vA kA :
  tsubst (ups (ups tau)) (idT kA (twk (twk vA)) (tV 1) (tV 0)) :: tsubst (ups tau) (twk vA)
    :: tsubst tau vA :: D' = Jctx_t D' (tsubst tau vA) kA.
Proof. unfold Jctx_t. rewrite idT_sub, !tsubst_twk. reflexivity. Qed.

Lemma s3_twk3 e b a X : tsubst (s3 e b a) (twk (twk (twk X))) = X.
Proof. tsimpl. apply tsubst_id_ext. intros; reflexivity. Qed.

Lemma s3_idT e b a kA A : tsubst (s3 e b a) (twk (idT kA (twk (twk A)) (tV 1) (tV 0))) = idT kA A a b.
Proof.
  unfold twk at 1. rewrite tsubst_tren, idT_sub. f_equal.
  tsimpl. apply tsubst_id_ext. intros; reflexivity.
Qed.

Lemma rfs_twk3 kA X : tsubst (rfs kA) (twk (twk (twk X))) = twk X.
Proof. tsub_ext. Qed.

Lemma rfs_idT kA A :
  tsubst (rfs kA) (twk (idT kA (twk (twk A)) (tV 1) (tV 0))) = idT kA (twk A) (tV 0) (tV 0).
Proof. unfold twk at 1. rewrite tsubst_tren, idT_sub. f_equal. tsub_ext. Qed.

Lemma sinl_twk X : tsubst sinl (twk X) = twk X.
Proof. tsub_ext. Qed.

Lemma sinr_twk X : tsubst sinr (twk X) = twk X.
Proof. tsub_ext. Qed.

Lemma bxs_twk X : tsubst bxs (twk X) = twk X.
Proof. tsub_ext. Qed.

Lemma twk_R A : twk (R A) = R (twk A).
Proof. unfold twk. rewrite !tren_as_tsubst, RDFrag.R_sub. reflexivity. Qed.

Lemma twk_tren r X : twk (tren r X) = tren (upr r) (twk X).
Proof. unfold twk. rewrite !tren_tren. apply tren_ext. reflexivity. Qed.

Lemma tsubst_var_ren r tau T : (forall n, tau n = tV (r n)) -> tsubst tau T = tren r T.
Proof. intros H. rewrite tren_as_tsubst. apply tsubst_ext. exact H. Qed.

(** ** The SepTT context is irrelevant *)

Lemma RTm_ctx Cv G D t R v : RTm Cv G D t R v -> forall G', RTm Cv G' D t R v.
Proof.
  induction 1; intros G';
    [ eapply R_var | eapply RDCore.R_sub | eapply R_conv | eapply R_sort | eapply R_pi | eapply R_lam
    | eapply R_app | eapply R_unit | eapply R_star | eapply R_empty | eapply R_exfalso | eapply R_id
    | eapply R_refl | eapply R_J | eapply R_unitT | eapply R_starT | eapply R_sig | eapply R_pair
    | eapply R_fst | eapply R_snd | eapply R_sum | eapply R_inl | eapply R_inr | eapply R_case
    | eapply R_closed | eapply R_cbox | eapply R_letbox ]; eauto.
Qed.

(** ** The generic substitution lemma *)

(** [sg] and [tau] are pointwise readings of each other, from [D] to [D']. *)
Definition rsub0 Cv (sg : nat -> tm) (tau : nat -> ttm) (G' : ctx) (D' D : list ttm) : Prop :=
  forall n T, tnth D n = Some T -> RTm Cv G' D' (sg n) (tsubst tau T) (tau n).

Section Gen.

Variable Cv : list ttm -> ttm -> ttm -> ttm -> Prop.

(** A class of substitution pairs, from [D] to [D']. *)
Variable Q : (nat -> tm) -> (nat -> ttm) -> list ttm -> list ttm -> Prop.

Hypothesis HQup : forall sg tau D' D X, Q sg tau D' D ->
  Q (Syntax.ups sg) (ups tau) (tsubst tau X :: D') (X :: D).

Hypothesis HQcv : forall sg tau D' D R R' p, Q sg tau D' D -> Cv D R R' p -> sbs tau D' D -> twf D' ->
  Cv D' (tsubst tau R) (tsubst tau R') (tsubst tau p).

Hypothesis HQr : forall sg tau G' D' D X G'', Q sg tau D' D -> rsub0 Cv sg tau G' D' D ->
  twf (tsubst tau X :: D') -> rsub0 Cv (Syntax.ups sg) (ups tau) G'' (tsubst tau X :: D') (X :: D).

Lemma rsub0_sbs sg tau G' D' D : rsub0 Cv sg tau G' D' D -> twf D' -> sbs tau D' D.
Proof. intros H HD n T E. eapply RTm_sound; [apply H, E | exact HD]. Qed.

Lemma ext1 sg tau G' D' D X s : Q sg tau D' D -> rsub0 Cv sg tau G' D' D -> twf D' ->
  tty D' (tsubst tau X) (tSort s) ->
  Q (Syntax.ups sg) (ups tau) (tsubst tau X :: D') (X :: D) /\
  (forall G'', rsub0 Cv (Syntax.ups sg) (ups tau) G'' (tsubst tau X :: D') (X :: D)) /\
  twf (tsubst tau X :: D').
Proof.
  intros HQ Hr HD HT. assert (W : twf (tsubst tau X :: D')) by (eapply twf_cons; eassumption).
  split; [apply HQup; exact HQ | split; [intros G''; eapply HQr; eassumption | exact W]].
Qed.

Lemma lift3 sg tau G' D' D vA kA : Q sg tau D' D -> rsub0 Cv sg tau G' D' D ->
  twf (Jctx_t D' (tsubst tau vA) kA) ->
  Q (Syntax.ups (Syntax.ups (Syntax.ups sg))) (ups (ups (ups tau))) (Jctx_t D' (tsubst tau vA) kA) (Jctx_t D vA kA) /\
  rsub0 Cv (Syntax.ups (Syntax.ups (Syntax.ups sg))) (ups (ups (ups tau))) G'
    (Jctx_t D' (tsubst tau vA) kA) (Jctx_t D vA kA).
Proof.
  intros HQ Hr HJ. rewrite <- (Jctx_t_sub tau D' vA kA) in HJ |- *.
  pose proof HJ as HJ2. apply wf_inv in HJ2. destruct HJ2 as [HJ2 _].
  pose proof HJ2 as HJ1. apply wf_inv in HJ1. destruct HJ1 as [HJ1 _].
  pose proof (HQup _ _ _ _ vA HQ) as Q1. pose proof (HQr _ _ _ _ _ vA G' HQ Hr HJ1) as R1.
  pose proof (HQup _ _ _ _ (twk vA) Q1) as Q2. pose proof (HQr _ _ _ _ _ (twk vA) G' Q1 R1 HJ2) as R2.
  unfold Jctx_t. split; [apply HQup; exact Q2 | eapply HQr; eassumption].
Qed.

Ltac nrm H :=
  cbn [tsubst] in H;
  rewrite ?tsubst_tinst, ?pS_sub, ?idT_sub, ?reflT_sub, ?sigT_sub, ?fstT_sub, ?RDFrag.R_sub,
    ?rfs_sub, ?bxs_sub, ?tsubst_sinl, ?tsubst_sinr in H.

Ltac spec :=
  repeat match goal with
  | IH : forall (G1 : ctx) (D1 : list ttm) (sg1 : nat -> tm) (tau1 : nat -> ttm),
           Q sg1 tau1 D1 ?Dx -> _,
    HQx : Q ?sgx ?taux ?D'x ?Dx, Hrx : rsub0 _ ?sgx ?taux ?G'x ?D'x ?Dx, HDx : twf ?D'x |- _ =>
      specialize (IH G'x D'x sgx taux HQx Hrx HDx); nrm IH
  end.

(** Extend by [X], given the typing [T] of its substitution instance. *)
Ltac extT X T :=
  match goal with
  | HQ0 : Q ?sg ?tau ?D' ?D, Hr0 : rsub0 _ ?sg ?tau ?G' ?D' ?D, HD0 : twf ?D' |- _ =>
      match type of T with tty D' _ _ =>
      let Q1 := fresh "Q" in let R1 := fresh "Rs" in let W1 := fresh "W" in
      destruct (ext1 _ _ _ _ _ X _ HQ0 Hr0 HD0 T) as (Q1 & R1 & W1); specialize (R1 G')
      end
  end.

(** Extend by [X], whose substitution instance has a reading at a sort. *)
Ltac ext X :=
  match goal with
  | H : RTm _ _ ?D' _ (tSort ?s) (tsubst ?tau X), HD0 : twf ?D' |- _ =>
      let T := fresh "T" in pose proof (RTm_sound _ _ _ _ _ _ H HD0) as T; extT X T
  end.

Ltac fin := solve [ eassumption | eapply RTm_ctx; eassumption ].

Lemma RTm_gen : forall G0 D0 t0 T0 w0, RTm Cv G0 D0 t0 T0 w0 ->
  forall G' D' sg tau, Q sg tau D' D0 -> rsub0 Cv sg tau G' D' D0 -> twf D' ->
  RTm Cv G' D' (subst sg t0) (tsubst tau T0) (tsubst tau w0).
Proof.
  induction 1; intros G' D' sg tau HQ Hr HD; pose proof (rsub0_sbs _ _ _ _ _ Hr HD) as Hs;
    cbn [subst tsubst ups_n];
    rewrite ?tsubst_tinst, ?pS_sub, ?idT_sub, ?reflT_sub, ?JT_sub, ?sigT_sub, ?pairT_sub, ?fstT_sub,
      ?RDFrag.R_sub, ?coeS_sub, ?s3_sub.
  - (* var *) apply Hr; assumption.
  - (* sub *) spec. eapply RDCore.R_sub; [fin | eapply subst_sub; eassumption].
  - (* conv *) spec.
    repeat match goal with
           | H : tty ?Dx ?t ?A, Hs : sbs ?taux ?D'x ?Dx, HDx : twf ?D'x |- _ =>
               apply (subst_ty _ _ _ _ _ HDx Hs) in H; cbn [tsubst] in H
           end.
    match goal with H : Cv _ _ _ _ |- _ => pose proof (HQcv _ _ _ _ _ _ _ HQ H Hs HD) end.
    eapply R_conv; fin.
  - (* sort *) apply R_sort.
  - (* pi *) spec. ext vA. spec. eapply R_pi; fin.
  - (* lam *) spec. ext vF. spec. eapply R_lam; fin.
  - (* app *) spec. eapply R_app; fin.
  - apply R_unit.
  - apply R_star.
  - apply R_empty.
  - (* exfalso *) spec. eapply R_exfalso; fin.
  - (* id *) spec. eapply R_id; fin.
  - (* refl *) spec. eapply R_refl; fin.
  - (* J *) spec.
    assert (HJ : twf (Jctx_t D' (tsubst tau vA) kA)) by (apply twf_Jt; eapply RTm_sound; eassumption).
    destruct (lift3 _ _ _ _ _ vA kA HQ Hr HJ) as [Q3 R3].
    ext vA. spec. eapply R_J; fin.
  - apply R_unitT.
  - apply R_starT.
  - (* sig *) spec. ext vA. spec. eapply R_sig; fin.
  - (* pair *) spec. ext vA. spec. eapply R_pair; fin.
  - (* fst *) spec. eapply R_fst; fin.
  - (* snd *) spec. eapply R_snd; fin.
  - (* sum *) spec. eapply R_sum; fin.
  - (* inl *) spec. eapply R_inl; fin.
  - (* inr *) spec. eapply R_inr; fin.
  - (* case *) spec.
    assert (TS : tty D' (tsubst tau (tSum vA vB)) (tSort (TU i)))
      by (cbn [tsubst]; apply T_sum; eapply RTm_sound; eassumption).
    extT (tSum vA vB) TS. ext vA. ext vB. spec. eapply R_case; fin.
  - (* closed *) spec. eapply R_closed; fin.
  - (* cbox *) spec. eapply R_cbox; fin.
  - (* letbox *) spec.
    assert (TS : tty D' (tsubst tau (tSq (R vA))) (tSort TS))
      by (cbn [tsubst]; rewrite RDFrag.R_sub; eapply sq_form; eapply RTm_sound; eassumption).
    extT (tSq (R vA)) TS. ext vA. spec. eapply R_letbox; fin.
Qed.

End Gen.

(** ** Renaming *)

Definition rensub (r : nat -> nat) (D D' : list ttm) : Prop :=
  forall n T, tnth D n = Some T -> tnth D' (r n) = Some (tren r T).

Definition Cv_ren (Cv : list ttm -> ttm -> ttm -> ttm -> Prop) : Prop :=
  forall D D' r R R' p, Cv D R R' p -> rensub r D D' -> twf D' -> Cv D' (tren r R) (tren r R') (tren r p).

Lemma rensub_up r D D' X : rensub r D D' -> rensub (upr r) (X :: D) (tren r X :: D').
Proof.
  intros H [|n] T E; cbn [tnth option_map upr] in E |- *.
  - injection E as <-. rewrite twk_tren. reflexivity.
  - destruct (tnth D n) as [T0|] eqn:E'; [|discriminate]. injection E as <-.
    rewrite (H _ _ E'). cbn [option_map]. rewrite twk_tren. reflexivity.
Qed.

(** Renamings, as substitution pairs. *)
Definition Qren (sg : nat -> tm) (tau : nat -> ttm) (D' D : list ttm) : Prop :=
  exists r, (forall n, sg n = tvar (r n)) /\ (forall n, tau n = tV (r n)) /\ rensub r D D'.

Lemma Qren_up sg tau D' D X : Qren sg tau D' D -> Qren (Syntax.ups sg) (ups tau) (tsubst tau X :: D') (X :: D).
Proof.
  intros (r & Hs & Ht & Hr). exists (upr r). split; [|split].
  - intros [|n]; [reflexivity|]. change (Syntax.ups sg (S n)) with (wk (sg n)). rewrite Hs. reflexivity.
  - intros [|n]; [reflexivity|]. change (ups tau (S n)) with (twk (tau n)). rewrite Ht. reflexivity.
  - rewrite (tsubst_var_ren r tau X Ht). apply rensub_up, Hr.
Qed.

Lemma Qren_rsub Cv sg tau G' D' D : Qren sg tau D' D -> rsub0 Cv sg tau G' D' D.
Proof.
  intros (r & Hs & Ht & Hr) n T E. rewrite Hs, Ht, (tsubst_var_ren r tau T Ht).
  apply R_var. apply Hr, E.
Qed.

Lemma RTm_ren Cv : Cv_ren Cv -> forall G D t R v, RTm Cv G D t R v ->
  forall G' D' r, rensub r D D' -> twf D' -> RTm Cv G' D' (ren r t) (tren r R) (tren r v).
Proof.
  intros HCv G D t R v H G' D' r Hr HD.
  assert (HQ : Qren (fun n => tvar (r n)) (fun n => tV (r n)) D' D) by (exists r; auto).
  pose proof (RTm_gen Cv Qren Qren_up) as Hg.
  refine (_ (Hg _ _ G D t R v H G' D' _ _ HQ (Qren_rsub _ _ _ _ _ _ HQ) HD)).
  - rewrite <- (ren_as_subst t r), <- !tren_as_tsubst. exact (fun x => x).
  - intros sg tau D1 D0 R0 R0' p (r' & _ & Ht & Hr') Hc _ HD1.
    rewrite !(tsubst_var_ren r' tau _ Ht). eapply HCv; eassumption.
  - intros sg tau G1 D1 D0 X G'' HQ' _ _. apply Qren_rsub, Qren_up, HQ'.
Qed.

Lemma RTm_wk Cv G D t R v B k T s : Cv_ren Cv -> RTm Cv G D t R v -> tty D T (tSort s) ->
  RTm Cv (evar B k :: G) (T :: D) (wk t) (twk R) (twk v).
Proof.
  intros HCv H HT. eapply (RTm_ren Cv HCv _ _ _ _ _ H _ _ S).
  - intros n T' E. cbn [tnth]. rewrite E. reflexivity.
  - eapply twf_cons; [eapply ty_wf; exact HT | exact HT].
Qed.

(** ** Substitution *)

Definition rsubst Cv (sg : nat -> tm) (tau : nat -> ttm) (G' : ctx) (D' D : list ttm) : Prop :=
  forall n T, tnth D n = Some T -> RTm Cv G' D' (sg n) (tsubst tau T) (tau n).

Definition Cv_subst (Cv : list ttm -> ttm -> ttm -> ttm -> Prop) : Prop :=
  forall D D' tau R R' p, Cv D R R' p -> sbs tau D' D -> twf D' ->
    Cv D' (tsubst tau R) (tsubst tau R') (tsubst tau p).

Lemma rsub_up Cv : Cv_ren Cv -> forall sg tau G' D' D X G'', rsub0 Cv sg tau G' D' D ->
  twf (tsubst tau X :: D') -> rsub0 Cv (Syntax.ups sg) (ups tau) G'' (tsubst tau X :: D') (X :: D).
Proof.
  intros HCv sg tau G' D' D X G'' Hr HW [|n] T E; cbn [tnth option_map] in E.
  - injection E as <-. change (Syntax.ups sg 0) with (tvar 0). change (ups tau 0) with (tV 0).
    rewrite tsubst_twk. apply R_var. reflexivity.
  - destruct (tnth D n) as [T0|] eqn:E'; [|discriminate]. injection E as <-.
    change (Syntax.ups sg (S n)) with (wk (sg n)). change (ups tau (S n)) with (twk (tau n)).
    rewrite tsubst_twk. apply wf_inv in HW. destruct HW as [_ [s HX]].
    apply (RTm_ctx _ (evar tunit kP :: G')).
    eapply RTm_wk; [exact HCv | apply Hr, E' | exact HX].
Qed.

Lemma RTm_subst Cv : Cv_ren Cv -> Cv_subst Cv -> forall G D t R v, RTm Cv G D t R v ->
  forall G' D' sg tau, rsubst Cv sg tau G' D' D -> twf D' ->
  RTm Cv G' D' (subst sg t) (tsubst tau R) (tsubst tau v).
Proof.
  intros HCv HCs G D t R v H G' D' sg tau Hr HD.
  refine (RTm_gen Cv (fun _ _ _ _ => True) _ _ _ G D t R v H G' D' sg tau I Hr HD).
  - intros; exact I.
  - intros sg' tau' D1 D0 R0 R0' p _ Hc Hs HD1. eapply HCs; eassumption.
  - intros sg' tau' G1 D1 D0 X G'' _ Hr' HW. eapply rsub_up; eassumption.
Qed.

(** ** Instantiation corollaries *)

Lemma RTm_inst1 Cv G D A k RA t R v a va : Cv_ren Cv -> Cv_subst Cv ->
  RTm Cv (evar A k :: G) (RA :: D) t R v -> RTm Cv G D a RA va -> twf D ->
  RTm Cv G D (inst1 t a) (tinst R va) (tinst v va).
Proof.
  intros HCv HCs Ht Ha HD. unfold inst1, tinst. eapply (RTm_subst Cv HCv HCs _ _ _ _ _ Ht); [|exact HD].
  intros [|n] T E; cbn [tnth option_map] in E.
  - injection E as <-. change (tsubst (scons va tV) (twk RA)) with (tinst (twk RA) va).
    rewrite tinst_twk. exact Ha.
  - destruct (tnth D n) as [T0|] eqn:E'; [|discriminate]. injection E as <-.
    change (tsubst (scons va tV) (twk T0)) with (tinst (twk T0) va). rewrite tinst_twk.
    apply R_var. exact E'.
Qed.

Lemma RTm_inst3 Cv G D kA A vA B U vB a b e va vb ve : Cv_ren Cv -> Cv_subst Cv ->
  RTm Cv (Jctx G A kA) (Jctx_t D vA kA) B U vB -> RTm Cv G D a vA va -> RTm Cv G D b vA vb ->
  RTm Cv G D e (idT kA vA va vb) ve -> twf D ->
  RTm Cv G D (inst3 B a b e) (tsubst (s3 ve vb va) U) (tsubst (s3 ve vb va) vB).
Proof.
  intros HCv HCs HB Ha Hb He HD. unfold inst3. eapply (RTm_subst Cv HCv HCs _ _ _ _ _ HB); [|exact HD].
  unfold Jctx_t. intros [|[|[|n]]] T E; cbn [tnth option_map] in E.
  - injection E as <-. rewrite s3_idT. exact He.
  - injection E as <-. rewrite s3_twk3. exact Hb.
  - injection E as <-. rewrite s3_twk3. exact Ha.
  - destruct (tnth D n) as [T0|] eqn:E'; [|discriminate]. injection E as <-.
    rewrite s3_twk3. apply R_var. exact E'.
Qed.

Lemma RTm_reflinst Cv G D kA A vA B U vB : Cv_ren Cv -> Cv_subst Cv ->
  RTm Cv (Jctx G A kA) (Jctx_t D vA kA) B U vB -> RTm Cv G D A (tSort (srt kA)) vA -> twf D ->
  RTm Cv (evar A kA :: G) (vA :: D) (reflinst kA B) (tsubst (rfs kA) U) (tsubst (rfs kA) vB).
Proof.
  intros HCv HCs HB HA HD. pose proof (RTm_sound _ _ _ _ _ _ HA HD) as TA.
  unfold reflinst. eapply (RTm_subst Cv HCv HCs _ _ _ _ _ HB); [|eapply twf_cons; eassumption].
  assert (H0 : RTm Cv (evar A kA :: G) (vA :: D) (tvar 0) (twk vA) (tV 0)) by (apply R_var; reflexivity).
  unfold Jctx_t. intros [|[|[|n]]] T E; cbn [tnth option_map] in E.
  - injection E as <-. rewrite rfs_idT. eapply R_refl. exact H0.
  - injection E as <-. rewrite rfs_twk3. exact H0.
  - injection E as <-. rewrite rfs_twk3. exact H0.
  - destruct (tnth D n) as [T0|] eqn:E'; [|discriminate]. injection E as <-.
    rewrite rfs_twk3. apply R_var. cbn [tnth]. rewrite E'. reflexivity.
Qed.

Lemma RTm_sinl Cv G D i A B vA vB C U vC : Cv_ren Cv -> Cv_subst Cv ->
  RTm Cv (evar (tsum (kT i) A B) (kT i) :: G) (tSum vA vB :: D) C U vC ->
  RTm Cv G D A (tSort (TU i)) vA -> RTm Cv G D B (tSort (TU i)) vB -> twf D ->
  RTm Cv (evar A (kT i) :: G) (vA :: D) (subst (sinlI (kT i)) C) (tsubst sinl U) (tsubst sinl vC).
Proof.
  intros HCv HCs HC HA HB HD. pose proof (RTm_sound _ _ _ _ _ _ HA HD) as TA.
  eapply (RTm_subst Cv HCv HCs _ _ _ _ _ HC); [|eapply twf_cons; eassumption].
  intros [|n] T E; cbn [tnth option_map] in E.
  - injection E as <-. rewrite sinl_twk. cbn [twk tren]. eapply R_inl with (B := wk B).
    + apply R_var. reflexivity.
    + exact (RTm_wk _ _ _ _ _ _ A (kT i) vA _ HCv HB TA).
  - destruct (tnth D n) as [T0|] eqn:E'; [|discriminate]. injection E as <-.
    rewrite sinl_twk. apply R_var. cbn [tnth]. rewrite E'. reflexivity.
Qed.

Lemma RTm_sinr Cv G D i A B vA vB C U vC : Cv_ren Cv -> Cv_subst Cv ->
  RTm Cv (evar (tsum (kT i) A B) (kT i) :: G) (tSum vA vB :: D) C U vC ->
  RTm Cv G D A (tSort (TU i)) vA -> RTm Cv G D B (tSort (TU i)) vB -> twf D ->
  RTm Cv (evar B (kT i) :: G) (vB :: D) (subst (sinrI (kT i)) C) (tsubst sinr U) (tsubst sinr vC).
Proof.
  intros HCv HCs HC HA HB HD. pose proof (RTm_sound _ _ _ _ _ _ HB HD) as TB.
  eapply (RTm_subst Cv HCv HCs _ _ _ _ _ HC); [|eapply twf_cons; eassumption].
  intros [|n] T E; cbn [tnth option_map] in E.
  - injection E as <-. rewrite sinr_twk. cbn [twk tren]. eapply R_inr with (A := wk A).
    + apply R_var. reflexivity.
    + exact (RTm_wk _ _ _ _ _ _ B (kT i) vB _ HCv HA TB).
  - destruct (tnth D n) as [T0|] eqn:E'; [|discriminate]. injection E as <-.
    rewrite sinr_twk. apply R_var. cbn [tnth]. rewrite E'. reflexivity.
Qed.

Lemma RTm_boxinst Cv G D k A vA B U vB : Cv_ren Cv -> Cv_subst Cv ->
  RTm Cv (evar (tclosed k A) kP :: G) (tSq (R vA) :: D) B U vB -> RTm Cv G D A (tSort (srt k)) vA -> twf D ->
  RTm Cv (evar A k :: G) (vA :: D) (boxinst B) (tsubst bxs U) (tsubst bxs vB).
Proof.
  intros HCv HCs HB HA HD. pose proof (RTm_sound _ _ _ _ _ _ HA HD) as TA.
  unfold boxinst. eapply (RTm_subst Cv HCv HCs _ _ _ _ _ HB); [|eapply twf_cons; eassumption].
  intros [|n] T E; cbn [tnth option_map] in E.
  - injection E as <-. rewrite bxs_twk. change (twk (tSq (R vA))) with (tSq (twk (R vA))).
    rewrite twk_R. eapply R_cbox with (A := wk A).
    + apply R_var. reflexivity.
    + exact (RTm_wk _ _ _ _ _ _ A k vA _ HCv HA TA).
  - destruct (tnth D n) as [T0|] eqn:E'; [|discriminate]. injection E as <-.
    rewrite bxs_twk. apply R_var. cbn [tnth]. rewrite E'. reflexivity.
Qed.

Print Assumptions RTm_ren.
Print Assumptions RTm_wk.
Print Assumptions RTm_subst.
Print Assumptions RTm_inst1.
Print Assumptions RTm_inst3.
Print Assumptions RTm_reflinst.
Print Assumptions RTm_sinl.
Print Assumptions RTm_sinr.
Print Assumptions RTm_boxinst.
