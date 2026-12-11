(** * Existence of readings for MLTT normal forms (deep conservativity).

    Every phase-0 normal form ([RDNf.nf0]) built from the MLTT formers,
    in a context whose types have readings, has a reading ([RDCore.RTm])
    at every reading of its type.

    The proof is by induction on the normal form. It uses two oracles,
    stated as section hypotheses, which are the *coherence of readings*
    (CONV):
    - [O_conv]: readings of two phase-0-equal types are joined by an
      admissible path ([Cv]);
    - [O_inv]: a reading of a type that reduces to a canonical type is
      joined by admissible paths to a canonical reading of the reduct,
      whose components are readings of the reduct's components.
    They are where the target's lack of SepTT's [¶]-equalities is
    repaired by transport (notes/deep-conservativity.md). It also uses
    the renaming and substitution lemmas of [RTm] (hypotheses [H_*],
    discharged in [RDCoreSubst.v]).

    Everything else is the induction. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing NRed NLRe CNf TSyntax TTyping TMeta TFunc TLemmas.
From IGTT Require Import RDFrag RDTool RDCore RDCoreSubst RDNf.

(** ** The MLTT fragment of the syntax *)

Fixpoint mlttS (t : tm) : Prop :=
  match t with
  | tvar _ | tsort _ | tunit | tstar | tempty | tunitT | tstarT => True
  | tpi _ _ A B | tsig _ _ A B => mlttS A /\ mlttS B
  | tlam _ X b => mlttS X /\ mlttS b
  | tapp _ f a => mlttS f /\ mlttS a
  | texfalso _ B a => mlttS B /\ mlttS a
  | tid _ A a b => mlttS A /\ mlttS a /\ mlttS b
  | trefl _ a => mlttS a
  | Syntax.tJ _ _ A B d a b e => mlttS A /\ mlttS B /\ mlttS d /\ mlttS a /\ mlttS b /\ mlttS e
  | tpair _ _ a b => mlttS a /\ mlttS b
  | tfst _ _ p | tsnd _ _ p => mlttS p
  | tsum k A B => sumsort k /\ mlttS A /\ mlttS B
  | tinl k a | tinr k a => sumsort k /\ mlttS a
  | tcase k _ A B C l r s => sumsort k /\ mlttS A /\ mlttS B /\ mlttS C /\ mlttS l /\ mlttS r /\ mlttS s
  | tclosed _ A => mlttS A
  | tcbox a => mlttS a
  | tletbox _ kC A B a b => kC = kP /\ mlttS A /\ mlttS B /\ mlttS a /\ mlttS b
  | _ => False
  end.

(** ** Sorts *)

Lemma kle_tsub D k1 k2 : twf D -> kle k1 k2 -> tsub D (tSort (srt k1)) (tSort (srt k2)).
Proof.
  intros HD H. destruct k1 as [i|], k2 as [j|]; cbn in H; try contradiction.
  - apply S_univ; auto.
  - apply S_conv with (s := TU 0). apply E_refl. apply T_sortS; exact HD.
Qed.

Section Exist.

Variable Cv : list ttm -> ttm -> ttm -> ttm -> Prop.

Notation RTm := (RTm Cv).

(** Contexts whose types have readings. *)
Inductive RCtx : ctx -> list ttm -> Prop :=
| RC_nil : RCtx [] []
| RC_var G D A k T : RCtx G D -> RTm G D A (tSort (srt k)) T -> RCtx (evar A k :: G) (T :: D).

(** Canonical readings of canonical types. *)
Inductive RTmc : ctx -> list ttm -> tm -> ttm -> Prop :=
| c_sort G D k0 : RTmc G D (tsort k0) (tSort (srt k0))
| c_pi G D kA kB F B RF RB : RTm G D F (tSort (srt kA)) RF ->
    RTm (evar F kA :: G) (RF :: D) B (tSort (srt kB)) RB -> RTmc G D (tpi kA kB F B) (tPi RF RB)
| c_sig G D kA kB F B RF RB : RTm G D F (tSort (srt kA)) RF ->
    RTm (evar F kA :: G) (RF :: D) B (tSort (srt kB)) RB -> RTmc G D (tsig kA kB F B) (sigT kA kB RF RB)
| c_sum G D i A1 A2 R1 R2 : RTm G D A1 (tSort (TU i)) R1 -> RTm G D A2 (tSort (TU i)) R2 ->
    RTmc G D (tsum (kT i) A1 A2) (tSum R1 R2)
| c_id G D kA A0 a b R0 ra rb : RTm G D A0 (tSort (srt kA)) R0 -> RTm G D a R0 ra -> RTm G D b R0 rb ->
    RTmc G D (tid kA A0 a b) (idT kA R0 ra rb)
| c_unit G D : RTmc G D tunit tTop
| c_empty G D : RTmc G D tempty tBot
| c_unitT G D : RTmc G D tunitT tUnit
| c_closed G D k0 A0 R0 : RTm G D A0 (tSort (srt k0)) R0 -> RTmc G D (tclosed k0 A0) (tSq (R R0)).

(** Admissible paths between two readings of a type, in both directions. *)
Definition Joined (D : list ttm) (s : tsrt) (R1 R2 : ttm) : Prop :=
  tty D R1 (tSort s) /\ tty D R2 (tSort s) /\
  (exists p, Cv D R1 R2 p /\ tty D p (tId (tSort s) R1 R2)) /\
  (exists q, Cv D R2 R1 q /\ tty D q (tId (tSort s) R2 R1)).

(** *** The oracles (coherence of readings) *)

Hypothesis O_conv : forall G D T A k1 k2 RT RA, RCtx G D -> twf D ->
  (exists k, tyeq G T A k) -> RTm G D T (tSort (srt k1)) RT -> RTm G D A (tSort (srt k2)) RA ->
  exists s, Joined D s RT RA.

Hypothesis O_inv : forall G D A W k RA, RCtx G D -> twf D -> redTy0 G A W k -> canonical W ->
  RTm G D A (tSort (srt k)) RA -> exists RW, RTmc G D W RW /\ Joined D (srt k) RW RA.

(** *** Renaming and substitution ([RDCoreSubst.v]) *)

Hypothesis H_wk : forall G D t R v B k T s, RTm G D t R v -> tty D T (tSort s) ->
  RTm (evar B k :: G) (T :: D) (wk t) (twk R) (twk v).

Hypothesis H_inst1 : forall G D A k RA t R v a va, RTm (evar A k :: G) (RA :: D) t R v ->
  RTm G D a RA va -> twf D -> RTm G D (inst1 t a) (tinst R va) (tinst v va).

Hypothesis H_inst3 : forall G D kA A vA B U vB a b e va vb ve,
  RTm (Jctx G A kA) (Jctx_t D vA kA) B U vB -> RTm G D a vA va -> RTm G D b vA vb ->
  RTm G D e (idT kA vA va vb) ve -> twf D ->
  RTm G D (inst3 B a b e) (tsubst (s3 ve vb va) U) (tsubst (s3 ve vb va) vB).

Hypothesis H_reflinst : forall G D kA A vA B U vB, RTm (Jctx G A kA) (Jctx_t D vA kA) B U vB ->
  RTm G D A (tSort (srt kA)) vA -> twf D ->
  RTm (evar A kA :: G) (vA :: D) (reflinst kA B) (tsubst (rfs kA) U) (tsubst (rfs kA) vB).

Hypothesis H_sinl : forall G D i A B vA vB C U vC,
  RTm (evar (tsum (kT i) A B) (kT i) :: G) (tSum vA vB :: D) C U vC ->
  RTm G D A (tSort (TU i)) vA -> RTm G D B (tSort (TU i)) vB -> twf D ->
  RTm (evar A (kT i) :: G) (vA :: D) (subst (sinlI (kT i)) C) (tsubst sinl U) (tsubst sinl vC).

Hypothesis H_sinr : forall G D i A B vA vB C U vC,
  RTm (evar (tsum (kT i) A B) (kT i) :: G) (tSum vA vB :: D) C U vC ->
  RTm G D A (tSort (TU i)) vA -> RTm G D B (tSort (TU i)) vB -> twf D ->
  RTm (evar B (kT i) :: G) (vB :: D) (subst (sinrI (kT i)) C) (tsubst sinr U) (tsubst sinr vC).

Hypothesis H_boxinst : forall G D k A vA B U vB,
  RTm (evar (tclosed k A) kP :: G) (tSq (R vA) :: D) B U vB -> RTm G D A (tSort (srt k)) vA -> twf D ->
  RTm (evar A k :: G) (vA :: D) (boxinst B) (tsubst bxs U) (tsubst bxs vB).

(** Inversion of canonical readings. *)
Lemma invc_pi G D kA kB F B RW : RTmc G D (tpi kA kB F B) RW -> exists RF RB, RW = tPi RF RB /\
  RTm G D F (tSort (srt kA)) RF /\ RTm (evar F kA :: G) (RF :: D) B (tSort (srt kB)) RB.
Proof. inversion 1; subst; eauto. Qed.
Lemma invc_sig G D kA kB F B RW : RTmc G D (tsig kA kB F B) RW -> exists RF RB, RW = sigT kA kB RF RB /\
  RTm G D F (tSort (srt kA)) RF /\ RTm (evar F kA :: G) (RF :: D) B (tSort (srt kB)) RB.
Proof. inversion 1; subst; eauto. Qed.
Lemma invc_sum G D k A1 A2 RW : RTmc G D (tsum k A1 A2) RW -> exists i R1 R2, k = kT i /\ RW = tSum R1 R2 /\
  RTm G D A1 (tSort (TU i)) R1 /\ RTm G D A2 (tSort (TU i)) R2.
Proof. inversion 1; subst; eauto 10. Qed.
Lemma invc_id G D kA A0 a b RW : RTmc G D (tid kA A0 a b) RW -> exists R0 ra rb, RW = idT kA R0 ra rb /\
  RTm G D A0 (tSort (srt kA)) R0 /\ RTm G D a R0 ra /\ RTm G D b R0 rb.
Proof. inversion 1; subst; eauto 10. Qed.
Lemma invc_closed G D k0 A0 RW : RTmc G D (tclosed k0 A0) RW -> exists R0, RW = tSq (R R0) /\
  RTm G D A0 (tSort (srt k0)) R0.
Proof. inversion 1; subst; eauto. Qed.
Lemma invc_sort G D k0 RW : RTmc G D (tsort k0) RW -> RW = tSort (srt k0).
Proof. inversion 1; subst; eauto. Qed.
Lemma invc_unit G D RW : RTmc G D tunit RW -> RW = tTop.
Proof. inversion 1; subst; eauto. Qed.
Lemma invc_unitT G D RW : RTmc G D tunitT RW -> RW = tUnit.
Proof. inversion 1; subst; eauto. Qed.

(** ** Basic facts *)

Lemma RCtx_lookup G D : RCtx G D -> twf D -> forall n A k, lookup G n A k ->
  exists R, tnth D n = Some R /\ RTm G D A (tSort (srt k)) R.
Proof.
  induction 1 as [|G D A0 k0 T HC IH HT]; intros HD n A k Hl; [inversion Hl|].
  inversion HD as [|? ? s0 HD' HTs]; subst.
  pose proof (RTm_sound _ _ _ _ _ _ HT HD') as HT'.
  inversion Hl; subst.
  - exists (twk T). split; [reflexivity|]. change (tSort (srt k)) with (twk (tSort (srt k))).
    eapply H_wk; eauto.
  - match goal with Hl' : lookup G _ _ _ |- _ => destruct (IH HD' _ _ _ Hl') as [R0 [E HR]] end. exists (twk R0). split; [cbn; rewrite E; reflexivity|].
    change (tSort (srt k)) with (twk (tSort (srt k))). eapply H_wk; eauto.
Qed.

Lemma RCtx_ext G D A k T : RCtx G D -> RTm G D A (tSort (srt k)) T -> RCtx (evar A k :: G) (T :: D).
Proof. intros; constructor; auto. Qed.

Lemma twf_ext' G D A k T : twf D -> RTm G D A (tSort (srt k)) T -> twf (T :: D).
Proof. intros HD H. eapply twf_cons; [exact HD | eapply RTm_sound; eauto]. Qed.

(** Moving a reading along joined types. *)
Lemma move G D t s R1 R2 v : Joined D s R1 R2 -> RTm G D t R1 v -> exists v', RTm G D t R2 v'.
Proof. intros [H1 [H2 [[p [Hc Hp]] _]]] Hv. eexists. eapply R_conv; eauto. Qed.

Lemma move_back G D t s R1 R2 v : Joined D s R1 R2 -> RTm G D t R2 v -> exists v', RTm G D t R1 v'.
Proof. intros [H1 [H2 [_ [q [Hc Hq]]]]] Hv. eexists. eapply R_conv; eauto. Qed.

(** Codes: a reading at a universe [U k'] (after cumulativity) moves to any
    reading of a type that reduces to [U k']. *)
Lemma code_fin G D A k k' k1 t v RA : RCtx G D -> twf D -> isU G A k k' -> kle k1 k' ->
  RTm G D A (tSort (srt k)) RA -> RTm G D t (tSort (srt k1)) v -> exists v', RTm G D t RA v'.
Proof.
  intros HC HD HU Hk HA Ht.
  destruct (O_inv _ _ _ _ _ _ HC HD HU I HA) as [RW [Hc HJ]].
  apply invc_sort in Hc; subst.
  eapply move; [exact HJ|]. eapply R_sub; [exact Ht | apply kle_tsub; auto].
Qed.

(** ** The existence theorem *)

Definition PNf (G : ctx) (v A : tm) (k : kind) : Prop :=
  mlttS v -> forall D, RCtx G D -> twf D -> forall RA, RTm G D A (tSort (srt k)) RA ->
  exists v', RTm G D v RA v'.

Definition PNe (G : ctx) (n T : tm) (k : kind) : Prop :=
  mlttS n -> forall D, RCtx G D -> twf D ->
  exists RT v', RTm G D T (tSort (srt k)) RT /\ RTm G D n RT v'.

Ltac nomltt := intros; cbn in *; try contradiction; try (match goal with H : _ /\ _ |- _ => tauto end).

Theorem exist0 : (forall G v A k, nf0 G v A k -> PNf G v A k) /\ (forall G n T k, nfne0 G n T k -> PNe G n T k).
Proof.
  apply nf0_ind2; unfold PNf, PNe.
  (* nf0_ne *)
  - intros G n A k T kn Hn IHn Hsc [j Hj] Hty Hm D HC HD RA HA.
    destruct (IHn Hm D HC HD) as [RT [vn [HT Hvn]]].
    destruct (O_conv _ _ _ _ kn k _ _ HC HD (ex_intro _ _ Hj) HT HA) as [s HJ].
    eapply move; eauto.
  (* nf0_sort *)
  - intros G A k k' k0 HU Hk Hty Hm D HC HD RA HA.
    eapply code_fin; eauto. apply R_sort.
  (* nf0_cpi *)
  - intros G A k k' kA kB F B HU Hk HF IHF HB IHB Hty [mF mB] D HC HD RA HA.
    destruct (IHF mF D HC HD _ (R_sort _ G D kA)) as [vF HvF].
    destruct (IHB mB _ (RCtx_ext _ _ _ _ _ HC HvF) (twf_ext' _ _ _ _ _ HD HvF) _ (R_sort _ _ _ kB)) as [vB HvB].
    eapply code_fin; eauto. eapply R_pi; eauto.
  (* nf0_csig *)
  - intros G A k k' kA kB F B HU Hk HF IHF HB IHB Hty [mF mB] D HC HD RA HA.
    destruct (IHF mF D HC HD _ (R_sort _ G D kA)) as [vF HvF].
    destruct (IHB mB _ (RCtx_ext _ _ _ _ _ HC HvF) (twf_ext' _ _ _ _ _ HD HvF) _ (R_sort _ _ _ kB)) as [vB HvB].
    eapply code_fin; eauto. eapply R_sig; eauto.
  (* nf0_csum *)
  - intros G A k k' k0 A1 A2 HU Hs Hk H1 IH1 H2 IH2 Hty [_ [m1 m2]] D HC HD RA HA.
    destruct k0 as [i|]; [|destruct Hs].
    destruct (IH1 m1 D HC HD _ (R_sort _ G D (kT i))) as [v1 Hv1].
    destruct (IH2 m2 D HC HD _ (R_sort _ G D (kT i))) as [v2 Hv2].
    eapply code_fin with (k1 := kT i); eauto. eapply R_sum; eauto.
  (* nf0_cid *)
  - intros G A k k' kA A0 a b HU Hk H0 IH0 Ha IHa Hb IHb Hty [m0 [ma mb]] D HC HD RA HA.
    destruct (IH0 m0 D HC HD _ (R_sort _ G D kA)) as [v0 Hv0].
    destruct (IHa ma D HC HD _ Hv0) as [va Hva]. destruct (IHb mb D HC HD _ Hv0) as [vb Hvb].
    eapply code_fin; eauto. eapply R_id; eauto.
  (* nf0_cunit, cempty, cunitT *)
  - intros G A k k' HU Hk Hty _ D HC HD RA HA. eapply code_fin with (k1 := kP); eauto. apply R_unit.
  - intros G A k k' HU Hk Hty _ D HC HD RA HA. eapply code_fin with (k1 := kP); eauto. apply R_empty.
  - intros G A k k' HU Hk Hty _ D HC HD RA HA. eapply code_fin with (k1 := kT 0); eauto. apply R_unitT.
  (* cflat, csharp, copen *)
  - nomltt.
  - nomltt.
  - nomltt.
  (* nf0_cclosed *)
  - intros G A k k' k0 A0 HU Hk H0 IH0 Hty m0 D HC HD RA HA.
    destruct (IH0 m0 D HC HD _ (R_sort _ G D k0)) as [v0 Hv0].
    eapply code_fin with (k1 := kP); eauto. eapply R_closed; eauto.
  (* cfall, cexists, cparam *)
  - nomltt.
  - nomltt.
  - nomltt.
  (* nf0_lam *)
  - intros G A k kA kB F B X b Hred Hb IHb Hty [_ mb] D HC HD RA HA.
    destruct (O_inv _ _ _ _ _ _ HC HD Hred I HA) as [RW [Hc HJ]].
    apply invc_pi in Hc as [RF [RB [-> [HF HB]]]].
    destruct (IHb mb _ (RCtx_ext _ _ _ _ _ HC HF) (twf_ext' _ _ _ _ _ HD HF) _ HB) as [vb Hvb].
    eapply move; [exact HJ|]. eapply R_lam; eauto.
  (* nf0_pair *)
  - intros G A k kA kB F B a b Hred Ha IHa Hb IHb Hty [ma mb] D HC HD RA HA.
    destruct (O_inv _ _ _ _ _ _ HC HD Hred I HA) as [RW [Hc HJ]].
    apply invc_sig in Hc as [RF [RB [-> [HF HB]]]].
    destruct (IHa ma D HC HD _ HF) as [va Hva].
    assert (HBa : RTm G D (inst1 B a) (tSort (srt kB)) (tinst RB va)).
    { change (tSort (srt kB)) with (tinst (tSort (srt kB)) va). eapply H_inst1; eauto. }
    destruct (IHb mb D HC HD _ HBa) as [vb Hvb].
    eapply move; [exact HJ|]. eapply R_pair; eauto.
  (* nf0_star *)
  - intros G A k Hred Hty _ D HC HD RA HA.
    destruct (O_inv _ _ _ _ _ _ HC HD Hred I HA) as [RW [Hc HJ]]. apply invc_unit in Hc; subst.
    eapply move; [exact HJ|]. apply R_star.
  (* nf0_starT *)
  - intros G A k Hred Hty _ D HC HD RA HA.
    destruct (O_inv _ _ _ _ _ _ HC HD Hred I HA) as [RW [Hc HJ]]. apply invc_unitT in Hc; subst.
    eapply move; [exact HJ|]. apply R_starT.
  (* nf0_inl *)
  - intros G A k k0 A1 A2 a Hred Ha IHa Hty [Hs ma] D HC HD RA HA.
    destruct (O_inv _ _ _ _ _ _ HC HD Hred I HA) as [RW [Hc HJ]].
    apply invc_sum in Hc as [i [R1 [R2 [-> [-> [H1 H2]]]]]].
    destruct (IHa ma D HC HD _ H1) as [va Hva].
    eapply move; [exact HJ|]. eapply R_inl; eauto.
  (* nf0_inr *)
  - intros G A k k0 A1 A2 b Hred Hb IHb Hty [Hs mb] D HC HD RA HA.
    destruct (O_inv _ _ _ _ _ _ HC HD Hred I HA) as [RW [Hc HJ]].
    apply invc_sum in Hc as [i [R1 [R2 [-> [-> [H1 H2]]]]]].
    destruct (IHb mb D HC HD _ H2) as [vb Hvb].
    eapply move; [exact HJ|]. eapply R_inr; eauto.
  (* nf0_refl *)
  - intros G A k kA A0 a b x Hred Hx IHx [k2 Heq] Hty mx D HC HD RA HA.
    destruct (O_inv _ _ _ _ _ _ HC HD Hred I HA) as [RW [Hc HJ]].
    apply invc_id in Hc as [R0 [ra [rb [-> [H0 [Ha Hb]]]]]].
    destruct (IHx mx D HC HD _ H0) as [vx Hvx].
    assert (HT : RTm G D (tid kA A0 x x) (tSort (srt (kT (lvl kA)))) (idT kA R0 vx vx)) by (eapply R_id; eauto).
    destruct (O_conv _ _ _ _ _ k _ _ HC HD (ex_intro _ _ Heq) HT HA) as [s HJ'].
    eapply move; [exact HJ'|]. eapply R_refl; eauto.
  (* fint, sint, box *)
  - nomltt.
  - nomltt.
  - nomltt.
  (* nf0_cbox *)
  - intros G A k k0 A0 a Hred Ha IHa Hty ma D HC HD RA HA.
    destruct (O_inv _ _ _ _ _ _ HC HD Hred I HA) as [RW [Hc HJ]].
    apply invc_closed in Hc as [R0 [-> H0]].
    destruct (IHa ma D HC HD _ H0) as [va Hva].
    eapply move; [exact HJ|]. eapply R_cbox; eauto.
  (* Lam, pack, plam, coe *)
  - nomltt.
  - nomltt.
  - nomltt.
  - nomltt.
  (* ne0_var *)
  - intros G x T k Hwf Hl _ D HC HD.
    destruct (RCtx_lookup _ _ HC HD _ _ _ Hl) as [R0 [E HR]].
    exists R0, (tV x). split; [exact HR | apply R_var; exact E].
  (* ne0_app *)
  - intros G kB n a T kn kA F B Hn IHn Hred Ha IHa Hty [mn ma] D HC HD.
    destruct (IHn mn D HC HD) as [RT [vn [HT Hvn]]].
    destruct (O_inv _ _ _ _ _ _ HC HD Hred I HT) as [RW [Hc HJ]].
    apply invc_pi in Hc as [RF [RB [-> [HF HB]]]].
    destruct (move_back _ _ _ _ _ _ _ HJ Hvn) as [vn' Hvn'].
    destruct (IHa ma D HC HD _ HF) as [va Hva].
    exists (tinst RB va), (tApp vn' va). split.
    + change (tSort (srt kB)) with (tinst (tSort (srt kB)) va). eapply H_inst1; eauto.
    + eapply R_app; eauto.
  (* ne0_fst *)
  - intros G kA kB n T kn F B Hn IHn Hred Hty mn D HC HD.
    destruct (IHn mn D HC HD) as [RT [vn [HT Hvn]]].
    destruct (O_inv _ _ _ _ _ _ HC HD Hred I HT) as [RW [Hc HJ]].
    apply invc_sig in Hc as [RF [RB [-> [HF HB]]]].
    destruct (move_back _ _ _ _ _ _ _ HJ Hvn) as [vn' Hvn'].
    exists RF, (fstT kA kB vn'). split; [exact HF | eapply R_fst; eauto].
  (* ne0_snd *)
  - intros G kA kB n T kn F B Hn IHn Hred Hty mn D HC HD.
    destruct (IHn mn D HC HD) as [RT [vn [HT Hvn]]].
    destruct (O_inv _ _ _ _ _ _ HC HD Hred I HT) as [RW [Hc HJ]].
    apply invc_sig in Hc as [RF [RB [-> [HF HB]]]].
    destruct (move_back _ _ _ _ _ _ _ HJ Hvn) as [vn' Hvn'].
    exists (tinst RB (fstT kA kB vn')), (tSnd vn'). split.
    + change (tSort (srt kB)) with (tinst (tSort (srt kB)) (fstT kA kB vn')). eapply H_inst1; eauto.
      eapply R_fst; eauto.
    + eapply R_snd; eauto.
  (* ne0_case *)
  - intros G k kC A B C l r n T kn Hn IHn Heq HA IHA HB IHB HCm IHC Hl IHl Hr IHr Hty
      [Hs [mA [mB [mC [ml [mr mn]]]]]] D HC HD.
    destruct k as [i|]; [|destruct Hs]. destruct Heq as [j Hj].
    destruct (IHA mA D HC HD _ (R_sort _ G D (kT i))) as [vA HvA].
    destruct (IHB mB D HC HD _ (R_sort _ G D (kT i))) as [vB HvB].
    assert (HS : RTm G D (tsum (kT i) A B) (tSort (srt (kT i))) (tSum vA vB)) by (eapply R_sum; eauto).
    destruct (IHn mn D HC HD) as [RT [vn [HT Hvn]]].
    destruct (O_conv _ _ _ _ kn (kT i) _ _ HC HD (ex_intro _ _ Hj) HT HS) as [s HJ].
    destruct (move _ _ _ _ _ _ _ HJ Hvn) as [vx Hvx].
    destruct (IHC mC _ (RCtx_ext _ _ _ _ _ HC HS) (twf_ext' _ _ _ _ _ HD HS) _ (R_sort _ _ _ kC)) as [vC HvC].
    assert (HL : RTm (evar A (kT i) :: G) (vA :: D) (subst (sinlI (kT i)) C) (tSort (srt kC)) (tsubst sinl vC)).
    { change (tSort (srt kC)) with (tsubst sinl (tSort (srt kC))). eapply H_sinl; eauto. }
    assert (HR : RTm (evar B (kT i) :: G) (vB :: D) (subst (sinrI (kT i)) C) (tSort (srt kC)) (tsubst sinr vC)).
    { change (tSort (srt kC)) with (tsubst sinr (tSort (srt kC))). eapply H_sinr; eauto. }
    destruct (IHl ml _ (RCtx_ext _ _ _ _ _ HC HvA) (twf_ext' _ _ _ _ _ HD HvA) _ HL) as [vl Hvl].
    destruct (IHr mr _ (RCtx_ext _ _ _ _ _ HC HvB) (twf_ext' _ _ _ _ _ HD HvB) _ HR) as [vr Hvr].
    exists (tinst vC vx), (tCase vC vl vr vx). split.
    + change (tSort (srt kC)) with (tinst (tSort (srt kC)) vx). eapply H_inst1; eauto.
    + eapply R_case; eauto.
  (* ne0_J *)
  - intros G kA kB A B d a b e T kn He IHe Heq HA IHA Ha IHa Hb IHb HB IHB Hd IHd Hty
      [mA [mB [md [ma [mb me]]]]] D HC HD.
    destruct Heq as [j Hj].
    destruct (IHA mA D HC HD _ (R_sort _ G D kA)) as [vA HvA].
    destruct (IHa ma D HC HD _ HvA) as [va Hva]. destruct (IHb mb D HC HD _ HvA) as [vb Hvb].
    assert (HI : RTm G D (tid kA A a b) (tSort (srt (kT (lvl kA)))) (idT kA vA va vb)) by (eapply R_id; eauto).
    destruct (IHe me D HC HD) as [RT [ve0 [HT Hve0]]].
    destruct (O_conv _ _ _ _ kn _ _ _ HC HD (ex_intro _ _ Hj) HT HI) as [s HJ].
    destruct (move _ _ _ _ _ _ _ HJ Hve0) as [ve Hve].
    assert (HvA' : tty D vA (tSort (srt kA))) by (eapply RTm_sound; eauto).
    assert (HCJ : RCtx (Jctx G A kA) (Jctx_t D vA kA)).
    { unfold Jctx, Jctx_t. pose proof (twf_ext' _ _ _ _ _ HD HvA) as HD1.
      assert (HvA1 : RTm (evar A kA :: G) (vA :: D) (wk A) (tSort (srt kA)) (twk vA)).
      { change (tSort (srt kA)) with (twk (tSort (srt kA))). eapply H_wk; eauto. }
      pose proof (twf_ext' _ _ _ _ _ HD1 HvA1) as HD2.
      apply RC_var; [apply RC_var; [apply RC_var; auto | exact HvA1]|].
      eapply R_id.
      - change (tSort (srt kA)) with (twk (tSort (srt kA))). eapply H_wk; [exact HvA1|]. eapply RTm_sound; eauto.
      - apply R_var. reflexivity.
      - apply R_var. reflexivity. }
    destruct (IHB mB _ HCJ (twf_Jt _ _ _ HvA') _ (R_sort _ _ _ kB)) as [vB HvB].
    assert (HDm : RTm (evar A kA :: G) (vA :: D) (reflinst kA B) (tSort (srt kB)) (tsubst (rfs kA) vB)).
    { change (tSort (srt kB)) with (tsubst (rfs kA) (tSort (srt kB))). eapply H_reflinst; eauto. }
    destruct (IHd md _ (RCtx_ext _ _ _ _ _ HC HvA) (twf_ext' _ _ _ _ _ HD HvA) _ HDm) as [vd Hvd].
    exists (tsubst (s3 ve vb va) vB), (JT kA vB vd va ve). split.
    + change (tSort (srt kB)) with (tsubst (s3 ve vb va) (tSort (srt kB))). eapply H_inst3; eauto.
    + eapply R_J; eauto.
  (* ne0_H *)
  - nomltt.
  (* ne0_exfalso *)
  - intros G k B a Ha IHa HB IHB Hty [mB ma] D HC HD.
    destruct (IHa ma D HC HD _ (R_empty _ G D)) as [va Hva].
    destruct (IHB mB D HC HD _ (R_sort _ G D k)) as [vB HvB].
    exists vB, (tBotE vB va). split; [exact HvB | eapply R_exfalso; eauto].
  (* ne0_letbox *)
  - intros G kA kC A B a b T kn Ha IHa Heq HA IHA HB IHB Hb IHb Hty [EkC [mA [mB [ma mb]]]] D HC HD.
    subst kC. destruct Heq as [j Hj].
    destruct (IHA mA D HC HD _ (R_sort _ G D kA)) as [vA HvA].
    assert (HQ : RTm G D (tclosed kA A) (tSort (srt kP)) (tSq (R vA))) by (eapply R_closed; eauto).
    destruct (IHa ma D HC HD) as [RT [va0 [HT Hva0]]].
    destruct (O_conv _ _ _ _ kn kP _ _ HC HD (ex_intro _ _ Hj) HT HQ) as [s HJ].
    destruct (move _ _ _ _ _ _ _ HJ Hva0) as [va Hva].
    destruct (IHB mB _ (RCtx_ext _ _ _ _ _ HC HQ) (twf_ext' _ _ _ _ _ HD HQ) _ (R_sort _ _ _ kP)) as [vB HvB].
    assert (HBx : RTm (evar A kA :: G) (vA :: D) (boxinst B) (tSort (srt kP)) (tsubst bxs vB)).
    { change (tSort (srt kP)) with (tsubst bxs (tSort (srt kP))). eapply H_boxinst; eauto. }
    destruct (IHb mb _ (RCtx_ext _ _ _ _ _ HC HvA) (twf_ext' _ _ _ _ _ HD HvA) _ HBx) as [vb Hvb].
    exists (tinst vB va), (tSqE (tinst vB va) (tsubst pS vb) va). split.
    + change (tSort (srt kP)) with (tinst (tSort (srt kP)) va). eapply H_inst1; eauto.
    + eapply R_letbox; eauto.
  (* flet, sel, inst, unpack, papp *)
  - nomltt.
  - nomltt.
  - nomltt.
  - nomltt.
  - nomltt.
Qed.

End Exist.

(** ** With the substitution lemmas discharged

    What remains assumed is exactly the coherence of readings: the
    admissible paths are stable under renaming and substitution, and the
    two oracles hold. *)
Theorem exist_mltt Cv : Cv_ren Cv -> Cv_subst Cv ->
  (forall G D T A k1 k2 RT RA, RCtx Cv G D -> twf D ->
    (exists k, tyeq G T A k) -> RDCore.RTm Cv G D T (tSort (srt k1)) RT ->
    RDCore.RTm Cv G D A (tSort (srt k2)) RA -> exists s, Joined Cv D s RT RA) ->
  (forall G D A W k RA, RCtx Cv G D -> twf D -> redTy0 G A W k -> canonical W ->
    RDCore.RTm Cv G D A (tSort (srt k)) RA -> exists RW, RTmc Cv G D W RW /\ Joined Cv D (srt k) RW RA) ->
  forall G v A k, nf0 G v A k -> mlttS v -> forall D, RCtx Cv G D -> twf D ->
    forall RA, RDCore.RTm Cv G D A (tSort (srt k)) RA -> exists v', RDCore.RTm Cv G D v RA v'.
Proof.
  intros Hr Hs Oc Oi G v A k Hv.
  refine (proj1 (exist0 Cv Oc Oi _ _ _ _ _ _ _) G v A k Hv).
  - intros; eapply RTm_wk; eauto.
  - intros; eapply RTm_inst1; eauto.
  - intros; eapply RTm_inst3; eauto.
  - intros; eapply RTm_reflinst; eauto.
  - intros; eapply RTm_sinl; eauto.
  - intros; eapply RTm_sinr; eauto.
  - intros; eapply RTm_boxinst; eauto.
Qed.

Print Assumptions exist_mltt.
