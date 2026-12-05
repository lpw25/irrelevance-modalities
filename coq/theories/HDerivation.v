(** * [H_c] at ♭-types is derivable from [J].

    In the context of crisp variables [A : 𝕌_k], [a b : A] and an
    ordinary variable [e : Id(♭(○_c A), (box a)♭, (box b)♭)], we derive a
    term of type [Id(♭A, a♭, b♭)] without [H]. This is the type that
    [ty_Hc] gives [H_c(a, e)]. The derivation is the one in the notes:
    - [T(u) := {A | ¶_c ↪ unbox u}], for crisp [u : ○_c A];
    - the motive [D(x) := let u♭ ≔ x in Π(t : ♭T(u)). let s♭ ≔ t in
      Id(♭A, a♭, (outS s)♭)] over [x : ♭(○_c A)];
    - at [x ≡ (box a)♭] it is inhabited by [λt. let s♭ ≔ t in refl(a♭)],
      since under [¶_c] we have [outS s ≡ unbox (box a) ≡ a] ([Ext-Irr]),
      and so [outS s ≡ a] under the ♭-lock by [Eq-Contracted];
    - transport along [e] by [J] and apply to [(inS b)♭], using [Ext-β].

    Every instance of [H_c] at ♭-types follows by (crisp) substitution
    for the variables. *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl.

Ltac lkJ := unfold Jctx; lk.
Ltac wfc := repeat first [apply wf_lock | apply wf_restr]; assumption.
Ltac tv := apply ty_var; [wfc | lk].

Section HDerivation.

Variable k : kind.

Notation kI := (kT (lvl k)).
Notation U := (tsort k).

Lemma ty_U G : wf G -> typ G (tsort k) (tsort (usort k)) (usort (usort k)).
Proof. intros HG. destruct k; cbn; first [apply ty_typeform | apply ty_ghostform | apply ty_propform]; exact HG. Qed.

Lemma ty_UI G : wf G -> typ G (tsort kI) (tsort (usort kI)) (usort (usort kI)).
Proof. intros HG. exact (ty_typeform G (lvl k) HG). Qed.

Lemma isty_UI G : wf G -> isty G (tsort kI) (usort kI).
Proof. intros HG. apply decode. now apply ty_UI. Qed.

(** ** The families *)

Definition OA (A : tm) : tm := topen Pc k A.
Definition bx (a : tm) : tm := tfint (tbox Pc a).
(** [T(u) = {A | ¶_c ↪ unbox u}]. *)
Definition Tu (A u : tm) : tm := text Pc k A (tunbox Pc u).
(** [Id(♭A, a♭, (outS s)♭)] for the crisp variable [s = tvar 0]. *)
Definition NB (A a u : tm) : tm := tid k (tflat k A) (tfint a) (tfint (toutS Pc (tunbox Pc u) (tvar 0))).
(** [let s♭ ≔ z in Id(♭A, a♭, (outS s)♭)]. *)
Definition FB (A a u z : tm) : tm := tflet (usort kI) kP (Tu A u) (tsort kI) z (NB (wk A) (wk a) (wk u)).
(** [Π(t : ♭T(u)). let s♭ ≔ t in …] for the crisp variable [u = tvar 0]. *)
Definition N (A a : tm) : tm :=
  tpi kP kI (tflat kP (Tu (wk A) (tvar 0))) (FB (wk (wk A)) (wk (wk a)) (tvar 1) (tvar 0)).
(** [D(x) = let u♭ ≔ x in N]. *)
Definition D (A a x : tm) : tm := tflet (usort kI) k (OA A) (tsort kI) x (N A a).

(** ** Weakening under a ♭-lock *)

Lemma wkF G X kX t T kt : wf (evar X kX :: G) -> typ (elock Mflat :: G) t T kt ->
  typ (elock Mflat :: evar X kX :: G) (wk t) (wk T) kt.
Proof. intros HW Ht. exact (ren_typ _ _ _ _ _ _ Ht (wren_lock _ _ _ _ (wren_wk1 _ _ _ HW))). Qed.

Lemma wkcF G X kX t T kt : wf (ecrisp X kX :: G) -> typ (elock Mflat :: G) t T kt ->
  typ (elock Mflat :: ecrisp X kX :: G) (wk t) (wk T) kt.
Proof. intros HW Ht. exact (ren_typ _ _ _ _ _ _ Ht (wren_lock _ _ _ _ (wren_wkc _ _ _ HW))). Qed.

Lemma dupF G t T kt : wf G -> typ (elock Mflat :: G) t T kt -> typ (elock Mflat :: elock Mflat :: G) t T kt.
Proof. intros HG Ht. exact (typ_wren_id _ _ _ _ _ Ht (wren_flat_dup _ HG)). Qed.

(** ** Typing of the families *)

Lemma ty_OA G A : typ G A U (usort k) -> typ G (OA A) U (usort k).
Proof. intros HA. apply ty_openform. now apply ty_wkr. Qed.

Lemma ty_bx G A a : typ (elock Mflat :: G) A U (usort k) -> typ (elock Mflat :: G) a A k ->
  typ G (bx a) (tflat k (OA A)) k.
Proof.
  intros HA Ha. apply ty_fint; [apply decode; now apply ty_OA|].
  apply ty_box. now apply ty_wkr.
Qed.

Lemma ty_Tu G A u : typ (elock Mflat :: G) A U (usort k) -> typ (elock Mflat :: G) u (OA A) k ->
  typ G (Tu A u) (tsort kP) (usort kP).
Proof.
  intros HA Hu. unfold Tu.
  refine (ty_extform G Pc A (tunbox Pc u) k HA _).
  apply ty_unbox; [now apply ty_wkr | apply hp_here | apply isty_wkr; now apply decode].
Qed.

Lemma ty_FT G A u : wf G -> typ (elock Mflat :: G) A U (usort k) -> typ (elock Mflat :: G) u (OA A) k ->
  typ G (tflat kP (Tu A u)) (tsort kP) (usort kP).
Proof. intros HG HA Hu. apply ty_flatform. apply ty_Tu; now apply dupF. Qed.

Lemma isty_Tu G A u : wf G -> typ (elock Mflat :: G) A U (usort k) -> typ (elock Mflat :: G) u (OA A) k ->
  isty (elock Mflat :: G) (Tu A u) kP.
Proof. intros HG HA Hu. apply decode. apply ty_Tu; now apply dupF. Qed.

Lemma ty_NB G A a u : wf G ->
  typ (elock Mflat :: G) A U (usort k) -> typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) u (OA A) k ->
  typ (ecrisp (Tu A u) kP :: G) (NB (wk A) (wk a) (wk u)) (tsort kI) (usort kI).
Proof.
  intros HG HA Ha Hu.
  assert (HD3 : wf (ecrisp (Tu A u) kP :: G)) by (apply wf_crisp; [exact HG | now apply isty_Tu]).
  pose proof (wkcF _ _ _ _ _ _ HD3 HA) as HA3.
  pose proof (wkcF _ _ _ _ _ _ HD3 Ha) as Ha3.
  pose proof (wkcF _ _ _ _ _ _ HD3 Hu) as Hu3.
  assert (Hs : typ (elock Mflat :: ecrisp (Tu A u) kP :: G) (tvar 0) (Tu (wk A) (wk u)) kP) by tv.
  unfold NB. apply ty_idform.
  - apply ty_flatform. exact HA3.
  - apply ty_fint; [apply decode; exact HA3 | exact Ha3].
  - apply ty_fint; [apply decode; exact HA3|].
    apply (ty_outS _ Pc (wk A) (tvar 0) (tunbox Pc (wk u)) k); [exact Hs | | apply decode; exact HA3].
    apply ty_unbox; [apply ty_wkr; exact Hu3 | apply hp_here | apply isty_wkr; apply decode; exact HA3].
Qed.

Lemma ty_FB G A a u z : wf G ->
  typ (elock Mflat :: G) A U (usort k) -> typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) u (OA A) k ->
  typ G z (tflat kP (Tu A u)) kP -> typ G (FB A a u z) (tsort kI) (usort kI).
Proof.
  intros HG HA Ha Hu Hz. unfold FB.
  refine (ty_flet G (Tu A u) (tsort kI) z _ kP (usort kI) (isty_Tu _ _ _ HG HA Hu) _ Hz (ty_NB _ _ _ _ HG HA Ha Hu)).
  apply isty_UI. apply wf_var; [exact HG | apply decode; now apply ty_FT].
Qed.

Lemma FB_beta G A a u m : wf G ->
  typ (elock Mflat :: G) A U (usort k) -> typ (elock Mflat :: G) a A k -> typ (elock Mflat :: G) u (OA A) k ->
  typ (elock Mflat :: G) m (Tu A u) kP ->
  tmeq G (FB A a u (tfint m)) (inst1 (NB (wk A) (wk a) (wk u)) m) (tsort kI) (usort kI).
Proof.
  intros HG HA Ha Hu Hm. unfold FB.
  refine (flat_beta G (Tu A u) (tsort kI) m _ kP (usort kI) (isty_Tu _ _ _ HG HA Hu) _ Hm (ty_NB _ _ _ _ HG HA Ha Hu)).
  apply isty_UI. apply wf_var; [exact HG | apply decode; now apply ty_FT].
Qed.

Lemma ty_N G A a : wf G -> typ (elock Mflat :: G) A U (usort k) -> typ (elock Mflat :: G) a A k ->
  typ (ecrisp (OA A) k :: G) (N A a) (tsort kI) (usort kI).
Proof.
  intros HG HA Ha.
  assert (HC1 : wf (ecrisp (OA A) k :: G)) by (apply wf_crisp; [exact HG | apply decode; now apply ty_OA]).
  pose proof (wkcF _ _ _ _ _ _ HC1 HA) as HA1.
  pose proof (wkcF _ _ _ _ _ _ HC1 Ha) as Ha1.
  assert (Hu1 : typ (elock Mflat :: ecrisp (OA A) k :: G) (tvar 0) (OA (wk A)) k) by tv.
  assert (HFT1 : typ (ecrisp (OA A) k :: G) (tflat kP (Tu (wk A) (tvar 0))) (tsort kP) (usort kP))
    by (apply ty_FT; assumption).
  assert (HC2 : wf (evar (tflat kP (Tu (wk A) (tvar 0))) kP :: ecrisp (OA A) k :: G))
    by (apply wf_var; [exact HC1 | apply decode; exact HFT1]).
  unfold N.
  refine (ty_piform _ _ _ kP kI HFT1 _).
  apply ty_FB.
  - exact HC2.
  - exact (wkF _ _ _ _ _ _ HC2 HA1).
  - exact (wkF _ _ _ _ _ _ HC2 Ha1).
  - tv.
  - tv.
Qed.

Lemma ty_D G A a x : wf G -> typ (elock Mflat :: G) A U (usort k) -> typ (elock Mflat :: G) a A k ->
  typ G x (tflat k (OA A)) k -> typ G (D A a x) (tsort kI) (usort kI).
Proof.
  intros HG HA Ha Hx. unfold D.
  refine (ty_flet G (OA A) (tsort kI) x (N A a) k (usort kI) _ _ Hx (ty_N _ _ _ HG HA Ha)).
  - apply decode. now apply ty_OA.
  - apply isty_UI. apply wf_var; [exact HG | apply decode, ty_flatform, ty_OA; exact HA].
Qed.

Lemma D_beta G A a m : wf G -> typ (elock Mflat :: G) A U (usort k) -> typ (elock Mflat :: G) a A k ->
  typ (elock Mflat :: G) m (OA A) k ->
  tmeq G (D A a (tfint m)) (inst1 (N A a) m) (tsort kI) (usort kI).
Proof.
  intros HG HA Ha Hm. unfold D.
  refine (flat_beta G (OA A) (tsort kI) m (N A a) k (usort kI) _ _ Hm (ty_N _ _ _ HG HA Ha)).
  - apply decode. now apply ty_OA.
  - apply isty_UI. apply wf_var; [exact HG | apply decode, ty_flatform, ty_OA; exact HA].
Qed.

Lemma wf_Jctx' G A : wf G -> typ G A (tsort k) (usort k) -> wf (Jctx G A k).
Proof.
  intros HG HA. unfold Jctx.
  assert (H1 : wf (evar A k :: G)) by (eapply wf_var; [exact HG | now apply decode]).
  assert (HA1 : typ (evar A k :: G) (wk A) (tsort k) (usort k)).
  { exact (ty_wk _ A (tsort k) (usort k) A k HA (decode _ _ _ HA)). }
  assert (H2 : wf (evar (wk A) k :: evar A k :: G)) by (eapply wf_var; [exact H1 | now apply decode]).
  apply wf_var; [exact H2|]. apply decode.
  apply ty_idform.
  - exact (ty_wk _ (wk A) (tsort k) (usort k) (wk A) k HA1 (decode _ _ _ HA1)).
  - apply ty_var; [exact H2 | lkJ].
  - apply ty_var; [exact H2 | lkJ].
Qed.

(** ** The derivation *)

Section Main.

Variable G : ctx.
Hypothesis HG : wf G.

(** [A : 𝕌_k, a : A, b : A], all crisp. *)
Definition G0 : ctx := ecrisp (tvar 1) k :: ecrisp (tvar 0) k :: ecrisp (tsort k) (usort k) :: G.
(** [e : Id(♭(○_c A), (box a)♭, (box b)♭)]. *)
Definition Eab : tm := tid k (tflat k (OA (tvar 2))) (bx (tvar 1)) (bx (tvar 0)).
Definition G1 : ctx := evar Eab kI :: G0.

Ltac tv ::= apply ty_var;
  [wfc | repeat match goal with C := _ |- _ => subst C end; unfold G1, G0, Jctx; lk].

Lemma wf_G0 : wf G0.
Proof.
  unfold G0.
  assert (H1 : wf (ecrisp (tsort k) (usort k) :: G))
    by (apply wf_crisp; [exact HG | apply decode, ty_U; now apply wf_lock]).
  assert (H2 : wf (ecrisp (tvar 0) k :: ecrisp (tsort k) (usort k) :: G))
    by (apply wf_crisp; [exact H1 | apply decode; tv]).
  apply wf_crisp; [exact H2 | apply decode; tv].
Qed.

Lemma wf_G1 : wf G1.
Proof.
  pose proof wf_G0 as H0. apply wf_var; [exact H0|]. apply decode. unfold Eab.
  apply ty_idform.
  - apply ty_flatform, ty_OA. tv.
  - apply ty_bx; tv.
  - apply ty_bx; tv.
Qed.

(** [J], with the motive [x, y, p ⊢ D(x) → D(y)]. *)
Definition FA3 : tm := tflat k (OA (tvar 3)).
Definition Bm : tm := tpi kI kI (D (tvar 6) (tvar 5) (tvar 2)) (D (tvar 7) (tvar 6) (tvar 2)).
Definition dm : tm := tlam kI (D (tvar 4) (tvar 3) (tvar 0)) (tvar 0).
Definition Jt : tm := tJ k (kpi kI kI) FA3 Bm dm (bx (tvar 2)) (bx (tvar 1)) (tvar 0).

Lemma ty_Bm : isty (Jctx G1 FA3 k) Bm (kpi kI kI).
Proof.
  pose proof wf_G1 as H1.
  assert (HJ : wf (Jctx G1 FA3 k)) by (apply wf_Jctx'; [exact H1 | apply ty_flatform, ty_OA; tv]).
  unfold Jctx in HJ |- *.
  assert (HD : typ (evar (tid k (wk (wk FA3)) (tvar 1) (tvar 0)) kI :: evar (wk FA3) k :: evar FA3 k :: G1)
                 (D (tvar 6) (tvar 5) (tvar 2)) (tsort kI) (usort kI))
    by (apply ty_D; [exact HJ | tv | tv | tv]).
  apply decode. apply ty_piform; [exact HD|].
  assert (HJ' : wf (evar (D (tvar 6) (tvar 5) (tvar 2)) kI ::
                    evar (tid k (wk (wk FA3)) (tvar 1) (tvar 0)) kI :: evar (wk FA3) k :: evar FA3 k :: G1))
    by (apply wf_var; [exact HJ | apply decode; exact HD]).
  apply ty_D; [exact HJ' | tv | tv | tv].
Qed.

Lemma ty_dm : typ (evar FA3 k :: G1) dm (reflinst k Bm) (kpi kI kI).
Proof.
  pose proof wf_G1 as H1.
  assert (HC : wf (evar FA3 k :: G1)) by (apply wf_var; [exact H1 | apply decode, ty_flatform, ty_OA; tv]).
  assert (HD : typ (evar FA3 k :: G1) (D (tvar 4) (tvar 3) (tvar 0)) (tsort kI) (usort kI))
    by (apply ty_D; [exact HC | tv | tv | tv]).
  replace (reflinst k Bm) with (tpi kI kI (D (tvar 4) (tvar 3) (tvar 0)) (D (tvar 5) (tvar 4) (tvar 1)))
    by reflexivity.
  apply ty_lam; [apply decode; exact HD|].
  assert (HC' : wf (evar (D (tvar 4) (tvar 3) (tvar 0)) kI :: evar FA3 k :: G1))
    by (apply wf_var; [exact HC | apply decode; exact HD]).
  tv.
Qed.

Lemma ty_Jt : typ G1 Jt (tpi kI kI (D (tvar 3) (tvar 2) (bx (tvar 2))) (D (tvar 4) (tvar 3) (bx (tvar 2))))
                (kpi kI kI).
Proof.
  pose proof wf_G1 as H1.
  replace (tpi kI kI (D (tvar 3) (tvar 2) (bx (tvar 2))) (D (tvar 4) (tvar 3) (bx (tvar 2))))
    with (inst3 Bm (bx (tvar 2)) (bx (tvar 1)) (tvar 0)) by reflexivity.
  apply (ty_J G1 FA3 Bm dm (bx (tvar 2)) (bx (tvar 1)) (tvar 0) k (kpi kI kI)).
  - apply decode, ty_flatform, ty_OA. tv.
  - exact ty_Bm.
  - exact ty_dm.
  - apply ty_bx; tv.
  - apply ty_bx; tv.
  - tv.
Qed.

(** The base case [λt. let s♭ ≔ t in refl(a♭) : D((box a)♭)]. *)
Definition Ta : tm := Tu (tvar 3) (tbox Pc (tvar 2)).
Definition Ta1 : tm := Tu (tvar 4) (tbox Pc (tvar 3)).
Definition Cm : tm := FB (tvar 5) (tvar 4) (tbox Pc (tvar 4)) (tvar 0).
Definition d0 : tm := tlam kI (tflat kP Ta) (tflet kI kP Ta1 Cm (tvar 0) (trefl k (tfint (tvar 4)))).

Lemma ty_d0 : typ G1 d0 (D (tvar 3) (tvar 2) (bx (tvar 2))) kI.
Proof.
  pose proof wf_G1 as H1.
  apply ty_conv with (A := inst1 (N (tvar 3) (tvar 2)) (tbox Pc (tvar 2))).
  2:{ apply tyeq_sym, tyeq_decode. apply D_beta; [exact H1 | tv | tv | apply ty_box; tv]. }
  replace (inst1 (N (tvar 3) (tvar 2)) (tbox Pc (tvar 2)))
    with (tpi kP kI (tflat kP Ta) (FB (tvar 4) (tvar 3) (tbox Pc (tvar 3)) (tvar 0))) by reflexivity.
  assert (HTa : typ G1 (tflat kP Ta) (tsort kP) (usort kP)) by (apply ty_FT; [exact H1 | tv | apply ty_box; tv]).
  refine (ty_lam _ _ _ _ kP kI (decode _ _ _ HTa) _).
  set (C2 := evar (tflat kP Ta) kP :: G1).
  assert (HC2 : wf C2) by (apply wf_var; [exact H1 | apply decode; exact HTa]).
  replace (FB (tvar 4) (tvar 3) (tbox Pc (tvar 3)) (tvar 0)) with (inst1 Cm (tvar 0)) by reflexivity.
  assert (HTa1 : isty (elock Mflat :: C2) Ta1 kP) by (apply isty_Tu; [exact HC2 | tv | apply ty_box; tv]).
  assert (HFa1 : typ C2 (tflat kP Ta1) (tsort kP) (usort kP)) by (apply ty_FT; [exact HC2 | tv | apply ty_box; tv]).
  apply (ty_flet C2 Ta1 Cm (tvar 0) (trefl k (tfint (tvar 4))) kP kI HTa1).
  - assert (HC : wf (evar (tflat kP Ta1) kP :: C2)) by (apply wf_var; [exact HC2 | apply decode; exact HFa1]).
    apply decode. apply ty_FB; [exact HC | tv | tv | apply ty_box; tv | tv].
  - tv.
  - set (C3 := ecrisp Ta1 kP :: C2).
    assert (HC3 : wf C3) by (apply wf_crisp; [exact HC2 | exact HTa1]).
    replace (flatinst Cm) with (FB (tvar 5) (tvar 4) (tbox Pc (tvar 4)) (tfint (tvar 0))) by reflexivity.
    assert (HA : typ (elock Mflat :: C3) (tvar 5) U (usort k)) by tv.
    assert (Ha : typ (elock Mflat :: C3) (tvar 4) (tvar 5) k) by tv.
    assert (Hs : typ (elock Mflat :: C3) (tvar 0) (Tu (tvar 5) (tbox Pc (tvar 4))) kP) by tv.
    assert (Hub : forall P, typ (erestr Pc :: erestr P :: elock Mflat :: C3) (tunbox Pc (tbox Pc (tvar 4))) (tvar 5) k).
    { intros P0. apply ty_unbox; [apply ty_box; tv | apply hp_here | apply decode; tv]. }
    apply ty_conv with (A := tid k (tflat k (tvar 5)) (tfint (tvar 4)) (tfint (tvar 4))).
    + apply ty_refl; [apply decode, ty_flatform; exact HA | apply ty_fint; [apply decode; exact HA | exact Ha]].
    + apply tyeq_trans with (B := inst1 (NB (wk (tvar 5)) (wk (tvar 4)) (wk (tbox Pc (tvar 4)))) (tvar 0)).
      2:{ apply tyeq_sym, tyeq_decode. apply FB_beta; [exact HC3 | exact HA | exact Ha | apply ty_box; tv | exact Hs]. }
      apply tyeq_decode. cbn.
      apply cong_id.
      * apply eq_refl'. apply ty_flatform. exact HA.
      * apply eq_refl'. apply ty_fint; [apply decode; exact HA | exact Ha].
      * apply cong_fint; [apply decode; exact HA|].
        (* [a ≡ outS s] under the ♭-lock, by [Eq-Contracted]. *)
        apply eq_contracted_adm.
        -- exact Ha.
        -- apply (ty_outS _ Pc (tvar 5) (tvar 0) (tunbox Pc (tbox Pc (tvar 4))) k); [exact Hs | | apply decode; exact HA].
           apply ty_unbox; [apply ty_box; tv | apply hp_here | apply decode; tv].
        -- apply eq_sym. apply eq_trans with (b := tunbox Pc (tbox Pc (tvar 4))).
           ++ apply (ext_irr _ Pc (tvar 5) (tvar 0) (tunbox Pc (tbox Pc (tvar 4))) k);
                [apply hp_here | apply ty_wkr; exact Hs | exact (Hub Pc)].
           ++ apply open_beta; [tv | apply hp_here].
Qed.

(** Transport along [e] and apply to [(inS b)♭]. *)
Definition w : tm := tfint (tinS Pc (tvar 1)).
Definition Hterm : tm := tapp kI (tapp kI Jt d0) w.

Theorem ty_Hterm : typ G1 Hterm (tid k (tflat k (tvar 3)) (tfint (tvar 2)) (tfint (tvar 1))) kI.
Proof.
  pose proof wf_G1 as H1.
  assert (HA : typ (elock Mflat :: G1) (tvar 3) U (usort k)) by tv.
  assert (Ha : typ (elock Mflat :: G1) (tvar 2) (tvar 3) k) by tv.
  assert (Hb : typ (elock Mflat :: G1) (tvar 1) (tvar 3) k) by tv.
  (* [Jt d0 : D((box b)♭)] *)
  assert (Hh : typ G1 (tapp kI Jt d0) (D (tvar 3) (tvar 2) (bx (tvar 1))) kI).
  { replace (D (tvar 3) (tvar 2) (bx (tvar 1))) with (inst1 (D (tvar 4) (tvar 3) (bx (tvar 2))) d0) by reflexivity.
    apply (ty_app G1 Jt d0 (D (tvar 3) (tvar 2) (bx (tvar 2))) (D (tvar 4) (tvar 3) (bx (tvar 2))) kI kI).
    - exact ty_Jt.
    - exact ty_d0.
    - assert (HD : typ G1 (D (tvar 3) (tvar 2) (bx (tvar 2))) (tsort kI) (usort kI))
        by (apply ty_D; [exact H1 | exact HA | exact Ha | apply ty_bx; tv]).
      assert (HC : wf (evar (D (tvar 3) (tvar 2) (bx (tvar 2))) kI :: G1)) by (apply wf_var; [exact H1 | apply decode; exact HD]).
      apply decode. apply ty_D; [exact HC | tv | tv | apply ty_bx; tv]. }
  set (Tb := Tu (tvar 3) (tbox Pc (tvar 1))).
  assert (Hh' : typ G1 (tapp kI Jt d0) (tpi kP kI (tflat kP Tb) (FB (tvar 4) (tvar 3) (tbox Pc (tvar 2)) (tvar 0))) kI).
  { apply ty_conv with (A := D (tvar 3) (tvar 2) (bx (tvar 1))); [exact Hh|].
    replace (tpi kP kI (tflat kP Tb) (FB (tvar 4) (tvar 3) (tbox Pc (tvar 2)) (tvar 0)))
      with (inst1 (N (tvar 3) (tvar 2)) (tbox Pc (tvar 1))) by reflexivity.
    apply tyeq_decode. apply D_beta; [exact H1 | exact HA | exact Ha | apply ty_box; tv]. }
  (* [inS b : T(box b)] under the ♭-lock *)
  assert (Hbb : typ (erestr Pc :: elock Mflat :: elock Mflat :: G1) (tunbox Pc (tbox Pc (tvar 1))) (tvar 3) k)
    by (apply ty_unbox; [apply ty_box; tv | apply hp_here | apply decode; tv]).
  assert (Hbeq : tmeq (erestr Pc :: elock Mflat :: G1) (tvar 1) (tunbox Pc (tbox Pc (tvar 1))) (tvar 3) k)
    by (apply eq_sym, open_beta; [tv | apply hp_here]).
  assert (Hin : typ (elock Mflat :: G1) (tinS Pc (tvar 1)) Tb kP).
  { exact (ty_inS_adm _ Pc (tvar 3) (tvar 1) (tunbox Pc (tbox Pc (tvar 1))) k Hb Hbeq (decode _ _ _ (dupF _ _ _ _ H1 HA)) Hbb). }
  assert (HFb : typ G1 (tflat kP Tb) (tsort kP) (usort kP)) by (apply ty_FT; [exact H1 | exact HA | apply ty_box; tv]).
  assert (Hw : typ G1 w (tflat kP Tb) kP) by (apply ty_fint; [apply decode, ty_Tu; [apply dupF; [exact H1 | exact HA] | apply ty_box; tv] | exact Hin]).
  unfold Hterm.
  apply ty_conv with (A := inst1 (FB (tvar 4) (tvar 3) (tbox Pc (tvar 2)) (tvar 0)) w).
  - apply (ty_app G1 _ w (tflat kP Tb) (FB (tvar 4) (tvar 3) (tbox Pc (tvar 2)) (tvar 0)) kP kI); [exact Hh' | exact Hw|].
    assert (HC : wf (evar (tflat kP Tb) kP :: G1)) by (apply wf_var; [exact H1 | apply decode; exact HFb]).
    apply decode. apply ty_FB; [exact HC | tv | tv | apply ty_box; tv | tv].
  - replace (inst1 (FB (tvar 4) (tvar 3) (tbox Pc (tvar 2)) (tvar 0)) w)
      with (FB (tvar 3) (tvar 2) (tbox Pc (tvar 1)) (tfint (tinS Pc (tvar 1)))) by reflexivity.
    apply tyeq_trans with (B := inst1 (NB (wk (tvar 3)) (wk (tvar 2)) (wk (tbox Pc (tvar 1)))) (tinS Pc (tvar 1))).
    + apply tyeq_decode. apply FB_beta; [exact H1 | exact HA | exact Ha | apply ty_box; tv | exact Hin].
    + apply tyeq_decode. cbn.
      apply cong_id.
      * apply eq_refl'. apply ty_flatform. exact HA.
      * apply eq_refl'. apply ty_fint; [apply decode; exact HA | exact Ha].
      * apply cong_fint; [apply decode; exact HA|].
        exact (ext_beta_adm _ Pc (tvar 3) (tvar 1) (tunbox Pc (tbox Pc (tvar 1))) k Hb Hbeq Hin).
Qed.

(** For comparison: the primitive [H_c] has the same type. *)
Lemma ty_Hc_same : typ G1 (tH Pc k (tvar 2) (tvar 0)) (tid k (tflat k (tvar 3)) (tfint (tvar 2)) (tfint (tvar 1))) kI.
Proof.
  pose proof wf_G1 as H1.
  apply (ty_Hc G1 (tvar 3) (tvar 2) (tvar 1) (tvar 0) k); [apply decode; tv | tv | tv | tv].
Qed.

End Main.

End HDerivation.
