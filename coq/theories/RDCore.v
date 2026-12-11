(** * The readback relation for the MLTT core (deep conservativity).

    [RTm Γ Δ t R v]: the SepTT term [t] (in the SepTT context [Γ]) reads
    as the target term [v] of the target type [R] (in the target context
    [Δ]). The rules follow [RDFrag.nt] former by former, with the
    combinators [idT], [sigT], [JT], [R], … for the places where [N] has
    no rule for a proposition. Variables of [Γ] are read by the
    variables of [Δ] at the same index: only binding entries of [Γ]
    have a counterpart in [Δ].

    Two rules change the type of a reading:
    - [R_sub]: judgemental conversion and cumulativity of [N];
    - [R_conv]: transport along a path of types. Which paths may be used
      is a parameter [Cv] of the relation; the readback uses the paths
      given by the coherence of readings of [¶]-equal types.

    Soundness ([RTm_sound]) holds by construction. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas RDFrag RDTool.

(** Transport along a path in the universe [tSort s]. *)
Definition coeS (p v : ttm) : ttm := tr (tV 0) p v.

Definition sortsort (s : tsrt) : tsrt := match s with TU i => TU (S i) | TS => TU 0 end.

Lemma T_sort_sort G s : twf G -> tty G (tSort s) (tSort (sortsort s)).
Proof. intros HG. destruct s; cbn; [apply T_sortU | apply T_sortS]; exact HG. Qed.

Lemma T_coeS G s R R' p v :
  tty G R (tSort s) -> tty G p (tId (tSort s) R R') -> tty G v R -> tty G (coeS p v) R'.
Proof.
  intros HR Hp Hv. pose proof (ty_wf _ _ _ HR) as HG. unfold coeS. change R' with (tinst (tV 0) R').
  pose proof (T_sort_sort G s HG) as Hs.
  assert (HG' : twf (tSort s :: G)) by (eapply twf_cons; [exact HG | exact Hs]).
  destruct s as [i|].
  - eapply T_tr with (A := tSort (TU i)) (a := R) (s := TU i) (i := S i); [exact Hs | exact HR | | exact Hp | exact Hv].
    eapply T_var; [exact HG' | reflexivity].
  - eapply T_tr with (A := tSort TS) (a := R) (s := TS) (i := 0); [exact Hs | exact HR | | exact Hp | exact Hv].
    eapply T_var; [exact HG' | reflexivity].
Qed.

(** The context of an (unbased) [J] motive is well formed. *)
Lemma twf_Jt G A kA : tty G A (tSort (srt kA)) -> twf (Jctx_t G A kA).
Proof.
  intros HA. pose proof (ty_wf _ _ _ HA) as HG.
  assert (H1 : twf (A :: G)) by (eapply twf_cons; eauto).
  assert (HA1 : tty (A :: G) (twk A) (tSort (srt kA))) by (eapply T_wkS; eauto).
  assert (H2 : twf (twk A :: A :: G)) by (eapply twf_cons; eauto).
  unfold Jctx_t. eapply twf_cons; [exact H2|]. eapply idT_form.
  - eapply T_wkS; eauto.
  - eapply T_var; [exact H2 | reflexivity].
  - eapply T_var; [exact H2 | reflexivity].
Qed.

Section Rel.

(** The admissible conversion paths: [Cv Δ R R' p]. *)
Variable Cv : list ttm -> ttm -> ttm -> ttm -> Prop.

Inductive RTm : ctx -> list ttm -> tm -> ttm -> ttm -> Prop :=
| R_var G D n R : tnth D n = Some R -> RTm G D (tvar n) R (tV n)
| R_sub G D t R R' v : RTm G D t R v -> tsub D R R' -> RTm G D t R' v
| R_conv G D t R R' v s p : RTm G D t R v -> Cv D R R' p -> tty D R (tSort s) -> tty D R' (tSort s) ->
    tty D p (tId (tSort s) R R') -> RTm G D t R' (coeS p v)
| R_sort G D k : RTm G D (tsort k) (tSort (srt (usort k))) (tSort (srt k))
| R_pi G D kA kB A B vA vB :
    RTm G D A (tSort (srt kA)) vA -> RTm (evar A kA :: G) (vA :: D) B (tSort (srt kB)) vB ->
    RTm G D (tpi kA kB A B) (tSort (srt (kpi kA kB))) (tPi vA vB)
| R_lam G D kA kB F X b vF RB vb :
    RTm G D F (tSort (srt kA)) vF -> RTm (evar F kA :: G) (vF :: D) b RB vb ->
    RTm G D (tlam kB X b) (tPi vF RB) (tLam vb)
| R_app G D kB f a RA RB vf va :
    RTm G D f (tPi RA RB) vf -> RTm G D a RA va -> RTm G D (tapp kB f a) (tinst RB va) (tApp vf va)
| R_unit G D : RTm G D tunit (tSort TS) tTop
| R_star G D : RTm G D tstar tTop tTtS
| R_empty G D : RTm G D tempty (tSort TS) tBot
| R_exfalso G D k B a vB va : RTm G D B (tSort (srt k)) vB -> RTm G D a tBot va ->
    RTm G D (texfalso k B a) vB (tBotE vB va)
| R_id G D kA A a b vA va vb : RTm G D A (tSort (srt kA)) vA -> RTm G D a vA va -> RTm G D b vA vb ->
    RTm G D (tid kA A a b) (tSort (srt (kT (lvl kA)))) (idT kA vA va vb)
| R_refl G D kA x vA vx : RTm G D x vA vx -> RTm G D (trefl kA x) (idT kA vA vx vx) (reflT kA)
| R_J G D kA (kB : kind) A B d a b e vA vB vd va vb ve s :
    RTm G D A (tSort (srt kA)) vA -> RTm (Jctx G A kA) (Jctx_t D vA kA) B (tSort s) vB ->
    RTm (evar A kA :: G) (vA :: D) d (tsubst (rfs kA) vB) vd ->
    RTm G D a vA va -> RTm G D b vA vb -> RTm G D e (idT kA vA va vb) ve ->
    RTm G D (Syntax.tJ kA kB A B d a b e) (tsubst (s3 ve vb va) vB) (JT kA vB vd va ve)
| R_unitT G D : RTm G D tunitT (tSort (TU 0)) tUnit
| R_starT G D : RTm G D tstarT tUnit tTt
| R_sig G D kA kB A B vA vB :
    RTm G D A (tSort (srt kA)) vA -> RTm (evar A kA :: G) (vA :: D) B (tSort (srt kB)) vB ->
    RTm G D (tsig kA kB A B) (tSort (srt (ksig kA kB))) (sigT kA kB vA vB)
| R_pair G D kA kB A B a b vA vB va vb :
    RTm G D A (tSort (srt kA)) vA -> RTm (evar A kA :: G) (vA :: D) B (tSort (srt kB)) vB ->
    RTm G D a vA va -> RTm G D b (tinst vB va) vb ->
    RTm G D (tpair kA kB a b) (sigT kA kB vA vB) (pairT kA kB va vb)
| R_fst G D kA kB p vA vB vp : RTm G D p (sigT kA kB vA vB) vp ->
    RTm G D (tfst kA kB p) vA (fstT kA kB vp)
| R_snd G D kA kB p vA vB vp : RTm G D p (sigT kA kB vA vB) vp ->
    RTm G D (tsnd kA kB p) (tinst vB (fstT kA kB vp)) (tSnd vp)
| R_sum G D i A B vA vB : RTm G D A (tSort (TU i)) vA -> RTm G D B (tSort (TU i)) vB ->
    RTm G D (tsum (kT i) A B) (tSort (TU i)) (tSum vA vB)
| R_inl G D i a B va vA vB : RTm G D a vA va -> RTm G D B (tSort (TU i)) vB ->
    RTm G D (tinl (kT i) a) (tSum vA vB) (tInl va)
| R_inr G D i A b vb vA vB : RTm G D b vB vb -> RTm G D A (tSort (TU i)) vA ->
    RTm G D (tinr (kT i) b) (tSum vA vB) (tInr vb)
| R_case G D i (kC : kind) A B C l r x vA vB vC vl vr vx s :
    RTm G D A (tSort (TU i)) vA -> RTm G D B (tSort (TU i)) vB ->
    RTm (evar (tsum (kT i) A B) (kT i) :: G) (tSum vA vB :: D) C (tSort s) vC ->
    RTm (evar A (kT i) :: G) (vA :: D) l (tsubst sinl vC) vl ->
    RTm (evar B (kT i) :: G) (vB :: D) r (tsubst sinr vC) vr ->
    RTm G D x (tSum vA vB) vx ->
    RTm G D (tcase (kT i) kC A B C l r x) (tinst vC vx) (tCase vC vl vr vx)
| R_closed G D k A vA : RTm G D A (tSort (srt k)) vA -> RTm G D (tclosed k A) (tSort TS) (tSq (R vA))
| R_cbox G D k A a vA va : RTm G D a vA va -> RTm G D A (tSort (srt k)) vA ->
    RTm G D (tcbox a) (tSq (R vA)) (tSqI (tPair tTt va))
| R_letbox G D k A B a b vA vB va vb :
    RTm G D A (tSort (srt k)) vA ->
    RTm (evar (tclosed k A) kP :: G) (tSq (R vA) :: D) B (tSort TS) vB ->
    RTm (evar A k :: G) (vA :: D) b (tsubst bxs vB) vb ->
    RTm G D a (tSq (R vA)) va ->
    RTm G D (tletbox k kP A B a b) (tinst vB va) (tSqE (tinst vB va) (tsubst pS vb) va).

End Rel.


(** ** Soundness: readings are well-typed target terms *)

Theorem RTm_sound Cv G D t R v : RTm Cv G D t R v -> twf D -> tty D v R.
Proof.
  induction 1; intros HD.
  - apply T_var; auto.
  - eapply T_sub; eauto.
  - eapply T_coeS; [exact H1 | exact H3 | auto].
  - apply T_sort_u; exact HD.
  - pose proof (IHRTm1 HD) as HA. rewrite <- srt_kpi. eapply T_pi; [exact HA|].
    apply IHRTm2. eapply twf_cons; eauto.
  - pose proof (IHRTm1 HD) as HF. eapply T_lam; [exact HF|]. apply IHRTm2. eapply twf_cons; eauto.
  - eapply T_app; eauto.
  - apply T_top; exact HD.
  - apply T_ttS; exact HD.
  - apply T_bot; exact HD.
  - eapply T_botE; eauto.
  - eapply idT_form; eauto.
  - eapply reflT_ty; eauto.
  - pose proof (IHRTm1 HD) as HA. eapply J_ty; eauto.
    + apply IHRTm2. apply twf_Jt; exact HA.
    + apply IHRTm3. eapply twf_cons; eauto.
  - apply T_unit; exact HD.
  - apply T_tt; exact HD.
  - pose proof (IHRTm1 HD) as HA. eapply sig_form; eauto. apply IHRTm2. eapply twf_cons; eauto.
  - pose proof (IHRTm1 HD) as HA. eapply pair_ty; eauto. apply IHRTm2. eapply twf_cons; eauto.
  - eapply fst_ty; eauto.
  - eapply snd_ty; eauto.
  - apply T_sum; eauto.
  - eapply T_inl; eauto.
  - eapply T_inr; eauto.
  - pose proof (IHRTm1 HD) as HA. pose proof (IHRTm2 HD) as HB.
    assert (HS : tty D (tSum vA vB) (tSort (TU i))) by (apply T_sum; auto).
    eapply T_case; [exact HA | exact HB | | | | eauto].
    + apply IHRTm3. eapply twf_cons; eauto.
    + apply IHRTm4. eapply twf_cons; eauto.
    + apply IHRTm5. eapply twf_cons; eauto.
  - eapply sq_form; eauto.
  - eapply sqI_ty; eauto.
  - pose proof (IHRTm1 HD) as HA. eapply sqE_ty; eauto.
    + apply IHRTm2. eapply twf_cons; [exact HD | eapply sq_form; eauto].
    + apply IHRTm3. eapply twf_cons; eauto.
Qed.

Print Assumptions RTm_sound.
