(** * Normalisation at phase c: the fundamental lemma.

    Every term typed in a context without [¶e] is valid at phase c, so its
    closing instances are reducible: they have weak-head normal forms at
    phase c, hereditarily through the relevant structure. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing Sound NSubst NRen NRed NDecl NCode NLRe NLReProps NLReWk
  NLReConv NLReLevel NValid NFund0 NFund1 NFund3 NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgPack NLRgSum
  NCValid NCFund1 NCAux NCPi NCFall NCSig NCMisc NCMod NCExt NCSum NCId NCLetbox.

(** [box_e]: at phase c the open pack of [○_e] asks nothing of the
    contents, which live under [¶e]. *)
Lemma v_box_e G a A k : typ (erestr Pe :: G) a A k -> VT G (tbox Pe a) (topen Pe k A) k.
Proof.
  intros Ta. vstart. cbn [subst].
  pose proof (VS_restr _ _ _ _ Pe Hp V) as Vr.
  destruct (VS_typ _ _ _ _ _ _ _ Ta Hw Hp Vr) as (Ta1 & Ta2 & Ta12 & _).
  pose proof (ty_box _ Pe _ _ _ (ty_wkr _ Pe _ _ _ Ta1)) as T1.
  pose proof (ty_box _ Pe _ _ _ (ty_wkr _ Pe _ _ _ Ta2)) as T2.
  pose proof (cong_box _ Pe _ _ _ _ (eq_wkr _ Pe _ _ _ _ Ta12)) as T12.
  destruct (notP_dec k) as [Hk|Hk].
  2: { subst k. destruct (LRgl_exists (ph:=phc) (fi:=False) (rank kP) _ _ _ (le_n _) Hw Hp
                            (typ_isty_e _ _ _ _ Hp T1)) as [P0 X0].
       exists P0. split; [exact X0 | exact (prop_tmeq0 _ _ _ _ _ _ X0 T1 T2 T12)]. }
  destruct (LRgl_exists (ph:=phc) (fi:=False) (rank k) _ _ _ (le_n _) Hw Hp (typ_isty_e _ _ _ _ Hp Ta1)) as [PA XA].
  exists (openPackg phc D (topen Pe k (subst s A)) k PA k Pe (subst s A)). split; [apply open_pack; assumption|].
  cbn. splits; [exact T1 | exact T2 | exact T12 |]. intros _.
  splits; [exists (tbox Pe (subst s a)); split; [apply redTm0_refl; exact T1 | exact I]
          | exists (tbox Pe (subst s' a)); split; [apply redTm0_refl; exact T2 | exact I] |].
  intros HP. discriminate HP.
Qed.

Ltac spec_nope := repeat match goal with
  | H : nope ?G -> _ |- _ => specialize (H ltac:(cbn [nope]; assumption))
  end.

Ltac vcode := intros; eapply v_codeform; [econstructor; eassumption | exact I | intros; exact I].

Theorem fundamental_c :
  (forall G, wf G -> True) /\
  (forall G A k, isty G A k -> True) /\
  (forall G t A k, typ G t A k -> nope G -> VT G t A k) /\
  (forall G A B k, tyeq G A B k -> True) /\
  (forall G t u A k, tmeq G t u A k -> True).
Proof.
  apply igtt_mut; try (intros; exact I).
  - (* ty_var *) intros. apply v_var; assumption.
  - (* ty_conv *) intros. spec_nope. eapply v_conv; eassumption.
  - (* ty_wk *) intros. spec_nope. apply v_wk; assumption.
  - (* ty_wkr *) intros G P t A k _ IH N. destruct P; [| contradiction]. spec_nope. apply v_wkr; assumption.
  - (* ty_discharge *) intros G P t A k HP _ IH N. destruct P.
    + spec_nope. eapply v_discharge; eassumption.
    + exfalso. exact (nope_haspred _ N HP).
  - (* ty_typeform *) vcode.
  - (* ty_ghostform *) vcode.
  - (* ty_propform *) vcode.
  - (* ty_cumulT *) intros. spec_nope. eapply v_cumul; [apply ty_cumulT; eassumption | eassumption].
  - (* ty_cumulG *) intros. spec_nope. eapply v_cumul; [apply ty_cumulG; eassumption | eassumption].
  - (* ty_liftT *) intros. spec_nope. eapply v_lift; [| eassumption]. cbn. lia.
  - (* ty_liftG *) intros. spec_nope. eapply v_lift; [| eassumption]. cbn. lia.
  - (* ty_lowerT *) intros. spec_nope. eapply v_lower; [| eassumption | eassumption]. cbn. lia.
  - (* ty_lowerG *) intros. spec_nope. eapply v_lower; [| eassumption | eassumption]. cbn. lia.
  - (* ty_piform *) vcode.
  - (* ty_lam *) intros. spec_nope. apply v_lam; assumption.
  - (* ty_app *) intros. spec_nope. eapply v_app; eassumption.
  - (* ty_unitform *) vcode.
  - (* ty_star *) intros. apply v_prop, ty_star; assumption.
  - (* ty_emptyform *) vcode.
  - (* ty_exfalso *) intros. apply v_exfalso; assumption.
  - (* ty_idform *) vcode.
  - (* ty_refl *) intros. spec_nope. apply v_refl; assumption.
  - (* ty_J *) intros. spec_nope. apply v_J; assumption.
  - (* ty_Hc *) intros. spec_nope. apply v_H; try assumption. apply ty_Hc; assumption.
  - (* ty_He *) intros. spec_nope. apply v_H; try assumption. apply ty_He; assumption.
  - (* ty_openform *) vcode.
  - (* ty_box *) intros G P a A k Ta IH N. destruct P.
    + spec_nope. apply v_box; assumption.
    + apply v_box_e; assumption.
  - (* ty_unbox *) intros G P a A k Ta IH HP HA _ N. destruct P.
    + spec_nope. apply v_unbox; [reflexivity | assumption ..].
    + exfalso. exact (nope_haspred _ N HP).
  - (* ty_closedform *) vcode.
  - (* ty_cbox *) intros. spec_nope. apply v_cbox; assumption.
  - (* ty_letbox *) intros. spec_nope. eapply v_letbox; eassumption.
  - (* ty_extform *) vcode.
  - (* ty_inS *) intros. spec_nope. apply v_inS; assumption.
  - (* ty_outS *) intros G P A a b k Ta IHa Tb IHb HA _ N. destruct P.
    + spec_nope. cbn [kpred] in Ta. apply v_outS_c; assumption.
    + spec_nope. apply v_outS_e; assumption.
  - (* ty_dummy *) intros G B i HP _ _ N. exfalso. exact (nope_haspred _ N HP).
  - (* ty_fallform *) vcode.
  - (* ty_Lam *) intros. spec_nope. apply v_Lam; assumption.
  - (* ty_inst *) intros. spec_nope. eapply v_inst; eassumption.
  - (* ty_unitTform *) vcode.
  - (* ty_starT *) intros. apply v_starT; assumption.
  - (* ty_sigform *) vcode.
  - (* ty_pair *) intros. spec_nope. apply v_pair; assumption.
  - (* ty_fst *) intros. spec_nope. eapply v_fst; eassumption.
  - (* ty_snd *) intros. spec_nope. eapply v_snd; eassumption.
  - (* ty_sumform *) vcode.
  - (* ty_inl *) intros. spec_nope. apply v_inl; assumption.
  - (* ty_inr *) intros. spec_nope. apply v_inr; assumption.
  - (* ty_case *) intros. spec_nope. apply v_case; assumption.
  - (* ty_subst *) intros. spec_nope. eapply v_subst; eassumption.
Qed.

(** ** Normalisation *)

(** Reducible terms of relevant or ghost sorts have weak-head normal forms. *)
Lemma LRg_hasnf ph fi l rec G A k P : LRg ph fi l rec G A k P -> notP k -> forall t, pTm P t -> hasnfg ph t.
Proof.
  induction 1; intros Hk t Ht.
  1: destruct Hk.
  12: exact (IHLRg Hk t (PE_tm2 _ _ _ E Ht)).
  all: cbn in Ht; destruct Ht as [_ Ht]; specialize (Ht Hk); unfold wnfg, redTmg in Ht.
  all: repeat match goal with
              | H : _ /\ _ |- _ => destruct H
              | H : exists _, _ |- _ => destruct H
              | H : _ \/ _ |- _ => destruct H
              end; subst.
  all: first [ assumption
             | match goal with
               | H : reds _ ?t ?w, N : neutral _ ?w |- hasnfg _ ?t => exists w; split; [exact H | exact (proj1 N)]
               | H : reds _ ?t ?w, N : whnf _ ?w |- hasnfg _ ?t => exists w; split; [exact H | exact N]
               | H : reds _ ?t ?w |- hasnfg _ ?t => exists w; split; [exact H | exact I]
               end ].
Qed.

Lemma ne_var n : neutral phc (tvar n).
Proof. split; [exact I | intros H; exact H]. Qed.

(** The renaming substitutions are valid. *)
Lemma VS_ren G : forall D r, wren D r G -> haspred D Pe ->
  VS D (fun n => tvar (r n)) (fun n => tvar (r n)) G.
Proof.
  induction G as [|[A k|Q] G IH]; intros D r w Hp; cbn.
  - exact I.
  - split; [exact (IH _ _ (wren_shift _ _ _ _ _ w) Hp)|].
    pose proof (proj1 w) as Hw.
    assert (T : typ D (tvar (r 0)) (ren r (wk A)) k) by (apply ty_var; [exact Hw | apply (proj1 (proj2 w)); constructor]).
    rewrite ren_wk_shift, ren_as_subst in T.
    destruct (LRgl_exists (ph:=phc) (fi:=False) (rank k) _ _ _ (le_n _) Hw Hp (typ_isty_e _ _ _ _ Hp T)) as [P X].
    exists P. split; [exact X|].
    exact (proj2 (LRgl_reflect _ _ _ _ _ X) _ _ T T (ne_var _) (ne_var _) (eq_refl' _ _ _ _ T)).
  - split; [exact (IH _ _ (wren_unrestr _ _ _ _ w) Hp) | exact (proj2 (proj2 w) Q (hp_here _ _))].
Qed.

(** Every term typed without [¶e], at a relevant or ghost sort, has a
    weak-head normal form at phase c. *)
Theorem normalisation_c G t A k : typ G t A k -> nope G -> notP k -> hasnfg phc t.
Proof.
  intros Ht N Hk. pose proof (typ_wf _ _ _ _ Ht) as Hw.
  pose proof (wf_restr _ Pe Hw) as HwD. pose proof (hp_here Pe G) as HpD.
  pose proof (VS_ren G _ _ (wren_wkr G Pe Hw) HpD) as V.
  destruct (proj1 (proj2 (proj2 fundamental_c)) _ _ _ _ Ht N _ _ _ HwD HpD V) as [P (X & H)].
  rewrite subst_var_id in H by (intros; reflexivity).
  destruct (LRgl_pTmEq_pTm _ _ _ _ _ _ _ X H) as [h _].
  apply LRgl_recg in X. exact (LRg_hasnf _ _ _ _ _ _ _ _ X Hk t h).
Qed.
