(** * The corrected normal forms are stable under well-typed renamings.

    Kripke monotonicity of normal forms, needed by any relation over
    weakenings of the world (as in layers S and C): if [v] is a normal
    form in [Γ] and [ρ : Δ → Γ] is a well-typed renaming, then [v[ρ]] is
    one in [Δ]. Also: renaming preserves [mlttS]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NRed NLRe CNf CNfAux RDExist
  RDNfL RDNfLx.

Lemma RenCtx_all G : wf G -> RenCtx G.
Proof. induction 1; cbn; repeat split; auto; intros D r Hr; eapply ren_isty; eassumption. Qed.

Lemma wren_upw A k G D r : wf (evar A k :: G) -> wren D r G ->
  wren (evar (ren r A) k :: D) (upr r) (evar A k :: G).
Proof. intros Hw Hr. exact (wren_up _ _ _ _ _ _ (RenCtx_all _ Hw) Hr eq_refl). Qed.

Lemma wren_Jctxw G A k D r : wf (Jctx G A k) -> wren D r G ->
  wren (Jctx D (ren r A) k) (upr_n 3 r) (Jctx G A k).
Proof. intros Hw Hr. exact (wren_Jctx _ _ _ _ _ (RenCtx_all _ Hw) Hr). Qed.

Lemma baseL_ren r A : baseL A -> baseL (ren r A).
Proof. destruct A; cbn; tauto. Qed.

Lemma mlttS_ren r t : mlttS t -> mlttS (ren r t).
Proof.
  revert r; induction t; intros r H; cbn in *; try tauto;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; auto.
Qed.

Lemma wf_of_nfLx irrP G v A k : nfLx irrP G v A k -> wf G.
Proof. intros H. exact (typ_wf _ _ _ _ (nfLx_typ _ _ _ _ _ H)). Qed.

Ltac ren_rw_in H :=
  rewrite ?ren_inst1, ?ren_inst3, ?ren_reflinst, ?ren_boxinst, ?ren_sinl, ?ren_sinr in H; cbn [ren] in H.

(** The renamings of the binders of a clause. *)
Ltac mk_wrens :=
  repeat match goal with
  | Hn : nfLx _ (evar ?Y ?kY :: ?G) _ _ _, w : wren ?D ?r ?G |- _ =>
      lazymatch goal with
      | _ : wren _ (upr r) (evar Y kY :: G) |- _ => fail
      | _ => pose proof (wren_upw _ _ _ _ _ (wf_of_nfLx _ _ _ _ _ Hn) w)
      end
  | Hn : nfLx _ (Jctx ?G ?A ?kA) _ _ _, w : wren ?D ?r ?G |- _ =>
      lazymatch goal with
      | _ : wren _ (upr_n 3 r) (Jctx G A kA) |- _ => fail
      | _ => pose proof (wren_Jctxw _ _ _ _ _ (wf_of_nfLx _ _ _ _ _ Hn) w)
      end
  end.

Ltac ren_goal :=
  first
    [ assumption
    | apply baseL_ren; assumption
    | match goal with IH : forall D r, wren D r _ -> _ |- _ => eapply IH; eassumption end
    | match goal with
      | H : typ ?G _ _ _, w : wren ?D ?r ?G |- typ ?D _ _ _ =>
          let HH := fresh in pose proof (ren_typ _ _ _ _ _ _ H w) as HH; ren_rw_in HH; exact HH
      | H : tyeq ?G _ _ _, w : wren ?D ?r ?G |- tyeq ?D _ _ _ =>
          let HH := fresh in pose proof (ren_tyeq _ _ _ _ _ _ H w) as HH; ren_rw_in HH; exact HH
      end
    | match goal with w : wren ?D _ _ |- wf ?D => exact (wren_wf _ _ _ w) end
    | match goal with w : wren _ _ _, L : lookup _ _ _ _ |- lookup _ _ _ _ => exact (proj1 (proj2 w) _ _ _ L) end ].

Theorem nfLx_ren irrP :
  (forall G v A k, nfLx irrP G v A k -> forall D r, wren D r G -> nfLx irrP D (ren r v) (ren r A) k) /\
  (forall G n T k, neLx irrP G n T k -> forall D r, wren D r G -> neLx irrP D (ren r n) (ren r T) k).
Proof.
  apply nfLx_ind2; intros; cbn [ren] in *; mk_wrens.
  - eapply nfLx_sort; ren_goal.
  - eapply nfLx_cpi; ren_goal.
  - eapply nfLx_csig; ren_goal.
  - eapply nfLx_csum; ren_goal.
  - eapply nfLx_cid; ren_goal.
  - eapply nfLx_cunit; ren_goal.
  - eapply nfLx_cempty; ren_goal.
  - eapply nfLx_cunitT; ren_goal.
  - eapply nfLx_cclosed; ren_goal.
  - eapply nfLx_lam; ren_goal.
  - eapply nfLx_pair; ren_goal.
  - eapply nfLx_starT; ren_goal.
  - eapply nfLx_star; ren_goal.
  - eapply nfLx_inl; ren_goal.
  - eapply nfLx_inr; ren_goal.
  - eapply nfLx_refl; ren_goal.
  - eapply nfLx_cbox; ren_goal.
  - (* the switch *)
    eapply nfLx_ne; [ren_goal | ren_goal | | ren_goal].
    match goal with C : cumL _ _ _ _ _, w : wren _ _ _ |- _ =>
      destruct C as [S [[j E] | (i & j' & Hij & E1 & E2)]] end.
    + split; [exact S | left; exists j; exact (ren_tyeq _ _ _ _ _ _ E ltac:(eassumption))].
    + split; [exact S | right; exists i, j'; split; [exact Hij | split]].
      * exact (ren_tyeq _ _ _ _ _ _ E1 ltac:(eassumption)).
      * exact (ren_tyeq _ _ _ _ _ _ E2 ltac:(eassumption)).
  - eapply nfLx_prf; ren_goal.
  - eapply neLx_var; ren_goal.
  - eapply neLx_app; ren_goal.
  - eapply neLx_fst; ren_goal.
  - eapply neLx_snd; ren_goal.
  - eapply neLx_case; ren_goal.
  - eapply neLx_J; ren_goal.
  - eapply neLx_exfalso; ren_goal.
  - eapply neLx_letbox; ren_goal.
Qed.

Print Assumptions nfLx_ren.
