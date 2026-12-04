(** * Normalisation and completeness at phase c

    Every well-typed term in a context [Γ] without [¶e] has a phase-c
    normal form at [Γ, ¶c]; judgementally equal terms have the same one;
    and terms with the same normal form are judgementally equal. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NLReProps
  CTy CNf CNfDet CNfSoundMain CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti CValid CFund0 CFundMain.

(** ** The identity substitution is valid *)

Lemma VSubEqC_ren D r G : wf D -> haspred D Pc -> wf G -> wren D r G ->
  VSubEqC D (fun n => tvar (r n)) (fun n => tvar (r n)) G.
Proof.
  intros Hw Hp. revert r. induction G as [|[A k|Q] G IH]; intros r HG w; cbn.
  - exact I.
  - destruct (wf_inv_var _ _ _ HG) as [HG' HA].
    pose proof (wren_shift _ _ _ _ _ w) as w'.
    split; [exact (IH _ HG' w')|].
    assert (L : lookup D (r 0) (subst (fun n => tvar (r (S n))) A) k).
    { destruct w as (_ & Hl & _). pose proof (Hl 0 (wk A) k (look_here A k G)) as L.
      unfold wk in L. rewrite ren_ren, ren_as_subst in L. exact L. }
    assert (HA' : isty D (subst (fun n => tvar (r (S n))) A) k).
    { rewrite <- ren_as_subst. exact (ren_isty _ _ _ _ _ HA w'). }
    destruct (packability _ _ _ Hp HA') as [P X].
    exists P. split; [exact X|]. split; [exact (LRC_tyrefl _ _ _ _ X)|].
    apply (LRC_tmrefl _ _ _ _ X). exact (LRC_var _ _ _ _ X _ L).
  - split; [exact (IH _ (wf_inv_restr _ _ HG) (wren_unrestr _ _ _ _ w)) |].
    destruct w as (_ & _ & Hq). apply Hq. constructor.
Qed.

Lemma VSubEqC_idc G : wf G -> VSubEqC (erestr Pc :: G) tvar tvar G.
Proof.
  intros Hw. exact (VSubEqC_ren (erestr Pc :: G) (fun n => n) G (wf_restr _ _ Hw) (hp_here _ _) Hw (wren_wkr _ _ Hw)).
Qed.

(** ** Reducibility at [Γ, ¶c] *)

Theorem reducibleC G t u A k : ~ haspred G Pe -> tmeq G t u A k ->
  exists P, LRC (erestr Pc :: G) A k P /\ pTmEq P t u.
Proof.
  intros Hn H. pose proof (tmeq_wf _ _ _ _ _ H) as Hw.
  destruct (proj2 (proj2 (proj2 (proj2 fundamentalC))) _ _ _ _ _ H Hn _ _ _ (wf_restr _ _ Hw) (hp_here _ _)
              (VSubEqC_idc _ Hw)) as [P (X & _ & E)].
  rewrite !subst_id in X. rewrite !subst_id in E. exists P. split; assumption.
Qed.

Theorem normalise_c G t A k : ~ haspred G Pe -> typ G t A k -> exists v, nfC (erestr Pc :: G) t A k v.
Proof.
  intros Hn Ht. destruct (reducibleC _ _ _ _ _ Hn (eq_refl' _ _ _ _ Ht)) as [P (X & H)].
  destruct (LRC_esc_eq _ _ _ _ X _ _ H) as [v [Hv _]]. exists v. exact Hv.
Qed.

Theorem complete_c G t u A k : ~ haspred G Pe -> tmeq G t u A k ->
  exists v, nfC (erestr Pc :: G) t A k v /\ nfC (erestr Pc :: G) u A k v.
Proof.
  intros Hn H. destruct (reducibleC _ _ _ _ _ Hn H) as [P (X & HP)].
  exact (LRC_esc_eq _ _ _ _ X _ _ HP).
Qed.

(** Soundness: terms with a common normal form are equal. *)
Theorem sound_c G t u A k v : typ G t A k -> typ G u A k ->
  nfC (erestr Pc :: G) t A k v -> nfC (erestr Pc :: G) u A k v -> tmeq G t u A k.
Proof.
  intros Ht Hu Nt Nu. apply eq_contracted; [exact Ht | exact Hu|].
  exact (proj1 nfC_sound _ _ _ _ _ Nt (hp_here _ _) _ _ Nu (samecls_refl _)).
Qed.

(** Hence: equality at [Γ] without [¶e] is equality of normal forms. *)
Theorem conv_iff_nf_c G t u A k v : ~ haspred G Pe -> nfC (erestr Pc :: G) t A k v ->
  typ G t A k -> typ G u A k ->
  (tmeq G t u A k <-> nfC (erestr Pc :: G) u A k v).
Proof.
  intros Hn Nt Ht Hu. split.
  - intros H. destruct (complete_c _ _ _ _ _ Hn H) as [v' [Nt' Nu']].
    pose proof (proj1 nfC_det _ _ _ _ _ Nt _ _ Nt' (samecls_refl _)) as <-. exact Nu'.
  - intros Nu. exact (sound_c _ _ _ _ _ _ Ht Hu Nt Nu).
Qed.
