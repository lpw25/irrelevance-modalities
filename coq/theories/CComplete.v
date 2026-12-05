(** * Normalisation and completeness at phase c

    Every well-typed term in a context [Γ] without [¶e] has a phase-c
    normal form at [Γ, ¶c]; judgementally equal terms have the same one;
    and terms with the same normal form are judgementally equal. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NLReProps
  CTy CNf CNfDet CNfSoundMain CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect CLRPack CLRAnti NValid CValid CFund0 CFundMain NFundMain.

(** ** The identity substitution is valid *)

Lemma VEntC_renC D r A k : wf D -> haspred D Pc ->
  isty D (ren (fun n => r (S n)) A) k -> lookup D (r 0) (ren r (wk A)) k ->
  VEntC D (fun n => tvar (r n)) (fun n => tvar (r n)) A k.
Proof.
  intros Hw Hp HA L. unfold wk in L. rewrite ren_ren in L.
  destruct (packability _ _ _ Hp HA) as [P X].
  assert (E : subst (shift (fun n => tvar (r n))) A = ren (fun n => r (S n)) A)
    by (rewrite ren_as_subst; reflexivity).
  exists P. rewrite E. split; [exact X|]. split; [exact (LRC_tyrefl _ _ _ _ X)|].
  apply (LRC_tmrefl _ _ _ _ X). exact (LRC_var _ _ _ _ X _ L).
Qed.

(** A renaming of the crisp variables of [G] into [D] is a renaming of
    [♭::G], when [G] does not prove [¶c]. *)
Lemma wren_flat_crisp D r G : wf D -> hasp G Pc = false ->
  (forall n A k, clookup G n A k -> clookup D (r n) (ren r A) k) -> wren D r (elock Mflat :: G).
Proof.
  intros Hw Hn Hc. repeat split; [exact Hw | | |].
  - intros n A k Hl. inversion Hl; subst.
    match goal with H : clookup G _ _ _ |- _ => exact (clookup_lookup _ _ _ _ (Hc _ _ _ H)) end.
  - intros P HP. exfalso. exact (hasp_false_haspred _ _ Hn (haspred_lock_inv _ _ _ HP)).
  - intros n A k Hl. inversion Hl; subst.
    + match goal with H : clookup G _ _ _ |- _ => exact (Hc _ _ _ H) end.
    + exfalso. match goal with H : haspred (elock Mflat :: G) Pc |- _ =>
        exact (hasp_false_haspred _ _ Hn (haspred_lock_inv _ _ _ H)) end.
Qed.

Lemma VSubEqC_ren_both D : wf D -> haspred D Pc -> forall G, wf G ->
  (forall r, wren D r G -> VSubEqC D (fun n => tvar (r n)) (fun n => tvar (r n)) G) /\
  (forall r, hasp G Pc = false -> (forall n A k, clookup G n A k -> clookup D (r n) (ren r A) k) ->
     VSubEqCr D (fun n => tvar (r n)) (fun n => tvar (r n)) G).
Proof.
  intros Hw Hp. induction G as [|[A k|Q|A k|[|]] G IH]; intros HG; split; intros r; cbn.
  - intros _. exact I.
  - intros _ _. exact I.
  - (* evar *) intros w. destruct (wf_inv_var _ _ _ HG) as [HG' HA].
    pose proof (wren_shift _ _ _ _ _ w) as w'. split; [exact (proj1 (IH HG') _ w')|].
    apply (VEntC_renC _ _ _ _ Hw Hp (ren_isty _ _ _ _ _ HA w')).
    destruct w as (_ & Hl & _). exact (Hl 0 (wk A) k (look_here A k G)).
  - intros Hn Hc. destruct (wf_inv_var _ _ _ HG) as [HG' HA].
    apply (proj2 (IH HG')); [exact Hn|]. intros n B k' Hl.
    specialize (Hc (S n) (wk B) k' (cl_there _ _ _ _ _ _ Hl)). unfold wk in Hc. rewrite ren_ren in Hc. exact Hc.
  - (* restriction *) intros w. split; [exact (proj1 (IH (wf_inv_restr _ _ HG)) _ (wren_unrestr _ _ _ _ w)) |].
    destruct w as (_ & _ & Hq & _). apply Hq. constructor.
  - intros Hn. exfalso. destruct Q; discriminate.
  - (* crisp *) intros w. destruct (wf_inv_crisp _ _ _ HG) as [HG' HA].
    pose proof (wren_cshift _ _ _ _ _ w) as w'. split; [exact (proj1 (IH HG') _ w')|].
    apply (VEntC_renC _ _ _ _ Hw Hp (ren_isty _ _ _ _ _ (isty_flat_out _ _ _ HA) w')).
    destruct w as (_ & Hl & _). exact (Hl 0 (wk A) k (look_chere A k G)).
  - intros Hn Hc. destruct (wf_inv_crisp _ _ _ HG) as [HG' HA].
    assert (Hc' : forall n B k', clookup G n B k' -> clookup D (r (S n)) (ren (fun n => r (S n)) B) k').
    { intros n B k' Hl. specialize (Hc (S n) (wk B) k' (cl_cthere _ _ _ _ _ _ Hl)).
      unfold wk in Hc. rewrite ren_ren in Hc. exact Hc. }
    split; [exact (proj2 (IH HG') _ Hn Hc')|].
    apply (VEntC_renC _ _ _ _ Hw Hp).
    + exact (ren_isty _ _ _ _ _ HA (wren_flat_crisp _ _ _ Hw Hn Hc')).
    + exact (clookup_lookup _ _ _ _ (Hc 0 (wk A) k (cl_here A k G))).
  - (* ♭-lock *) intros w. pose proof (wf_inv_lock _ _ HG) as HG'.
    destruct (hasp G Pc) eqn:E.
    + exact (proj1 (IH HG') _ (wren_unlock Mflat _ _ _ (fun _ => proj1 (hasp_haspred _ _) E) w)).
    + apply (proj2 (IH HG')); [reflexivity|]. intros n B k' Hl. destruct w as (_ & _ & _ & Hc).
      exact (Hc _ _ _ (cl_flat _ _ _ _ Hl)).
  - intros Hn Hc. exact (proj2 (IH (wf_inv_lock _ _ HG)) _ Hn (fun n B k' Hl => Hc _ _ _ (cl_flat _ _ _ _ Hl))).
  - (* ♯-lock *) intros w. exact (proj1 (IH (wf_inv_lock _ _ HG)) _ (wren_unlock Msharp _ _ _ (fun E => ltac:(discriminate)) w)).
  - intros Hn Hc. apply (proj1 (IH (wf_inv_lock _ _ HG))). repeat split; [exact Hw | | |].
    + intros n B k' Hl. exact (clookup_lookup _ _ _ _ (Hc _ _ _ (cl_sharp _ _ _ _ Hl))).
    + intros P HP. exfalso. exact (hasp_false_haspred _ _ Hn HP).
    + intros n B k' Hl. exact (Hc _ _ _ (cl_sharp _ _ _ _ (clookup_lookup _ _ _ _ Hl))).
Qed.

Lemma VSubEqC_ren D r G : wf D -> haspred D Pc -> wf G -> wren D r G ->
  VSubEqC D (fun n => tvar (r n)) (fun n => tvar (r n)) G.
Proof. intros Hw Hp HG w. exact (proj1 (VSubEqC_ren_both D Hw Hp G HG) r w). Qed.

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
  intros Ht Hu Nt Nu. apply eq_contracted_adm; [exact Ht | exact Hu|].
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
