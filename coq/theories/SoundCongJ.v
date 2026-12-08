(** * Soundness of the congruence rule for [J]. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul.

#[local] Hint Extern 1 (twf _) => tw : core.

(** ** Tools *)

Lemma seqs_nil s s' Γ : seqs s s' Γ [].
Proof. intros [|n] A E'; discriminate. Qed.

Lemma tty_eqT G t T T' : tty G t T -> T = T' -> tty G t T'.
Proof. intros H <-. exact H. Qed.

Lemma teq_eqR G t u u' T : teq G t u T -> u = u' -> teq G t u' T.
Proof. intros H <-. exact H. Qed.

(** Context conversion for equalities. *)
Lemma ctx_conv1_eq G X X' s t u T : twf (X' :: G) -> tty G X' (tSort s) -> teq G X' X (tSort s) ->
  teq (X :: G) t u T -> teq (X' :: G) t u T.
Proof.
  intros HG HX Q H. assert (Hs : sbs tV (X' :: G) (X :: G)).
  { intros [|n] Y E'; cbn in E'; rewrite tsubst_id.
    - injection E' as <-. eapply T_conv; [apply T_var; [exact HG | reflexivity] | eapply E_wk'; [exact Q | exact HX | reflexivity]].
    - destruct (tnth G n) eqn:En; cbn in E'; [| discriminate]. injection E' as <-.
      apply T_var; [exact HG | cbn; rewrite En; reflexivity]. }
  pose proof (subst_eq _ _ _ _ _ _ HG Hs H) as H'. rewrite !tsubst_id in H'. exact H'.
Qed.

(** The substitution of [reflinst] in the erased layer. *)
Lemma sbs_reflsub Γ kA EA : twf Γ -> tty Γ EA (codeTy kA) ->
  sbs (reflsub kA) (Ele kA EA :: Γ)
    (Ele (kT (lvl kA)) (idE kA (twk (twk EA)) (tV 1) (tV 0)) :: Ele kA (twk EA) :: Ele kA EA :: Γ).
Proof.
  intros HG HA. pose proof (ji_G1 _ _ _ HG HA) as G1. pose proof (ji_A1 _ _ _ HG HA) as A1.
  assert (Hv : tty (Ele kA EA :: Γ) (tV 0) (Ele kA (twk EA))) by (eapply T_var'; [exact G1 | sj]).
  unfold reflsub. apply sbs_scons; [exact G1 | apply sbs_scons; [exact G1 | apply sbs_scons; [exact G1 | apply (sbs_ren S); [exact G1 | apply rok_wk] |] |] |].
  - eapply tty_eqT; [exact Hv |]. rewrite Ele_sub. f_equal. unfold twk. rewrite tren_as_tsubst. reflexivity.
  - eapply tty_eqT; [exact Hv |]. rewrite Ele_sub. f_equal. unfold twk. rewrite tsubst_tren, tren_as_tsubst.
    apply tsubst_ext. intros; reflexivity.
  - eapply T_conv; [apply (ty_refl_E _ kA (twk EA) (tV 0)); [exact G1 | exact A1 | exact Hv] |].
    eapply teq_eqR; [apply E_sym, eq_Ele_idE; [exact G1 | exact A1 | exact Hv | exact Hv] |].
    rewrite Ele_sub, idE_sub. cbn [tsubst scons]. f_equal. f_equal. unfold twk. rewrite tren_tren, tsubst_tren, tren_as_tsubst.
    apply tsubst_ext. intros; reflexivity.
Qed.

(** Congruence for the motive as a triple abstraction. *)
Lemma ji_f_eq Γ kA kB EA EB EB' : twf Γ -> tty Γ EA (codeTy kA) ->
  teq (Ele (kT (lvl kA)) (idE kA (twk (twk EA)) (tV 1) (tV 0)) :: Ele kA (twk EA) :: Ele kA EA :: Γ) EB EB' (codeTy kB) ->
  teq Γ (tLam (tLam (tLam EB))) (tLam (tLam (tLam EB'))) (FT kA kB EA).
Proof.
  intros HG HA Q. unfold FT.
  eapply C_lam; [apply ty_Ele; [exact HG | exact HA] |].
  eapply C_lam; [apply ty_Ele; [exact (ji_G1 _ _ _ HG HA) | exact (ji_A1 _ _ _ HG HA)] |].
  eapply C_lam; [exact (ji_Id _ _ _ HG HA) |].
  eapply ctx_conv1_eq; [exact (ji_G3 _ _ _ HG HA) | exact (ji_Id _ _ _ HG HA) | | exact Q].
  apply E_sym, eq_Ele_idE; [exact (ji_G2 _ _ _ HG HA) | exact (ji_A2 _ _ _ HG HA) | exact (ji_x _ _ _ HG HA) | exact (ji_y _ _ _ HG HA)].
Qed.

(** The type of the body of the erased [g]. *)
Lemma ji_gT Γ kA kB EA EB : twf Γ -> tty Γ EA (codeTy kA) ->
  tty (Ele (kT (lvl kA)) (idE kA (twk (twk EA)) (tV 1) (tV 0)) :: Ele kA (twk EA) :: Ele kA EA :: Γ) EB (codeTy kB) ->
  teq (Ele kA EA :: Γ) (Ele kB (tsubst (reflsub kA) EB))
      (Ele kB (tApp3 (twk (tLam (tLam (tLam EB)))) (tV 0) (tV 0) (tInl (REFL kA)))) (tSort (TU (lvl kB))).
Proof.
  intros HG HA HB. pose proof (ji_G1 _ _ _ HG HA) as G1. apply eq_Ele; [exact G1 |]. apply E_sym.
  replace (tsubst (reflsub kA) EB) with (tinst3 (tren (upr (upr (upr S))) EB) (tV 0) (tV 0) (tInl (REFL kA))).
  - apply (ji_beta Γ kA kB EA EB HG HA HB); [exact G1 | apply rok_wk | eapply T_var'; [exact G1 | sj] | eapply T_var'; [exact G1 | sj] |].
    apply ty_refl_E; [exact G1 | eapply ty_wkcode; [exact HA | apply ty_Ele; auto] | eapply T_var'; [exact G1 | sj]].
  - unfold tinst3, reflsub. rewrite tsubst_tren. apply tsubst_ext. intros [|[|[|n]]]; reflexivity.
Qed.

Lemma ty_app3gen kA kB : tty (DE kA kB) (tApp3 (tV 4) (tV 2) (tV 1) (tV 0)) (codeTy kB).
Proof.
  pose proof (wfDE kA kB) as H6.
  apply (ty_motE kA kB (DE kA kB) 4 (tV 5)); [exact H6 | sj | eapply T_var'; [exact H6 | sj] ..].
Qed.

(** ** Congruence of the generic instances *)

Section JCong.
  Context (kA kB : kind) (Γ : list ttm) (X f f' g g' a a' b b' e e' : ttm) (HG : twf Γ) (HX : tty Γ X (codeTy kA))
    (Hf : tty Γ f (FT kA kB X)) (Hf' : tty Γ f' (FT kA kB X)) (Hg : tty Γ g (GT kA kB X f)) (Hg' : tty Γ g' (GT kA kB X f'))
    (Ha : tty Γ a (Ele kA X)) (Ha' : tty Γ a' (Ele kA X)) (Hb : tty Γ b (Ele kA X)) (Hb' : tty Γ b' (Ele kA X))
    (He : tty Γ e (EIdTy kA X a b)) (He' : tty Γ e' (EIdTy kA X a' b'))
    (Qf : teq Γ f f' (FT kA kB X)) (Qg : teq Γ g g' (GT kA kB X f)) (Qa : teq Γ a a' (Ele kA X))
    (Qb : teq Γ b b' (Ele kA X)) (Qe : teq Γ e e' (EIdTy kA X a b)).

  Lemma seqs_DE : seqs (sl [e; b; a; g; f; X]) (sl [e'; b'; a'; g'; f'; X]) Γ (DE kA kB).
  Proof.
    unfold DE, FT, GT in *. repeat apply seqs_scons; try apply seqs_nil; sj; first [assumption | apply E_refl; assumption].
  Qed.

  Lemma JE_cong : teq Γ (JE kA kB f g a b e) (JE kA kB f' g' a' b' e') (Ele kB (tApp3 f a b e)).
  Proof.
    rewrite (JE_sl kA kB X f g a b e), (JE_sl kA kB X f' g' a' b' e').
    pose proof (func_ty _ _ _ _ _ _ HG (sbs_DE kA kB Γ X f g a b HG HX Hf Hg Ha Hb e He)
                  (sbs_DE kA kB Γ X f' g' a' b' HG HX Hf' Hg' Ha' Hb' e' He') seqs_DE (ty_JEgen kA kB)) as H.
    revert H. sj. auto.
  Qed.

  Lemma app3_cong : teq Γ (tApp3 f a b e) (tApp3 f' a' b' e') (codeTy kB).
  Proof.
    pose proof (func_ty _ _ _ _ _ _ HG (sbs_DE kA kB Γ X f g a b HG HX Hf Hg Ha Hb e He)
                  (sbs_DE kA kB Γ X f' g' a' b' HG HX Hf' Hg' Ha' Hb' e' He') seqs_DE (ty_app3gen kA kB)) as H.
    revert H. sj. auto.
  Qed.

  Context (ca ca' h h' : ttm) (Hca : tty Γ ca (Elc kA X a)) (Hca' : tty Γ ca' (Elc kA X a'))
    (Hh : tty Γ h (HT kA kB X f g)) (Hh' : tty Γ h' (HT kA kB X f' g'))
    (Qca : teq Γ ca ca' (Elc kA X a)) (Qh : teq Γ h h' (HT kA kB X f g)).

  Lemma seqs_DC : seqs (sl [h; ca; e; b; a; g; f; X]) (sl [h'; ca'; e'; b'; a'; g'; f'; X]) Γ (DC kA kB).
  Proof.
    unfold DC. apply seqs_scons; [apply seqs_scons; [exact seqs_DE |] |]; unfold HT in *; sj; assumption.
  Qed.

  Lemma JC_cong : teq Γ (JC kA kB f g a b e ca h) (JC kA kB f' g' a' b' e' ca' h')
    (Elc kB (tApp3 f a b e) (JE kA kB f g a b e)).
  Proof.
    rewrite (JC_sl kA kB X f g a b ca h e), (JC_sl kA kB X f' g' a' b' ca' h' e').
    pose proof (func_ty _ _ _ _ _ _ HG (sbs_DC kA kB Γ X f g a b ca h HG HX Hf Hg Ha Hb Hca Hh e He)
                  (sbs_DC kA kB Γ X f' g' a' b' ca' h' HG HX Hf' Hg' Ha' Hb' Hca' Hh' e' He') seqs_DC (ty_JCgen kA kB)) as H.
    revert H. sj. auto.
  Qed.
End JCong.

(** The type of the body of the contracted [h], as in [J_C_h]. *)
Lemma J_C_hT G A B d kA kB : twf (ctxE G) -> twf (ctxC (evar A kA :: G)) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (Jctx G A kA)) (E B) (codeTy kB) -> tty (ctxE (evar A kA :: G)) (E d) (Ele kB (E (reflinst kA B))) ->
  teq (Elc kA (twk (Ec A)) (tV 0) :: Ele kA (Ec A) :: ctxC G) (Elc kB (Ec (reflinst kA B)) (Ec d))
    (Elc kB (tApp3 (twk (twk (tren ece (tLam (tLam (tLam (E B))))))) (tV 1) (tV 1) (tInl (REFL kA)))
            (tApp (twk (twk (tren ece (tLam (E d))))) (tV 1))) (tSort (TU (lvl kB))).
Proof.
  intros HGE HGC1 HA HB Hd.
  pose proof (proj1 (twf_inv _ _ HGC1)) as HG1. pose proof (proj1 (twf_inv _ _ HG1)) as HG. cbn [ctxC] in HGC1, HG1, HG.
  rewrite ctxE_Jctx in HB. cbn [ctxE] in Hd. rewrite E_reflinst in Hd.
  assert (HcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
  set (D2 := Elc kA (twk (Ec A)) (tV 0) :: Ele kA (Ec A) :: ctxC G).
  assert (Hr2 : rok (fun n => S (S (ece n))) (ctxE G) D2).
  { exact (rok_comp ece (fun m => S (S m)) _ _ _ (rok_ece G) (rok_comp S S _ _ _ (rok_wk _ _) (rok_wk _ _))). }
  apply eq_Elc; [exact HGC1 | |].
  - apply E_sym. unfold twk. rewrite !tren_tren.
    replace (Ec (reflinst kA B)) with (tinst3 (tren (upr (upr (upr (fun n => S (S (ece n)))))) (E B)) (tV 1) (tV 1) (tInl (REFL kA))).
    + apply (ji_beta (ctxE G) kA kB (E A) (E B) HGE HA HB (fun n => S (S (ece n))) _ (tV 1) (tV 1) (tInl (REFL kA)) HGC1 Hr2);
        [eapply T_var'; [exact HGC1 | unfold Ec; sjy] .. |].
      apply ty_refl_E; [exact HGC1 | | eapply T_var'; [exact HGC1 | unfold Ec; sjy]].
      rewrite <- (codeTy_ren (fun n => S (S (ece n)))). eapply ty_ren; [exact HGC1 | exact Hr2 | exact HA].
    + unfold Ec. rewrite E_reflinst. unfold tinst3, reflsub. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext.
      intros [|[|[|n]]]; cbn; unfold REFL; rewrite ?ifT_ren; try reflexivity; f_equal; unfold ece; lia.
  - apply E_sym. unfold twk. rewrite !tren_tren.
    replace (Ec d) with (tinst (tren (upr (fun n => S (S (ece n)))) (E d)) (tV 1)).
    2: { unfold Ec, tinst. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros [|n]; cbn; try reflexivity; f_equal; unfold ece; lia. }
    replace (Ele kB (Ec (reflinst kA B))) with (tinst (tren (upr (fun n => S (S (ece n)))) (Ele kB (tsubst (reflsub kA) (E B)))) (tV 1)).
    2: { unfold Ec, tinst. rewrite E_reflinst, ?Ele_ren, ?Ele_sub, ?Ele_ren. f_equal.
         rewrite tsubst_tren, !tren_tsubst, tsubst_tsubst. apply tsubst_ext. intros [|[|[|n]]]; cbn; unfold REFL; rewrite ?ifT_ren, ?ifT_sub, ?ifT_ren; try reflexivity; f_equal; unfold ece; lia. }
    eapply (eq_beta_ren _ (ctxE G) D2 (Ele kA (E A)) (E d) _ 1 (TU (lvl kA))); [exact HGC1 | exact Hr2 | apply ty_Ele; auto | exact Hd |].
    eapply T_var'; [exact HGC1 |]. cbn [tnth option_map D2]. unfold twk, Ec. rewrite !Ele_ren, !tren_tren. reflexivity.
Qed.

(** ** The congruence rule *)

(** Term equality without the contracted equation: the contracted [J]
    does not look at the contracted components of [b] and [e]. *)
Definition PtmeqE G a b A k : Prop := forall q, q <= ph G -> Pwfq q G ->
  Vty q G A k /\
  (tty (ctxE G) (E a) (Ele k (E A)) /\ tty (ctxE G) (E b) (Ele k (E A)) /\
   teq (ctxE G) (E a) (E b) (Ele k (E A))) /\
  (1 <= q -> tty (ctxC G) (C a) (Elc k (Ec A) (Ec a)) /\ tty (ctxC G) (C b) (Elc k (Ec A) (Ec b))).

Lemma Ptmeq_PtmeqE G a b A k : Ptmeq G a b A k -> PtmeqE G a b A k.
Proof.
  intros IH q Hq HW. destruct (IH q Hq HW) as (V & HE & HC).
  split; [exact V | split; [exact HE | intros Hq1; destruct (HC Hq1) as (? & ? & _); split; assumption]].
Qed.

Lemma sr_cong_J_gen G A A' B B' d d' a a' b b' e e' kA kB :
  Ptyeq G A A' kA -> Ptyeq (Jctx G A kA) B B' kB -> Ptmeq (evar A kA :: G) d d' (reflinst kA B) kB ->
  Ptmeq G a a' A kA -> PtmeqE G b b' A kA -> PtmeqE G e e' (tid kA A a b) (kT (lvl kA)) ->
  Ptmeq G (Syntax.tJ kA kB A B d a b e) (Syntax.tJ kA kB A' B' d' a' b' e') (inst3 B a b e) kB.
Proof.
  intros IHA IHB IHd IHa IHb IHe q Hq HW.
  destruct (IHA q Hq HW) as (VA & _ & _ & _).
  pose proof (Pwfq_ext _ _ _ _ HW VA) as W1.
  pose proof (Pwfq_Jctx q G A kA Hq HW VA) as WJ.
  destruct (IHB q Hq WJ) as (VB & VB' & EBe & _).
  destruct (IHd q Hq W1) as (_ & (Ed & Ed' & Ede) & Cds).
  destruct (IHa q Hq HW) as (_ & (Ea & Ea' & Eae) & Cas).
  destruct (IHb q Hq HW) as (_ & (Eb & Eb' & Ebe) & Cbs).
  destruct (IHe q Hq HW) as (_ & (Ee & Ee' & Eee) & Ces).
  pose proof VA as [EA _]. pose proof VB as [EB _]. pose proof VB' as [EB' _].
  pose proof HW as (HwE & HwC & _). pose proof W1 as (_ & HwC1 & _).
  (* the erased components *)
  pose proof EB as EBj. rewrite ctxE_Jctx in EBj. pose proof EB' as EBj'. rewrite ctxE_Jctx in EBj'.
  pose proof EBe as EBej. rewrite ctxE_Jctx in EBej.
  pose proof Ed as Edr. cbn [ctxE] in Edr. rewrite E_reflinst in Edr.
  pose proof Ed' as Edr'. cbn [ctxE] in Edr'. rewrite E_reflinst in Edr'.
  pose proof Ede as Eder. cbn [ctxE] in Eder. rewrite E_reflinst in Eder.
  pose proof (ji_G1 _ _ _ HwE EA) as G1.
  assert (HR : teq (Ele kA (E A) :: ctxE G) (tsubst (reflsub kA) (E B)) (tsubst (reflsub kA) (E B')) (codeTy kB)).
  { rewrite <- (codeTy_sub (reflsub kA) kB). eapply subst_eq; [exact G1 | apply sbs_reflsub; auto | exact EBej]. }
  assert (Edr'' : tty (Ele kA (E A) :: ctxE G) (E d') (Ele kB (tsubst (reflsub kA) (E B')))).
  { eapply T_conv; [exact Edr' | apply eq_Ele; [exact G1 | exact HR]]. }
  pose proof (ji_f _ _ _ _ _ HwE EA EBj) as Hf. pose proof (ji_f _ _ _ _ _ HwE EA EBj') as Hf'.
  pose proof (ji_g _ _ _ _ _ _ HwE EA EBj Edr) as Hg. pose proof (ji_g _ _ _ _ _ _ HwE EA EBj' Edr'') as Hg'.
  pose proof (ji_f_eq _ _ _ _ _ _ HwE EA EBej) as Qf.
  assert (Qg : teq (ctxE G) (tLam (E d)) (tLam (E d')) (GT kA kB (E A) (tLam (tLam (tLam (E B)))))).
  { unfold GT. eapply C_lam; [apply ty_Ele; [exact HwE | exact EA] |].
    eapply E_conv; [exact Eder | exact (ji_gT _ _ _ _ _ HwE EA EBj)]. }
  pose proof Ee as Ee0. rewrite E_id in Ee, Ee', Eee.
  assert (He : tty (ctxE G) (E e) (EIdTy kA (E A) (E a) (E b))) by (eapply T_conv; [exact Ee | apply eq_Ele_idE; auto]).
  assert (Qe : teq (ctxE G) (E e) (E e') (EIdTy kA (E A) (E a) (E b))) by (eapply E_conv; [exact Eee | apply eq_Ele_idE; auto]).
  assert (He' : tty (ctxE G) (E e') (EIdTy kA (E A) (E a') (E b'))).
  { eapply T_conv; [exact Ee' |]. eapply (E_trans _ _ (Ele (kT (lvl kA)) (idE kA (E A) (E a') (E b'))));
      [apply (eq_Ele _ (kT (lvl kA))); [exact HwE |] | exact (eq_Ele_idE _ kA _ _ _ HwE EA Ea' Eb')].
    apply (eq_idE _ kA HwE (E A) (E A) (E a) (E a') (E b) (E b')); auto. apply E_refl; auto. }
  pose proof (JE_cong kA kB (ctxE G) (E A) _ _ _ _ _ _ _ _ _ _ HwE EA Hf Hf' Hg Hg' Ea Ea' Eb Eb' He He' Qf Qg Eae Ebe Qe) as JEeq.
  pose proof (app3_cong kA kB (ctxE G) (E A) _ _ _ _ _ _ _ _ _ _ HwE EA Hf Hf' Hg Hg' Ea Ea' Eb Eb' He He' Qf Qg Eae Ebe Qe) as Capp.
  assert (Hbeta : teq (ctxE G) (tApp3 (tLam (tLam (tLam (E B)))) (E a) (E b) (E e)) (E (inst3 B a b e)) (codeTy kB)).
  { pose proof (ji_beta (ctxE G) kA kB (E A) (E B) HwE EA EBj (fun n => n) (ctxE G) (E a) (E b) (E e) HwE (rok_id _)) as H.
    rewrite !tren_id' in H. replace (tren (upr (upr (upr (fun n => n)))) (E B)) with (E B) in H
      by (symmetry; rewrite <- (tren_id' (E B)) at 2; apply tren_ext; intros [|[|[|n]]]; reflexivity).
    rewrite E_inst3. apply H; auto. }
  split; [apply (Vty_inst3 q G A B a b e kA kB HW VA WJ VB Ea Eb Ee0); intros Hq1;
          [exact (proj1 (Cas Hq1)) | exact (proj1 (Cbs Hq1)) | exact (proj1 (Ces Hq1))] |].
  split.
  { split; [| split].
    - apply J_E; [exact HwE | exact EA | exact EB | exact Ed | exact Ea | exact Eb | exact Ee0].
    - rewrite E_J. eapply T_conv; [eapply ty_JE; [exact HwE | exact EA | exact Hf' | exact Hg' | exact Ea' | exact Eb' | exact He'] |].
      apply eq_Ele; [exact HwE |]. eapply E_trans; [apply E_sym, Capp | exact Hbeta].
    - rewrite !E_J. eapply E_conv; [exact JEeq | apply eq_Ele; [exact HwE | exact Hbeta]]. }
  (* the contracted layer *)
  intros Hq1. specialize (HwC Hq1). specialize (HwC1 Hq1).
  destruct (Cds Hq1) as (Cd & Cd' & Cde). destruct (Cas Hq1) as (Ca & Ca' & Cae).
  pose proof (proj1 (twf_inv _ _ HwC1)) as HG1. cbn [ctxC] in HG1.
  assert (HcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
  assert (Hcf : tty (ctxC G) (tren ece (tLam (tLam (tLam (E B))))) (FT kA kB (Ec A))).
  { unfold Ec. rewrite <- FT_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact Hf]. }
  assert (Hcf' : tty (ctxC G) (tren ece (tLam (tLam (tLam (E B'))))) (FT kA kB (Ec A))).
  { unfold Ec. rewrite <- FT_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact Hf']. }
  assert (Hcg : tty (ctxC G) (tren ece (tLam (E d))) (GT kA kB (Ec A) (tren ece (tLam (tLam (tLam (E B))))))).
  { unfold Ec. rewrite <- GT_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact Hg]. }
  assert (Hcg' : tty (ctxC G) (tren ece (tLam (E d'))) (GT kA kB (Ec A) (tren ece (tLam (tLam (tLam (E B'))))))).
  { unfold Ec. rewrite <- GT_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact Hg']. }
  assert (Qcf : teq (ctxC G) (tren ece (tLam (tLam (tLam (E B))))) (tren ece (tLam (tLam (tLam (E B'))))) (FT kA kB (Ec A))).
  { unfold Ec. rewrite <- FT_ren. eapply eq_ren; [exact HwC | apply rok_ece | exact Qf]. }
  assert (Qcg : teq (ctxC G) (tren ece (tLam (E d))) (tren ece (tLam (E d'))) (GT kA kB (Ec A) (tren ece (tLam (tLam (tLam (E B))))))).
  { unfold Ec. rewrite <- GT_ren. eapply eq_ren; [exact HwC | apply rok_ece | exact Qg]. }
  assert (Hcea : tty (ctxC G) (Ec a) (Ele kA (Ec A))) by (apply eC_ty; auto).
  assert (Hcea' : tty (ctxC G) (Ec a') (Ele kA (Ec A))) by (apply eC_ty; auto).
  assert (Hceb : tty (ctxC G) (Ec b) (Ele kA (Ec A))) by (apply eC_ty; auto).
  assert (Hceb' : tty (ctxC G) (Ec b') (Ele kA (Ec A))) by (apply eC_ty; auto).
  assert (Qcea : teq (ctxC G) (Ec a) (Ec a') (Ele kA (Ec A))) by (apply eC_eq; auto).
  assert (Qceb : teq (ctxC G) (Ec b) (Ec b') (Ele kA (Ec A))) by (apply eC_eq; auto).
  assert (Hcee : tty (ctxC G) (Ec e) (EIdTy kA (Ec A) (Ec a) (Ec b))).
  { unfold Ec. rewrite <- EIdTy_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact He]. }
  assert (Hcee' : tty (ctxC G) (Ec e') (EIdTy kA (Ec A) (Ec a') (Ec b'))).
  { unfold Ec. rewrite <- EIdTy_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact He']. }
  assert (Qcee : teq (ctxC G) (Ec e) (Ec e') (EIdTy kA (Ec A) (Ec a) (Ec b))).
  { unfold Ec. rewrite <- EIdTy_ren. eapply eq_ren; [exact HwC | apply rok_ece | exact Qe]. }
  (* the contracted [h] *)
  assert (EdB' : tty (ctxE (evar A kA :: G)) (E d') (Ele kB (E (reflinst kA B')))).
  { cbn [ctxE]. rewrite E_reflinst. exact Edr''. }
  assert (CdB' : tty (ctxC (evar A kA :: G)) (C d') (Elc kB (Ec (reflinst kA B')) (Ec d'))).
  { eapply T_conv; [exact Cd' | apply eq_Elc; [exact HwC1 | | apply E_refl, eC_ty; [exact HwC1 | exact Ed']]].
    apply eC_eqcode; [exact HwC1 |]. cbn [ctxE]. rewrite !E_reflinst. exact HR. }
  pose proof (J_C_h G A B d kA kB HwE HwC1 EA EB Ed Cd) as Hh.
  pose proof (J_C_h G A B' d' kA kB HwE HwC1 EA EB' EdB' CdB') as Hh'.
  assert (Qh : teq (ctxC G) (tLam (tLam (C d))) (tLam (tLam (C d')))
                 (HT kA kB (Ec A) (tren ece (tLam (tLam (tLam (E B))))) (tren ece (tLam (E d))))).
  { unfold HT. eapply C_lam; [apply ty_Ele; [exact HwC | exact HcA] |].
    eapply C_lam; [apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HcA | apply ty_Ele; auto] | apply ty_v0E; auto] |].
    cbn [ctxC] in Cde. eapply E_conv; [exact Cde | exact (J_C_hT G A B d kA kB HwE HwC1 EA EB Ed)]. }
  pose proof (JC_cong kA kB (ctxC G) (Ec A) _ _ _ _ _ _ _ _ _ _ HwC HcA Hcf Hcf' Hcg Hcg' Hcea Hcea' Hceb Hceb' Hcee Hcee'
                Qcf Qcg Qcea Qceb Qcee _ _ _ _ Ca Ca' Hh Hh' Cae Qh) as JCeq.
  pose proof (app3_cong kA kB (ctxC G) (Ec A) _ _ _ _ _ _ _ _ _ _ HwC HcA Hcf Hcf' Hcg Hcg' Hcea Hcea' Hceb Hceb' Hcee Hcee'
                Qcf Qcg Qcea Qceb Qcee) as Cappc.
  assert (Hbetac : teq (ctxC G) (tApp3 (tren ece (tLam (tLam (tLam (E B))))) (Ec a) (Ec b) (Ec e)) (Ec (inst3 B a b e)) (codeTy kB)).
  { rewrite Ec_inst3. exact (ji_beta (ctxE G) kA kB (E A) (E B) HwE EA EBj ece (ctxC G) (Ec a) (Ec b) (Ec e) HwC (rok_ece G) Hcea Hceb Hcee). }
  split; [| split].
  - apply J_C; [exact HwE | exact HwC1 | exact EA | exact EB | exact Ed | exact Cd | exact Ea | exact Eb | exact Ee0 | exact Ca].
  - rewrite C_J, Ec_J.
    eapply T_conv; [eapply ty_JC; [exact HwC | exact HcA | exact Hcf' | exact Hcg' | exact Hcea' | exact Hceb' | exact Ca' | exact Hh' | exact Hcee'] |].
    apply eq_Elc; [exact HwC | eapply E_trans; [apply E_sym, Cappc | exact Hbetac] |].
    apply E_refl. eapply ty_JE; [exact HwC | exact HcA | exact Hcf' | exact Hcg' | exact Hcea' | exact Hceb' | exact Hcee'].
  - rewrite !C_J, Ec_J. eapply E_conv; [exact JCeq |].
    apply eq_Elc; [exact HwC | exact Hbetac |].
    apply E_refl. eapply ty_JE; [exact HwC | exact HcA | exact Hcf | exact Hcg | exact Hcea | exact Hceb | exact Hcee].
Qed.

Lemma sr_cong_J G A A' B B' d d' a a' b b' e e' kA kB :
  Ptyeq G A A' kA -> Ptyeq (Jctx G A kA) B B' kB -> Ptmeq (evar A kA :: G) d d' (reflinst kA B) kB ->
  Ptmeq G a a' A kA -> Ptmeq G b b' A kA -> Ptmeq G e e' (tid kA A a b) (kT (lvl kA)) ->
  Ptmeq G (Syntax.tJ kA kB A B d a b e) (Syntax.tJ kA kB A' B' d' a' b' e') (inst3 B a b e) kB.
Proof.
  intros IHA IHB IHd IHa IHb IHe.
  apply sr_cong_J_gen; try assumption; apply Ptmeq_PtmeqE; assumption.
Qed.

(** ** [J] on a [refl] whose endpoints agree only at [¶ₑ] *)

Lemma E_inst3_eqb G A B kA kB a b b' e : twf (ctxE G) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (Jctx G A kA)) (E B) (codeTy kB) ->
  tty (ctxE G) (E a) (Ele kA (E A)) -> tty (ctxE G) (E b) (Ele kA (E A)) -> tty (ctxE G) (E b') (Ele kA (E A)) ->
  teq (ctxE G) (E b) (E b') (Ele kA (E A)) ->
  tty (ctxE G) (E e) (Ele (kT (lvl kA)) (E (tid kA A a b))) -> tty (ctxE G) (E e) (Ele (kT (lvl kA)) (E (tid kA A a b'))) ->
  teq (ctxE G) (E (inst3 B a b e)) (E (inst3 B a b' e)) (codeTy kB).
Proof.
  intros HwE EA EB Ea Eb Eb' Qb Ee Ee'. rewrite E_id in Ee, Ee'.
  rewrite !E_inst3. rewrite <- (codeTy_sub (scons (E e) (scons (E b) (scons (E a) tV))) kB). unfold tinst3.
  eapply func_ty; [exact HwE | | | | exact EB].
  - unfold Jctx. cbn [ctxE]. repeat apply sbs_scons; try exact HwE; [apply sbs_id, HwE | ..].
    all: rewrite ?E_id, ?E_wk; nrm; rewrite ?idE_sub; cbn [tsubst scons]; nrm.
    all: first [exact Ea | exact Eb | exact Ee].
  - unfold Jctx. cbn [ctxE]. repeat apply sbs_scons; try exact HwE; [apply sbs_id, HwE | ..].
    all: rewrite ?E_id, ?E_wk; nrm; rewrite ?idE_sub; cbn [tsubst scons]; nrm.
    all: first [exact Ea | exact Eb' | exact Ee'].
  - unfold Jctx. cbn [ctxE]. repeat apply seqs_scons; [apply seqs_id, HwE | ..].
    all: rewrite ?E_id, ?E_wk; nrm; rewrite ?idE_sub; cbn [tsubst scons]; nrm.
    all: first [exact Qb | apply E_refl; first [exact Ea | exact Ee]].
Qed.

Lemma s_J_beta_refl G A B d a b x kA kB : Pisty G A kA -> Pisty (Jctx G A kA) B kB ->
  Ptyp (evar A kA :: G) d (reflinst kA B) kB -> Ptyp G a A kA -> Ptyp G b A kA ->
  Ptyp G (trefl kA x) (tid kA A a b) (kT (lvl kA)) -> Ptmeq (erestr :: G) a b A kA ->
  Ptmeq G (Syntax.tJ kA kB A B d a b (trefl kA x)) (inst1 d a) (inst3 B a b (trefl kA x)) kB.
Proof.
  intros IHA IHB IHd IHa IHb IHx IHab.
  pose proof (s_J_beta G A B d a kA kB IHA IHB IHd IHa) as Hbeta.
  pose proof (s_refl G A a kA IHA IHa) as IHr.
  assert (Eab : forall q, q <= ph G -> Pwfq q G -> teq (ctxE G) (E a) (E b) (Ele kA (E A))).
  { intros q Hq HW. destruct (IHab 0 (ph_restr_0 _) (Pwfq_restr0 _ _ HW)) as (_ & (_ & _ & H) & _).
    exact H. }
  assert (Q1 : Ptmeq G (Syntax.tJ kA kB A B d a b (trefl kA x)) (Syntax.tJ kA kB A B d a a (trefl kA a))
                 (inst3 B a b (trefl kA x)) kB).
  { apply sr_cong_J_gen; [apply s_tyeq_refl; exact IHA | apply s_tyeq_refl; exact IHB |
                          apply s_eq_refl; exact IHd | apply s_eq_refl; exact IHa | |].
    - intros q Hq HW. destruct (IHb q Hq HW) as (VA & Eb & Cb & _). destruct (IHa q Hq HW) as (_ & Ea & Ca & _).
      split; [exact VA | split; [split; [exact Eb | split; [exact Ea | apply E_sym; exact (Eab q Hq HW)]] |]].
      intros Hq1. split; [exact (Cb Hq1) | exact (Ca Hq1)].
    - intros q Hq HW. destruct (IHx q Hq HW) as (V & Ex & Cx & _).
      split; [exact V | split; [split; [exact Ex | split; [exact Ex | apply E_refl; exact Ex]] |]].
      intros Hq1. split; [exact (Cx Hq1) | exact (Cx Hq1)]. }
  eapply s_eq_trans; [exact Q1 |]. eapply s_eq_convE; [exact Hbeta |].
  intros q Hq HW.
  destruct (s_J G A B d a b (trefl kA x) kA kB IHA IHB IHd IHa IHb IHx q Hq HW) as (VJ & _).
  split; [exact VJ |].
  pose proof (IHA q Hq HW) as VA. pose proof (Pwfq_Jctx q G A kA Hq HW VA) as WJ. pose proof (IHB q Hq WJ) as VB.
  destruct VA as [EA _]. destruct VB as [EB _]. pose proof HW as (HwE & _).
  destruct (IHa q Hq HW) as (_ & Ea & _). destruct (IHb q Hq HW) as (_ & Eb & _).
  destruct (IHr q Hq HW) as (_ & Er & _). destruct (IHx q Hq HW) as (_ & Ex & _).
  replace (E (inst3 B a b (trefl kA x))) with (E (inst3 B a b (trefl kA a))) by (rewrite !E_inst3; reflexivity).
  exact (E_inst3_eqb G A B kA kB a a b (trefl kA a) HwE EA EB Ea Ea Eb (Eab q Hq HW) Er Ex).
Qed.

(* degho-done *)
