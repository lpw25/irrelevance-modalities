(** * Soundness: [J] and its β-rule.

    Each layer of [J] is an instance of a generic term (see
    [Translation]). Here we type the generic terms once, in closed
    contexts of variables, and instantiate. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId SoundCong SoundCongPi.

#[local] Hint Extern 1 (twf _) => tw : core.


(** ** Tools *)

Lemma ifT_sub kA s : tsubst s (if isT kA then tRefl else tTt) = if isT kA then tRefl else tTt.
Proof. destruct kA; reflexivity. Qed.
Lemma ifT_ren kA r : tren r (if isT kA then tRefl else tTt) = if isT kA then tRefl else tTt.
Proof. destruct kA; reflexivity. Qed.

Lemma scons_trenS c s t : tsubst (scons c s) (tren S t) = tsubst s t.
Proof. rewrite tsubst_tren. apply tsubst_ext. intros; reflexivity. Qed.

Lemma ups_trenS s t : tsubst (ups s) (tren S t) = tren S (tsubst s t).
Proof. apply tsubst_twk. Qed.

Lemma tsubst_tren_id s r X : (forall m, s (r m) = tV m) -> tsubst s (tren r X) = X.
Proof. intros H. rewrite tsubst_tren. apply tsubst_id_ext, H. Qed.

Lemma transp_ren Fam q u r : tren r (transp Fam q u) = transp (tren (upr r) Fam) (tren r q) (tren r u).
Proof. rewrite !transp_unfold. cbn [tren]. rewrite sh_tsh. reflexivity. Qed.
Lemma transp_sub Fam q u s : tsubst s (transp Fam q u) = transp (tsubst (ups s) Fam) (tsubst s q) (tsubst s u).
Proof. rewrite !transp_unfold. cbn [tsubst]. rewrite ss_tsh. reflexivity. Qed.

Ltac sj_extra := idtac.
Ltac sj :=
  repeat progress (unfold tinst, tinst2, tinst3, tApp2, tApp3, tApp9, twk, sinl, sinr; sj_extra;
    cbn [tnth option_map tsubst tren ups upr scons sl isT];
    rewrite ?Ele_sub, ?Elc_sub, ?Elv_sub, ?erre_sub, ?errc_sub, ?PredTy_sub, ?codeTy_sub, ?EIdTy_sub,
            ?JE_sub, ?JC_sub, ?idC_sub, ?Ele_ren, ?Elc_ren, ?Elv_ren, ?erre_ren, ?errc_ren, ?PredTy_ren,
            ?codeTy_ren, ?EIdTy_ren, ?JE_ren, ?JC_ren, ?idC_ren, ?ifT_sub, ?ifT_ren, ?scons_trenS, ?tsubst_id, ?transp_ren, ?transp_sub);
  try reflexivity.

(** Normalisation of substitution instances of types built from abstract
    terms; for goals without existential variables. *)
Ltac nrm := repeat progress (unfold tinst, tinst2, tinst3, twk, tApp2, tApp3; cbn [tsubst tren ups upr scons isT];
    rewrite ?Ele_sub, ?Elc_sub, ?Elv_sub, ?PredTy_sub, ?codeTy_sub, ?EIdTy_sub, ?idC_sub,
            ?Ele_ren, ?Elc_ren, ?Elv_ren, ?PredTy_ren, ?codeTy_ren, ?EIdTy_ren, ?idC_ren,
            ?tsubst_tsubst, ?tsubst_tren, ?tren_tren);
  repeat match goal with |- context [tsubst ?s ?t] => rewrite (tsubst_id_ext s t) by (intros; reflexivity) end;
  try reflexivity.

(** A variant also pushing substitutions under binders through weakenings;
    only for goals without existential variables. *)
Ltac sjx := repeat progress (sj; rewrite ?ups_trenS); try reflexivity.
Ltac sjy := repeat progress (sj; rewrite ?ups_trenS, ?tren_tren); try reflexivity.

Lemma T_case' G A B P l r x s i T :
  tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) -> tty (tSum A B :: G) P (tSort s) ->
  tty (A :: G) l (tsubst sinl P) -> tty (B :: G) r (tsubst sinr P) ->
  tty G x (tSum A B) -> tinst P x = T -> tty G (tCase P l r x) T.
Proof. intros H1 H2 H3 H4 H5 H6 <-. exact (T_case G A B P l r x s i H1 H2 H3 H4 H5 H6). Qed.

Lemma eq_app3 G f a a' b b' c c' A B C' D T : tty G f (tPi A (tPi B (tPi C' D))) ->
  teq G a a' A -> teq G b b' (tinst B a) -> teq G c c' (tinst2 C' a b) -> tinst3 D a b c = T ->
  teq G (tApp3 f a b c) (tApp3 f a' b' c') T.
Proof.
  intros Hf Ha Hb Hc <-. unfold tApp3, tApp2.
  eapply C_app'; [eapply C_app'; [eapply C_app'; [apply E_refl, Hf | exact Ha | reflexivity] | exact Hb | reflexivity] | |].
  { match goal with |- teq _ _ _ ?T => replace T with (tinst2 C' a b); [exact Hc |] end.
    unfold tinst, tinst2. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; cbn; [reflexivity |].
    unfold twk. rewrite tsubst_tren. cbn. symmetry. apply tsubst_id. }
  unfold tinst2, tinst3. cbn [tsubst]. unfold tinst. rewrite !tsubst_tsubst. apply tsubst_ext.
  intros [|[|[|n]]]; cbn; try reflexivity; unfold twk; rewrite ?tsubst_tren; cbn; rewrite ?tsubst_tren; cbn;
    rewrite ?tsubst_id; reflexivity.
Qed.

Definition REFL kA := if isT kA then tRefl else tTt.

(** ** The erased layer *)

Section GenE.
  Context (kA kB : kind).

  Definition fT := tPi (Ele kA (tV 0)) (tPi (Ele kA (tV 1)) (tPi (EIdTy kA (tV 2) (tV 1) (tV 0)) (codeTy kB))).
  Definition gT := tPi (Ele kA (tV 1)) (Ele kB (tApp3 (tV 1) (tV 0) (tV 0) (tInl (REFL kA)))).
  Definition DE := [EIdTy kA (tV 4) (tV 1) (tV 0); Ele kA (tV 3); Ele kA (tV 2); gT; fT; codeTy kA].

  Ltac sj_extra ::= unfold DE, fT, gT, REFL.

  Lemma wfE0 : twf [codeTy kA]. Proof. exact (twf_cons [] (codeTy kA) _ twf_nil (ty_codeTy [] kA twf_nil)). Qed.

  Lemma ty_fT : exists s, tty [codeTy kA] fT (tSort s).
  Proof.
    pose proof wfE0 as H0. assert (HX : tty [codeTy kA] (tV 0) (codeTy kA)) by (eapply T_var'; [exact H0 | sj]).
    assert (H1 : twf [Ele kA (tV 0); codeTy kA]) by (apply twf_extE; auto).
    assert (H2 : twf [Ele kA (tV 1); Ele kA (tV 0); codeTy kA]).
    { eapply twf_cons; [exact H1 | apply ty_Ele; [exact H1 | eapply T_var'; [exact H1 | sj]]]. }
    assert (H3 : tty [Ele kA (tV 1); Ele kA (tV 0); codeTy kA] (EIdTy kA (tV 2) (tV 1) (tV 0)) (tSort (TU (lvl kA)))).
    { apply ty_EIdTy; [exact H2 | eapply T_var'; [exact H2 | sj] | eapply T_var'; [exact H2 | sj] | eapply T_var'; [exact H2 | sj]]. }
    eexists. unfold fT. eapply T_pi; [apply ty_Ele; auto |]. eapply T_pi; [apply ty_Ele; [exact H1 | eapply T_var'; [exact H1 | sj]] |].
    eapply T_pi; [exact H3 | apply ty_codeTy; eapply twf_cons; eauto].
  Qed.

  Lemma wfE1 : twf [fT; codeTy kA]. Proof. destruct ty_fT as [s H]. eapply twf_cons; [exact wfE0 | exact H]. Qed.

  Lemma ty_gT : exists s, tty [fT; codeTy kA] gT (tSort s).
  Proof.
    pose proof wfE1 as H1.
    assert (H2 : twf [Ele kA (tV 1); fT; codeTy kA]).
    { eapply twf_cons; [exact H1 | apply ty_Ele; [exact H1 | eapply T_var'; [exact H1 | sj]]]. }
    eexists. unfold gT. eapply T_pi; [apply ty_Ele; [exact H1 | eapply T_var'; [exact H1 | sj]] |].
    apply ty_Ele; [exact H2 |]. eapply T_app3.
    - eapply T_var'; [exact H2 | unfold fT; sj].
    - eapply T_var'; [exact H2 | sj].
    - eapply T_var'; [exact H2 | sj].
    - sj. apply ty_refl_E; [exact H2 | eapply T_var'; [exact H2 | sj] | eapply T_var'; [exact H2 | sj]].
    - sj.
  Qed.

  Lemma wfE2 : twf [gT; fT; codeTy kA]. Proof. destruct ty_gT as [s H]. eapply twf_cons; [exact wfE1 | exact H]. Qed.
  Lemma wfE3 : twf [Ele kA (tV 2); gT; fT; codeTy kA].
  Proof. pose proof wfE2. eapply twf_cons; [eassumption | apply ty_Ele; [eassumption | eapply T_var'; [eassumption | sj]]]. Qed.
  Lemma wfE4 : twf [Ele kA (tV 3); Ele kA (tV 2); gT; fT; codeTy kA].
  Proof. pose proof wfE3. eapply twf_cons; [eassumption | apply ty_Ele; [eassumption | eapply T_var'; [eassumption | sj]]]. Qed.
  Lemma wfDE : twf DE.
  Proof.
    pose proof wfE4 as H4. eapply twf_cons; [exact H4 |].
    apply ty_EIdTy; [exact H4 | eapply T_var'; [exact H4 | sj] | eapply T_var'; [exact H4 | sj] | eapply T_var'; [exact H4 | sj]].
  Qed.
  (** The motive [Ele kB (f a b z)] over [z]. *)
  Lemma ty_motE G n X m l z : twf G ->
    tnth G n = Some (tPi (Ele kA X) (tPi (Ele kA (twk X)) (tPi (EIdTy kA (twk (twk X)) (tV 1) (tV 0)) (codeTy kB)))) ->
    tty G m (Ele kA X) -> tty G l (Ele kA X) -> tty G z (EIdTy kA X m l) ->
    tty G (tApp3 (tV n) m l z) (codeTy kB).
  Proof.
    intros HG Hn Hm Hl Hz. eapply T_app3; [eapply T_var'; [exact HG | exact Hn] | exact Hm | | |].
    - replace (tinst (Ele kA (twk X)) m) with (Ele kA X); [exact Hl |]. unfold tinst at 1. rewrite Ele_sub. f_equal. symmetry. apply tinst_twk.
    - unfold tinst2. rewrite EIdTy_sub. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact Hz.
    - unfold tinst3. apply codeTy_sub.
  Qed.

End GenE.

Ltac sj_extra ::= unfold DE, fT, gT, REFL.

Definition EIdA kA X a b := match kA with kT _ => tId (Ele kA X) a b | _ => tUnit end.
Lemma EIdTy_A kA X a b : EIdTy kA X a b = tSum (EIdA kA X a b) tUnit. Proof. destruct kA; reflexivity. Qed.
Lemma EIdA_sub kA X a b s : tsubst s (EIdA kA X a b) = EIdA kA (tsubst s X) (tsubst s a) (tsubst s b).
Proof. destruct kA; reflexivity. Qed.

Definition JEP kB := Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tV 0)).
Definition JEL kA kB := if isT kA then tJ (Ele kB (tApp3 (tV 7) (tV 5) (tV 1) (tInl (tV 0)))) (tApp (tV 4) (tV 3)) (tV 0)
                        else tApp (tV 4) (tV 3).
Definition JER kB := erre kB (tApp3 (tV 5) (tV 3) (tV 2) (tInr (tV 0))).
Lemma JEgen_eq kA kB : JEgen kA kB = tCase (JEP kB) (JEL kA kB) (JER kB) (tV 0). Proof. reflexivity. Qed.

(** The components of the case of [JEgen]. *)
Lemma ty_JE_parts kA kB :
  tty (DE kA kB) (EIdA kA (tV 5) (tV 2) (tV 1)) (tSort (TU (lvl kA))) /\
  tty (tSum (EIdA kA (tV 5) (tV 2) (tV 1)) tUnit :: DE kA kB) (JEP kB) (tSort (TU (lvl kB))) /\
  tty (EIdA kA (tV 5) (tV 2) (tV 1) :: DE kA kB) (JEL kA kB) (tsubst sinl (JEP kB)) /\
  tty (tUnit :: DE kA kB) (JER kB) (tsubst sinr (JEP kB)).
  Proof.
    pose proof (wfDE kA kB) as H6.
    assert (HX : tty (DE kA kB) (tV 5) (codeTy kA)) by (eapply T_var'; [exact H6 | sj]).
    unfold JEP, JEL, JER. destruct kA as [i|i|] ; cbn [isT EIdA].
    - (* relevant [A] *)
      set (IdT := tId (Ele (kT i) (tV 5)) (tV 2) (tV 1)).
      assert (HIdT : tty (DE (kT i) kB) IdT (tSort (TU i))).
      { eapply T_id; [apply (ty_Ele _ (kT i)); [exact H6 | exact HX] | eapply T_var'; [exact H6 | sj] | eapply T_var'; [exact H6 | sj]]. }
      assert (G7 : twf (tSum IdT tUnit ::  DE (kT i) kB)) by (eapply twf_cons; [exact H6 | apply T_sumU; [exact HIdT | apply T_unitU, H6]]).
      assert (GL : twf (IdT ::  DE (kT i) kB)) by (eapply twf_cons; [exact H6 | exact HIdT]).
      assert (GR : twf (tUnit ::  DE (kT i) kB)) by (eapply twf_cons; [exact H6 | apply T_unit, H6]).
      split; [exact HIdT | split; [| split]].
      + apply ty_Ele; [exact G7 |]. eapply (ty_motE _ _ _ _ (tV 6)); [exact G7 | sj | eapply T_var'; [exact G7 | sj] | eapply T_var'; [exact G7 | sj] |
          eapply T_var'; [exact G7 | sj]].
      + (* the inl branch: J on the erased path *)
        assert (HA1 : tty (IdT ::  DE (kT i) kB) (Ele (kT i) (tV 6)) (tSort (TU i))).
        { apply (ty_Ele _ (kT i)); [exact GL | eapply T_var'; [exact GL | sj]]. }
        assert (Ha1 : tty (IdT ::  DE (kT i) kB) (tV 3) (Ele (kT i) (tV 6))) by (eapply T_var'; [exact GL | sj]).
        assert (GJ1 : twf (Ele (kT i) (tV 6) :: IdT ::  DE (kT i) kB)) by (eapply twf_cons; [exact GL | exact HA1]).
        assert (GJ : twf (tId (twk (Ele (kT i) (tV 6))) (twk (tV 3)) (tV 0) :: Ele (kT i) (tV 6) :: IdT ::  DE (kT i) kB)).
        { eapply twf_cons; [exact GJ1 |]. eapply T_id; [eapply T_wk'; [exact HA1 | exact HA1 | reflexivity] |
            eapply T_wk'; [exact Ha1 | exact HA1 | reflexivity] | eapply T_var'; [exact GJ1 | sj]]. }
        eapply T_J' with (A := Ele (kT i) (tV 6)) (a := tV 3) (b := tV 2) (s := TU (lvl kB)) (i := i).
        * exact HA1.
        * exact Ha1.
        * apply ty_Ele; [exact GJ |]. eapply (ty_motE _ _ _ _ (tV 8)); [exact GJ | sj | eapply T_var'; [exact GJ | sj] | eapply T_var'; [exact GJ | sj] |]. eapply (T_inl _ _ _ _ i); [eapply T_var'; [exact GJ | sj] | apply T_unitU, GJ].
        * eapply T_app'; [eapply T_var'; [exact GL | unfold gT; sj] | eapply T_var'; [exact GL | sj] | unfold REFL; sj].
        * eapply T_var'; [exact GL | sj].
        * sj.
      + replace (tsubst sinr (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tV 0)))) with (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tInr (tV 0)))) by sj.
        apply ty_erre; [exact GR |]. eapply (ty_motE _ _ _ _ (tV 6)); [exact GR | sj | eapply T_var'; [exact GR | sj] | eapply T_var'; [exact GR | sj] |]. eapply (T_inr _ _ _ _ i); [eapply T_var'; [exact GR | sj] | exact (TTyping.T_wk _ _ _ _ _ HIdT (T_unit _ H6))].
    - (* ghost or propositional [A]: the erased identity is [unit + unit] *)
      all: assert (G7 : twf (tSum tUnit tUnit :: DE _ kB)) by (eapply twf_cons; [exact H6 | apply T_sumU; apply T_unitU, H6]).
      all: assert (GR : twf (tUnit :: DE _ kB)) by (eapply twf_cons; [exact H6 | apply T_unit, H6]).
      all: split; [apply T_unitU, H6 | split; [| split]].
      all: try (apply ty_Ele; [exact G7 |]; eapply (ty_motE _ _ _ _ (tV 6)); [exact G7 | sj | eapply T_var'; [exact G7 | sj] |
                 eapply T_var'; [exact G7 | sj] | eapply T_var'; [exact G7 | sj]]).
      all: try (replace (tsubst sinr (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tV 0)))) with (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tInr (tV 0)))) by sj;
        apply ty_erre; [exact GR |]; eapply (ty_motE _ _ _ _ (tV 6)); [exact GR | sj | eapply T_var'; [exact GR | sj] |
          eapply T_var'; [exact GR | sj] | eapply (T_inr _ _ _ _ 0); [eapply T_var'; [exact GR | sj] | apply T_unit, GR]]).
      all: sj; eapply T_conv; [eapply T_app'; [eapply T_var'; [exact GR | sj] | eapply T_var'; [exact GR | sj] | sj] |].
      all: apply eq_Ele; [exact GR |]; eapply eq_app3; [eapply T_var'; [exact GR | sj] | apply E_refl; eapply T_var'; [exact GR | sj] | | | sj].
      all: sj.
      all: try (unfold Ele at 1; apply unit_eq; (eapply T_var'; [exact GR | sj])).
      all: try (eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, GR | eapply T_var'; [exact GR | sj]] | apply T_unit, GR]).
    - (* propositional [A] *)
      all: assert (G7 : twf (tSum tUnit tUnit :: DE _ kB)) by (eapply twf_cons; [exact H6 | apply T_sumU; apply T_unitU, H6]).
      all: assert (GR : twf (tUnit :: DE _ kB)) by (eapply twf_cons; [exact H6 | apply T_unit, H6]).
      all: split; [apply T_unitU, H6 | split; [| split]].
      all: try (apply ty_Ele; [exact G7 |]; eapply (ty_motE _ _ _ _ (tV 6)); [exact G7 | sj | eapply T_var'; [exact G7 | sj] |
                 eapply T_var'; [exact G7 | sj] | eapply T_var'; [exact G7 | sj]]).
      all: try (replace (tsubst sinr (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tV 0)))) with (Ele kB (tApp3 (tV 5) (tV 3) (tV 2) (tInr (tV 0)))) by sj;
        apply ty_erre; [exact GR |]; eapply (ty_motE _ _ _ _ (tV 6)); [exact GR | sj | eapply T_var'; [exact GR | sj] |
          eapply T_var'; [exact GR | sj] | eapply (T_inr _ _ _ _ 0); [eapply T_var'; [exact GR | sj] | apply T_unit, GR]]).
      all: sj; eapply T_conv; [eapply T_app'; [eapply T_var'; [exact GR | sj] | eapply T_var'; [exact GR | sj] | sj] |].
      all: apply eq_Ele; [exact GR |]; eapply eq_app3; [eapply T_var'; [exact GR | sj] | apply E_refl; eapply T_var'; [exact GR | sj] | | | sj].
      all: sj.
      all: try (unfold Ele at 1; apply unit_eq; (eapply T_var'; [exact GR | sj])).
      all: try (eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, GR | eapply T_var'; [exact GR | sj]] | apply T_unit, GR]).
  Unshelve. all: exact 0.
  Qed.

Lemma ty_JEgen kA kB : tty (DE kA kB) (JEgen kA kB) (Ele kB (tApp3 (tV 4) (tV 2) (tV 1) (tV 0))).
Proof.
  destruct (ty_JE_parts kA kB) as (H1 & H2 & H3 & H4). pose proof (wfDE kA kB) as H6.
  rewrite JEgen_eq. eapply T_case'; [exact H1 | apply T_unitU, H6 | exact H2 | exact H3 | exact H4 | | unfold JEP; sj].
  rewrite <- EIdTy_A. eapply T_var'; [exact H6 | sj].
Qed.


(** ** Instances of the erased layer *)

Definition FT kA kB X := tPi (Ele kA X) (tPi (Ele kA (twk X)) (tPi (EIdTy kA (twk (twk X)) (tV 1) (tV 0)) (codeTy kB))).
Definition GT kA kB X f := tPi (Ele kA X) (Ele kB (tApp3 (twk f) (tV 0) (tV 0) (tInl (REFL kA)))).
Ltac sj_extra ::= unfold DE, fT, gT, FT, GT, REFL.

(** Weakening the types of the generic variables. *)
Ltac wk_solve := unfold FT, GT, REFL, twk; cbn [tren];
  rewrite ?Ele_ren, ?Elc_ren, ?EIdTy_ren, ?codeTy_ren, ?ifT_ren; cbn [tren];
  rewrite ?Ele_ren, ?Elc_ren, ?EIdTy_ren, ?codeTy_ren, ?ifT_ren; cbn [tren]; rewrite ?tren_tren;
  repeat (f_equal; try (apply tren_ext; intros [|[|n]]; reflexivity)).
Lemma FT_ren kA kB X r : tren r (FT kA kB X) = FT kA kB (tren r X).
Proof. unfold FT. cbn [tren]. rewrite !Ele_ren, EIdTy_ren, codeTy_ren. cbn [tren]. rewrite !sh_wk. cbn [upr]. rewrite ?ifT_ren. reflexivity. Qed.
Lemma GT_ren kA kB X f r : tren r (GT kA kB X f) = GT kA kB (tren r X) (tren r f).
Proof. unfold GT, REFL. cbn [tren]. rewrite !Ele_ren, ?ifT_ren. unfold tApp3, tApp2. cbn [tren]. rewrite !sh_wk. cbn [upr]. rewrite ?ifT_ren. reflexivity. Qed.
Lemma FT_wk kA kB X : twk (FT kA kB X) = FT kA kB (twk X). Proof. apply FT_ren. Qed.
Lemma GT_wk kA kB X f : twk (GT kA kB X f) = GT kA kB (twk X) (twk f). Proof. apply GT_ren. Qed.

Lemma sbs_nil Γ : sbs (fun _ => tTt) Γ [].
Proof. intros [|n] A E'; discriminate. Qed.

Lemma ty_fapp kA kB Γ X f m l z : tty Γ f (FT kA kB X) -> tty Γ m (Ele kA X) -> tty Γ l (Ele kA X) ->
  tty Γ z (EIdTy kA X m l) -> tty Γ (tApp3 f m l z) (codeTy kB).
Proof.
  intros Hf Hm Hl Hz. eapply T_app3; [exact Hf | exact Hm | | |].
  - replace (tinst (Ele kA (twk X)) m) with (Ele kA X); [exact Hl |]. unfold tinst at 1. rewrite Ele_sub. f_equal. symmetry. apply tinst_twk.
  - unfold tinst2. rewrite EIdTy_sub. unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. exact Hz.
  - unfold tinst3. apply codeTy_sub.
Qed.

Section InstE.
  Context (kA kB : kind) (Γ : list ttm) (X f g a b : ttm) (HG : twf Γ) (HX : tty Γ X (codeTy kA))
    (Hf : tty Γ f (FT kA kB X)) (Hg : tty Γ g (GT kA kB X f)) (Ha : tty Γ a (Ele kA X)) (Hb : tty Γ b (Ele kA X)).

  Lemma sbs_DE e : tty Γ e (EIdTy kA X a b) -> sbs (sl [e; b; a; g; f; X]) Γ (DE kA kB).
  Proof.
    intros He. unfold DE, FT, GT in *.
    repeat apply sbs_scons; try apply sbs_nil; try exact HG; sj; assumption.
  Qed.

  Lemma JE_sl e : JE kA kB f g a b e = tsubst (sl [e; b; a; g; f; X]) (JEgen kA kB).
  Proof. unfold JE. eapply clb_subst; [apply clb_JEgen |]. intros [|[|[|[|[|n]]]]] Hn; try reflexivity; lia. Qed.

  Lemma ty_JE e : tty Γ e (EIdTy kA X a b) -> tty Γ (JE kA kB f g a b e) (Ele kB (tApp3 f a b e)).
  Proof.
    intros He. rewrite JE_sl. pose proof (subst_ty _ _ _ _ _ HG (sbs_DE e He) (ty_JEgen kA kB)) as H.
    revert H. sj. auto.
  Qed.
End InstE.

(** Case-β for a substitution instance of a typed case. *)
Lemma case_inl_inst D Γ σ A B P l r s i c :
  twf Γ -> sbs σ Γ D -> tty D A (tSort (TU i)) -> tty D B (tSort (TU i)) -> tty (tSum A B :: D) P (tSort s) ->
  tty (A :: D) l (tsubst sinl P) -> tty (B :: D) r (tsubst sinr P) -> tty Γ c (tsubst σ A) ->
  teq Γ (tCase (tsubst (ups σ) P) (tsubst (ups σ) l) (tsubst (ups σ) r) (tInl c))
        (tinst (tsubst (ups σ) l) c) (tinst (tsubst (ups σ) P) (tInl c)).
Proof.
  intros HG Hs HA HB HP Hl Hr Hc.
  pose proof (subst_ty _ _ _ _ _ HG Hs HA) as HA'. pose proof (subst_ty _ _ _ _ _ HG Hs HB) as HB'. cbn in HA', HB'.
  assert (HS : tty Γ (tsubst σ (tSum A B)) (tSort (TU i))) by (cbn; apply T_sumU; auto).
  assert (G1 : twf (tsubst σ (tSum A B) :: Γ)) by (eapply twf_cons; eauto).
  assert (GA : twf (tsubst σ A :: Γ)) by (eapply twf_cons; eauto).
  assert (GB : twf (tsubst σ B :: Γ)) by (eapply twf_cons; eauto).
  pose proof (subst_ty _ _ _ _ _ G1 (sbs_up _ _ _ _ _ HG Hs HS) HP) as HP'.
  pose proof (subst_ty _ _ _ _ _ GA (sbs_up _ _ _ _ _ HG Hs HA') Hl) as Hl'.
  pose proof (subst_ty _ _ _ _ _ GB (sbs_up _ _ _ _ _ HG Hs HB') Hr) as Hr'.
  rewrite tsubst_sinl in Hl'. rewrite tsubst_sinr in Hr'. cbn in HP'.
  eapply E_case_inl; [exact HA' | exact HP' | exact Hl' | exact Hr' | exact Hc | exact HB'].
Qed.

Lemma JE_inl kA kB Γ X f g a b c : twf Γ -> tty Γ X (codeTy kA) -> tty Γ f (FT kA kB X) -> tty Γ g (GT kA kB X f) ->
  tty Γ a (Ele kA X) -> tty Γ b (Ele kA X) -> tty Γ c (EIdA kA X a b) ->
  teq Γ (JE kA kB f g a b (tInl c)) (tinst (tsubst (ups (sl [tInl c; b; a; g; f; X])) (JEL kA kB)) c)
        (Ele kB (tApp3 f a b (tInl c))).
Proof.
  intros HG HX Hf Hg Ha Hb Hc.
  assert (He : tty Γ (tInl c) (EIdTy kA X a b)).
  { rewrite EIdTy_A. eapply (T_inl _ _ _ _ (lvl kA)); [exact Hc | apply T_unitU, HG]. }
  pose proof (sbs_DE kA kB Γ X f g a b HG HX Hf Hg Ha Hb _ He) as Hs.
  destruct (ty_JE_parts kA kB) as (H1 & H2 & H3 & H4).
  rewrite (JE_sl kA kB X), JEgen_eq. cbn [tsubst sl scons].
  replace (Ele kB (tApp3 f a b (tInl c))) with (tinst (tsubst (ups (sl [tInl c; b; a; g; f; X])) (JEP kB)) (tInl c)).
  2: { unfold JEP. sj. }
  eapply case_inl_inst; [exact HG | exact Hs | exact H1 | apply T_unitU, (wfDE kA kB) | exact H2 | exact H3 | exact H4 |].
  rewrite EIdA_sub. sj. exact Hc.
Qed.

Lemma JE_beta kA kB Γ X f g a : twf Γ -> tty Γ X (codeTy kA) -> tty Γ f (FT kA kB X) -> tty Γ g (GT kA kB X f) ->
  tty Γ a (Ele kA X) -> teq Γ (JE kA kB f g a a (tInl (REFL kA))) (tApp g a) (Ele kB (tApp3 f a a (tInl (REFL kA)))).
Proof.
  intros HG HX Hf Hg Ha.
  assert (Hd : tty Γ (tApp g a) (Ele kB (tApp3 f a a (tInl (REFL kA))))).
  { eapply T_app'; [exact Hg | exact Ha | sjx]. }
  eapply E_trans; [eapply JE_inl; [exact HG | exact HX | exact Hf | exact Hg | exact Ha | exact Ha |] |].
  { destruct kA; cbn [EIdA REFL isT]; [apply T_refl, Ha | apply T_tt, HG | apply T_tt, HG]. }
  destruct kA as [i|i|]; unfold JEL; cbn [isT REFL]; sjx; [| apply E_refl, Hd | apply E_refl, Hd].
  assert (HA : tty Γ (Ele (kT i) X) (tSort (TU i))) by (apply (ty_Ele _ (kT i)); auto).
  assert (G1 : twf (Ele (kT i) X :: Γ)) by (eapply twf_cons; eauto).
  assert (HId : tty (Ele (kT i) X :: Γ) (tId (twk (Ele (kT i) X)) (twk a) (tV 0)) (tSort (TU i))).
  { eapply T_id; [eapply T_wk'; [exact HA | exact HA | reflexivity] | eapply T_wk'; [exact Ha | exact HA | reflexivity] |
      eapply T_var'; [exact G1 | reflexivity]]. }
  assert (G2 : twf (tId (twk (Ele (kT i) X)) (twk a) (tV 0) :: Ele (kT i) X :: Γ)) by (eapply twf_cons; eauto).
  eapply E_conv; [eapply E_J_beta with (A := Ele (kT i) X) (a := a) (s := TU (lvl kB)) (i := i) |].
  - exact HA.
  - exact Ha.
  - assert (Hf2 := wk2_ty _ _ _ _ _ G2 Hf). rewrite !FT_wk in Hf2.
    assert (Ha2 : tty (tId (twk (Ele (kT i) X)) (twk a) (tV 0) :: Ele (kT i) X :: Γ) (twk (twk a)) (Ele (kT i) (twk (twk X))))
      by (pose proof (wk2_ty _ _ _ _ _ G2 Ha) as H; revert H; unfold twk; rewrite !Ele_ren; auto).
    apply ty_Ele; [exact G2 |]. apply (ty_fapp (kT i) kB _ (twk (twk X))); [exact Hf2 | exact Ha2 | eapply T_var'; [exact G2 | sj] |].
    cbn [EIdTy]. eapply (T_inl _ _ _ _ i); [eapply T_var'; [exact G2 | sj] | apply T_unitU, G2].
  - sjx. exact Hd.
  - sjx. apply E_refl, ty_Ele; [exact HG |]. eapply ty_fapp; [exact Hf | exact Ha | exact Ha |].
    eapply (T_inl _ _ _ _ i); [apply T_refl, Ha | apply T_unitU, HG].
Qed.

(** ** The contracted layer *)

Definition HT kA kB X f g := tPi (Ele kA X) (tPi (Elc kA (twk X) (tV 0))
  (Elc kB (tApp3 (twk (twk f)) (tV 1) (tV 1) (tInl (REFL kA))) (tApp (twk (twk g)) (tV 1)))).
Definition DC kA kB := HT kA kB (tV 6) (tV 5) (tV 4) :: Elc kA (tV 5) (tV 2) :: DE kA kB.

Ltac sj_extra ::= unfold DE, DC, fT, gT, FT, GT, HT, REFL.

Lemma wfDC kA kB : twf (DC kA kB).
Proof.
  pose proof (wfDE kA kB) as H6.
  assert (H7 : twf (Elc kA (tV 5) (tV 2) :: DE kA kB)).
  { eapply twf_cons; [exact H6 | apply ty_Elc; [exact H6 | eapply T_var'; [exact H6 | sj] | eapply T_var'; [exact H6 | sj]]]. }
  assert (HX : tty (Elc kA (tV 5) (tV 2) :: DE kA kB) (tV 6) (codeTy kA)) by (eapply T_var'; [exact H7 | sj]).
  assert (H8 : twf (Ele kA (tV 6) :: Elc kA (tV 5) (tV 2) :: DE kA kB)) by (apply twf_extE; auto).
  assert (H9 : twf (Elc kA (tV 7) (tV 0) :: Ele kA (tV 6) :: Elc kA (tV 5) (tV 2) :: DE kA kB)).
  { eapply twf_cons; [exact H8 | apply ty_Elc; [exact H8 | eapply T_var'; [exact H8 | sj] | eapply T_var'; [exact H8 | sj]]]. }
  eapply twf_cons; [exact H7 |]. unfold HT. eapply T_pi; [apply ty_Ele; auto |]. eapply T_pi; [eapply ty_Elc; [exact H8 | eapply T_var'; [exact H8 | sj] | eapply T_var'; [exact H8 | sj]] |].
  apply ty_Elc; [exact H9 | |].
  - eapply (ty_fapp _ _ _ (tV 8)); [eapply T_var'; [exact H9 | sj] | eapply T_var'; [exact H9 | sj] | eapply T_var'; [exact H9 | sj] |].
    sj. apply ty_refl_E; [exact H9 | eapply T_var'; [exact H9 | sj] | eapply T_var'; [exact H9 | sj]].
  - eapply T_app'; [eapply T_var'; [exact H9 | sj] | eapply T_var'; [exact H9 | sj] | sj].
Qed.

Definition JCP kA kB := Elc kB (tApp3 (tV 7) (tV 5) (tV 4) (tV 0)) (JE kA kB (tV 7) (tV 6) (tV 5) (tV 4) (tV 0)).
Definition JCL kA kB :=
  if isT kA then
    tJ (Elc kB (tApp3 (tV 9) (tV 7) (tV 1) (tInl (tV 0))) (JE kA kB (tV 9) (tV 8) (tV 7) (tV 1) (tInl (tV 0))))
       (tApp2 (tV 1) (tV 5) (tV 2)) (tV 0)
  else tApp2 (tV 1) (tV 5) (tV 2).
Definition JCR kA kB := errc kB (tApp3 (tV 7) (tV 5) (tV 4) (tInr (tV 0))) (JE kA kB (tV 7) (tV 6) (tV 5) (tV 4) (tInr (tV 0))).
Lemma JCgen_eq kA kB : JCgen kA kB = tCase (JCP kA kB) (JCL kA kB) (JCR kA kB) (tV 2). Proof. reflexivity. Qed.

Lemma ty_EIdA Γ kA X a b : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> tty Γ b (Ele kA X) ->
  tty Γ (EIdA kA X a b) (tSort (TU (lvl kA))).
Proof. intros HG HX Ha Hb. destruct kA; cbn; [eapply T_id; [apply (ty_Ele _ (kT _)); auto | auto | auto] | apply T_unitU, HG ..]. Qed.

Lemma ty_JC_parts kA kB :
  tty (DC kA kB) (EIdA kA (tV 7) (tV 4) (tV 3)) (tSort (TU (lvl kA))) /\
  tty (tSum (EIdA kA (tV 7) (tV 4) (tV 3)) tUnit :: DC kA kB) (JCP kA kB) (tSort (TU (lvl kB))) /\
  tty (EIdA kA (tV 7) (tV 4) (tV 3) :: DC kA kB) (JCL kA kB) (tsubst sinl (JCP kA kB)) /\
  tty (tUnit :: DC kA kB) (JCR kA kB) (tsubst sinr (JCP kA kB)).
Proof.
  pose proof (wfDC kA kB) as H8.
  assert (HA : tty (DC kA kB) (EIdA kA (tV 7) (tV 4) (tV 3)) (tSort (TU (lvl kA)))).
  { apply ty_EIdA; [exact H8 | eapply T_var'; [exact H8 | sj] ..]. }
  assert (G9 : twf (tSum (EIdA kA (tV 7) (tV 4) (tV 3)) tUnit :: DC kA kB)) by (eapply twf_cons; [exact H8 | apply T_sumU; [exact HA | apply T_unitU, H8]]).
  assert (GL : twf (EIdA kA (tV 7) (tV 4) (tV 3) :: DC kA kB)) by (eapply twf_cons; [exact H8 | exact HA]).
  assert (GR : twf (tUnit :: DC kA kB)) by (eapply twf_cons; [exact H8 | apply T_unit, H8]).
  (* the variables X, f, g, a, b one binder down *)
  assert (V1 : forall Z, twf (Z :: DC kA kB) ->
      tty (Z :: DC kA kB) (tV 8) (codeTy kA) /\ tty (Z :: DC kA kB) (tV 7) (FT kA kB (tV 8)) /\
      tty (Z :: DC kA kB) (tV 6) (GT kA kB (tV 8) (tV 7)) /\ tty (Z :: DC kA kB) (tV 5) (Ele kA (tV 8)) /\
      tty (Z :: DC kA kB) (tV 4) (Ele kA (tV 8))).
  { intros Z HZ. repeat split; (eapply T_var'; [exact HZ | sj]). }
  split; [exact HA | split; [| split]].
  - destruct (V1 _ G9) as (HX & Hf & Hg & Ha & Hb).
    assert (Hz : tty (tSum (EIdA kA (tV 7) (tV 4) (tV 3)) tUnit :: DC kA kB) (tV 0) (EIdTy kA (tV 8) (tV 5) (tV 4))).
    { rewrite EIdTy_A. eapply T_var'; [exact G9 |]. sj; try (destruct kA; reflexivity). }
    unfold JCP. apply ty_Elc; [exact G9 | eapply ty_fapp; eauto | eapply ty_JE; eauto].
  - destruct (V1 _ GL) as (HX & Hf & Hg & Ha & Hb).
    assert (Hh : tty (EIdA kA (tV 7) (tV 4) (tV 3) :: DC kA kB) (tApp2 (tV 1) (tV 5) (tV 2))
                   (Elc kB (tApp3 (tV 7) (tV 5) (tV 5) (tInl (REFL kA))) (tApp (tV 6) (tV 5)))).
    { eapply T_app2; [eapply T_var'; [exact GL | sj] | exact Ha | eapply T_var'; [exact GL | sj] | sj]. }
    unfold JCL, JCP. destruct kA as [i|i|]; cbn [isT REFL] in *.
    + (* relevant [A]: J on the erased path *)
      assert (HA1 : tty (EIdA (kT i) (tV 7) (tV 4) (tV 3) :: DC (kT i) kB) (Ele (kT i) (tV 8)) (tSort (TU i))).
      { apply (ty_Ele _ (kT i)); [exact GL | exact HX]. }
      assert (GJ1 : twf (Ele (kT i) (tV 8) :: EIdA (kT i) (tV 7) (tV 4) (tV 3) :: DC (kT i) kB)) by (eapply twf_cons; [exact GL | exact HA1]).
      assert (GJ : twf (tId (twk (Ele (kT i) (tV 8))) (twk (tV 5)) (tV 0) :: Ele (kT i) (tV 8) :: EIdA (kT i) (tV 7) (tV 4) (tV 3) :: DC (kT i) kB)).
      { eapply twf_cons; [exact GJ1 |]. eapply T_id; [eapply T_wk'; [exact HA1 | exact HA1 | reflexivity] |
          eapply T_wk'; [exact Ha | exact HA1 | reflexivity] | eapply T_var'; [exact GJ1 | sj]]. }
      eapply T_J' with (A := Ele (kT i) (tV 8)) (a := tV 5) (b := tV 4) (s := TU (lvl kB)) (i := i).
      * exact HA1.
      * exact Ha.
      * assert (Hq : tty (tId (twk (Ele (kT i) (tV 8))) (twk (tV 5)) (tV 0) :: Ele (kT i) (tV 8) :: EIdA (kT i) (tV 7) (tV 4) (tV 3) :: DC (kT i) kB)
                       (tInl (tV 0)) (EIdTy (kT i) (tV 10) (tV 7) (tV 1))).
        { cbn [EIdTy]. eapply (T_inl _ _ _ _ i); [eapply T_var'; [exact GJ | sj] | apply T_unitU, GJ]. }
        apply ty_Elc; [exact GJ | eapply ty_fapp | eapply ty_JE]; try exact Hq; try exact GJ; eapply T_var'; try exact GJ; sj.
      * sj. eapply T_conv; [exact Hh |]. apply eq_Elc; [exact GL | apply E_refl; eapply ty_fapp; [exact Hf | exact Ha | exact Ha |] |].
        { cbn [EIdTy]. eapply (T_inl _ _ _ _ i); [apply T_refl, Ha | apply T_unitU, GL]. }
        apply E_sym. exact (JE_beta (kT i) kB _ _ _ _ _ GL HX Hf Hg Ha).
      * eapply T_var'; [exact GL | sj].
      * sj.
    + sj. eapply T_conv; [exact Hh |].
      assert (Hu : tty (EIdA _ (tV 7) (tV 4) (tV 3) :: DC _ kB) (tV 0) tUnit) by (eapply T_var'; [exact GL | sj]).
      lazymatch type of Hu with tty ?G0 _ _ =>
        assert (Hc : teq G0 (tApp3 (tV 7) (tV 5) (tV 5) (tInl tTt)) (tApp3 (tV 7) (tV 5) (tV 4) (tInl (tV 0))) (codeTy kB)) end.
      { eapply eq_app3; [exact Hf | apply E_refl, Ha | | | sj].
        - sj. apply unit_eq; [exact Ha | exact Hb].
        - sj. eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, GL | exact Hu] | apply T_unit, GL]. }
      apply eq_Elc; [exact GL | exact Hc |].
      pose proof (JE_inl _ kB _ _ _ _ _ _ (tV 0) GL HX Hf Hg Ha Hb Hu) as Hi. unfold JEL in Hi. cbn [isT] in Hi. revert Hi. sjx. intros Hi.
      apply E_sym. eapply E_conv; [exact Hi | apply E_sym, eq_Ele; [exact GL | exact Hc]].
    + sj. eapply T_conv; [exact Hh |].
      assert (Hu : tty (EIdA _ (tV 7) (tV 4) (tV 3) :: DC _ kB) (tV 0) tUnit) by (eapply T_var'; [exact GL | sj]).
      lazymatch type of Hu with tty ?G0 _ _ =>
        assert (Hc : teq G0 (tApp3 (tV 7) (tV 5) (tV 5) (tInl tTt)) (tApp3 (tV 7) (tV 5) (tV 4) (tInl (tV 0))) (codeTy kB)) end.
      { eapply eq_app3; [exact Hf | apply E_refl, Ha | | | sj].
        - sj. apply unit_eq; [exact Ha | exact Hb].
        - sj. eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, GL | exact Hu] | apply T_unit, GL]. }
      apply eq_Elc; [exact GL | exact Hc |].
      pose proof (JE_inl _ kB _ _ _ _ _ _ (tV 0) GL HX Hf Hg Ha Hb Hu) as Hi. unfold JEL in Hi. cbn [isT] in Hi. revert Hi. sjx. intros Hi.
      apply E_sym. eapply E_conv; [exact Hi | apply E_sym, eq_Ele; [exact GL | exact Hc]].
  - destruct (V1 _ GR) as (HX & Hf & Hg & Ha & Hb).
    assert (Hz : tty (tUnit :: DC kA kB) (tInr (tV 0)) (EIdTy kA (tV 8) (tV 5) (tV 4))).
    { rewrite EIdTy_A. eapply (T_inr _ _ _ _ (lvl kA)); [eapply T_var'; [exact GR | sj] |].
      replace (EIdA kA (tV 8) (tV 5) (tV 4)) with (twk (EIdA kA (tV 7) (tV 4) (tV 3))) by (unfold twk; rewrite tren_as_tsubst, EIdA_sub; reflexivity).
      exact (TTyping.T_wk _ _ _ _ _ HA (T_unit _ H8)). }
    unfold JCR. replace (tsubst sinr (JCP kA kB)) with (Elc kB (tApp3 (tV 7) (tV 5) (tV 4) (tInr (tV 0))) (JE kA kB (tV 7) (tV 6) (tV 5) (tV 4) (tInr (tV 0))))
      by (unfold JCP; sj).
    apply ty_errc; [exact GR | eapply ty_fapp; eauto | eapply ty_JE; eauto].
Qed.

Lemma ty_JCgen kA kB : tty (DC kA kB) (JCgen kA kB)
  (Elc kB (tApp3 (tV 6) (tV 4) (tV 3) (tV 2)) (JE kA kB (tV 6) (tV 5) (tV 4) (tV 3) (tV 2))).
Proof.
  destruct (ty_JC_parts kA kB) as (H1 & H2 & H3 & H4). pose proof (wfDC kA kB) as H8.
  rewrite JCgen_eq. eapply T_case'; [exact H1 | apply T_unitU, H8 | exact H2 | exact H3 | exact H4 | | unfold JCP; sj].
  eapply T_var'; [exact H8 |]. sj; try (destruct kA; reflexivity).
Qed.

Lemma HT_ren kA kB X f g r : tren r (HT kA kB X f g) = HT kA kB (tren r X) (tren r f) (tren r g).
Proof.
  unfold HT, REFL. cbn [tren]. rewrite !Ele_ren, !Elc_ren, ?ifT_ren. unfold tApp3, tApp2. cbn [tren].
  rewrite !sh_wk. cbn [upr]. rewrite ?ifT_ren. reflexivity.
Qed.
Lemma HT_wk kA kB X f g : twk (HT kA kB X f g) = HT kA kB (twk X) (twk f) (twk g). Proof. apply HT_ren. Qed.

Section InstC.
  Context (kA kB : kind) (Γ : list ttm) (X f g a b ca h : ttm) (HG : twf Γ) (HX : tty Γ X (codeTy kA))
    (Hf : tty Γ f (FT kA kB X)) (Hg : tty Γ g (GT kA kB X f)) (Ha : tty Γ a (Ele kA X)) (Hb : tty Γ b (Ele kA X))
    (Hca : tty Γ ca (Elc kA X a)) (Hh : tty Γ h (HT kA kB X f g)).

  Lemma sbs_DC e : tty Γ e (EIdTy kA X a b) -> sbs (sl [h; ca; e; b; a; g; f; X]) Γ (DC kA kB).
  Proof.
    intros He. pose proof (sbs_DE kA kB Γ X f g a b HG HX Hf Hg Ha Hb e He) as Hs.
    unfold DC. apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | exact Hs |] |]; unfold HT in *; sj; assumption.
  Qed.

  Lemma JC_sl e : JC kA kB f g a b e ca h = tsubst (sl [h; ca; e; b; a; g; f; X]) (JCgen kA kB).
  Proof. unfold JC. eapply clb_subst; [apply clb_JCgen |]. intros n Hn. do 7 (destruct n as [|n]; [reflexivity |]). lia. Qed.

  Lemma ty_JC e : tty Γ e (EIdTy kA X a b) ->
    tty Γ (JC kA kB f g a b e ca h) (Elc kB (tApp3 f a b e) (JE kA kB f g a b e)).
  Proof.
    intros He. rewrite JC_sl. pose proof (subst_ty _ _ _ _ _ HG (sbs_DC e He) (ty_JCgen kA kB)) as H.
    revert H. sj. auto.
  Qed.

  Lemma JC_inl c : tty Γ c (EIdA kA X a b) ->
    teq Γ (JC kA kB f g a b (tInl c) ca h) (tinst (tsubst (ups (sl [h; ca; tInl c; b; a; g; f; X])) (JCL kA kB)) c)
          (Elc kB (tApp3 f a b (tInl c)) (JE kA kB f g a b (tInl c))).
  Proof.
    intros Hc.
    assert (He : tty Γ (tInl c) (EIdTy kA X a b)).
    { rewrite EIdTy_A. eapply (T_inl _ _ _ _ (lvl kA)); [exact Hc | apply T_unitU, HG]. }
    pose proof (sbs_DC _ He) as Hs.
    destruct (ty_JC_parts kA kB) as (H1 & H2 & H3 & H4).
    rewrite JC_sl, JCgen_eq. cbn [tsubst sl scons].
    replace (Elc kB (tApp3 f a b (tInl c)) (JE kA kB f g a b (tInl c)))
      with (tinst (tsubst (ups (sl [h; ca; tInl c; b; a; g; f; X])) (JCP kA kB)) (tInl c)) by (unfold JCP; sj).
    eapply case_inl_inst; [exact HG | exact Hs | exact H1 | apply T_unitU, (wfDC kA kB) | exact H2 | exact H3 | exact H4 |].
    rewrite EIdA_sub. sj. exact Hc.
  Qed.
End InstC.

Lemma JC_beta kA kB Γ X f g a ca h : twf Γ -> tty Γ X (codeTy kA) -> tty Γ f (FT kA kB X) -> tty Γ g (GT kA kB X f) ->
  tty Γ a (Ele kA X) -> tty Γ ca (Elc kA X a) -> tty Γ h (HT kA kB X f g) ->
  teq Γ (JC kA kB f g a a (tInl (REFL kA)) ca h) (tApp2 h a ca)
        (Elc kB (tApp3 f a a (tInl (REFL kA))) (JE kA kB f g a a (tInl (REFL kA)))).
Proof.
  intros HG HX Hf Hg Ha Hca Hh.
  assert (Hr : tty Γ (tInl (REFL kA)) (EIdTy kA X a a)) by (apply ty_refl_E; auto).
  assert (Hcode : tty Γ (tApp3 f a a (tInl (REFL kA))) (codeTy kB)) by (eapply ty_fapp; eauto).
  assert (Hd0 : tty Γ (tApp2 h a ca) (Elc kB (tApp3 f a a (tInl (REFL kA))) (tApp g a))).
  { eapply T_app2; [exact Hh | exact Ha | | unfold tinst2; sjx]. unfold tinst. rewrite Elc_sub. sjx. exact Hca. }
  assert (Hd : tty Γ (tApp2 h a ca) (Elc kB (tApp3 f a a (tInl (REFL kA))) (JE kA kB f g a a (tInl (REFL kA))))).
  { eapply T_conv; [exact Hd0 | apply eq_Elc; [exact HG | apply E_refl, Hcode | apply E_sym, (JE_beta kA kB Γ X f g a HG HX Hf Hg Ha)]]. }
  eapply E_trans; [eapply JC_inl; [exact HG | exact HX | exact Hf | exact Hg | exact Ha | exact Ha | exact Hca | exact Hh |] |].
  { destruct kA; cbn [EIdA REFL isT]; [apply T_refl, Ha | apply T_tt, HG | apply T_tt, HG]. }
  destruct kA as [i|i|]; unfold JCL; cbn [isT REFL] in *; sjx; [| apply E_refl, Hd | apply E_refl, Hd].
  assert (HA : tty Γ (Ele (kT i) X) (tSort (TU i))) by (apply (ty_Ele _ (kT i)); auto).
  assert (G1 : twf (Ele (kT i) X :: Γ)) by (eapply twf_cons; eauto).
  assert (HId : tty (Ele (kT i) X :: Γ) (tId (twk (Ele (kT i) X)) (twk a) (tV 0)) (tSort (TU i))).
  { eapply T_id; [eapply T_wk'; [exact HA | exact HA | reflexivity] | eapply T_wk'; [exact Ha | exact HA | reflexivity] |
      eapply T_var'; [exact G1 | reflexivity]]. }
  assert (G2 : twf (tId (twk (Ele (kT i) X)) (twk a) (tV 0) :: Ele (kT i) X :: Γ)) by (eapply twf_cons; eauto).
  assert (HX2 := wk2_ty _ _ _ _ _ G2 HX). assert (Hf2 := wk2_ty _ _ _ _ _ G2 Hf). assert (Hg2 := wk2_ty _ _ _ _ _ G2 Hg).
  assert (Ha2 := wk2_ty _ _ _ _ _ G2 Ha).
  rewrite !FT_wk in Hf2. rewrite !GT_wk in Hg2.
  assert (HX2' : tty (tId (twk (Ele (kT i) X)) (twk a) (tV 0) :: Ele (kT i) X :: Γ) (twk (twk X)) (codeTy (kT i)))
    by (revert HX2; unfold twk; rewrite !codeTy_ren; auto). clear HX2. rename HX2' into HX2.
  assert (Ha2' : tty (tId (twk (Ele (kT i) X)) (twk a) (tV 0) :: Ele (kT i) X :: Γ) (twk (twk a)) (Ele (kT i) (twk (twk X))))
    by (revert Ha2; unfold twk; rewrite !Ele_ren; auto).
  assert (Hy : tty (tId (twk (Ele (kT i) X)) (twk a) (tV 0) :: Ele (kT i) X :: Γ) (tV 1) (Ele (kT i) (twk (twk X))))
    by (eapply T_var'; [exact G2 | sj]).
  assert (Hq : tty (tId (twk (Ele (kT i) X)) (twk a) (tV 0) :: Ele (kT i) X :: Γ) (tInl (tV 0)) (EIdTy (kT i) (twk (twk X)) (twk (twk a)) (tV 1))).
  { cbn [EIdTy]. eapply (T_inl _ _ _ _ i); [eapply T_var'; [exact G2 | sj] | apply T_unitU, G2]. }
  eapply E_conv; [eapply E_J_beta with (A := Ele (kT i) X) (a := a) (s := TU (lvl kB)) (i := i) |].
  - exact HA.
  - exact Ha.
  - apply ty_Elc; [exact G2 | eapply ty_fapp | eapply ty_JE]; eauto. 
  - sjx. exact Hd.
  - sjx. apply E_refl, ty_Elc; [exact HG | exact Hcode | eapply ty_JE; eauto].
Qed.

(** ** Iterated β *)

Ltac sub_pw := rewrite ?tsubst_tsubst; apply tsubst_ext;
  intros [|[|[|n]]]; cbn; try reflexivity; unfold twk; rewrite ?tsubst_tren; cbn;
  rewrite ?tsubst_tren; cbn; rewrite ?tsubst_tren; cbn; rewrite ?tsubst_id; try reflexivity;
  rewrite ?tsubst_tren, ?tren_tren; cbn; first [reflexivity | apply tsubst_id_ext; intros; reflexivity | symmetry; apply tsubst_id_ext; intros; reflexivity].

Lemma sbs_one Γ A x : twf Γ -> tty Γ x A -> sbs (scons x tV) Γ (A :: Γ).
Proof. intros HG Hx. apply sbs_scons; [exact HG | apply sbs_id, HG | rewrite tsubst_id; exact Hx]. Qed.

Lemma eq_beta2 Γ A B t D x y s1 s2 :
  twf Γ -> tty Γ A (tSort s1) -> tty (A :: Γ) B (tSort s2) -> tty (B :: A :: Γ) t D ->
  tty Γ x A -> tty Γ y (tinst B x) ->
  teq Γ (tApp2 (tLam (tLam t)) x y) (tinst2 t x y) (tinst2 D x y).
Proof.
  intros HG HA HB Ht Hx Hy.
  pose proof (sbs_one _ _ _ HG Hx) as S1.
  pose proof (subst_ty _ _ _ _ _ HG S1 HB) as HB1. cbn in HB1.
  assert (G1 : twf (tsubst (scons x tV) B :: Γ)) by (eapply twf_cons; eauto).
  pose proof (subst_ty _ _ _ _ _ G1 (sbs_up _ _ _ _ _ HG S1 HB1) Ht) as Ht1.
  assert (HG1 : twf (A :: Γ)) by (eapply twf_cons; eauto).
  assert (E1 : teq Γ (tApp (tLam (tLam t)) x) (tLam (tsubst (ups (scons x tV)) t)) (tPi (tsubst (scons x tV) B) (tsubst (ups (scons x tV)) D))).
  { change (tLam (tsubst (ups (scons x tV)) t)) with (tinst (tLam t) x).
    change (tPi (tsubst (scons x tV) B) (tsubst (ups (scons x tV)) D)) with (tinst (tPi B D) x).
    eapply E_beta; [exact HA | eapply T_lam; [exact HB | exact Ht] | exact Hx]. }
  replace (tinst2 t x y) with (tinst (tsubst (ups (scons x tV)) t) y) by (unfold tinst, tinst2; sub_pw).
  replace (tinst2 D x y) with (tinst (tsubst (ups (scons x tV)) D) y) by (unfold tinst, tinst2; sub_pw).
  unfold tApp2. eapply E_trans; [eapply C_app'; [exact E1 | apply E_refl, Hy | reflexivity] |].
  eapply E_beta; [exact HB1 | exact Ht1 | exact Hy].
Qed.

Lemma eq_beta3 Γ A B C' t D x y z s1 s2 s3 :
  twf Γ -> tty Γ A (tSort s1) -> tty (A :: Γ) B (tSort s2) -> tty (B :: A :: Γ) C' (tSort s3) -> tty (C' :: B :: A :: Γ) t D ->
  tty Γ x A -> tty Γ y (tinst B x) -> tty Γ z (tinst2 C' x y) ->
  teq Γ (tApp3 (tLam (tLam (tLam t))) x y z) (tinst3 t x y z) (tinst3 D x y z).
Proof.
  intros HG HA HB HC Ht Hx Hy Hz.
  pose proof (sbs_one _ _ _ HG Hx) as S1.
  pose proof (subst_ty _ _ _ _ _ HG S1 HB) as HB1. cbn in HB1.
  assert (G1 : twf (tsubst (scons x tV) B :: Γ)) by (eapply twf_cons; eauto).
  pose proof (sbs_up _ _ _ _ _ HG S1 HB1) as S2.
  pose proof (subst_ty _ _ _ _ _ G1 S2 HC) as HC1.
  assert (G2 : twf (tsubst (ups (scons x tV)) C' :: tsubst (scons x tV) B :: Γ)) by (eapply twf_cons; eauto).
  pose proof (subst_ty _ _ _ _ _ G2 (sbs_up _ _ _ _ _ G1 S2 HC1) Ht) as Ht1.
  assert (HG1 : twf (A :: Γ)) by (eapply twf_cons; eauto).
  assert (HG2 : twf (B :: A :: Γ)) by (eapply twf_cons; eauto).
  assert (E1 : teq Γ (tApp (tLam (tLam (tLam t))) x) (tLam (tLam (tsubst (ups (ups (scons x tV))) t)))
                 (tPi (tsubst (scons x tV) B) (tPi (tsubst (ups (scons x tV)) C') (tsubst (ups (ups (scons x tV))) D)))).
  { change (tLam (tLam (tsubst (ups (ups (scons x tV))) t))) with (tinst (tLam (tLam t)) x).
    change (tPi (tsubst (scons x tV) B) (tPi (tsubst (ups (scons x tV)) C') (tsubst (ups (ups (scons x tV))) D)))
      with (tinst (tPi B (tPi C' D)) x).
    eapply E_beta; [exact HA | eapply T_lam; [exact HB | eapply T_lam; [exact HC | exact Ht]] | exact Hx]. }
  assert (Hz' : tty Γ z (tinst (tsubst (ups (scons x tV)) C') y))
    by (replace (tinst (tsubst (ups (scons x tV)) C') y) with (tinst2 C' x y) by (unfold tinst, tinst2; sub_pw); exact Hz).
  pose proof (eq_beta2 _ _ _ _ _ y z _ _ HG HB1 HC1 Ht1 Hy Hz') as H.
  replace (tinst3 t x y z) with (tinst2 (tsubst (ups (ups (scons x tV))) t) y z) by (unfold tinst3, tinst2; sub_pw).
  replace (tinst3 D x y z) with (tinst2 (tsubst (ups (ups (scons x tV))) D) y z) by (unfold tinst3, tinst2; sub_pw).
  eapply E_trans; [| exact H]. unfold tApp3, tApp2.
  eapply C_app'; [eapply C_app'; [exact E1 | apply E_refl, Hy | reflexivity] | apply E_refl, Hz' |].
  unfold tinst, tinst2. sub_pw.
Qed.

Lemma eq_beta3_ren r Γ Δ X1 X2 X3 t T x y z s1 s2 s3 : twf Δ -> rok r Γ Δ ->
  tty Γ X1 (tSort s1) -> tty (X1 :: Γ) X2 (tSort s2) -> tty (X2 :: X1 :: Γ) X3 (tSort s3) -> tty (X3 :: X2 :: X1 :: Γ) t T ->
  tty Δ x (tren r X1) -> tty Δ y (tinst (tren (upr r) X2) x) -> tty Δ z (tinst2 (tren (upr (upr r)) X3) x y) ->
  teq Δ (tApp3 (tren r (tLam (tLam (tLam t)))) x y z) (tinst3 (tren (upr (upr (upr r))) t) x y z)
        (tinst3 (tren (upr (upr (upr r))) T) x y z).
Proof.
  intros HD Hr H1 H2 H3 Ht Hx Hy Hz.
  assert (R1 := rok_up _ _ _ X1 Hr). assert (R2 := rok_up _ _ _ X2 R1). assert (R3 := rok_up _ _ _ X3 R2).
  assert (K1 : tty Δ (tren r X1) (tSort s1)) by (eapply ty_ren'; [exact HD | exact Hr | exact H1 | reflexivity]).
  assert (D1 : twf (tren r X1 :: Δ)) by (eapply twf_cons; eauto).
  assert (K2 : tty (tren r X1 :: Δ) (tren (upr r) X2) (tSort s2)) by (eapply ty_ren'; [exact D1 | exact R1 | exact H2 | reflexivity]).
  assert (D2 : twf (tren (upr r) X2 :: tren r X1 :: Δ)) by (eapply twf_cons; eauto).
  assert (K3 : tty (tren (upr r) X2 :: tren r X1 :: Δ) (tren (upr (upr r)) X3) (tSort s3))
    by (eapply ty_ren'; [exact D2 | exact R2 | exact H3 | reflexivity]).
  assert (D3 : twf (tren (upr (upr r)) X3 :: tren (upr r) X2 :: tren r X1 :: Δ)) by (eapply twf_cons; eauto).
  cbn [tren]. eapply eq_beta3; [exact HD | exact K1 | exact K2 | exact K3 | | exact Hx | exact Hy | exact Hz].
  eapply ty_ren'; [exact D3 | exact R3 | exact Ht | reflexivity].
Qed.



(** ** The erased layer of [J] at an instance *)

Definition IdCtx kA EA := EIdTy kA (twk (twk EA)) (tV 1) (tV 0) :: Ele kA (twk EA) :: Ele kA EA :: nil.
Definition reflsub kA : nat -> ttm := scons (tInl (REFL kA)) (scons (tV 0) (scons (tV 0) (fun n => tV (S n)))).

Section JInstE.
  Context (Γ : list ttm) (kA kB : kind) (EA EB Ed : ttm) (HG : twf Γ) (HA : tty Γ EA (codeTy kA))
    (HB : tty (Ele (kT (lvl kA)) (idE kA (twk (twk EA)) (tV 1) (tV 0)) :: Ele kA (twk EA) :: Ele kA EA :: Γ) EB (codeTy kB))
    (Hd : tty (Ele kA EA :: Γ) Ed (Ele kB (tsubst (reflsub kA) EB))).

  Local Notation G1 := (Ele kA EA :: Γ).
  Local Notation G2 := (Ele kA (twk EA) :: Ele kA EA :: Γ).
  Lemma ji_G1 : twf G1. Proof. apply twf_extE; auto. Qed.
  Lemma ji_A1 : tty G1 (twk EA) (codeTy kA). Proof. eapply ty_wkcode; [exact HA | apply ty_Ele; auto]. Qed.
  Lemma ji_G2 : twf G2. Proof. apply twf_extE; [exact ji_G1 | exact ji_A1]. Qed.
  Lemma ji_A2 : tty G2 (twk (twk EA)) (codeTy kA). Proof. eapply ty_wkcode; [exact ji_A1 | apply ty_Ele; [exact ji_G1 | exact ji_A1]]. Qed.
  Lemma ji_x : tty G2 (tV 1) (Ele kA (twk (twk EA))). Proof. eapply T_var'; [exact ji_G2 | sj]. Qed.
  Lemma ji_y : tty G2 (tV 0) (Ele kA (twk (twk EA))). Proof. eapply T_var'; [exact ji_G2 | sj]. Qed.
  Lemma ji_Id : tty G2 (EIdTy kA (twk (twk EA)) (tV 1) (tV 0)) (tSort (TU (lvl kA))).
  Proof. apply ty_EIdTy; [exact ji_G2 | exact ji_A2 | exact ji_x | exact ji_y]. Qed.
  Lemma ji_G3 : twf (EIdTy kA (twk (twk EA)) (tV 1) (tV 0) :: G2). Proof. eapply twf_cons; [exact ji_G2 | exact ji_Id]. Qed.

  Lemma ji_B : tty (EIdTy kA (twk (twk EA)) (tV 1) (tV 0) :: G2) EB (codeTy kB).
  Proof.
    eapply ctx_conv1; [exact ji_G3 | exact ji_Id | | exact HB].
    apply E_sym, eq_Ele_idE; [exact ji_G2 | exact ji_A2 | exact ji_x | exact ji_y].
  Qed.

  Lemma ji_f : tty Γ (tLam (tLam (tLam EB))) (FT kA kB EA).
  Proof.
    unfold FT. eapply T_lam; [apply ty_Ele; auto |]. eapply T_lam; [apply ty_Ele; [exact ji_G1 | exact ji_A1] |].
    eapply T_lam; [exact ji_Id | exact ji_B].
  Qed.

  (** β for the motive, after a renaming. *)
  Lemma ji_beta r Δ x y z : twf Δ -> rok r Γ Δ -> tty Δ x (Ele kA (tren r EA)) -> tty Δ y (Ele kA (tren r EA)) ->
    tty Δ z (EIdTy kA (tren r EA) x y) ->
    teq Δ (tApp3 (tren r (tLam (tLam (tLam EB)))) x y z) (tinst3 (tren (upr (upr (upr r))) EB) x y z) (codeTy kB).
  Proof.
    intros HD Hr Hx Hy Hz. replace (codeTy kB) with (tinst3 (tren (upr (upr (upr r))) (codeTy kB)) x y z)
      by (unfold tinst3; rewrite codeTy_ren, codeTy_sub; reflexivity).
    eapply eq_beta3_ren; [exact HD | exact Hr | apply ty_Ele; auto | apply ty_Ele; [exact ji_G1 | exact ji_A1] | exact ji_Id | exact ji_B | | |].
    - revert Hx; sjy; rewrite ?tsubst_tren; cbn [scons]; rewrite <- ?tren_as_tsubst; intros; assumption.
    - revert Hy; sjy; rewrite ?tsubst_tren; cbn [scons]; rewrite <- ?tren_as_tsubst; intros; assumption.
    - revert Hz; sjy; rewrite ?tsubst_tren; cbn [scons]; rewrite <- ?tren_as_tsubst; intros; assumption.
    Unshelve. - revert Hz; sjy; rewrite ?tsubst_tren; cbn [scons]; rewrite <- ?tren_as_tsubst; intros; assumption.
  Qed.

  Lemma ji_g : tty Γ (tLam Ed) (GT kA kB EA (tLam (tLam (tLam EB)))).
  Proof.
    unfold GT. eapply T_lam; [apply ty_Ele; auto |]. eapply T_conv; [exact Hd |].
    apply eq_Ele; [exact ji_G1 |]. apply E_sym.
    replace (tsubst (reflsub kA) EB) with (tinst3 (tren (upr (upr (upr S))) EB) (tV 0) (tV 0) (tInl (REFL kA))).
    - apply ji_beta; [exact ji_G1 | apply rok_wk | eapply T_var'; [exact ji_G1 | sj] | eapply T_var'; [exact ji_G1 | sj] |].
      apply ty_refl_E; [exact ji_G1 | eapply ty_wkcode; [exact HA | apply ty_Ele; auto] | eapply T_var'; [exact ji_G1 | sj]].
    - unfold tinst3, reflsub. rewrite tsubst_tren. apply tsubst_ext. intros [|[|[|n]]]; reflexivity.
  Qed.
End JInstE.

Lemma tren_id' t : tren (fun n => n) t = t. Proof. rewrite tren_as_tsubst. apply tsubst_id. Qed.
Lemma rok_id Γ : rok (fun n => n) Γ Γ. Proof. intros n B E'. rewrite tren_id'. exact E'. Qed.

(** ** Translation facts about [J] *)

Lemma E_inst3 B a b e : E (inst3 B a b e) = tinst3 (E B) (E a) (E b) (E e).
Proof. unfold inst3. rewrite E_subst. apply tsubst_ext. intros [|[|[|n]]]; reflexivity. Qed.

Lemma E_reflinst kA B : E (reflinst kA B) = tsubst (reflsub kA) (E B).
Proof. unfold reflinst. rewrite E_subst. apply tsubst_ext. intros [|[|[|n]]]; reflexivity. Qed.

Lemma ctxE_Jctx G A kA : ctxE (Jctx G A kA) =
  Ele (kT (lvl kA)) (idE kA (twk (twk (E A))) (tV 1) (tV 0)) :: Ele kA (twk (E A)) :: Ele kA (E A) :: ctxE G.
Proof. unfold Jctx. cbn [ctxE]. rewrite E_id, !E_wk. reflexivity. Qed.

Lemma E_J kA kB A B d a b e :
  E (Syntax.tJ kA kB A B d a b e) = JE kA kB (tLam (tLam (tLam (E B)))) (tLam (E d)) (E a) (E b) (E e).
Proof. reflexivity. Qed.

(** The erased layer of [J] and of its β-rule. *)
Lemma J_E G A B d a b e kA kB : twf (ctxE G) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (Jctx G A kA)) (E B) (codeTy kB) -> tty (ctxE (evar A kA :: G)) (E d) (Ele kB (E (reflinst kA B))) ->
  tty (ctxE G) (E a) (Ele kA (E A)) -> tty (ctxE G) (E b) (Ele kA (E A)) ->
  tty (ctxE G) (E e) (Ele (kT (lvl kA)) (E (tid kA A a b))) ->
  tty (ctxE G) (E (Syntax.tJ kA kB A B d a b e)) (Ele kB (E (inst3 B a b e))).
Proof.
  intros HG HA HB Hd Ha Hb He. rewrite ctxE_Jctx in HB. cbn [ctxE] in Hd. rewrite E_reflinst in Hd.
  rewrite E_id in He.
  assert (He' : tty (ctxE G) (E e) (EIdTy kA (E A) (E a) (E b))) by (eapply T_conv; [exact He | apply eq_Ele_idE; auto]).
  rewrite E_J, E_inst3. eapply T_conv; [eapply ty_JE; [exact HG | exact HA | apply ji_f | apply ji_g | exact Ha | exact Hb | exact He']; auto |].
  apply eq_Ele; [exact HG |].
  pose proof (ji_beta (ctxE G) kA kB (E A) (E B) HG HA HB (fun n => n) (ctxE G) (E a) (E b) (E e) HG (rok_id _)) as H.
  rewrite !tren_id' in H. replace (tren (upr (upr (upr (fun n => n)))) (E B)) with (E B) in H
    by (symmetry; rewrite <- (tren_id' (E B)) at 2; apply tren_ext; intros [|[|[|n]]]; reflexivity).
  apply H; auto.
Qed.

Lemma C_J kA kB A B d a b e :
  C (Syntax.tJ kA kB A B d a b e) =
  JC kA kB (tren ece (tLam (tLam (tLam (E B))))) (tren ece (tLam (E d))) (Ec a) (Ec b) (Ec e) (C a) (tLam (tLam (C d))).
Proof. reflexivity. Qed.

Lemma Ec_J kA kB A B d a b e :
  Ec (Syntax.tJ kA kB A B d a b e) = JE kA kB (tren ece (tLam (tLam (tLam (E B))))) (tren ece (tLam (E d))) (Ec a) (Ec b) (Ec e).
Proof. unfold Ec at 1. rewrite E_J, JE_ren. reflexivity. Qed.

Lemma Ec_inst3 B a b e : Ec (inst3 B a b e) = tinst3 (tren (upr (upr (upr ece))) (E B)) (Ec a) (Ec b) (Ec e).
Proof.
  unfold Ec at 1. rewrite E_inst3. unfold tinst3. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext.
  intros [|[|[|n]]]; reflexivity.
Qed.

(** The contracted layer of [J]. *)
Lemma J_C_h G A B d kA kB : twf (ctxE G) -> twf (ctxC (evar A kA :: G)) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (Jctx G A kA)) (E B) (codeTy kB) -> tty (ctxE (evar A kA :: G)) (E d) (Ele kB (E (reflinst kA B))) ->
  tty (ctxC (evar A kA :: G)) (C d) (Elc kB (Ec (reflinst kA B)) (Ec d)) ->
  tty (ctxC G) (tLam (tLam (C d))) (HT kA kB (Ec A) (tren ece (tLam (tLam (tLam (E B))))) (tren ece (tLam (E d)))).
Proof.
  intros HGE HGC1 HA HB Hd Hcd.
  pose proof (proj1 (twf_inv _ _ HGC1)) as HG1. pose proof (proj1 (twf_inv _ _ HG1)) as HG. cbn [ctxC] in HGC1, HG1, HG.
  rewrite ctxE_Jctx in HB. cbn [ctxE] in Hd. rewrite E_reflinst in Hd.
  pose proof (ji_f _ _ _ _ _ HGE HA HB) as Hf. pose proof (ji_g _ _ _ _ _ _ HGE HA HB Hd) as Hg.
  assert (HcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
  assert (Hcf : tty (ctxC G) (tren ece (tLam (tLam (tLam (E B))))) (FT kA kB (Ec A))).
  { unfold Ec. rewrite <- FT_ren. eapply ty_ren; [exact HG | apply rok_ece | exact Hf]. }
  assert (Hcg : tty (ctxC G) (tren ece (tLam (E d))) (GT kA kB (Ec A) (tren ece (tLam (tLam (tLam (E B))))))).
  { unfold Ec. rewrite <- GT_ren. eapply ty_ren; [exact HG | apply rok_ece | exact Hg]. }
  (* the contracted base case *)
  set (D2 := Elc kA (twk (Ec A)) (tV 0) :: Ele kA (Ec A) :: ctxC G).
  assert (Hr2 : rok (fun n => S (S (ece n))) (ctxE G) D2).
  { exact (rok_comp ece (fun m => S (S m)) _ _ _ (rok_ece G) (rok_comp S S _ _ _ (rok_wk _ _) (rok_wk _ _))). }
  enough (Hch : tty (ctxC G) (tLam (tLam (C d))) (HT kA kB (Ec A) (tren ece (tLam (tLam (tLam (E B))))) (tren ece (tLam (E d))))) by exact Hch.
  { unfold HT. eapply T_lam; [apply ty_Ele; auto |]. eapply (T_lam _ _ _ _ (TU (lvl kA))); [apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HcA | apply ty_Ele; auto] | apply ty_v0E; auto] |].
    cbn [ctxC] in Hcd. fold D2. eapply T_conv; [exact Hcd |]. apply eq_Elc; [exact HGC1 | |].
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
      eapply T_var'; [exact HGC1 |]. cbn [tnth option_map D2]. unfold twk, Ec. rewrite !Ele_ren, !tren_tren. reflexivity. }
Qed.

Lemma J_C G A B d a b e kA kB : twf (ctxE G) -> twf (ctxC (evar A kA :: G)) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (Jctx G A kA)) (E B) (codeTy kB) -> tty (ctxE (evar A kA :: G)) (E d) (Ele kB (E (reflinst kA B))) ->
  tty (ctxC (evar A kA :: G)) (C d) (Elc kB (Ec (reflinst kA B)) (Ec d)) ->
  tty (ctxE G) (E a) (Ele kA (E A)) -> tty (ctxE G) (E b) (Ele kA (E A)) ->
  tty (ctxE G) (E e) (Ele (kT (lvl kA)) (E (tid kA A a b))) -> tty (ctxC G) (C a) (Elc kA (Ec A) (Ec a)) ->
  tty (ctxC G) (C (Syntax.tJ kA kB A B d a b e)) (Elc kB (Ec (inst3 B a b e)) (Ec (Syntax.tJ kA kB A B d a b e))).
Proof.
  intros HGE HGC1 HA HB Hd Hcd Ha Hb He Hca.
  pose proof (proj1 (twf_inv _ _ HGC1)) as HG1. pose proof (proj1 (twf_inv _ _ HG1)) as HG. cbn [ctxC] in HGC1, HG1, HG.
  rewrite ctxE_Jctx in HB. cbn [ctxE] in Hd. rewrite E_reflinst in Hd.
  pose proof (ji_f _ _ _ _ _ HGE HA HB) as Hf. pose proof (ji_g _ _ _ _ _ _ HGE HA HB Hd) as Hg.
  assert (HcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
  assert (Hcf : tty (ctxC G) (tren ece (tLam (tLam (tLam (E B))))) (FT kA kB (Ec A))).
  { unfold Ec. rewrite <- FT_ren. eapply ty_ren; [exact HG | apply rok_ece | exact Hf]. }
  assert (Hcg : tty (ctxC G) (tren ece (tLam (E d))) (GT kA kB (Ec A) (tren ece (tLam (tLam (tLam (E B))))))).
  { unfold Ec. rewrite <- GT_ren. eapply ty_ren; [exact HG | apply rok_ece | exact Hg]. }
  assert (Hcea : tty (ctxC G) (Ec a) (Ele kA (Ec A))) by (apply eC_ty; auto).
  assert (Hceb : tty (ctxC G) (Ec b) (Ele kA (Ec A))) by (apply eC_ty; auto).
  assert (Hcee : tty (ctxC G) (Ec e) (EIdTy kA (Ec A) (Ec a) (Ec b))).
  { eapply T_conv; [apply (eC_ty G e (tid kA A a b) (kT (lvl kA))); auto |]. rewrite Ec_id. apply eq_Ele_idE; auto. }
  (* the contracted base case *)
  set (D2 := Elc kA (twk (Ec A)) (tV 0) :: Ele kA (Ec A) :: ctxC G).
  assert (Hr2 : rok (fun n => S (S (ece n))) (ctxE G) D2).
  { exact (rok_comp ece (fun m => S (S m)) _ _ _ (rok_ece G) (rok_comp S S _ _ _ (rok_wk _ _) (rok_wk _ _))). }
  assert (Hch : tty (ctxC G) (tLam (tLam (C d))) (HT kA kB (Ec A) (tren ece (tLam (tLam (tLam (E B))))) (tren ece (tLam (E d))))).
  { unfold HT. eapply T_lam; [apply ty_Ele; auto |]. eapply (T_lam _ _ _ _ (TU (lvl kA))); [apply ty_Elc; [exact HG1 | eapply ty_wkcode; [exact HcA | apply ty_Ele; auto] | apply ty_v0E; auto] |].
    cbn [ctxC] in Hcd. fold D2. eapply T_conv; [exact Hcd |]. apply eq_Elc; [exact HGC1 | |].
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
      eapply T_var'; [exact HGC1 |]. cbn [tnth option_map D2]. unfold twk, Ec. rewrite !Ele_ren, !tren_tren. reflexivity. }
  rewrite C_J, Ec_J, Ec_inst3.
  eapply T_conv; [eapply ty_JC; [exact HG | exact HcA | exact Hcf | exact Hcg | exact Hcea | exact Hceb | exact Hca | exact Hch | exact Hcee] |].
  apply eq_Elc; [exact HG | | apply E_refl; eapply ty_JE; eauto].
  pose proof (ji_beta (ctxE G) kA kB (E A) (E B) HGE HA HB ece (ctxC G) (Ec a) (Ec b) (Ec e) HG (rok_ece G) Hcea Hceb Hcee) as H.
  exact H.
Qed.

(** ** The validity layer *)

Lemma ty_transp Γ kA X a y q ca : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> tty Γ y (Ele kA X) ->
  tty Γ q (tId (Ele kA X) a y) -> tty Γ ca (Elc kA X a) -> tty Γ (transp (Elc kA (twk X) (tV 0)) q ca) (Elc kA X y).
Proof.
  intros HG HX Ha Hy Hq Hca. unfold transp.
  assert (HAs : tty Γ (Ele kA X) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
  assert (G1 : twf (Ele kA X :: Γ)) by (eapply twf_cons; eauto).
  assert (GD : twf (tId (twk (Ele kA X)) (twk a) (tV 0) :: Ele kA X :: Γ)).
  { eapply twf_cons; [exact G1 |]. eapply T_id; [eapply T_wk'; [exact HAs | exact HAs | reflexivity] |
      eapply T_wk'; [exact Ha | exact HAs | reflexivity] | eapply T_var'; [exact G1 | reflexivity]]. }
  eapply T_J' with (A := Ele kA X) (a := a) (b := y) (s := TU (lvl kA)) (i := lvl kA); [exact HAs | exact Ha | | | exact Hq |].
  - rewrite Elc_ren. cbn [tren]. apply ty_Elc; [exact GD | | eapply T_var'; [exact GD | sjy]].
    unfold twk. rewrite tren_tren. rewrite <- (codeTy_ren (fun n => S (S n))). eapply ty_ren; [exact GD | | exact HX].
    exact (rok_comp S S _ _ _ (rok_wk _ _) (rok_wk _ _)).
  - unfold tinst2, twk. rewrite Elc_ren, Elc_sub, tren_tren, tsubst_tren. rewrite (tsubst_id_ext _ X) by (intros; reflexivity). sjx. exact Hca.
  - unfold tinst2, twk. rewrite Elc_ren, Elc_sub, tren_tren, tsubst_tren. rewrite (tsubst_id_ext _ X) by (intros; reflexivity). sjx.
Qed.

Lemma transp_refl Γ kA X a ca : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> tty Γ ca (Elc kA X a) ->
  teq Γ (transp (Elc kA (twk X) (tV 0)) tRefl ca) ca (Elc kA X a).
Proof.
  intros HG HX Ha Hca. unfold transp.
  assert (HAs : tty Γ (Ele kA X) (tSort (TU (lvl kA)))) by (apply ty_Ele; auto).
  assert (G1 : twf (Ele kA X :: Γ)) by (eapply twf_cons; eauto).
  assert (GD : twf (tId (twk (Ele kA X)) (twk a) (tV 0) :: Ele kA X :: Γ)).
  { eapply twf_cons; [exact G1 |]. eapply T_id; [eapply T_wk'; [exact HAs | exact HAs | reflexivity] |
      eapply T_wk'; [exact Ha | exact HAs | reflexivity] | eapply T_var'; [exact G1 | reflexivity]]. }
  replace (Elc kA X a) with (tinst2 (tren (fun n => match n with 0 => 1 | S n => S (S n) end) (Elc kA (twk X) (tV 0))) a tRefl)
    by (unfold tinst2, twk; rewrite Elc_ren, Elc_sub, tren_tren, tsubst_tren; rewrite (tsubst_id_ext _ X) by (intros; reflexivity); sjx).
  eapply E_J_beta with (A := Ele kA X) (s := TU (lvl kA)) (i := lvl kA); [exact HAs | exact Ha | |].
  - rewrite Elc_ren. cbn [tren]. apply ty_Elc; [exact GD | | eapply T_var'; [exact GD | sjy]].
    unfold twk. rewrite tren_tren. rewrite <- (codeTy_ren (fun n => S (S n))). eapply ty_ren; [exact GD | | exact HX].
    exact (rok_comp S S _ _ _ (rok_wk _ _) (rok_wk _ _)).
  - unfold tinst2, twk. rewrite Elc_ren, Elc_sub, tren_tren, tsubst_tren. rewrite (tsubst_id_ext _ X) by (intros; reflexivity). sjx. exact Hca.
Qed.

(** The validity of an identity proof, on [inl] and on [inr]. *)
Definition okI kA X b ca cb q :=
  match kA with
  | kT _ => tSq (tId (Elc kA X b) (transp (Elc kA (twk X) (tV 0)) q ca) cb)
  | kG _ => tSq (tId (Elc kA X tTt) ca cb)
  | kP => tTop
  end.

Ltac pw_sub := rewrite ?tren_as_tsubst, ?tsubst_tsubst; first [apply tsubst_ext; intros; reflexivity | apply tsubst_id_ext; intros; reflexivity | symmetry; apply tsubst_id_ext; intros; reflexivity].

Lemma okC_inst kA X b ca cb c x :
  tsubst (ups (scons c (scons x tV))) (okC kA X b ca cb) = okI kA (twk X) (twk b) (twk ca) (twk cb) (tV 0).
Proof.
  destruct kA; cbn [okC okI tsubst]; [| | reflexivity];
    unfold transp, twk; cbn [tsubst tren]; rewrite ?Elc_sub, ?Elc_ren; cbn [tsubst tren];
    rewrite ?Elc_sub, ?Elc_ren; repeat f_equal; pw_sub.
Qed.

Lemma okI_inst kA X b ca cb q :
  tinst (okI kA (twk X) (twk b) (twk ca) (twk cb) (tV 0)) q = okI kA X b ca cb q.
Proof.
  destruct kA; cbn [okI]; [| | reflexivity]; unfold tinst, transp, twk; cbn [tsubst tren];
    rewrite ?Elc_sub, ?Elc_ren; cbn [tsubst tren]; rewrite ?Elc_sub, ?Elc_ren; repeat f_equal; try reflexivity; pw_sub.
Qed.

Lemma ty_okI Γ kA X a b ca cb q : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> tty Γ b (Ele kA X) ->
  tty Γ ca (Elc kA X a) -> tty Γ cb (Elc kA X b) -> tty Γ q (EIdA kA X a b) -> tty Γ (okI kA X b ca cb q) (tSort TS).
Proof.
  intros HG HX Ha Hb Hca Hcb Hq. destruct kA as [i|i|]; cbn [okI EIdA] in *.
  - eapply (T_sq _ _ i). eapply T_id; [apply (ty_Elc _ (kT i)); auto | eapply ty_transp; [exact HG | exact HX | exact Ha | exact Hb | exact Hq | exact Hca] | exact Hcb].
  - eapply (T_sq _ _ i). eapply T_id; [apply (ty_Elc _ (kG i)); [auto | auto | apply T_tt, HG] | exact Hca | exact Hcb].
  - apply T_top, HG.
Qed.

Section IdCases.
  Context (Γ : list ttm) (kA : kind) (X a b ca cb c : ttm) (HG : twf Γ) (HX : tty Γ X (codeTy kA))
    (Ha : tty Γ a (Ele kA X)) (Hb : tty Γ b (Ele kA X)) (Hca : tty Γ ca (Elc kA X a)) (Hcb : tty Γ cb (Elc kA X b))
    (Hc : tty Γ c tUnit).

  Lemma idC_beta x : tty Γ x (EIdTy kA X a b) ->
    teq Γ (Elv (kT (lvl kA)) (idC kA X a b ca cb) x c)
          (tCase (tSort TS) (okI kA (twk X) (twk b) (twk ca) (twk cb) (tV 0)) tBot x) (tSort TS).
  Proof.
    intros Hx. unfold Elv. rewrite idC_okC.
    assert (H := eq_beta2 _ _ _ _ _ x c _ _ HG (ty_EIdTy Γ kA X a b HG HX Ha Hb)
                  (T_unit _ (id_G1 Γ kA X a b HG HX Ha Hb)) (ty_idC_body Γ kA X a b ca cb HG HX Ha Hb Hca Hcb) Hx Hc).
    unfold tinst2 in H at 2. cbn [tsubst] in H. unfold tinst2 in H. cbn [tsubst ups scons] in H.
    rewrite okC_inst in H. exact H.
  Qed.

  Lemma EIdA_ren' r : tren r (EIdA kA X a b) = EIdA kA (tren r X) (tren r a) (tren r b).
  Proof. destruct kA; reflexivity. Qed.

  Lemma ty_okI_body : tty (EIdA kA X a b :: Γ) (okI kA (twk X) (twk b) (twk ca) (twk cb) (tV 0)) (tSort TS).
  Proof.
    assert (HI := ty_EIdA Γ kA X a b HG HX Ha Hb).
    assert (G1 : twf (EIdA kA X a b :: Γ)) by (eapply twf_cons; eauto).
    apply ty_okI with (a := twk a); [exact G1 | eapply ty_wkcode; eauto | | | | |].
    - eapply T_wk'; [exact Ha | exact HI | unfold twk; apply Ele_ren].
    - eapply T_wk'; [exact Hb | exact HI | unfold twk; apply Ele_ren].
    - eapply T_wk'; [exact Hca | exact HI | unfold twk; apply Elc_ren].
    - eapply T_wk'; [exact Hcb | exact HI | unfold twk; apply Elc_ren].
    - eapply T_var'; [exact G1 | cbn; unfold twk; rewrite EIdA_ren'; reflexivity].
  Qed.

  Lemma idC_inl q : tty Γ q (EIdA kA X a b) ->
    teq Γ (Elv (kT (lvl kA)) (idC kA X a b ca cb) (tInl q) c) (okI kA X b ca cb q) (tSort TS).
  Proof.
    intros Hq. assert (HI := ty_EIdA Γ kA X a b HG HX Ha Hb).
    eapply E_trans; [apply idC_beta; rewrite EIdTy_A; eapply (T_inl _ _ _ _ (lvl kA)); [exact Hq | apply T_unitU, HG] |].
    rewrite <- (okI_inst kA X b ca cb q). change (tSort TS) with (tinst (tSort TS) (tInl q)) at 2.
    eapply E_case_inl with (s := TU 0) (i := lvl kA); [exact HI | | exact ty_okI_body | | exact Hq | apply T_unitU, HG].
    - apply T_sortS. eapply twf_cons; [exact HG | apply T_sumU; [exact HI | apply T_unitU, HG]].
    - apply T_bot. eapply twf_cons; [exact HG | apply T_unit, HG].
  Qed.

  Lemma idC_inr u : tty Γ u tUnit ->
    teq Γ (Elv (kT (lvl kA)) (idC kA X a b ca cb) (tInr u) c) tBot (tSort TS).
  Proof.
    intros Hu. assert (HI := ty_EIdA Γ kA X a b HG HX Ha Hb).
    eapply E_trans; [apply idC_beta; rewrite EIdTy_A; eapply (T_inr _ _ _ _ (lvl kA)); [exact Hu | exact HI] |].
    change tBot with (tinst tBot u) at 2. change (tSort TS) with (tinst (tSort TS) (tInr u)) at 2.
    eapply E_case_inr with (s := TU 0) (i := lvl kA); [apply T_unitU, HG | | exact ty_okI_body | | exact Hu | exact HI].
    - apply T_sortS. eapply twf_cons; [exact HG | apply T_sumU; [exact HI | apply T_unitU, HG]].
    - apply T_bot. eapply twf_cons; [exact HG | apply T_unit, HG].
  Qed.
End IdCases.

Lemma ty_idV Γ kA X a b ca cb x c : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> tty Γ b (Ele kA X) ->
  tty Γ ca (Elc kA X a) -> tty Γ cb (Elc kA X b) -> tty Γ x (EIdTy kA X a b) -> tty Γ c tUnit ->
  tty Γ (Elv (kT (lvl kA)) (idC kA X a b ca cb) x c) (tSort TS).
Proof.
  intros HG HX Ha Hb Hca Hcb Hx Hc. apply (ty_Elv _ _ (idE kA X a b)); [exact HG | apply ty_idE; auto | apply ty_idC_pred; auto | |].
  - eapply T_conv; [exact Hx | apply E_sym, eq_Ele_idE; auto].
  - eapply T_conv; [exact Hc | apply E_sym, eq_Elc_idE; auto].
Qed.

(** The types of the validity components. *)
Definition REFLV kA := match kA with kP => tTtS | _ => tSqI tRefl end.

Definition FvT kA kB X PA f :=
  tPi (Ele kA X) (tPi (Elc kA (tren (plus 1) X) (tV 0)) (tPi (Elv kA (tren (plus 2) PA) (tV 1) (tV 0))
  (tPi (Ele kA (tren (plus 3) X)) (tPi (Elc kA (tren (plus 4) X) (tV 0)) (tPi (Elv kA (tren (plus 5) PA) (tV 1) (tV 0))
  (tPi (EIdTy kA (tren (plus 6) X) (tV 5) (tV 2)) (tPi tUnit
  (tPi (Elv (kT (lvl kA)) (idC kA (tren (plus 8) X) (tV 7) (tV 4) (tV 6) (tV 3)) (tV 1) (tV 0))
       (PredTy kB (tApp3 (tren (plus 9) f) (tV 8) (tV 5) (tV 2))))))))))).

Definition KT kA kB X PA g h F :=
  tPi (Ele kA X) (tPi (Elc kA (tren (plus 1) X) (tV 0)) (tPi (Elv kA (tren (plus 2) PA) (tV 1) (tV 0))
    (Elv kB (tApp9 (tren (plus 3) F) (tV 2) (tV 1) (tV 0) (tV 2) (tV 1) (tV 0) (tInl (REFL kA)) tTt (REFLV kA))
            (tApp (tren (plus 3) g) (tV 2)) (tApp2 (tren (plus 3) h) (tV 2) (tV 1))))).

Lemma ty_Fapp Γ kA kB X PA f F xe xc xv ye yc yv pe pc pv : tty Γ F (FvT kA kB X PA f) ->
  tty Γ xe (Ele kA X) -> tty Γ xc (Elc kA X xe) -> tty Γ xv (Elv kA PA xe xc) ->
  tty Γ ye (Ele kA X) -> tty Γ yc (Elc kA X ye) -> tty Γ yv (Elv kA PA ye yc) ->
  tty Γ pe (EIdTy kA X xe ye) -> tty Γ pc tUnit -> tty Γ pv (Elv (kT (lvl kA)) (idC kA X xe ye xc yc) pe pc) ->
  tty Γ (tApp9 F xe xc xv ye yc yv pe pc pv) (PredTy kB (tApp3 f xe ye pe)).
Proof.
  intros HF H1 H2 H3 H4 H5 H6 H7 H8 H9. unfold tApp9.
  do 8 (eapply T_app'; [| shelve | shelve]). eapply T_app'; [exact HF | exact H1 | reflexivity].
  Unshelve.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: unfold FvT; nrm; try assumption.
Qed.

Lemma eq_Fapp Γ kA kB X PA f F xe xc xv ye yc yv pe pc pv xe' xc' xv' ye' yc' yv' pe' pc' pv' :
  tty Γ F (FvT kA kB X PA f) ->
  teq Γ xe xe' (Ele kA X) -> teq Γ xc xc' (Elc kA X xe) -> teq Γ xv xv' (Elv kA PA xe xc) ->
  teq Γ ye ye' (Ele kA X) -> teq Γ yc yc' (Elc kA X ye) -> teq Γ yv yv' (Elv kA PA ye yc) ->
  teq Γ pe pe' (EIdTy kA X xe ye) -> teq Γ pc pc' tUnit -> teq Γ pv pv' (Elv (kT (lvl kA)) (idC kA X xe ye xc yc) pe pc) ->
  teq Γ (tApp9 F xe xc xv ye yc yv pe pc pv) (tApp9 F xe' xc' xv' ye' yc' yv' pe' pc' pv') (PredTy kB (tApp3 f xe ye pe)).
Proof.
  intros HF H1 H2 H3 H4 H5 H6 H7 H8 H9. unfold tApp9.
  do 8 (eapply C_app'; [| shelve | shelve]). eapply C_app'; [apply E_refl, HF | exact H1 | reflexivity].
  Unshelve.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: try reflexivity.
  all: unfold FvT; nrm; try assumption.
Qed.

Definition DV kA kB :=
  [KT kA kB (tV 14) (tV 13) (tV 11) (tV 4) (tV 0);
   FvT kA kB (tV 13) (tV 12) (tV 11);
   Elv (kT (lvl kA)) (idC kA (tV 12) (tV 8) (tV 7) (tV 5) (tV 4)) (tV 6) (tV 3);
   Elv kA (tV 10) (tV 6) (tV 3);
   Elv kA (tV 9) (tV 6) (tV 3);
   HT kA kB (tV 9) (tV 7) (tV 6);
   tUnit;
   Elc kA (tV 7) (tV 2);
   Elc kA (tV 6) (tV 2);
   EIdTy kA (tV 5) (tV 1) (tV 0);
   Ele kA (tV 4);
   Ele kA (tV 3);
   GT kA kB (tV 2) (tV 0);
   FT kA kB (tV 1);
   PredTy kA (tV 0);
   codeTy kA].

Ltac sj_extra ::= unfold DE, DC, DV, fT, gT, FT, GT, HT, FvT, KT, REFL.

Lemma rok_plusS n Y Γ Δ : rok (plus n) Γ Δ -> rok (plus (S n)) Γ (Y :: Δ).
Proof.
  intros H m B E'. change (tnth (Y :: Δ) (plus (S n) m)) with (option_map twk (tnth Δ (plus n m))).
  rewrite (H m B E'). cbn. f_equal. unfold twk. rewrite tren_tren. reflexivity.
Qed.
Lemma rok_p0 Γ : rok (plus 0) Γ Γ.
Proof. intros m B E'. change (plus 0 m) with m. rewrite E'. f_equal. rewrite <- (tren_id' B) at 1. apply tren_ext. reflexivity. Qed.

Ltac rokp := repeat (apply rok_plusS); apply rok_p0.

Lemma ty_renp n Γ Δ t T : twf Δ -> rok (plus n) Γ Δ -> tty Γ t T -> tty Δ (tren (plus n) t) (tren (plus n) T).
Proof. intros. eapply ty_ren; eauto. Qed.

Section GenTypes.
  Context (kA kB : kind).

  Lemma ty_FT Γ X : twf Γ -> tty Γ X (codeTy kA) -> exists s, tty Γ (FT kA kB X) (tSort s).
  Proof.
    intros HG HX. assert (G1 : twf (Ele kA X :: Γ)) by (apply twf_extE; auto).
    assert (X1 : tty (Ele kA X :: Γ) (twk X) (codeTy kA)) by (eapply ty_wkcode; [exact HX | apply ty_Ele; auto]).
    assert (G2 : twf (Ele kA (twk X) :: Ele kA X :: Γ)) by (apply twf_extE; auto).
    assert (X2 : tty (Ele kA (twk X) :: Ele kA X :: Γ) (twk (twk X)) (codeTy kA)) by (eapply ty_wkcode; [exact X1 | apply ty_Ele; auto]).
    eexists. unfold FT. eapply T_pi; [apply ty_Ele; auto |]. eapply T_pi; [apply ty_Ele; auto |].
    eapply T_pi; [apply ty_EIdTy; [exact G2 | exact X2 | eapply T_var'; [exact G2 | sj] | eapply T_var'; [exact G2 | sj]] |].
    apply ty_codeTy. eapply twf_cons; [exact G2 | apply ty_EIdTy; [exact G2 | exact X2 | eapply T_var'; [exact G2 | sj] | eapply T_var'; [exact G2 | sj]]].
  Qed.

  Lemma ty_GT Γ X f : twf Γ -> tty Γ X (codeTy kA) -> tty Γ f (FT kA kB X) -> exists s, tty Γ (GT kA kB X f) (tSort s).
  Proof.
    intros HG HX Hf. assert (G1 : twf (Ele kA X :: Γ)) by (apply twf_extE; auto).
    assert (X1 : tty (Ele kA X :: Γ) (twk X) (codeTy kA)) by (eapply ty_wkcode; [exact HX | apply ty_Ele; auto]).
    assert (f1 : tty (Ele kA X :: Γ) (twk f) (FT kA kB (twk X))) by (rewrite <- FT_wk; eapply T_wk; [exact Hf | apply ty_Ele; auto]).
    eexists. unfold GT. eapply T_pi; [apply ty_Ele; auto |]. apply ty_Ele; [exact G1 |].
    assert (v0 : tty (Ele kA X :: Γ) (tV 0) (Ele kA (twk X))) by (eapply T_var'; [exact G1 | sj]).
    eapply ty_fapp; [exact f1 | exact v0 | exact v0 | apply ty_refl_E; auto].
  Qed.

  Lemma ty_HT Γ X f g : twf Γ -> tty Γ X (codeTy kA) -> tty Γ f (FT kA kB X) -> tty Γ g (GT kA kB X f) ->
    exists s, tty Γ (HT kA kB X f g) (tSort s).
  Proof.
    intros HG HX Hf Hg. assert (G1 : twf (Ele kA X :: Γ)) by (apply twf_extE; auto).
    assert (X1 : tty (Ele kA X :: Γ) (twk X) (codeTy kA)) by (eapply ty_wkcode; [exact HX | apply ty_Ele; auto]).
    assert (G2 : twf (Elc kA (twk X) (tV 0) :: Ele kA X :: Γ)) by (apply twf_extC; auto).
    assert (f2 := wk2_ty _ _ _ _ _ G2 Hf). assert (g2 := wk2_ty _ _ _ _ _ G2 Hg).
    rewrite !FT_wk in f2. rewrite !GT_wk in g2.
    assert (X2 : tty (Elc kA (twk X) (tV 0) :: Ele kA X :: Γ) (twk (twk X)) (codeTy kA))
      by (pose proof (wk2_ty _ _ _ _ _ G2 HX) as H; revert H; unfold twk; rewrite !codeTy_ren; auto).
    assert (v1 : tty (Elc kA (twk X) (tV 0) :: Ele kA X :: Γ) (tV 1) (Ele kA (twk (twk X)))) by (eapply T_var'; [exact G2 | sj]).
    eexists. unfold HT. eapply T_pi; [apply ty_Ele; auto |]. eapply T_pi; [apply ty_Elc; [exact G1 | exact X1 | apply ty_v0E; auto] |].
    apply ty_Elc; [exact G2 | eapply ty_fapp; [exact f2 | exact v1 | exact v1 | apply ty_refl_E; auto] |].
    eapply T_app'; [exact g2 | exact v1 | unfold GT; sjx].
  Qed.

  Lemma ty_REFLV Γ X a ca : twf Γ -> tty Γ X (codeTy kA) -> tty Γ a (Ele kA X) -> tty Γ ca (Elc kA X a) ->
    tty Γ (REFLV kA) (Elv (kT (lvl kA)) (idC kA X a a ca ca) (tInl (REFL kA)) tTt).
  Proof.
    intros HG HX Ha Hca. eapply T_conv; [| apply E_sym, idC_inl; auto; [apply T_tt, HG |]].
    2: { destruct kA; cbn; [apply T_refl, Ha | apply T_tt, HG | apply T_tt, HG]. }
    destruct kA as [i|i|]; cbn [REFLV okI REFL isT].
    - eapply T_sqI with (i := i); [| eapply T_id; [apply (ty_Elc _ (kT i)); auto | eapply ty_transp; eauto; apply T_refl, Ha | exact Hca]].
      eapply T_conv; [apply T_refl, Hca |]. apply (C_id _ _ _ _ _ _ _ i); [apply E_refl, (ty_Elc _ (kT i)); auto | | apply E_refl, Hca].
      apply E_sym. apply transp_refl; auto.
    - eapply T_sqI with (i := i); [apply T_refl, Hca | eapply T_id; [apply (ty_Elc _ (kG i)); [auto | auto | apply T_tt, HG] | exact Hca | exact Hca]].
    - apply T_ttS, HG.
  Qed.
End GenTypes.

Section GenTypes2.
  Context (kA kB : kind).

  Lemma ty_FvT Γ X PA f : twf Γ -> tty Γ X (codeTy kA) -> tty Γ PA (PredTy kA X) -> tty Γ f (FT kA kB X) ->
    exists s, tty Γ (FvT kA kB X PA f) (tSort s).
  Proof.
    intros HG HX HP Hf.
    assert (Xn : forall n Δ, twf Δ -> rok (plus n) Γ Δ -> tty Δ (tren (plus n) X) (codeTy kA))
      by (intros n Δ HD Hr; rewrite <- (codeTy_ren (plus n)); eapply ty_ren; eauto).
    assert (Pn : forall n Δ, twf Δ -> rok (plus n) Γ Δ -> tty Δ (tren (plus n) PA) (PredTy kA (tren (plus n) X)))
      by (intros n Δ HD Hr; rewrite <- PredTy_ren; eapply ty_ren; eauto).
    assert (G1 : twf (Ele kA X :: Γ)) by (apply twf_extE; auto).
    assert (G2 : twf (Elc kA (tren (plus 1) X) (tV 0) :: Ele kA X :: Γ)).
    { eapply twf_cons; [exact G1 | apply ty_Elc; [exact G1 | apply Xn; [exact G1 | rokp] | eapply T_var'; [exact G1 | repeat match goal with H := _ |- _ => subst H end; sjy]]]. }
    set (D2 := Elc kA (tren (plus 1) X) (tV 0) :: Ele kA X :: Γ) in *.
    assert (G3 : twf (Elv kA (tren (plus 2) PA) (tV 1) (tV 0) :: D2)).
    { eapply twf_cons; [exact G2 | apply (ty_Elv _ _ (tren (plus 2) X)); [exact G2 | apply Xn; [exact G2 | rokp] | apply Pn; [exact G2 | rokp] |
        eapply T_var'; [exact G2 | repeat match goal with H := _ |- _ => subst H end; sjy] | eapply T_var'; [exact G2 | repeat match goal with H := _ |- _ => subst H end; sjy]]]. }
    set (D3 := Elv kA (tren (plus 2) PA) (tV 1) (tV 0) :: D2) in *.
    assert (G4 : twf (Ele kA (tren (plus 3) X) :: D3)) by (apply twf_extE; [exact G3 | apply Xn; [exact G3 | rokp]]).
    set (D4 := Ele kA (tren (plus 3) X) :: D3) in *.
    assert (G5 : twf (Elc kA (tren (plus 4) X) (tV 0) :: D4)).
    { eapply twf_cons; [exact G4 | apply ty_Elc; [exact G4 | apply Xn; [exact G4 | rokp] | eapply T_var'; [exact G4 | repeat match goal with H := _ |- _ => subst H end; sjy]]]. }
    set (D5 := Elc kA (tren (plus 4) X) (tV 0) :: D4) in *.
    assert (G6 : twf (Elv kA (tren (plus 5) PA) (tV 1) (tV 0) :: D5)).
    { eapply twf_cons; [exact G5 | apply (ty_Elv _ _ (tren (plus 5) X)); [exact G5 | apply Xn; [exact G5 | rokp] | apply Pn; [exact G5 | rokp] |
        eapply T_var'; [exact G5 | repeat match goal with H := _ |- _ => subst H end; sjy] | eapply T_var'; [exact G5 | repeat match goal with H := _ |- _ => subst H end; sjy]]]. }
    set (D6 := Elv kA (tren (plus 5) PA) (tV 1) (tV 0) :: D5) in *.
    assert (HI : tty D6 (EIdTy kA (tren (plus 6) X) (tV 5) (tV 2)) (tSort (TU (lvl kA)))).
    { apply ty_EIdTy; [exact G6 | apply Xn; [exact G6 | rokp] | eapply T_var'; [exact G6 | repeat match goal with H := _ |- _ => subst H end; sjy] | eapply T_var'; [exact G6 | repeat match goal with H := _ |- _ => subst H end; sjy]]. }
    assert (G7 : twf (EIdTy kA (tren (plus 6) X) (tV 5) (tV 2) :: D6)) by (eapply twf_cons; eauto).
    set (D7 := EIdTy kA (tren (plus 6) X) (tV 5) (tV 2) :: D6) in *.
    assert (G8 : twf (tUnit :: D7)) by (eapply twf_cons; [exact G7 | apply T_unit, G7]).
    assert (HV : tty (tUnit :: D7) (Elv (kT (lvl kA)) (idC kA (tren (plus 8) X) (tV 7) (tV 4) (tV 6) (tV 3)) (tV 1) (tV 0)) (tSort TS)).
    { apply ty_idV; [exact G8 | apply Xn; [exact G8 | rokp] | eapply T_var'; [exact G8 | repeat match goal with H := _ |- _ => subst H end; sjy] .. ]. }
    assert (G9 : twf (Elv (kT (lvl kA)) (idC kA (tren (plus 8) X) (tV 7) (tV 4) (tV 6) (tV 3)) (tV 1) (tV 0) :: tUnit :: D7))
      by (eapply twf_cons; eauto).
    eexists. unfold FvT. eapply T_pi; [apply ty_Ele; auto |].
    eapply T_pi; [apply ty_Elc; [exact G1 | apply Xn; [exact G1 | rokp] | eapply T_var'; [exact G1 | repeat match goal with H := _ |- _ => subst H end; sjy]] |].
    eapply T_pi; [apply (ty_Elv _ _ (tren (plus 2) X)); [exact G2 | apply Xn; [exact G2 | rokp] | apply Pn; [exact G2 | rokp] |
        eapply T_var'; [exact G2 | repeat match goal with H := _ |- _ => subst H end; sjy] | eapply T_var'; [exact G2 | repeat match goal with H := _ |- _ => subst H end; sjy]] |].
    eapply T_pi; [apply ty_Ele; [exact G3 | apply Xn; [exact G3 | rokp]] |].
    eapply T_pi; [apply ty_Elc; [exact G4 | apply Xn; [exact G4 | rokp] | eapply T_var'; [exact G4 | repeat match goal with H := _ |- _ => subst H end; sjy]] |].
    eapply T_pi; [apply (ty_Elv _ _ (tren (plus 5) X)); [exact G5 | apply Xn; [exact G5 | rokp] | apply Pn; [exact G5 | rokp] |
        eapply T_var'; [exact G5 | repeat match goal with H := _ |- _ => subst H end; sjy] | eapply T_var'; [exact G5 | repeat match goal with H := _ |- _ => subst H end; sjy]] |].
    eapply T_pi; [exact HI |]. eapply T_pi; [apply T_unit, G7 |]. eapply T_pi; [exact HV |].
    apply ty_PredTy; [exact G9 |]. eapply ty_fapp.
    - rewrite <- FT_ren. eapply ty_ren; [exact G9 | rokp | exact Hf].
    - eapply T_var'; [exact G9 | repeat match goal with H := _ |- _ => subst H end; sjy].
    - eapply T_var'; [exact G9 | repeat match goal with H := _ |- _ => subst H end; sjy].
    - eapply T_var'; [exact G9 | repeat match goal with H := _ |- _ => subst H end; sjy].
  Qed.
End GenTypes2.

Lemma FvT_ren kA kB X PA f r : tren r (FvT kA kB X PA f) = FvT kA kB (tren r X) (tren r PA) (tren r f).
Proof. unfold FvT. sjy. Qed.

Lemma ty_KT kA kB Γ X PA f g h F : twf Γ -> tty Γ X (codeTy kA) -> tty Γ PA (PredTy kA X) -> tty Γ f (FT kA kB X) ->
  tty Γ g (GT kA kB X f) -> tty Γ h (HT kA kB X f g) -> tty Γ F (FvT kA kB X PA f) ->
  exists s, tty Γ (KT kA kB X PA g h F) (tSort s).
Proof.
  intros HG HX HP Hf Hg Hh HF.
  assert (G1 : twf (Ele kA X :: Γ)) by (apply twf_extE; auto).
  assert (G2 : twf (Elc kA (tren (plus 1) X) (tV 0) :: Ele kA X :: Γ)).
  { eapply twf_cons; [exact G1 | apply ty_Elc; [exact G1 | rewrite <- (codeTy_ren (plus 1)); eapply ty_ren; [exact G1 | rokp | exact HX] |
      eapply T_var'; [exact G1 | repeat match goal with H := _ |- _ => subst H end; sjy]]]. }
  set (D2 := Elc kA (tren (plus 1) X) (tV 0) :: Ele kA X :: Γ) in *.
  assert (X2 : tty D2 (tren (plus 2) X) (codeTy kA)) by (rewrite <- (codeTy_ren (plus 2)); eapply ty_ren; [exact G2 | rokp | exact HX]).
  assert (HV : tty D2 (Elv kA (tren (plus 2) PA) (tV 1) (tV 0)) (tSort TS)).
  { apply (ty_Elv _ _ (tren (plus 2) X)); [exact G2 | exact X2 | rewrite <- PredTy_ren; eapply ty_ren; [exact G2 | rokp | exact HP] |
      eapply T_var'; [exact G2 | repeat match goal with H := _ |- _ => subst H end; sjy] | eapply T_var'; [exact G2 | repeat match goal with H := _ |- _ => subst H end; sjy]]. }
  assert (G3 : twf (Elv kA (tren (plus 2) PA) (tV 1) (tV 0) :: D2)) by (eapply twf_cons; eauto).
  set (D3 := Elv kA (tren (plus 2) PA) (tV 1) (tV 0) :: D2) in *.
  assert (X3 : tty D3 (tren (plus 3) X) (codeTy kA)) by (rewrite <- (codeTy_ren (plus 3)); eapply ty_ren; [exact G3 | rokp | exact HX]).
  assert (f3 : tty D3 (tren (plus 3) f) (FT kA kB (tren (plus 3) X))) by (rewrite <- FT_ren; eapply ty_ren; [exact G3 | rokp | exact Hf]).
  assert (g3 : tty D3 (tren (plus 3) g) (GT kA kB (tren (plus 3) X) (tren (plus 3) f))) by (rewrite <- GT_ren; eapply ty_ren; [exact G3 | rokp | exact Hg]).
  assert (h3 : tty D3 (tren (plus 3) h) (HT kA kB (tren (plus 3) X) (tren (plus 3) f) (tren (plus 3) g)))
    by (rewrite <- HT_ren; eapply ty_ren; [exact G3 | rokp | exact Hh]).
  assert (F3 : tty D3 (tren (plus 3) F) (FvT kA kB (tren (plus 3) X) (tren (plus 3) PA) (tren (plus 3) f)))
    by (rewrite <- FvT_ren; eapply ty_ren; [exact G3 | rokp | exact HF]).
  assert (z : tty D3 (tV 2) (Ele kA (tren (plus 3) X))) by (eapply T_var'; [exact G3 | repeat match goal with H := _ |- _ => subst H end; sjy]).
  assert (zc : tty D3 (tV 1) (Elc kA (tren (plus 3) X) (tV 2))) by (eapply T_var'; [exact G3 | repeat match goal with H := _ |- _ => subst H end; sjy]).
  assert (zv : tty D3 (tV 0) (Elv kA (tren (plus 3) PA) (tV 2) (tV 1))) by (eapply T_var'; [exact G3 | repeat match goal with H := _ |- _ => subst H end; sjy]).
  eexists. unfold KT. eapply T_pi; [apply ty_Ele; auto |].
  eapply T_pi; [apply ty_Elc; [exact G1 | rewrite <- (codeTy_ren (plus 1)); eapply ty_ren; [exact G1 | rokp | exact HX] | eapply T_var'; [exact G1 | repeat match goal with H := _ |- _ => subst H end; sjy]] |].
  eapply T_pi; [exact HV |].
  apply (ty_Elv _ _ (tApp3 (tren (plus 3) f) (tV 2) (tV 2) (tInl (REFL kA)))); [exact G3 | eapply ty_fapp; [exact f3 | exact z | exact z | apply ty_refl_E; auto] | | |].
  - eapply ty_Fapp; [exact F3 | exact z | exact zc | exact zv | exact z | exact zc | exact zv | apply ty_refl_E; auto | apply T_tt, G3 |].
    apply ty_REFLV; auto.
  - eapply T_app'; [exact g3 | exact z | unfold GT; sjy].
  - eapply T_app2; [exact h3 | exact z | | unfold HT; sjy]. unfold tinst. rewrite Elc_sub. sjy. exact zc.
Qed.

Lemma wfDV kA kB : twf (DV kA kB).
Proof.
  assert (H0 : twf [codeTy kA]) by (exact (twf_cons [] (codeTy kA) _ twf_nil (ty_codeTy [] kA twf_nil))).
  assert (H1 : twf [PredTy kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H0 |]. apply ty_PredTy; [exact H0 | eapply T_var'; [exact H0 | sjy]]. }
  assert (H2 : twf [FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { destruct (ty_FT kA kB [PredTy kA (tV 0); codeTy kA] (tV 1) H1 ltac:(eapply T_var'; [exact H1 | sjy])) as [s Hs]. eapply twf_cons; [exact H1 | exact Hs]. }
  assert (H3 : twf [GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { destruct (ty_GT kA kB [FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA] (tV 2) (tV 0) H2 ltac:(eapply T_var'; [exact H2 | sjy]) ltac:(eapply T_var'; [exact H2 | sjy])) as [s Hs]. eapply twf_cons; [exact H2 | exact Hs]. }
  assert (H4 : twf [Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H3 |]. apply ty_Ele; [exact H3 | eapply T_var'; [exact H3 | sjy]]. }
  assert (H5 : twf [Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H4 |]. apply ty_Ele; [exact H4 | eapply T_var'; [exact H4 | sjy]]. }
  assert (H6 : twf [EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H5 |]. apply ty_EIdTy; [exact H5 | eapply T_var'; [exact H5 | sjy] ..]. }
  assert (H7 : twf [Elc kA (tV 6) (tV 2); EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H6 |]. apply ty_Elc; [exact H6 | eapply T_var'; [exact H6 | sjy] ..]. }
  assert (H8 : twf [Elc kA (tV 7) (tV 2); Elc kA (tV 6) (tV 2); EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H7 |]. apply ty_Elc; [exact H7 | eapply T_var'; [exact H7 | sjy] ..]. }
  assert (H9 : twf [tUnit; Elc kA (tV 7) (tV 2); Elc kA (tV 6) (tV 2); EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H8 |]. apply T_unit, H8. }
  assert (H10 : twf [HT kA kB (tV 9) (tV 7) (tV 6); tUnit; Elc kA (tV 7) (tV 2); Elc kA (tV 6) (tV 2); EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { destruct (ty_HT kA kB [tUnit; Elc kA (tV 7) (tV 2); Elc kA (tV 6) (tV 2); EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA] (tV 9) (tV 7) (tV 6) H9 ltac:(eapply T_var'; [exact H9 | sjy]) ltac:(eapply T_var'; [exact H9 | sjy]) ltac:(eapply T_var'; [exact H9 | sjy])) as [s Hs]. eapply twf_cons; [exact H9 | exact Hs]. }
  assert (H11 : twf [Elv kA (tV 9) (tV 6) (tV 3); HT kA kB (tV 9) (tV 7) (tV 6); tUnit; Elc kA (tV 7) (tV 2); Elc kA (tV 6) (tV 2); EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H10 |]. apply (ty_Elv _ _ (tV 10)); [exact H10 | eapply T_var'; [exact H10 | sjy] ..]. }
  assert (H12 : twf [Elv kA (tV 10) (tV 6) (tV 3); Elv kA (tV 9) (tV 6) (tV 3); HT kA kB (tV 9) (tV 7) (tV 6); tUnit; Elc kA (tV 7) (tV 2); Elc kA (tV 6) (tV 2); EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H11 |]. apply (ty_Elv _ _ (tV 11)); [exact H11 | eapply T_var'; [exact H11 | sjy] ..]. }
  assert (H13 : twf [Elv (kT (lvl kA)) (idC kA (tV 12) (tV 8) (tV 7) (tV 5) (tV 4)) (tV 6) (tV 3); Elv kA (tV 10) (tV 6) (tV 3); Elv kA (tV 9) (tV 6) (tV 3); HT kA kB (tV 9) (tV 7) (tV 6); tUnit; Elc kA (tV 7) (tV 2); Elc kA (tV 6) (tV 2); EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { eapply twf_cons; [exact H12 |]. apply ty_idV; [exact H12 | eapply T_var'; [exact H12 | sjy] ..]. }
  assert (H14 : twf [FvT kA kB (tV 13) (tV 12) (tV 11); Elv (kT (lvl kA)) (idC kA (tV 12) (tV 8) (tV 7) (tV 5) (tV 4)) (tV 6) (tV 3); Elv kA (tV 10) (tV 6) (tV 3); Elv kA (tV 9) (tV 6) (tV 3); HT kA kB (tV 9) (tV 7) (tV 6); tUnit; Elc kA (tV 7) (tV 2); Elc kA (tV 6) (tV 2); EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { destruct (ty_FvT kA kB [Elv (kT (lvl kA)) (idC kA (tV 12) (tV 8) (tV 7) (tV 5) (tV 4)) (tV 6) (tV 3); Elv kA (tV 10) (tV 6) (tV 3); Elv kA (tV 9) (tV 6) (tV 3); HT kA kB (tV 9) (tV 7) (tV 6); tUnit; Elc kA (tV 7) (tV 2); Elc kA (tV 6) (tV 2); EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA] (tV 13) (tV 12) (tV 11) H13 ltac:(eapply T_var'; [exact H13 | sjy]) ltac:(eapply T_var'; [exact H13 | sjy]) ltac:(eapply T_var'; [exact H13 | sjy])) as [s Hs]. eapply twf_cons; [exact H13 | exact Hs]. }
  assert (H15 : twf [KT kA kB (tV 14) (tV 13) (tV 11) (tV 4) (tV 0); FvT kA kB (tV 13) (tV 12) (tV 11); Elv (kT (lvl kA)) (idC kA (tV 12) (tV 8) (tV 7) (tV 5) (tV 4)) (tV 6) (tV 3); Elv kA (tV 10) (tV 6) (tV 3); Elv kA (tV 9) (tV 6) (tV 3); HT kA kB (tV 9) (tV 7) (tV 6); tUnit; Elc kA (tV 7) (tV 2); Elc kA (tV 6) (tV 2); EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA]).
  { destruct (ty_KT kA kB [FvT kA kB (tV 13) (tV 12) (tV 11); Elv (kT (lvl kA)) (idC kA (tV 12) (tV 8) (tV 7) (tV 5) (tV 4)) (tV 6) (tV 3); Elv kA (tV 10) (tV 6) (tV 3); Elv kA (tV 9) (tV 6) (tV 3); HT kA kB (tV 9) (tV 7) (tV 6); tUnit; Elc kA (tV 7) (tV 2); Elc kA (tV 6) (tV 2); EIdTy kA (tV 5) (tV 1) (tV 0); Ele kA (tV 4); Ele kA (tV 3); GT kA kB (tV 2) (tV 0); FT kA kB (tV 1); PredTy kA (tV 0); codeTy kA] (tV 14) (tV 13) (tV 12) (tV 11) (tV 4) (tV 0) H14 ltac:(eapply T_var'; [exact H14 | sjy]) ltac:(eapply T_var'; [exact H14 | sjy]) ltac:(eapply T_var'; [exact H14 | sjy]) ltac:(eapply T_var'; [exact H14 | sjy]) ltac:(eapply T_var'; [exact H14 | sjy]) ltac:(eapply T_var'; [exact H14 | sjy])) as [s Hs]. eapply twf_cons; [exact H14 | exact Hs]. }
  exact H15.
Qed.

(** ** The generic validity term, in parts *)

Definition JVM (kA kB : kind) : ttm :=
  (tPi (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tV 0) (tV 7))
          (Elv kB (tApp9 (tV 3) (tV 13) (tV 10) (tV 6) (tV 12) (tV 9) (tV 5) (tV 1) (tV 8) (tV 0))
                  (JE kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tV 1))
                  (JC kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tV 1) (tV 10) (tV 7)))).
Definition JVL (kA kB : kind) : ttm :=
  (match kA with
        | kT _ =>
          tLam (tSqE
            (Elv kB (tApp9 (tV 3) (tV 13) (tV 10) (tV 6) (tV 12) (tV 9) (tV 5) (tInl (tV 1)) (tV 8) (tV 0))
                    (JE kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInl (tV 1)))
                    (JC kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInl (tV 1)) (tV 10) (tV 7)))
            (tApp3
               (tJ (tPi (Elc kA (tV 20) (tV 1))
                     (tPi (tId (Elc kA (tV 21) (tV 2)) (transp (Elc kA (tV 22) (tV 0)) (tV 1) (tV 14)) (tV 0))
                       (tPi (Elv kA (tV 21) (tV 3) (tV 1))
                         (Elv kB (tApp9 (tV 9) (tV 19) (tV 16) (tV 12) (tV 4) (tV 2) (tV 0) (tInl (tV 3)) (tV 14) (tSqI (tV 1)))
                                 (JE kA kB (tV 21) (tV 20) (tV 19) (tV 4) (tInl (tV 3)))
                                 (JC kA kB (tV 21) (tV 20) (tV 19) (tV 4) (tInl (tV 3)) (tV 16) (tV 13))))))
                   (tLam (tLam (tJ
                      (tPi (Elv kA (tV 21) (tV 18) (tV 1))
                         (Elv kB (tApp9 (tV 9) (tV 19) (tV 16) (tV 12) (tV 19) (tV 2) (tV 0) (tInl tRefl) (tV 14) (tSqI (tV 1)))
                                 (JE kA kB (tV 21) (tV 20) (tV 19) (tV 19) (tInl tRefl))
                                 (JC kA kB (tV 21) (tV 20) (tV 19) (tV 19) (tInl tRefl) (tV 16) (tV 13))))
                      (tLam (tApp3 (tV 6) (tV 17) (tV 14) (tV 0)))
                      (tV 0))))
                   (tV 2))
               (tV 10) (tV 0) (tV 6))
            (tV 0))
        | kG _ =>
          tLam (tSqE
            (Elv kB (tApp9 (tV 3) (tV 13) (tV 10) (tV 6) (tV 12) (tV 9) (tV 5) (tInl (tV 1)) (tV 8) (tV 0))
                    (JE kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInl (tV 1)))
                    (JC kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInl (tV 1)) (tV 10) (tV 7)))
            (tApp
               (tJ (tPi (Elv kA (tV 19) (tV 15) (tV 1))
                     (Elv kB (tApp9 (tV 7) (tV 17) (tV 14) (tV 10) (tV 16) (tV 2) (tV 0) (tInl (tV 5)) (tV 12) (tSqI (tV 1)))
                             (JE kA kB (tV 19) (tV 18) (tV 17) (tV 16) (tInl (tV 5)))
                             (JC kA kB (tV 19) (tV 18) (tV 17) (tV 16) (tInl (tV 5)) (tV 14) (tV 11))))
                   (tLam (tApp3 (tV 4) (tV 15) (tV 12) (tV 0)))
                   (tV 0))
               (tV 6))
            (tV 0))
        | kP => tLam (tApp3 (tV 2) (tV 13) (tV 10) (tV 6))
        end).
Definition JVR (kA kB : kind) : ttm :=
  (tLam (tBotE
          (Elv kB (tApp9 (tV 3) (tV 13) (tV 10) (tV 6) (tV 12) (tV 9) (tV 5) (tInr (tV 1)) (tV 8) (tV 0))
                  (JE kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInr (tV 1)))
                  (JC kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInr (tV 1)) (tV 10) (tV 7)))
          (tV 0))).
Lemma JVgen_eq kA kB : JVgen kA kB = tApp (tCase (JVM kA kB) (JVL kA kB) (JVR kA kB) (tV 9)) (tV 2).
Proof. reflexivity. Qed.

Lemma EIdA_ren kA X a b r : tren r (EIdA kA X a b) = EIdA kA (tren r X) (tren r a) (tren r b).
Proof. destruct kA; reflexivity. Qed.

Ltac sj_extra ::= unfold DE, DC, DV, fT, gT, FT, GT, HT, FvT, KT, REFL; rewrite ?EIdA_sub, ?EIdA_ren.

Ltac vt G := eapply T_var'; [exact G | sj].

Lemma ty_JVM kA kB : tty (tSum (EIdA kA (tV 15) (tV 11) (tV 10)) tUnit :: DV kA kB) (JVM kA kB) (tSort TS).
Proof.
  pose proof (wfDV kA kB) as H16.
  assert (HA : tty (DV kA kB) (EIdA kA (tV 15) (tV 11) (tV 10)) (tSort (TU (lvl kA)))) by (apply ty_EIdA; [exact H16 | vt H16 ..]).
  assert (G1 : twf (tSum (EIdA kA (tV 15) (tV 11) (tV 10)) tUnit :: DV kA kB))
    by (eapply twf_cons; [exact H16 | apply T_sumU; [exact HA | apply T_unitU, H16]]).
  assert (Hz : tty (tSum (EIdA kA (tV 15) (tV 11) (tV 10)) tUnit :: DV kA kB) (tV 0) (EIdTy kA (tV 16) (tV 12) (tV 11))).
  { rewrite EIdTy_A. vt G1. }
  assert (HD : tty (tSum (EIdA kA (tV 15) (tV 11) (tV 10)) tUnit :: DV kA kB)
                 (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tV 0) (tV 7)) (tSort TS)).
  { apply ty_idV; [exact G1 | vt G1 | vt G1 | vt G1 | vt G1 | vt G1 | exact Hz | vt G1]. }
  assert (G2 : twf (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tV 0) (tV 7)
                    :: tSum (EIdA kA (tV 15) (tV 11) (tV 10)) tUnit :: DV kA kB)) by (eapply twf_cons; eauto).
  assert (Hz2 : tty (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tV 0) (tV 7)
                    :: tSum (EIdA kA (tV 15) (tV 11) (tV 10)) tUnit :: DV kA kB) (tV 1) (EIdTy kA (tV 17) (tV 13) (tV 12))).
  { rewrite EIdTy_A. vt G2. }
  unfold JVM. eapply T_piS; [exact HD |].
  apply (ty_Elv _ _ (tApp3 (tV 15) (tV 13) (tV 12) (tV 1))).
  - exact G2.
  - apply (ty_fapp kA kB _ (tV 17)); [vt G2 | vt G2 | vt G2 | exact Hz2].
  - apply (ty_Fapp _ kA kB (tV 17) (tV 16) (tV 15)); [vt G2 | vt G2 | vt G2 | vt G2 | vt G2 | vt G2 | vt G2 | exact Hz2 | vt G2 | vt G2].
  - apply (ty_JE kA kB _ (tV 17)); [exact G2 | vt G2 .. | exact Hz2].
  - apply (ty_JC kA kB _ (tV 17)); [exact G2 | vt G2 .. | exact Hz2].
Qed.

Lemma ty_JVR kA kB : tty (tUnit :: DV kA kB) (JVR kA kB) (tsubst sinr (JVM kA kB)).
Proof.
  pose proof (wfDV kA kB) as H16.
  assert (G1 : twf (tUnit :: DV kA kB)) by (eapply twf_cons; [exact H16 | apply T_unit, H16]).
  assert (HA : tty (tUnit :: DV kA kB) (EIdA kA (tV 16) (tV 12) (tV 11)) (tSort (TU (lvl kA)))) by (apply ty_EIdA; [exact G1 | vt G1 ..]).
  assert (Hz : tty (tUnit :: DV kA kB) (tInr (tV 0)) (EIdTy kA (tV 16) (tV 12) (tV 11))).
  { rewrite EIdTy_A. eapply (T_inr _ _ _ _ (lvl kA)); [vt G1 | exact HA]. }
  assert (HD : tty (tUnit :: DV kA kB) (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInr (tV 0)) (tV 7)) (tSort TS)).
  { apply ty_idV; [exact G1 | vt G1 | vt G1 | vt G1 | vt G1 | vt G1 | exact Hz | vt G1]. }
  assert (G2 : twf ((Elv (kT (lvl kA)) (idC kA (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInr (tV 0)) (tV 7)) :: tUnit :: DV kA kB)) by (eapply twf_cons; eauto).
  assert (Hz2 : tty ((Elv (kT (lvl kA)) (idC kA (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInr (tV 0)) (tV 7)) :: tUnit :: DV kA kB) (tInr (tV 1)) (EIdTy kA (tV 17) (tV 13) (tV 12))).
  { rewrite EIdTy_A. eapply (T_inr _ _ _ _ (lvl kA)); [vt G2 |]. apply ty_EIdA; [exact G2 | vt G2 ..]. }
  replace (tsubst sinr (JVM kA kB)) with (tPi (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInr (tV 0)) (tV 7))
     (Elv kB (tApp9 (tV 3) (tV 13) (tV 10) (tV 6) (tV 12) (tV 9) (tV 5) (tInr (tV 1)) (tV 8) (tV 0))
             (JE kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInr (tV 1)))
             (JC kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInr (tV 1)) (tV 10) (tV 7)))) by (unfold JVM; sj).
  unfold JVR. eapply T_lam; [exact HD |]. eapply T_botE.
  - apply (ty_Elv _ _ (tApp3 (tV 15) (tV 13) (tV 12) (tInr (tV 1)))).
    + exact G2.
    + apply (ty_fapp kA kB _ (tV 17)); [vt G2 | vt G2 | vt G2 | exact Hz2].
    + apply (ty_Fapp _ kA kB (tV 17) (tV 16) (tV 15)); [vt G2 | vt G2 | vt G2 | vt G2 | vt G2 | vt G2 | vt G2 | exact Hz2 | vt G2 | vt G2].
    + apply (ty_JE kA kB _ (tV 17)); [exact G2 | vt G2 .. | exact Hz2].
    + apply (ty_JC kA kB _ (tV 17)); [exact G2 | vt G2 .. | exact Hz2].
  - eapply T_conv; [vt G2 |]. sj.
    apply (idC_inr _ kA (tV 17) (tV 13) (tV 12) (tV 10) (tV 9) (tV 8)); [exact G2 | vt G2 .. ].
Qed.

(** ** Conversions for the base case of the validity layer *)

Lemma ty_kapp kA kB Γ X PA g h F k a ca yv : tty Γ k (KT kA kB X PA g h F) ->
  tty Γ a (Ele kA X) -> tty Γ ca (Elc kA X a) -> tty Γ yv (Elv kA PA a ca) ->
  tty Γ (tApp3 k a ca yv) (Elv kB (tApp9 F a ca yv a ca yv (tInl (REFL kA)) tTt (REFLV kA)) (tApp g a) (tApp2 h a ca)).
Proof.
  intros Hk Ha Hca Hyv. eapply T_app3; [exact Hk | exact Ha | | |].
  - unfold KT; nrm; exact Hca.
  - unfold KT; nrm; exact Hyv.
  - unfold KT, tApp9, REFLV, REFL; destruct kA; nrm.
Qed.

Section NonT.
  Context (kA kB : kind) (HnT : isT kA = false) (Γ : list ttm) (X f g h a b u : ttm) (HG : twf Γ) (HX : tty Γ X (codeTy kA))
    (Hf : tty Γ f (FT kA kB X)) (Hg : tty Γ g (GT kA kB X f)) (Hh : tty Γ h (HT kA kB X f g))
    (Ha : tty Γ a (Ele kA X)) (Hb : tty Γ b (Ele kA X)) (Hu : tty Γ u tUnit).

  Lemma nt_Ele : Ele kA X = tUnit. Proof. destruct kA; [discriminate | reflexivity ..]. Qed.
  Lemma nt_REFL : REFL kA = tTt. Proof. destruct kA; [discriminate | reflexivity ..]. Qed.
  Lemma nt_EIdA : EIdA kA X a b = tUnit. Proof. destruct kA; [discriminate | reflexivity ..]. Qed.
  Lemma nt_EIdTy Y c d : EIdTy kA Y c d = tSum tUnit tUnit. Proof. destruct kA; [discriminate | reflexivity ..]. Qed.

  Lemma nt_code : teq Γ (tApp3 f a a (tInl tTt)) (tApp3 f a b (tInl u)) (codeTy kB).
  Proof.
    assert (Hab : teq Γ a b (Ele kA X)) by (rewrite nt_Ele; apply unit_eq; rewrite <- nt_Ele; assumption).
    eapply eq_app3; [exact Hf | apply E_refl, Ha | | | unfold tinst3; apply codeTy_sub].
    - replace (tinst (Ele kA (twk X)) a) with (Ele kA X); [exact Hab |]. unfold tinst. rewrite Ele_sub. f_equal. symmetry. apply tinst_twk.
    - replace (tinst2 (EIdTy kA (twk (twk X)) (tV 1) (tV 0)) a a) with (tSum tUnit tUnit) by (rewrite nt_EIdTy; reflexivity).
      eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, HG | exact Hu] | apply T_unit, HG].
  Qed.

  Lemma nt_ty_u : tty Γ u (EIdA kA X a b). Proof. rewrite nt_EIdA. exact Hu. Qed.

  Lemma nt_JE : teq Γ (tApp g a) (JE kA kB f g a b (tInl u)) (Ele kB (tApp3 f a a (tInl tTt))).
  Proof.
    pose proof (JE_inl kA kB Γ X f g a b u HG HX Hf Hg Ha Hb nt_ty_u) as H.
    replace (tinst (tsubst (ups (sl [tInl u; b; a; g; f; X])) (JEL kA kB)) u) with (tApp g a) in H
      by (unfold JEL; rewrite HnT; nrm).
    apply E_sym. eapply E_conv; [exact H | apply E_sym, eq_Ele; [exact HG | exact nt_code]].
  Qed.

  Context (ca : ttm) (Hca : tty Γ ca (Elc kA X a)).

  Lemma nt_JC : teq Γ (tApp2 h a ca) (JC kA kB f g a b (tInl u) ca h) (Elc kB (tApp3 f a a (tInl tTt)) (tApp g a)).
  Proof.
    pose proof (JC_inl kA kB Γ X f g a b ca h HG HX Hf Hg Ha Hb Hca Hh u nt_ty_u) as H.
    replace (tinst (tsubst (ups (sl [h; ca; tInl u; b; a; g; f; X])) (JCL kA kB)) u) with (tApp2 h a ca) in H
      by (unfold JCL; rewrite HnT; nrm).
    apply E_sym. eapply E_conv; [exact H |]. apply E_sym, eq_Elc; [exact HG | exact nt_code | exact nt_JE].
  Qed.
End NonT.

Lemma kP_branch kB Γ X PA f g h F k a b ca cb ce va vb q pv : twf Γ -> tty Γ X (codeTy kP) -> tty Γ PA (PredTy kP X) ->
  tty Γ f (FT kP kB X) -> tty Γ g (GT kP kB X f) -> tty Γ h (HT kP kB X f g) -> tty Γ F (FvT kP kB X PA f) ->
  tty Γ k (KT kP kB X PA g h F) -> tty Γ a (Ele kP X) -> tty Γ b (Ele kP X) -> tty Γ ca (Elc kP X a) -> tty Γ cb (Elc kP X b) ->
  tty Γ ce tUnit -> tty Γ va (Elv kP PA a ca) -> tty Γ vb (Elv kP PA b cb) -> tty Γ q tUnit ->
  tty Γ pv (Elv (kT (lvl kP)) (idC kP X a b ca cb) (tInl q) ce) ->
  tty Γ (tApp3 k a ca va) (Elv kB (tApp9 F a ca va b cb vb (tInl q) ce pv) (JE kP kB f g a b (tInl q)) (JC kP kB f g a b (tInl q) ca h)).
Proof.
  intros HG HX HP Hf Hg Hh HF Hk Ha Hb Hca Hcb Hce Hva Hvb Hq Hpv.
  eapply T_conv; [apply (ty_kapp kP kB Γ X PA g h F); auto |].
  apply (eq_Elv _ _ (tApp3 f a a (tInl tTt))).
  - apply (eq_Fapp _ kP kB X PA f F); [exact HF | apply E_refl, Ha | apply E_refl, Hca | apply E_refl, Hva | | | | | | ].
    + apply unit_eq; auto.
    + apply unit_eq; auto.
    + apply E_irr; [exact HP | exact Hva | exact Hvb].
    + cbn. eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, HG | exact Hq] | apply T_unit, HG].
    + apply unit_eq; [apply T_tt, HG | exact Hce].
    + apply E_irr; [apply ty_idV; auto; [exact (ty_refl_E Γ kP X a HG HX Ha) | apply T_tt, HG] | apply (ty_REFLV kP); auto |].
      eapply T_conv; [exact Hpv |]. eapply E_trans; [apply idC_inl; auto |].
      apply E_sym. apply (idC_inl Γ kP X a a ca ca tTt); auto; apply T_tt, HG.
  - eapply nt_JE with (Γ := Γ) (X := X) (h := h); auto.
  - eapply nt_JC with (Γ := Γ) (X := X); auto.
Qed.

Lemma JVM_inl kA kB : tsubst sinl (JVM kA kB) =
  tPi (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7))
    (Elv kB (tApp9 (tV 3) (tV 13) (tV 10) (tV 6) (tV 12) (tV 9) (tV 5) (tInl (tV 1)) (tV 8) (tV 0))
            (JE kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInl (tV 1)))
            (JC kA kB (tV 15) (tV 14) (tV 13) (tV 12) (tInl (tV 1)) (tV 10) (tV 7))).
Proof. unfold JVM. sj. Qed.

Lemma wf_inl kA kB : twf (EIdA kA (tV 15) (tV 11) (tV 10) :: DV kA kB) /\
  tty (EIdA kA (tV 15) (tV 11) (tV 10) :: DV kA kB) (Elv (kT (lvl kA)) (idC kA (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)) (tSort TS).
Proof.
  pose proof (wfDV kA kB) as H16.
  assert (HA : tty (DV kA kB) (EIdA kA (tV 15) (tV 11) (tV 10)) (tSort (TU (lvl kA)))) by (apply ty_EIdA; [exact H16 | vt H16 ..]).
  assert (G1 : twf (EIdA kA (tV 15) (tV 11) (tV 10) :: DV kA kB)) by (eapply twf_cons; eauto).
  split; [exact G1 |]. apply ty_idV; [exact G1 | vt G1 | vt G1 | vt G1 | vt G1 | vt G1 | | vt G1].
  rewrite EIdTy_A. eapply (T_inl _ _ _ _ (lvl kA)); [vt G1 | apply T_unitU, G1].
Qed.

Lemma ty_JVL_P kB : tty (EIdA kP (tV 15) (tV 11) (tV 10) :: DV kP kB) (JVL kP kB) (tsubst sinl (JVM kP kB)).
Proof.
  destruct (wf_inl kP kB) as [G1 HD]. rewrite JVM_inl. unfold JVL.
  eapply T_lam; [exact HD |].
  assert (G2 : twf (Elv (kT (lvl kP)) (idC kP (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)
                    :: EIdA kP (tV 15) (tV 11) (tV 10) :: DV kP kB)) by (eapply twf_cons; eauto).
  apply (kP_branch kB _ (tV 17) (tV 16) (tV 15) (tV 14) (tV 7) (tV 3) (tV 2) (tV 13) (tV 12) (tV 10) (tV 9) (tV 8) (tV 6) (tV 5) (tV 1) (tV 0));
    [exact G2 | vt G2 ..].
Qed.

(** Extending a well-formed context by a binder whose type is typed by a
    hypothesis. *)
Tactic Notation "ext" constr(H) ident(G) := match goal with |- context [tty (?A :: ?Γ) _ _] =>
  assert (G : twf (A :: Γ)) by (eapply twf_cons; [exact H | eassumption]) end.

Lemma ty_JVL_G i kB : tty (EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB) (JVL (kG i) kB) (tsubst sinl (JVM (kG i) kB)).
Proof.
  destruct (wf_inl (kG i) kB) as [G1 HD]. rewrite JVM_inl. unfold JVL.
  eapply T_lam; [exact HD |]. ext G1 G2.
  assert (HAt : tty (Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)
                     :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB)
                  (tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9)) (tSort (TU i))).
  { eapply T_id; [apply (ty_Elc _ (kG i)); [exact G2 | vt G2 | apply T_tt, G2] | vt G2 | vt G2]. }
  assert (Hu : tty (Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)
                     :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB) (tV 1) tUnit) by vt G2.
  assert (Hpv : tty (Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)
                     :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB)
                  (tV 0) (tSq (tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9)))).
  { eapply T_conv; [vt G2 |]. sj. change (tSq (tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9))) with (okI (kG i) (tV 17) (tV 12) (tV 10) (tV 9) (tV 1)).
    apply (idC_inl _ (kG i) (tV 17) (tV 13) (tV 12) (tV 10) (tV 9) (tV 8)); [exact G2 | vt G2 .. | exact Hu]. }
  eapply T_sqE with (A := tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9)) (i := i); [exact HAt | | | exact Hpv].
  { apply (ty_Elv _ _ (tApp3 (tV 15) (tV 13) (tV 12) (tInl (tV 1)))); [exact G2 | | | |].
    - apply (ty_fapp (kG i) kB _ (tV 17)); [vt G2 | vt G2 | vt G2 | cbn; eapply (T_inl _ _ _ _ 0); [exact Hu | apply T_unit, G2]].
    - apply (ty_Fapp _ (kG i) kB (tV 17) (tV 16) (tV 15)); [vt G2 .. | cbn; eapply (T_inl _ _ _ _ 0); [exact Hu | apply T_unit, G2] | vt G2 | vt G2].
    - apply (ty_JE (kG i) kB _ (tV 17)); [exact G2 | vt G2 .. | cbn; eapply (T_inl _ _ _ _ 0); [exact Hu | apply T_unit, G2]].
    - apply (ty_JC (kG i) kB _ (tV 17)); [exact G2 | vt G2 .. | cbn; eapply (T_inl _ _ _ _ 0); [exact Hu | apply T_unit, G2]]. }
  (* the body of the truncation eliminator: J on the contracted path *)
  ext G2 G3.
  assert (Hr : forall Z, twf Z -> True) by auto.
  eapply T_conv with (A := Elv kB (tApp9 (tV 4) (tV 14) (tV 11) (tV 7) (tV 13) (tV 10) (tV 6) (tInl (tV 2)) (tV 9) (tSqI (tV 0)))
                         (JE (kG i) kB (tV 16) (tV 15) (tV 14) (tV 13) (tInl (tV 2)))
                         (JC (kG i) kB (tV 16) (tV 15) (tV 14) (tV 13) (tInl (tV 2)) (tV 11) (tV 8))) (s := TS).
  2: { sj. assert (Hu3 : tty (tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9) :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)
                     :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB) (tInl (tV 2)) (EIdTy (kG i) (tV 18) (tV 14) (tV 13))).
       { cbn. eapply (T_inl _ _ _ _ 0); [vt G3 | apply T_unit, G3]. }
       apply (eq_Elv _ _ (tApp3 (tV 16) (tV 14) (tV 13) (tInl (tV 2)))).
       - apply (eq_Fapp _ (kG i) kB (tV 18) (tV 17) (tV 16)); [vt G3 | apply E_refl; vt G3 .. | apply E_refl, Hu3 | apply E_refl; vt G3 |].
         apply E_irr; [apply ty_idV; [exact G3 | vt G3 .. | exact Hu3 | vt G3] | | vt G3].
         eapply T_conv; [eapply T_sqI with (i := i); [vt G3 | eapply T_id; [apply (ty_Elc _ (kG i)); [exact G3 | vt G3 | apply T_tt, G3] | vt G3 | vt G3]] |].
         apply E_sym. change (tSq (tId (Elc (kG i) (tV 18) tTt) (tV 11) (tV 10))) with (okI (kG i) (tV 18) (tV 13) (tV 11) (tV 10) (tV 2)).
         apply (idC_inl _ (kG i) (tV 18) (tV 14) (tV 13) (tV 11) (tV 10) (tV 9)); [exact G3 | vt G3 ..].
       - apply E_refl. apply (ty_JE (kG i) kB _ (tV 18)); [exact G3 | vt G3 .. | exact Hu3].
       - apply E_refl. apply (ty_JC (kG i) kB _ (tV 18)); [exact G3 | vt G3 .. | exact Hu3]. }
  assert (HAJ : tty (tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9) :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)
                     :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB) (Elc (kG i) (tV 18) tTt) (tSort (TU i))).
  { apply (ty_Elc _ (kG i)); [exact G3 | vt G3 | apply T_tt, G3]. }
  assert (Hca3 : tty (tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9) :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)
                     :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB) (tV 11) (Elc (kG i) (tV 18) tTt)) by vt G3.
  eapply T_app' with (A := Elv (kG i) (tV 17) (tV 13) (tV 10))
    (B := Elv kB (tApp9 (tV 5) (tV 15) (tV 12) (tV 8) (tV 14) (tV 11) (tV 0) (tInl (tV 3)) (tV 10) (tSqI (tV 1)))
              (JE (kG i) kB (tV 17) (tV 16) (tV 15) (tV 14) (tInl (tV 3)))
              (JC (kG i) kB (tV 17) (tV 16) (tV 15) (tV 14) (tInl (tV 3)) (tV 12) (tV 9))); [| vt G3 | sj].
  eapply T_J' with (A := Elc (kG i) (tV 18) tTt) (a := tV 11) (b := tV 10) (s := TS) (i := i); [exact HAJ | exact Hca3 | | | vt G3 | sj].
  - (* the motive *)
    assert (G4 : twf (Elc (kG i) (tV 18) tTt :: tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9) :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB)) by (eapply twf_cons; [exact G3 | exact HAJ]).
    assert (HId : tty (Elc (kG i) (tV 18) tTt :: tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9) :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)
                     :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB) (tId (twk (Elc (kG i) (tV 18) tTt)) (twk (tV 11)) (tV 0)) (tSort (TU i))).
    { eapply T_id; [eapply T_wk'; [exact HAJ | exact HAJ | reflexivity] | eapply T_wk'; [exact Hca3 | exact HAJ | reflexivity] | vt G4]. }
    assert (G5 : twf (tId (twk (Elc (kG i) (tV 18) tTt)) (twk (tV 11)) (tV 0) :: Elc (kG i) (tV 18) tTt :: tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9) :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB)) by (eapply twf_cons; [exact G4 | exact HId]).
    assert (HDQ : tty (tId (twk (Elc (kG i) (tV 18) tTt)) (twk (tV 11)) (tV 0) :: Elc (kG i) (tV 18) tTt :: tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9) :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)
                     :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB) (Elv (kG i) (tV 19) (tV 15) (tV 1)) (tSort TS)).
    { apply (ty_Elv _ _ (tV 20)); [exact G5 | vt G5 ..]. }
    eapply T_piS; [exact HDQ |].
    assert (G6 : twf (Elv (kG i) (tV 19) (tV 15) (tV 1) :: tId (twk (Elc (kG i) (tV 18) tTt)) (twk (tV 11)) (tV 0) :: Elc (kG i) (tV 18) tTt :: tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9) :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB)) by (eapply twf_cons; [exact G5 | exact HDQ]).
    assert (Hu6 : tty (Elv (kG i) (tV 19) (tV 15) (tV 1) :: tId (twk (Elc (kG i) (tV 18) tTt)) (twk (tV 11)) (tV 0) :: Elc (kG i) (tV 18) tTt :: tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9) :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7)
                     :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB) (tInl (tV 5)) (EIdTy (kG i) (tV 21) (tV 17) (tV 16))).
    { cbn. eapply (T_inl _ _ _ _ 0); [vt G6 | apply T_unit, G6]. }
    apply (ty_Elv _ _ (tApp3 (tV 19) (tV 17) (tV 16) (tInl (tV 5)))); [exact G6 | | | |].
    + apply (ty_fapp (kG i) kB _ (tV 21)); [vt G6 | vt G6 | vt G6 | exact Hu6].
    + apply (ty_Fapp _ (kG i) kB (tV 21) (tV 20) (tV 19)); [vt G6 .. | exact Hu6 | vt G6 |].
      eapply T_conv; [eapply T_sqI with (i := i); [vt G6 | eapply T_id; [apply (ty_Elc _ (kG i)); [exact G6 | vt G6 | apply T_tt, G6] | vt G6 | vt G6]] |].
      apply E_sym. change (tSq (tId (Elc (kG i) (tV 21) tTt) (tV 14) (tV 2))) with (okI (kG i) (tV 21) (tV 16) (tV 14) (tV 2) (tV 5)).
      apply (idC_inl _ (kG i) (tV 21) (tV 17) (tV 16) (tV 14) (tV 2) (tV 12)); [exact G6 | vt G6 ..].
    + apply (ty_JE (kG i) kB _ (tV 21)); [exact G6 | vt G6 .. | exact Hu6].
    + apply (ty_JC (kG i) kB _ (tV 21)); [exact G6 | vt G6 .. | exact Hu6].
  - (* the base case *)
    sj. assert (HDd : tty (tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9) :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB) (Elv (kG i) (tV 17) (tV 13) (tV 11)) (tSort TS)) by (apply (ty_Elv _ _ (tV 18)); [exact G3 | vt G3 ..]).
    eapply T_lam; [exact HDd |].
    assert (G4 : twf (Elv (kG i) (tV 17) (tV 13) (tV 11) :: tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9) :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB)) by (eapply twf_cons; [exact G3 | exact HDd]).
    assert (Hu4 : tty (Elv (kG i) (tV 17) (tV 13) (tV 11) :: tId (Elc (kG i) (tV 17) tTt) (tV 10) (tV 9) :: Elv (kT (lvl (kG i))) (idC (kG i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kG i) (tV 15) (tV 11) (tV 10) :: DV (kG i) kB) (tV 3) tUnit) by vt G4.
    eapply T_conv; [apply (ty_kapp (kG i) kB _ (tV 19) (tV 18) (tV 16) (tV 9) (tV 5)); vt G4 |].
    apply (eq_Elv _ _ (tApp3 (tV 17) (tV 15) (tV 15) (tInl tTt))).
    + apply (eq_Fapp _ (kG i) kB (tV 19) (tV 18) (tV 17)); [vt G4 | apply E_refl; vt G4 | apply E_refl; vt G4 | | | apply E_refl; vt G4 | apply E_refl; vt G4 | | | ].
      * apply E_irr; [apply (ty_Elv _ _ (tV 19)); [exact G4 | vt G4 ..] | vt G4 | vt G4].
      * apply unit_eq; vt G4.
      * cbn. eapply (C_inl _ _ _ _ _ 0); [apply unit_eq; [apply T_tt, G4 | exact Hu4] | apply T_unit, G4].
      * apply unit_eq; [apply T_tt, G4 | vt G4].
      * apply E_refl. refine (ty_REFLV (kG i) _ (tV 19) (tV 15) (tV 12) G4 _ _ _); vt G4.
    + eapply nt_JE with (X := tV 19) (h := tV 9); [reflexivity | exact G4 | vt G4 .. | exact Hu4].
    + eapply nt_JC with (X := tV 19); [reflexivity | exact G4 | vt G4 .. | exact Hu4 | vt G4].
Qed.

Lemma ty_JVL_T i kB : tty (EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (JVL (kT i) kB) (tsubst sinl (JVM (kT i) kB)).
Proof.
  destruct (wf_inl (kT i) kB) as [G1 HD]. rewrite JVM_inl. unfold JVL.
  eapply T_lam; [exact HD |].
  assert (G2 : twf (Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G1 | exact HD]).
  assert (Hq : tty (Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tV 1) (tId (Ele (kT i) (tV 17)) (tV 13) (tV 12))) by vt G2.
  assert (Hq' : tty (Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tV 1) (EIdA (kT i) (tV 17) (tV 13) (tV 12))) by exact Hq.
  assert (HAt : tty (Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9)) (tSort (TU i))).
  { eapply T_id; [apply (ty_Elc _ (kT i)); [exact G2 | vt G2 | vt G2] | | vt G2].
    apply (ty_transp _ (kT i) (tV 17) (tV 13) (tV 12) (tV 1) (tV 10)); [exact G2 | vt G2 | vt G2 | vt G2 | exact Hq | vt G2]. }
  assert (Hpv : tty (Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tV 0) (tSq (tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9)))).
  { eapply T_conv; [vt G2 |]. sj. change (tSq (tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9))) with (okI (kT i) (tV 17) (tV 12) (tV 10) (tV 9) (tV 1)).
    apply (idC_inl _ (kT i) (tV 17) (tV 13) (tV 12) (tV 10) (tV 9) (tV 8)); [exact G2 | vt G2 .. | exact Hq']. }
  assert (HinlC1 : tty (Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tInl (tV 1)) (EIdTy (kT i) (tV 17) (tV 13) (tV 12))).
  { cbn. eapply (T_inl _ _ _ _ i); [exact Hq | apply T_unitU, G2]. }
  eapply T_sqE with (A := tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9)) (i := i); [exact HAt | | | exact Hpv].
  { apply (ty_Elv _ _ (tApp3 (tV 15) (tV 13) (tV 12) (tInl (tV 1)))); [exact G2 | | | |].
    - apply (ty_fapp (kT i) kB _ (tV 17)); [vt G2 | vt G2 | vt G2 | exact HinlC1].
    - apply (ty_Fapp _ (kT i) kB (tV 17) (tV 16) (tV 15)); [vt G2 .. | exact HinlC1 | vt G2 | vt G2].
    - apply (ty_JE (kT i) kB _ (tV 17)); [exact G2 | vt G2 .. | exact HinlC1].
    - apply (ty_JC (kT i) kB _ (tV 17)); [exact G2 | vt G2 .. | exact HinlC1]. }
  assert (G3 : twf (tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G2 | exact HAt]).
  assert (Hinl3 : tty (tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tInl (tV 2)) (EIdTy (kT i) (tV 18) (tV 14) (tV 13))).
  { cbn. eapply (T_inl _ _ _ _ i); [vt G3 | apply T_unitU, G3]. }
  eapply T_conv with (A := Elv kB (tApp9 (tV 4) (tV 14) (tV 11) (tV 7) (tV 13) (tV 10) (tV 6) (tInl (tV 2)) (tV 9) (tSqI (tV 0)))
                         (JE (kT i) kB (tV 16) (tV 15) (tV 14) (tV 13) (tInl (tV 2)))
                         (JC (kT i) kB (tV 16) (tV 15) (tV 14) (tV 13) (tInl (tV 2)) (tV 11) (tV 8))) (s := TS).
  2: { sj. apply (eq_Elv _ _ (tApp3 (tV 16) (tV 14) (tV 13) (tInl (tV 2)))).
       - apply (eq_Fapp _ (kT i) kB (tV 18) (tV 17) (tV 16)); [vt G3 | apply E_refl; vt G3 .. | apply E_refl, Hinl3 | apply E_refl; vt G3 |].
         apply E_irr; [apply ty_idV; [exact G3 | vt G3 .. | exact Hinl3 | vt G3] | | vt G3].
         eapply T_conv; [eapply T_sqI with (i := i); [vt G3 | eapply T_id; [apply (ty_Elc _ (kT i)); [exact G3 | vt G3 | vt G3] |
           apply (ty_transp _ (kT i) (tV 18) (tV 14) (tV 13) (tV 2) (tV 11)); [exact G3 | vt G3 ..] | vt G3]] |].
         apply E_sym. sj.
         change (tSq (tId (Elc (kT i) (tV 18) (tV 13)) (transp (Elc (kT i) (tV 19) (tV 0)) (tV 2) (tV 11)) (tV 10)))
           with (okI (kT i) (tV 18) (tV 13) (tV 11) (tV 10) (tV 2)).
         apply (idC_inl _ (kT i) (tV 18) (tV 14) (tV 13) (tV 11) (tV 10) (tV 9)); [exact G3 | vt G3 ..].
       - apply E_refl. apply (ty_JE (kT i) kB _ (tV 18)); [exact G3 | vt G3 .. | exact Hinl3].
       - apply E_refl. apply (ty_JC (kT i) kB _ (tV 18)); [exact G3 | vt G3 .. | exact Hinl3]. }
  eapply T_app3 with (A := Elc (kT i) (tV 18) (tV 13))
    (B := tId (Elc (kT i) (tV 19) (tV 14)) (transp (Elc (kT i) (tV 20) (tV 0)) (tV 3) (tV 12)) (tV 0))
    (C' := Elv (kT i) (tV 19) (tV 15) (tV 1))
    (D := Elv kB (tApp9 (tV 7) (tV 17) (tV 14) (tV 10) (tV 16) (tV 2) (tV 0) (tInl (tV 5)) (tV 12) (tSqI (tV 1)))
                 (JE (kT i) kB (tV 19) (tV 18) (tV 17) (tV 16) (tInl (tV 5)))
                 (JC (kT i) kB (tV 19) (tV 18) (tV 17) (tV 16) (tInl (tV 5)) (tV 14) (tV 11)));
    [| vt G3 | sj; vt G3 | sj; vt G3 | sj].
  eapply T_J' with (A := Ele (kT i) (tV 18)) (a := tV 14) (b := tV 13) (s := TS) (i := i);
    [apply (ty_Ele _ (kT i)); [exact G3 | vt G3] | vt G3 | | | vt G3 | sj].
  - (* the motive *)
    assert (HA3 : tty (tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (Ele (kT i) (tV 18)) (tSort (TU i))) by (apply (ty_Ele _ (kT i)); [exact G3 | vt G3]).
    assert (G4 : twf (Ele (kT i) (tV 18) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G3 | exact HA3]).
    assert (Ha3 : tty (tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tV 14) (Ele (kT i) (tV 18))) by vt G3.
    assert (HI4 : tty (Ele (kT i) (tV 18) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tId (twk (Ele (kT i) (tV 18))) (twk (tV 14)) (tV 0)) (tSort (TU i))).
    { eapply T_id; [eapply T_wk'; [exact HA3 | exact HA3 | reflexivity] | eapply T_wk'; [exact Ha3 | exact HA3 | reflexivity] | vt G4]. }
    assert (G5 : twf (tId (twk (Ele (kT i) (tV 18))) (twk (tV 14)) (tV 0) :: Ele (kT i) (tV 18) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G4 | exact HI4]).
    assert (HDY : tty (tId (twk (Ele (kT i) (tV 18))) (twk (tV 14)) (tV 0) :: Ele (kT i) (tV 18) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (Elc (kT i) (tV 20) (tV 1)) (tSort (TU i))) by (apply (ty_Elc _ (kT i)); [exact G5 | vt G5 | vt G5]).
    eapply T_piS; [exact HDY |].
    assert (G6 : twf (Elc (kT i) (tV 20) (tV 1) :: tId (twk (Ele (kT i) (tV 18))) (twk (tV 14)) (tV 0) :: Ele (kT i) (tV 18) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G5 | exact HDY]).
    assert (Hq6 : tty (Elc (kT i) (tV 20) (tV 1) :: tId (twk (Ele (kT i) (tV 18))) (twk (tV 14)) (tV 0) :: Ele (kT i) (tV 18) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tV 1) (tId (Ele (kT i) (tV 21)) (tV 17) (tV 2))) by vt G6.
    assert (HDR : tty (Elc (kT i) (tV 20) (tV 1) :: tId (twk (Ele (kT i) (tV 18))) (twk (tV 14)) (tV 0) :: Ele (kT i) (tV 18) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tId (Elc (kT i) (tV 21) (tV 2)) (transp (Elc (kT i) (tV 22) (tV 0)) (tV 1) (tV 14)) (tV 0)) (tSort (TU i))).
    { eapply T_id; [apply (ty_Elc _ (kT i)); [exact G6 | vt G6 | vt G6] | | vt G6].
      apply (ty_transp _ (kT i) (tV 21) (tV 17) (tV 2) (tV 1) (tV 14)); [exact G6 | vt G6 | vt G6 | vt G6 | exact Hq6 | vt G6]. }
    eapply T_piS; [exact HDR |].
    assert (G7 : twf (tId (Elc (kT i) (tV 21) (tV 2)) (transp (Elc (kT i) (tV 22) (tV 0)) (tV 1) (tV 14)) (tV 0) :: Elc (kT i) (tV 20) (tV 1) :: tId (twk (Ele (kT i) (tV 18))) (twk (tV 14)) (tV 0) :: Ele (kT i) (tV 18) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G6 | exact HDR]).
    assert (HDV : tty (tId (Elc (kT i) (tV 21) (tV 2)) (transp (Elc (kT i) (tV 22) (tV 0)) (tV 1) (tV 14)) (tV 0) :: Elc (kT i) (tV 20) (tV 1) :: tId (twk (Ele (kT i) (tV 18))) (twk (tV 14)) (tV 0) :: Ele (kT i) (tV 18) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (Elv (kT i) (tV 21) (tV 3) (tV 1)) (tSort TS)) by (apply (ty_Elv _ _ (tV 22)); [exact G7 | vt G7 ..]).
    eapply T_piS; [exact HDV |].
    assert (G8 : twf (Elv (kT i) (tV 21) (tV 3) (tV 1) :: tId (Elc (kT i) (tV 21) (tV 2)) (transp (Elc (kT i) (tV 22) (tV 0)) (tV 1) (tV 14)) (tV 0) :: Elc (kT i) (tV 20) (tV 1) :: tId (twk (Ele (kT i) (tV 18))) (twk (tV 14)) (tV 0) :: Ele (kT i) (tV 18) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G7 | exact HDV]).
    assert (Hq8 : tty (Elv (kT i) (tV 21) (tV 3) (tV 1) :: tId (Elc (kT i) (tV 21) (tV 2)) (transp (Elc (kT i) (tV 22) (tV 0)) (tV 1) (tV 14)) (tV 0) :: Elc (kT i) (tV 20) (tV 1) :: tId (twk (Ele (kT i) (tV 18))) (twk (tV 14)) (tV 0) :: Ele (kT i) (tV 18) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tV 3) (tId (Ele (kT i) (tV 23)) (tV 19) (tV 4))) by vt G8.
    assert (Hinl8 : tty (Elv (kT i) (tV 21) (tV 3) (tV 1) :: tId (Elc (kT i) (tV 21) (tV 2)) (transp (Elc (kT i) (tV 22) (tV 0)) (tV 1) (tV 14)) (tV 0) :: Elc (kT i) (tV 20) (tV 1) :: tId (twk (Ele (kT i) (tV 18))) (twk (tV 14)) (tV 0) :: Ele (kT i) (tV 18) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tInl (tV 3)) (EIdTy (kT i) (tV 23) (tV 19) (tV 4))).
    { cbn. eapply (T_inl _ _ _ _ i); [exact Hq8 | apply T_unitU, G8]. }
    apply (ty_Elv _ _ (tApp3 (tV 21) (tV 19) (tV 4) (tInl (tV 3)))); [exact G8 | | | |].
    + apply (ty_fapp (kT i) kB _ (tV 23)); [vt G8 | vt G8 | vt G8 | exact Hinl8].
    + apply (ty_Fapp _ (kT i) kB (tV 23) (tV 22) (tV 21)); [vt G8 .. | exact Hinl8 | vt G8 |].
      eapply T_conv; [eapply T_sqI with (i := i); [vt G8 | eapply T_id; [apply (ty_Elc _ (kT i)); [exact G8 | vt G8 | vt G8] |
          apply (ty_transp _ (kT i) (tV 23) (tV 19) (tV 4) (tV 3) (tV 16)); [exact G8 | vt G8 | vt G8 | vt G8 | exact Hq8 | vt G8] | vt G8]] |].
      apply E_sym. change (tSq (tId (Elc (kT i) (tV 23) (tV 4)) (transp (Elc (kT i) (tV 24) (tV 0)) (tV 3) (tV 16)) (tV 2)))
        with (okI (kT i) (tV 23) (tV 4) (tV 16) (tV 2) (tV 3)).
      apply (idC_inl _ (kT i) (tV 23) (tV 19) (tV 4) (tV 16) (tV 2) (tV 14)); [exact G8 | vt G8 .. | exact Hq8].
    + apply (ty_JE (kT i) kB _ (tV 23)); [exact G8 | vt G8 .. | exact Hinl8].
    + apply (ty_JC (kT i) kB _ (tV 23)); [exact G8 | vt G8 .. | exact Hinl8].
  - (* the base case: J on the contracted path *)
    sj. assert (HY : tty (tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (Elc (kT i) (tV 18) (tV 14)) (tSort (TU i))) by (apply (ty_Elc _ (kT i)); [exact G3 | vt G3 | vt G3]).
    eapply T_lam; [exact HY |].
    assert (G4 : twf (Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G3 | exact HY]).
    assert (HR : tty (Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0)) (tSort (TU i))).
    { eapply T_id; [apply (ty_Elc _ (kT i)); [exact G4 | vt G4 | vt G4] | | vt G4].
      apply (ty_transp _ (kT i) (tV 19) (tV 15) (tV 15) tRefl (tV 12)); [exact G4 | vt G4 | vt G4 | vt G4 | apply T_refl; vt G4 | vt G4]. }
    eapply T_lam; [exact HR |].
    assert (G5 : twf (tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G4 | exact HR]).
    assert (HA2 : tty (tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (Elc (kT i) (tV 20) (tV 16)) (tSort (TU i))) by (apply (ty_Elc _ (kT i)); [exact G5 | vt G5 | vt G5]).
    assert (Hca5 : tty (tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tV 13) (Elc (kT i) (tV 20) (tV 16))) by vt G5.
    assert (Htr5 : teq (tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (transp (Elc (kT i) (tV 21) (tV 0)) tRefl (tV 13)) (tV 13) (Elc (kT i) (tV 20) (tV 16)))
      by (apply (transp_refl _ (kT i) (tV 20) (tV 16) (tV 13)); [exact G5 | vt G5 ..]).
    eapply T_J' with (A := Elc (kT i) (tV 20) (tV 16)) (a := tV 13) (b := tV 1) (s := TS) (i := i); [exact HA2 | exact Hca5 | | | | sj].
    + (* the inner motive *)
      assert (G6 : twf (Elc (kT i) (tV 20) (tV 16) :: tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G5 | exact HA2]).
      assert (HI6 : tty (Elc (kT i) (tV 20) (tV 16) :: tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tId (twk (Elc (kT i) (tV 20) (tV 16))) (twk (tV 13)) (tV 0)) (tSort (TU i))).
      { eapply T_id; [eapply T_wk'; [exact HA2 | exact HA2 | reflexivity] | eapply T_wk'; [exact Hca5 | exact HA2 | reflexivity] | vt G6]. }
      assert (G7 : twf (tId (twk (Elc (kT i) (tV 20) (tV 16))) (twk (tV 13)) (tV 0) :: Elc (kT i) (tV 20) (tV 16) :: tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G6 | exact HI6]).
      assert (HD7 : tty (tId (twk (Elc (kT i) (tV 20) (tV 16))) (twk (tV 13)) (tV 0) :: Elc (kT i) (tV 20) (tV 16) :: tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (Elv (kT i) (tV 21) (tV 18) (tV 1)) (tSort TS)) by (apply (ty_Elv _ _ (tV 22)); [exact G7 | vt G7 ..]).
      eapply T_piS; [exact HD7 |].
      assert (G8 : twf (Elv (kT i) (tV 21) (tV 18) (tV 1) :: tId (twk (Elc (kT i) (tV 20) (tV 16))) (twk (tV 13)) (tV 0) :: Elc (kT i) (tV 20) (tV 16) :: tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G7 | exact HD7]).
      assert (Hrefl8 : tty (Elv (kT i) (tV 21) (tV 18) (tV 1) :: tId (twk (Elc (kT i) (tV 20) (tV 16))) (twk (tV 13)) (tV 0) :: Elc (kT i) (tV 20) (tV 16) :: tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tInl tRefl) (EIdTy (kT i) (tV 23) (tV 19) (tV 19))).
      { exact (ty_refl_E _ (kT i) (tV 23) (tV 19) G8 ltac:(vt G8) ltac:(vt G8)). }
      apply (ty_Elv _ _ (tApp3 (tV 21) (tV 19) (tV 19) (tInl tRefl))); [exact G8 | | | |].
      * apply (ty_fapp (kT i) kB _ (tV 23)); [vt G8 | vt G8 | vt G8 | exact Hrefl8].
      * apply (ty_Fapp _ (kT i) kB (tV 23) (tV 22) (tV 21)); [vt G8 .. | exact Hrefl8 | vt G8 |].
        assert (HI8 : tty (Elv (kT i) (tV 21) (tV 18) (tV 1) :: tId (twk (Elc (kT i) (tV 20) (tV 16))) (twk (tV 13)) (tV 0) :: Elc (kT i) (tV 20) (tV 16) :: tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tId (Elc (kT i) (tV 23) (tV 19)) (tV 16) (tV 2)) (tSort (TU i))).
        { eapply T_id; [apply (ty_Elc _ (kT i)); [exact G8 | vt G8 | vt G8] | vt G8 | vt G8]. }
        eapply T_conv; [eapply T_sqI with (i := i); [vt G8 | exact HI8] |].
        eapply E_trans with (u := tSq (tId (Elc (kT i) (tV 23) (tV 19)) (transp (Elc (kT i) (tV 24) (tV 0)) tRefl (tV 16)) (tV 2)));
          [apply (C_sq _ _ _ i); apply (C_id _ _ _ _ _ _ _ i);
          [apply E_refl, (ty_Elc _ (kT i)); [exact G8 | vt G8 | vt G8] | apply E_sym | apply E_refl; vt G8] |].
        { apply (transp_refl _ (kT i) (tV 23) (tV 19) (tV 16)); [exact G8 | vt G8 ..]. }
        apply E_sym. change (tSq (tId (Elc (kT i) (tV 23) (tV 19)) (transp (Elc (kT i) (tV 24) (tV 0)) tRefl (tV 16)) (tV 2)))
          with (okI (kT i) (tV 23) (tV 19) (tV 16) (tV 2) tRefl).
        apply (idC_inl _ (kT i) (tV 23) (tV 19) (tV 19) (tV 16) (tV 2) (tV 14)); [exact G8 | vt G8 .. | apply T_refl; vt G8].
      * apply (ty_JE (kT i) kB _ (tV 23)); [exact G8 | vt G8 .. | exact Hrefl8].
      * apply (ty_JC (kT i) kB _ (tV 23)); [exact G8 | vt G8 .. | exact Hrefl8].
    + (* the inner base case *)
      sj. assert (HD5 : tty (tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (Elv (kT i) (tV 19) (tV 16) (tV 13)) (tSort TS)) by (apply (ty_Elv _ _ (tV 20)); [exact G5 | vt G5 ..]).
      eapply T_lam; [exact HD5 |].
      assert (G6 : twf (Elv (kT i) (tV 19) (tV 16) (tV 13) :: tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB)) by (eapply twf_cons; [exact G5 | exact HD5]).
      assert (Hrefl6 : tty (Elv (kT i) (tV 19) (tV 16) (tV 13) :: tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tInl tRefl) (EIdTy (kT i) (tV 21) (tV 17) (tV 17))).
      { exact (ty_refl_E _ (kT i) (tV 21) (tV 17) G6 ltac:(vt G6) ltac:(vt G6)). }
      assert (Hcode : tty (Elv (kT i) (tV 19) (tV 16) (tV 13) :: tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (tApp3 (tV 19) (tV 17) (tV 17) (tInl tRefl)) (codeTy kB))
        by (apply (ty_fapp (kT i) kB _ (tV 21)); [vt G6 | vt G6 | vt G6 | exact Hrefl6]).
      assert (HJb : teq (Elv (kT i) (tV 19) (tV 16) (tV 13) :: tId (Elc (kT i) (tV 19) (tV 15)) (transp (Elc (kT i) (tV 20) (tV 0)) tRefl (tV 12)) (tV 0) :: Elc (kT i) (tV 18) (tV 14) :: tId (Elc (kT i) (tV 17) (tV 12)) (transp (Elc (kT i) (tV 18) (tV 0)) (tV 1) (tV 10)) (tV 9) :: Elv (kT (lvl (kT i))) (idC (kT i) (tV 16) (tV 12) (tV 11) (tV 9) (tV 8)) (tInl (tV 0)) (tV 7) :: EIdA (kT i) (tV 15) (tV 11) (tV 10) :: DV (kT i) kB) (JE (kT i) kB (tV 19) (tV 18) (tV 17) (tV 17) (tInl tRefl)) (tApp (tV 18) (tV 17))
                      (Ele kB (tApp3 (tV 19) (tV 17) (tV 17) (tInl tRefl)))).
      { exact (JE_beta (kT i) kB _ (tV 21) (tV 19) (tV 18) (tV 17) G6 ltac:(vt G6) ltac:(vt G6) ltac:(vt G6) ltac:(vt G6)). }
      eapply T_conv; [apply (ty_kapp (kT i) kB _ (tV 21) (tV 20) (tV 18) (tV 11) (tV 7)); vt G6 |].
      apply (eq_Elv _ _ (tApp3 (tV 19) (tV 17) (tV 17) (tInl tRefl))).
      * apply (eq_Fapp _ (kT i) kB (tV 21) (tV 20) (tV 19)); [vt G6 | apply E_refl; vt G6 | apply E_refl; vt G6 | |
          apply E_refl; vt G6 | apply E_refl; vt G6 | apply E_refl; vt G6 | apply E_refl, Hrefl6 | | ].
        -- apply E_irr; [apply (ty_Elv _ _ (tV 21)); [exact G6 | vt G6 ..] | vt G6 | vt G6].
        -- apply unit_eq; [apply T_tt, G6 | vt G6].
        -- apply E_refl. refine (ty_REFLV (kT i) _ (tV 21) (tV 17) (tV 14) G6 _ _ _); vt G6.
      * apply E_sym, HJb.
      * apply E_sym. eapply E_conv;
          [exact (JC_beta (kT i) kB _ (tV 21) (tV 19) (tV 18) (tV 17) (tV 14) (tV 11) G6 ltac:(vt G6) ltac:(vt G6) ltac:(vt G6) ltac:(vt G6) ltac:(vt G6) ltac:(vt G6)) |].
        apply eq_Elc; [exact G6 | apply E_refl, Hcode | exact HJb].
    + (* the contracted path, up to transport along refl *)
      eapply T_conv; [vt G5 | apply (C_id _ _ _ _ _ _ _ i); [apply E_refl, HA2 | exact Htr5 | apply E_refl; vt G5]].
Qed.

Lemma ty_JVL kA kB : tty (EIdA kA (tV 15) (tV 11) (tV 10) :: DV kA kB) (JVL kA kB) (tsubst sinl (JVM kA kB)).
Proof. destruct kA as [i|i|]; [apply ty_JVL_T | apply ty_JVL_G | apply ty_JVL_P]. Qed.

Lemma ty_JVgen kA kB : tty (DV kA kB) (JVgen kA kB)
  (Elv kB (tApp9 (tV 1) (tV 11) (tV 8) (tV 4) (tV 10) (tV 7) (tV 3) (tV 9) (tV 6) (tV 2))
          (JE kA kB (tV 13) (tV 12) (tV 11) (tV 10) (tV 9)) (JC kA kB (tV 13) (tV 12) (tV 11) (tV 10) (tV 9) (tV 8) (tV 5))).
Proof.
  pose proof (wfDV kA kB) as H16.
  assert (HA : tty (DV kA kB) (EIdA kA (tV 15) (tV 11) (tV 10)) (tSort (TU (lvl kA)))) by (apply ty_EIdA; [exact H16 | vt H16 ..]).
  rewrite JVgen_eq. eapply T_app'.
  - eapply T_case' with (i := lvl kA) (s := TS); [exact HA | apply T_unitU, H16 | apply ty_JVM | apply ty_JVL | apply ty_JVR | | reflexivity].
    rewrite <- EIdTy_A. vt H16.
  - vt H16.
  - unfold JVM. sj.
Qed.

(** ** Instances of the validity layer *)

Lemma REFL_sub kA s : tsubst s (REFL kA) = REFL kA. Proof. destruct kA; reflexivity. Qed.
Lemma REFLV_sub kA s : tsubst s (REFLV kA) = REFLV kA. Proof. destruct kA; reflexivity. Qed.

Section InstV.
  Context (kA kB : kind) (Γ : list ttm) (X PA f g a b e ca cb ce h va vb ve F k : ttm) (HG : twf Γ)
    (HX : tty Γ X (codeTy kA)) (HP : tty Γ PA (PredTy kA X)) (Hf : tty Γ f (FT kA kB X)) (Hg : tty Γ g (GT kA kB X f))
    (Ha : tty Γ a (Ele kA X)) (Hb : tty Γ b (Ele kA X)) (He : tty Γ e (EIdTy kA X a b))
    (Hca : tty Γ ca (Elc kA X a)) (Hcb : tty Γ cb (Elc kA X b)) (Hce : tty Γ ce tUnit) (Hh : tty Γ h (HT kA kB X f g))
    (Hva : tty Γ va (Elv kA PA a ca)) (Hvb : tty Γ vb (Elv kA PA b cb))
    (Hve : tty Γ ve (Elv (kT (lvl kA)) (idC kA X a b ca cb) e ce))
    (HF : tty Γ F (FvT kA kB X PA f)) (Hk : tty Γ k (KT kA kB X PA g h F)).

  Lemma sbs_DV : sbs (sl [k; F; ve; vb; va; h; ce; cb; ca; e; b; a; g; f; PA; X]) Γ (DV kA kB).
  Proof.
    unfold DV. repeat apply sbs_scons; try apply sbs_nil; try exact HG.
    all: lazymatch goal with |- tty _ ?t _ =>
      first [ constr_eq t X; sj; exact HX | constr_eq t PA; sj; exact HP | constr_eq t f; sj; exact Hf
            | constr_eq t g; revert Hg; unfold GT; nrm; sj; auto | constr_eq t a; sj; exact Ha | constr_eq t b; sj; exact Hb
            | constr_eq t e; sj; exact He | constr_eq t ca; sj; exact Hca | constr_eq t cb; sj; exact Hcb
            | constr_eq t ce; sj; exact Hce | constr_eq t h; revert Hh; unfold HT; nrm; sj; auto
            | constr_eq t va; sj; exact Hva | constr_eq t vb; sj; exact Hvb | constr_eq t ve; sj; exact Hve
            | constr_eq t F; unfold FvT in *; nrm; unfold Translation.plus; cbn [Nat.add]; nrm; exact HF
            | constr_eq t k; unfold KT, tApp9 in *; nrm; unfold Translation.plus; cbn [Nat.add]; nrm; rewrite ?REFL_sub, ?REFLV_sub; exact Hk ] end.
  Qed.

  Lemma ty_JV : tty Γ (JV kA kB X PA f g a b e ca cb ce h va vb ve F k)
    (Elv kB (tApp9 F a ca va b cb vb e ce ve) (JE kA kB f g a b e) (JC kA kB f g a b e ca h)).
  Proof.
    unfold JV. pose proof (subst_ty _ _ _ _ _ HG sbs_DV (ty_JVgen kA kB)) as H. revert H. sj. auto.
  Qed.
End InstV.

(** ** Iterated β, via application to bound variables *)

(** [lams n t] abstracts [n] variables, the innermost first. *)
Fixpoint lams (n : nat) (t : ttm) : ttm := match n with 0 => t | S n => lams n (tLam t) end.
(** [appv f n k] applies [f] to [tV (k+n-1), ..., tV k]. *)
Fixpoint appv (f : ttm) (n k : nat) : ttm := match n with 0 => f | S n => tApp (appv f n (S k)) (tV k) end.

Lemma appv_ren f n k r : tren r (appv f n k) = appv (tren r f) n k ->
  True.
Proof. auto. Qed.

Lemma appv_wk f n k : twk (appv f n k) = appv (twk f) n (S k).
Proof. revert k. induction n; intros k; cbn; [reflexivity |]. rewrite IHn. reflexivity. Qed.

Lemma beta_vars Δ G t T : twf (Δ ++ G) -> tty (Δ ++ G) t T ->
  teq (Δ ++ G) (appv (tren (plus (length Δ)) (lams (length Δ) t)) (length Δ) 0) t T.
Proof.
  revert t T. induction Δ as [|A Δ IH]; intros t T HG Ht; cbn [length lams appv app] in *.
  - rewrite tren_as_tsubst. rewrite (tsubst_id_ext _ t) by (intros; reflexivity). apply E_refl, Ht.
  - pose proof (twf_inv _ _ HG) as [HG' [s HA]].
    assert (Hl : tty (Δ ++ G) (tLam t) (tPi A T)) by (eapply T_lam; eauto).
    pose proof (IH _ _ HG' Hl) as H.
    eapply E_trans; [| apply (eq_beta_wk _ _ _ _ s); eauto].
    eapply C_app'; [| apply E_refl; eapply T_var'; [exact HG | reflexivity] |].
    + replace (appv (tren (plus (S (length Δ))) (lams (length Δ) (tLam t))) (length Δ) 1)
        with (twk (appv (tren (plus (length Δ)) (lams (length Δ) (tLam t))) (length Δ) 0)).
      * change (twk (tPi A T)) with (tPi (twk A) (tren (upr S) T)). eapply E_wk'; [exact H | exact HA | reflexivity].
      * rewrite appv_wk. f_equal. unfold twk. rewrite tren_tren. apply tren_ext. intros; reflexivity.
    + apply sc_up_wk.
Qed.

(** ** Abstractions over telescopes *)

Fixpoint pis (Δ : list ttm) (T : ttm) : ttm := match Δ with [] => T | A :: Δ => pis Δ (tPi A T) end.

Lemma lams_ty Δ G t T : twf (Δ ++ G) -> tty (Δ ++ G) t T -> tty G (lams (length Δ) t) (pis Δ T).
Proof.
  revert t T. induction Δ as [|A Δ IH]; intros t T HG Ht; cbn [length lams pis app] in *; [exact Ht |].
  pose proof (twf_inv _ _ HG) as [HG' [s HA]]. apply IH; [exact HG' | eapply T_lam; eauto].
Qed.

Lemma Ev_tvar n : Ev (tvar n) = tV (eve n). Proof. reflexivity. Qed.
Lemma Cv_tvar n : Cv (tvar n) = tV (evc (n + n)). Proof. reflexivity. Qed.

(** Domain equalities in telescopes: [A] and [A'] agree up to composing renamings. *)
Ltac domeq := lazymatch goal with |- teq _ ?A ?A' _ =>
  replace A' with A by (rewrite ?Ev_wk, ?Cv_wk; unfold twk; rewrite ?Ele_ren, ?Elc_ren, ?Elv_ren, ?tren_tren; reflexivity);
  apply E_refl; assumption end.

Lemma J_V_F G A B kA kB : twf (ctxE G) -> twf (ctxV (Jctx G A kA)) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (Jctx G A kA)) (E B) (codeTy kB) -> tty (ctxV (Jctx G A kA)) (Cv B) (PredTy kB (Ev B)) ->
  tty (ctxV G) (lams 9 (Cv B)) (FvT kA kB (Ev A) (Cv A) (tren eve (tLam (tLam (tLam (E B)))))).
Proof.
  intros HGE HJ HA HB HCv. pose proof (eV_code (Jctx G A kA) B kB HJ HB) as HEvB.
  pose proof HB as HB'. rewrite ctxE_Jctx in HB'. unfold Jctx in HJ, HCv, HEvB. cbn [ctxV] in HEvB. cbn [ctxV] in HJ, HCv.
  lazymatch type of HJ with twf (?e0 :: ?e1 :: ?e2 :: ?e3 :: ?e4 :: ?e5 :: ?e6 :: ?e7 :: ?e8 :: ctxV G) =>
    pose proof (lams_ty [e0; e1; e2; e3; e4; e5; e6; e7; e8] (ctxV G) (Cv B) _ HJ HCv) as HL end.
  pose proof (twf_inv _ _ HJ) as [J1 [s0 T0]]. pose proof (twf_inv _ _ J1) as [J2 [s1 T1]].
  pose proof (twf_inv _ _ J2) as [J3 [s2 T2]]. pose proof (twf_inv _ _ J3) as [J4 [s3 T3]].
  pose proof (twf_inv _ _ J4) as [J5 [s4 T4]]. pose proof (twf_inv _ _ J5) as [J6 [s5 T5]].
  pose proof (twf_inv _ _ J6) as [J7 [s6 T6]]. pose proof (twf_inv _ _ J7) as [J8 [s7 T7]].
  pose proof (twf_inv _ _ J8) as [J9 [s8 T8]].
  cbn [length pis] in HL. eapply T_conv; [exact HL |]. unfold FvT.
  eapply C_pi; [exact T8 | domeq |].
  eapply C_pi; [exact T7 | domeq |].
  eapply C_pi; [exact T6 | domeq |].
  eapply C_pi; [exact T5 | domeq |].
  eapply C_pi; [exact T4 | domeq |].
  eapply C_pi; [exact T3 | domeq |].
  assert (X6 : tty (ctxV (evar (wk A) kA :: evar A kA :: G)) (tren (plus 6) (Ev A)) (codeTy kA)).
  { rewrite <- (codeTy_ren (plus 6)). eapply ty_ren; [exact J3 | | apply eV_code; [exact J9 | exact HA]]. cbn [ctxV]. rokp. }
  cbn [ctxV] in X6.
  assert (Hev : Ev (tid kA (wk (wk A)) (tvar 1) (tvar 0)) = idE kA (tren (plus 6) (Ev A)) (tV 5) (tV 2)).
  { rewrite Ev_id, !Ev_wk. cbn [Ev E tren]. f_equal. unfold twk. rewrite !tren_tren. reflexivity. }
  assert (Hx5 : tty (Elv kA (twk (twk (Cv (wk A)))) (tV 1) (tV 0) :: Elc kA (twk (Ev (wk A))) (tV 0) :: Ele kA (Ev (wk A)) :: Elv kA (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: ctxV G) (tV 5) (Ele kA (tren (plus 6) (Ev A)))) by (eapply T_var'; [exact J3 | sjy]).
  assert (Hx2 : tty (Elv kA (twk (twk (Cv (wk A)))) (tV 1) (tV 0) :: Elc kA (twk (Ev (wk A))) (tV 0) :: Ele kA (Ev (wk A)) :: Elv kA (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: ctxV G) (tV 2) (Ele kA (tren (plus 6) (Ev A)))) by (eapply T_var'; [exact J3 | rewrite ?Ev_wk; sjy]).
  assert (HIdE : teq (Elv kA (twk (twk (Cv (wk A)))) (tV 1) (tV 0) :: Elc kA (twk (Ev (wk A))) (tV 0) :: Ele kA (Ev (wk A)) :: Elv kA (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: ctxV G) (Ele (kT (lvl kA)) (Ev (tid kA (wk (wk A)) (tvar 1) (tvar 0)))) (EIdTy kA (tren (plus 6) (Ev A)) (tV 5) (tV 2))
            (tSort (TU (lvl kA)))) by (rewrite Hev; apply eq_Ele_idE; auto).
  assert (HD2 : tty (Elv kA (twk (twk (Cv (wk A)))) (tV 1) (tV 0) :: Elc kA (twk (Ev (wk A))) (tV 0) :: Ele kA (Ev (wk A)) :: Elv kA (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: ctxV G) (Ele (kT (lvl kA)) (Ev (tid kA (wk (wk A)) (tvar 1) (tvar 0)))) (tSort (TU (lvl kA))))
    by (rewrite Hev; apply (ty_Ele _ (kT (lvl kA))); [exact J3 | apply ty_idE; auto]).
  eapply (C_pi _ _ _ _ _ (TU (lvl kA))); [exact HD2 | exact HIdE |].
  (* the contracted component of the identity proof *)
  assert (X7 : tty (Ele (kT (lvl kA)) (Ev (tid kA (wk (wk A)) (tvar 1) (tvar 0))) :: Elv kA (twk (twk (Cv (wk A)))) (tV 1) (tV 0) :: Elc kA (twk (Ev (wk A))) (tV 0) :: Ele kA (Ev (wk A)) :: Elv kA (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: ctxV G) (tren S (tren (plus 6) (Ev A))) (codeTy kA)) by (eapply ty_wkcode; [exact X6 | exact HD2]).
  assert (Hv0 : tty (Ele (kT (lvl kA)) (Ev (tid kA (wk (wk A)) (tvar 1) (tvar 0))) :: Elv kA (twk (twk (Cv (wk A)))) (tV 1) (tV 0) :: Elc kA (twk (Ev (wk A))) (tV 0) :: Ele kA (Ev (wk A)) :: Elv kA (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: ctxV G) (tV 0) (EIdTy kA (tren S (tren (plus 6) (Ev A))) (tV 6) (tV 3))).
  { eapply T_conv; [eapply T_var'; [exact J2 | reflexivity] |]. replace (EIdTy kA (tren S (tren (plus 6) (Ev A))) (tV 6) (tV 3)) with (twk (EIdTy kA (tren (plus 6) (Ev A)) (tV 5) (tV 2)))
      by (unfold twk; rewrite EIdTy_ren; reflexivity).
    eapply E_wk'; [exact HIdE | exact HD2 | reflexivity]. }
  assert (Hc1 : teq (Ele (kT (lvl kA)) (Ev (tid kA (wk (wk A)) (tvar 1) (tvar 0))) :: Elv kA (twk (twk (Cv (wk A)))) (tV 1) (tV 0) :: Elc kA (twk (Ev (wk A))) (tV 0) :: Ele kA (Ev (wk A)) :: Elv kA (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: ctxV G) (Elc (kT (lvl kA)) (twk (Ev (tid kA (wk (wk A)) (tvar 1) (tvar 0)))) (tV 0)) tUnit (tSort (TU (lvl kA)))).
  { replace (twk (Ev (tid kA (wk (wk A)) (tvar 1) (tvar 0)))) with (idE kA (tren S (tren (plus 6) (Ev A))) (tV 6) (tV 3))
      by (rewrite Hev; unfold twk; rewrite idE_ren; reflexivity). apply eq_Elc_idE; first [exact J2 | exact X7 | exact Hv0 | eapply T_var'; [exact J2 | rewrite ?Ev_wk; sjy]]. }
  assert (HD1 : tty (Ele (kT (lvl kA)) (Ev (tid kA (wk (wk A)) (tvar 1) (tvar 0))) :: Elv kA (twk (twk (Cv (wk A)))) (tV 1) (tV 0) :: Elc kA (twk (Ev (wk A))) (tV 0) :: Ele kA (Ev (wk A)) :: Elv kA (twk (twk (Cv A))) (tV 1) (tV 0) :: Elc kA (twk (Ev A)) (tV 0) :: Ele kA (Ev A) :: ctxV G) (Elc (kT (lvl kA)) (twk (Ev (tid kA (wk (wk A)) (tvar 1) (tvar 0)))) (tV 0)) (tSort (TU (lvl kA)))).
  { replace (twk (Ev (tid kA (wk (wk A)) (tvar 1) (tvar 0)))) with (idE kA (tren S (tren (plus 6) (Ev A))) (tV 6) (tV 3))
      by (rewrite Hev; unfold twk; rewrite idE_ren; reflexivity). apply (ty_Elc _ (kT (lvl kA))); [exact J2 | apply ty_idE; [exact J2 | exact X7 | eapply T_var'; [exact J2 | rewrite ?Ev_wk; sjy] ..] |].
    eapply T_conv; [exact Hv0 | apply E_sym, eq_Ele_idE; first [exact J2 | exact X7 | eapply T_var'; [exact J2 | rewrite ?Ev_wk; sjy]]]. }
  eapply (C_pi _ _ _ _ _ (TU (lvl kA))); [exact HD1 | exact Hc1 |].
  (* the validity component *)
  eapply C_pi; [exact T0 | |].
  { replace (Elv (kT (lvl kA)) (idC kA (tren (plus 8) (Ev A)) (tV 7) (tV 4) (tV 6) (tV 3)) (tV 1) (tV 0))
      with (Elv (kT (lvl kA)) (twk (twk (Cv (tid kA (wk (wk A)) (tvar 1) (tvar 0))))) (tV 1) (tV 0)); [apply E_refl, T0 |].
    rewrite Cv_id, !Ev_wk. unfold twk. rewrite !idC_ren. cbn [Ev Cv E C tren]. f_equal. f_equal. rewrite !tren_tren. reflexivity. }
  (* the codomain: the predicate of [B] is a β-reduct *)
  apply eq_PredTy; [exact HJ | exact HEvB |]. apply E_sym.
  assert (Hr : rok (fun n => plus 9 (eve n)) (ctxE G) (ctxV (evar (tid kA (wk (wk A)) (tvar 1) (tvar 0)) (kT (lvl kA)) :: evar (wk A) kA :: evar A kA :: G))).
  { exact (rok_comp eve (plus 9) _ _ _ (rok_eve G) ltac:(cbn [ctxV]; rokp)). }
  cbn [ctxV] in Hr.
  replace (tren (plus 9) (tren eve (tLam (tLam (tLam (E B)))))) with (tren (fun n => plus 9 (eve n)) (tLam (tLam (tLam (E B)))))
    by (rewrite tren_tren; reflexivity).
  replace (Ev B) with (tinst3 (tren (upr (upr (upr (fun n => plus 9 (eve n))))) (E B)) (tV 8) (tV 5) (tV 2)).
  2: { unfold Ev, tinst3. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext.
       intros [|[|[|n]]]; cbn; try reflexivity. unfold eve, plus. f_equal. lia. }
  apply (ji_beta (ctxE G) kA kB (E A) (E B) HGE HA HB' (fun n => plus 9 (eve n)) _ (tV 8) (tV 5) (tV 2) HJ Hr).
  - eapply T_var'; [exact HJ | unfold Ev; sjy].
  - eapply T_var'; [exact HJ | rewrite ?Ev_wk; unfold Ev; sjy].
  - pose proof (E_wk' _ _ _ _ _ _ _ HIdE HD2 eq_refl) as W1.
    pose proof (E_wk' _ _ _ _ _ _ _ W1 HD1 eq_refl) as W2.
    pose proof (E_wk' _ _ _ _ _ _ _ W2 T0 eq_refl) as W3.
    eapply T_conv; [eapply T_var'; [exact HJ | reflexivity] |].
    replace (EIdTy kA (tren (fun n => plus 9 (eve n)) (E A)) (tV 8) (tV 5))
      with (twk (twk (twk (EIdTy kA (tren (plus 6) (Ev A)) (tV 5) (tV 2))))) by (unfold twk, Ev; rewrite !EIdTy_ren, !tren_tren; reflexivity).
    exact W3.
Qed.

Lemma sbs_ren r Γ Δ : twf Δ -> rok r Γ Δ -> sbs (fun n => tV (r n)) Δ Γ.
Proof. intros HD Hr n B E'. rewrite <- tren_as_tsubst. apply T_var; [exact HD | apply Hr, E']. Qed.

Definition rsigV kA : nat -> ttm := scons (REFLV kA) (scons tTt (scons (tInl (REFL kA)) (scons (tV 0) (scons (tV 1) (scons (tV 2)
  (scons (tV 0) (scons (tV 1) (scons (tV 2) (fun n => tV (plus 3 n)))))))))).

Lemma rsigV_s3 kA m : rsigV kA m = s3 (scons (trefl kA (tvar 0)) (scons (tvar 0) (scons (tvar 0) (fun n => tvar (S n))))) m.
Proof.
  unfold rsigV. do 9 (destruct m as [|m]; [destruct kA; reflexivity |]). change (tV (plus 3 m) = s3 (fun n => tvar (S n)) m).
  destruct (split3 m) as [n [->|[->| ->]]]; [rewrite s3_0 | rewrite s3_1 | rewrite s3_2]; cbn [V Cv Ev E C tren].
  - unfold Translation.plus. f_equal. lia.
  - rewrite ?Cv_tvar, ?evc_even. unfold Translation.plus. f_equal. lia.
  - rewrite ?Ev_tvar. unfold eve, Translation.plus. f_equal. lia.
Qed.

Lemma J_V_k G A B d kA kB : twf (ctxE G) -> twf (ctxV (Jctx G A kA)) -> twf (ctxV (evar A kA :: G)) ->
  twf (ctxC (evar A kA :: G)) -> tty (ctxE G) (E A) (codeTy kA) ->
  tty (ctxE (Jctx G A kA)) (E B) (codeTy kB) -> tty (ctxE (evar A kA :: G)) (E d) (Ele kB (E (reflinst kA B))) ->
  tty (ctxC (evar A kA :: G)) (C d) (Elc kB (Ec (reflinst kA B)) (Ec d)) ->
  tty (ctxV (Jctx G A kA)) (Cv B) (PredTy kB (Ev B)) ->
  tty (ctxV (evar A kA :: G)) (V d) (Elv kB (Cv (reflinst kA B)) (Ev d) (Cv d)) ->
  tty (ctxV G) (lams 3 (V d)) (KT kA kB (Ev A) (Cv A) (tren eve (tLam (E d))) (tren evc (tLam (tLam (C d)))) (lams 9 (Cv B))).
Proof.
  intros HGE HJ HV1 HC1 HA HB Hd Hcd HCv HVd.
  pose proof HV1 as HV1'. cbn [ctxV] in HV1'.
  pose proof (lams_ty [Elv kA (twk (twk (Cv A))) (tV 1) (tV 0); Elc kA (twk (Ev A)) (tV 0); Ele kA (Ev A)] (ctxV G) (V d) _ HV1' HVd) as HL.
  pose proof (twf_inv _ _ HV1') as [J1 [s0 T0]]. pose proof (twf_inv _ _ J1) as [J2 [s1 T1]]. pose proof (twf_inv _ _ J2) as [J3 [s2 T2]].
  cbn [length pis] in HL. eapply T_conv; [exact HL |]. unfold KT.
  eapply C_pi; [exact T2 | domeq |].
  eapply C_pi; [exact T1 | domeq |].
  eapply C_pi; [exact T0 | domeq |].
  apply (eq_Elv _ _ (Ev (reflinst kA B))).
  - apply E_sym.
    pose proof HJ as HJ'. unfold Jctx in HJ'. cbn [ctxV] in HJ'.
    pose proof HCv as HCv'. unfold Jctx in HCv'. cbn [ctxV] in HCv'.
    lazymatch type of HJ' with twf (?e0 :: ?e1 :: ?e2 :: ?e3 :: ?e4 :: ?e5 :: ?e6 :: ?e7 :: ?e8 :: ctxV G) =>
      pose proof (beta_vars [e0; e1; e2; e3; e4; e5; e6; e7; e8] (ctxV G) (Cv B) _ HJ' HCv') as Hb end.
    assert (Hs : sbs (rsigV kA) (ctxV (evar A kA :: G)) (ctxV (Jctx G A kA))).
    { unfold rsigV. assert (HX3 : tty (ctxV (evar A kA :: G)) (tren (plus 3) (Ev A)) (codeTy kA))
        by (rewrite <- (codeTy_ren (plus 3)); eapply ty_renp; [exact HV1 | cbn [ctxV]; rokp | apply eV_code; [exact J3 | exact HA]]).
      assert (Ha2 : tty (ctxV (evar A kA :: G)) (tV 2) (Ele kA (tren (plus 3) (Ev A)))) by (eapply T_var'; [exact HV1 | cbn [ctxV]; sjy]).
      assert (Hc1 : tty (ctxV (evar A kA :: G)) (tV 1) (Elc kA (tren (plus 3) (Ev A)) (tV 2))) by (eapply T_var'; [exact HV1 | cbn [ctxV]; sjy]).
      set (D3 := ctxV (evar A kA :: G)) in *.
      unfold Jctx. cbn [ctxV]. repeat apply sbs_scons; try exact HV1; [apply sbs_ren; [exact HV1 | subst D3; cbn [ctxV]; rokp] | ..].
      all: rewrite ?Cv_id, ?Ev_id, ?Ev_wk, ?Cv_wk; nrm.
      all: rewrite ?idE_sub, ?idC_sub; cbn [Ev Cv E C tren]; unfold eve; cbn [evc Nat.add tsubst scons]; nrm.
      all: rewrite <- ?(tren_as_tsubst (plus 3)).
      all: cbn [evc scons Nat.add].
      all: first [exact Ha2 | exact Hc1 | subst D3; cbn [ctxV]; eapply T_var'; [exact HV1' | sjy]
        | eapply T_conv; [unfold REFL; apply ty_refl_E; [exact HV1 | exact HX3 | exact Ha2] | apply E_sym, (eq_Ele_idE _ _ _ _ _ HV1 HX3 Ha2 Ha2)]
        | eapply T_conv; [apply T_tt, HV1 | apply E_sym, (eq_Elc_idE _ _ _ _ _ HV1 HX3 Ha2 Ha2); unfold REFL; apply ty_refl_E; [exact HV1 | exact HX3 | exact Ha2]]
        | apply ty_REFLV; [exact HV1 | exact HX3 | exact Ha2 | exact Hc1] ]. }
    pose proof (subst_eq _ _ _ _ _ _ HV1 Hs Hb) as Hb'. cbn [length] in Hb'.
    replace (Cv (reflinst kA B)) with (tsubst (rsigV kA) (Cv B))
      by (unfold reflinst; rewrite Cv_subst; apply tsubst_ext; intros m; apply rsigV_s3).
    replace (PredTy kB (Ev (reflinst kA B))) with (tsubst (rsigV kA) (PredTy kB (Ev B)))
      by (unfold reflinst; rewrite PredTy_sub, Ev_subst; f_equal; apply tsubst_ext; intros m; apply rsigV_s3).
    replace (tApp9 (tren (plus 3) (lams 9 (Cv B))) (tV 2) (tV 1) (tV 0) (tV 2) (tV 1) (tV 0) (tInl (REFL kA)) tTt (REFLV kA))
      with (tsubst (rsigV kA) (appv (tren (plus 9) (lams 9 (Cv B))) 9 0)); [exact Hb' |].
    cbn [appv tsubst]. unfold tApp9. rewrite tsubst_tren. f_equal. do 8 f_equal.
    rewrite tren_as_tsubst. apply tsubst_ext. intros n. reflexivity.
  - apply E_sym.
    assert (Hr : rok (fun n => plus 3 (eve n)) (ctxE G) (ctxV (evar A kA :: G))).
    { exact (rok_comp eve (plus 3) _ _ _ (rok_eve G) ltac:(cbn [ctxV]; rokp)). }
    cbn [ctxV] in Hr. cbn [ctxE] in Hd.
    replace (tren (plus 3) (tren eve (tLam (E d)))) with (tren (fun n => plus 3 (eve n)) (tLam (E d))) by (rewrite tren_tren; reflexivity).
    replace (Ev d) with (tinst (tren (upr (fun n => plus 3 (eve n))) (E d)) (tV 2)).
    2: { unfold Ev, tinst. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros [|n]; cbn; try reflexivity. unfold eve, plus. f_equal. lia. }
    replace (Ele kB (Ev (reflinst kA B))) with (tinst (tren (upr (fun n => plus 3 (eve n))) (Ele kB (E (reflinst kA B)))) (tV 2)).
    2: { unfold Ev, tinst. rewrite Ele_ren, Ele_sub. f_equal. rewrite tsubst_tren, tren_as_tsubst. apply tsubst_ext.
         intros [|n]; cbn; try reflexivity. unfold eve, plus. f_equal. lia. }
    apply (eq_beta_ren _ (ctxE G) _ (Ele kA (E A)) (E d) _ 2 (TU (lvl kA))); [exact HV1' | exact Hr | apply ty_Ele; auto | exact Hd |].
    eapply T_var'; [exact HV1' | unfold Ev; sjy].
  - apply E_sym. pose proof HC1 as HC1'. cbn [ctxC] in HC1'.
    pose proof (beta_vars [Elc kA (twk (Ec A)) (tV 0); Ele kA (Ec A)] (ctxC G) (C d) _ HC1' Hcd) as Hb.
    pose proof (proj2 (embV (evar A kA :: G) HV1) _ _ _ Hb) as Hb'. cbn [ctxV] in Hb'.
    replace (Cv d) with (tren evc (C d)) by reflexivity.
    replace (Elc kB (Ev (reflinst kA B)) (Ev d)) with (tren evc (Elc kB (Ec (reflinst kA B)) (Ec d)))
      by (rewrite Elc_ren, !Cv_Ec; reflexivity).
    replace (tApp2 (tren (plus 3) (tren evc (tLam (tLam (C d))))) (tV 2) (tV 1))
      with (tren evc (appv (tren (plus (length [Elc kA (twk (Ec A)) (tV 0); Ele kA (Ec A)])) (lams 2 (C d))) 2 0)).
    + exact Hb'.
    + cbn [length appv lams tren]. unfold tApp2. rewrite !tren_tren. cbn [tren].
      repeat (lazymatch goal with |- tren _ _ = tren _ _ => fail | _ => f_equal end).
      apply tren_ext. intros [|[|n]]; cbn; try reflexivity.
Qed.

Lemma s3_tvar m : s3 (fun k => tvar k) m = tV m.
Proof.
  destruct (split3 m) as [n [->|[->| ->]]]; [rewrite s3_0 | rewrite s3_1 | rewrite s3_2]; cbn [V Cv Ev E C tren].
  - reflexivity.
  - rewrite ?Cv_tvar, ?evc_even. reflexivity.
  - rewrite ?Ev_tvar. reflexivity.
Qed.

(** β for a nine-fold abstraction, instantiated by a substitution. *)
Lemma beta9 Γ9 Γ Δ σ t T : length Γ9 = 9 -> twf (Γ9 ++ Γ) -> tty (Γ9 ++ Γ) t T -> twf Δ -> sbs σ Δ (Γ9 ++ Γ) ->
  teq Δ (tApp9 (tsubst (fun n => σ (9 + n)) (lams 9 t)) (σ 8) (σ 7) (σ 6) (σ 5) (σ 4) (σ 3) (σ 2) (σ 1) (σ 0))
        (tsubst σ t) (tsubst σ T).
Proof.
  intros Hl HG Ht HD Hs. pose proof (beta_vars Γ9 Γ t T HG Ht) as Hb. rewrite Hl in Hb.
  pose proof (subst_eq _ _ _ _ _ _ HD Hs Hb) as H. cbn [appv tsubst] in H. rewrite tsubst_tren in H. exact H.
Qed.

Lemma evc_ece_tren t : tren evc (tren ece t) = tren eve t.
Proof. rewrite tren_tren. apply tren_ext. intros n. apply evc_ece. Qed.

Lemma J_V G A B d a b e kA kB :
  twf (ctxE G) -> twf (ctxV G) -> twf (ctxC (evar A kA :: G)) -> twf (ctxV (evar A kA :: G)) ->
  twf (ctxV (Jctx G A kA)) ->
  tty (ctxE G) (E A) (codeTy kA) -> tty (ctxC G) (C A) (PredTy kA (Ec A)) ->
  tty (ctxE (Jctx G A kA)) (E B) (codeTy kB) -> tty (ctxC (Jctx G A kA)) (C B) (PredTy kB (Ec B)) ->
  tty (ctxE (evar A kA :: G)) (E d) (Ele kB (E (reflinst kA B))) ->
  tty (ctxC (evar A kA :: G)) (C d) (Elc kB (Ec (reflinst kA B)) (Ec d)) ->
  tty (ctxV (evar A kA :: G)) (V d) (Elv kB (Cv (reflinst kA B)) (Ev d) (Cv d)) ->
  tty (ctxE G) (E a) (Ele kA (E A)) -> tty (ctxE G) (E b) (Ele kA (E A)) ->
  tty (ctxE G) (E e) (Ele (kT (lvl kA)) (E (tid kA A a b))) ->
  tty (ctxC G) (C a) (Elc kA (Ec A) (Ec a)) -> tty (ctxC G) (C b) (Elc kA (Ec A) (Ec b)) ->
  tty (ctxC G) (C e) (Elc (kT (lvl kA)) (Ec (tid kA A a b)) (Ec e)) ->
  tty (ctxV G) (V a) (Elv kA (Cv A) (Ev a) (Cv a)) -> tty (ctxV G) (V b) (Elv kA (Cv A) (Ev b) (Cv b)) ->
  tty (ctxV G) (V e) (Elv (kT (lvl kA)) (Cv (tid kA A a b)) (Ev e) (Cv e)) ->
  tty (ctxV G) (V (Syntax.tJ kA kB A B d a b e))
      (Elv kB (Cv (inst3 B a b e)) (Ev (Syntax.tJ kA kB A B d a b e)) (Cv (Syntax.tJ kA kB A B d a b e))).
Proof.
  intros HGE HGV HC1 HV1 HJ HA HcA HB HcB Hd Hcd HVd Ha Hb He Hca Hcb Hce Hva Hvb Hve.
  pose proof (proj1 (twf_inv _ _ HC1)) as HGC. cbn [ctxC] in HGC.
  pose proof (embV G HGV) as [EmV _].
  assert (HCvA : tty (ctxV G) (Cv A) (PredTy kA (Ev A))) by (pose proof (EmV _ _ HcA) as H; rewrite PredTy_ren, Cv_Ec in H; exact H).
  assert (HCvB : tty (ctxV (Jctx G A kA)) (Cv B) (PredTy kB (Ev B)))
    by (pose proof (proj1 (embV _ HJ) _ _ HcB) as H; rewrite PredTy_ren, Cv_Ec in H; exact H).
  assert (HEA : tty (ctxV G) (Ev A) (codeTy kA)) by (apply eV_code; auto).
  assert (HEa : tty (ctxV G) (Ev a) (Ele kA (Ev A))) by (apply eV_ty; auto).
  assert (HEb : tty (ctxV G) (Ev b) (Ele kA (Ev A))) by (apply eV_ty; auto).
  assert (HEe0 : tty (ctxV G) (Ev e) (Ele (kT (lvl kA)) (idE kA (Ev A) (Ev a) (Ev b)))) by (rewrite <- Ev_id; apply eV_ty; auto).
  assert (HEe : tty (ctxV G) (Ev e) (EIdTy kA (Ev A) (Ev a) (Ev b))) by (eapply T_conv; [exact HEe0 | apply eq_Ele_idE; auto]).
  assert (HCa : tty (ctxV G) (Cv a) (Elc kA (Ev A) (Ev a))) by (pose proof (EmV _ _ Hca) as H; rewrite Elc_ren, !Cv_Ec in H; exact H).
  assert (HCb : tty (ctxV G) (Cv b) (Elc kA (Ev A) (Ev b))) by (pose proof (EmV _ _ Hcb) as H; rewrite Elc_ren, !Cv_Ec in H; exact H).
  assert (HCe0 : tty (ctxV G) (Cv e) (Elc (kT (lvl kA)) (idE kA (Ev A) (Ev a) (Ev b)) (Ev e)))
    by (pose proof (EmV _ _ Hce) as H; rewrite Elc_ren, !Cv_Ec, Ev_id in H; exact H).
  assert (HCe : tty (ctxV G) (Cv e) tUnit) by (eapply T_conv; [exact HCe0 | apply eq_Elc_idE; auto]).
  pose proof Hve as Hve'. rewrite Cv_id in Hve'.
  pose proof HB as HB'. rewrite ctxE_Jctx in HB'. pose proof Hd as Hd'. cbn [ctxE] in Hd'. rewrite E_reflinst in Hd'.
  pose proof (ji_f _ _ _ _ _ HGE HA HB') as Hf0. pose proof (ji_g _ _ _ _ _ _ HGE HA HB' Hd') as Hg0.
  assert (Hf : tty (ctxV G) (tren eve (tLam (tLam (tLam (E B))))) (FT kA kB (Ev A)))
    by (unfold Ev; rewrite <- FT_ren; eapply ty_ren; [exact HGV | apply rok_eve | exact Hf0]).
  assert (Hg : tty (ctxV G) (tren eve (tLam (E d))) (GT kA kB (Ev A) (tren eve (tLam (tLam (tLam (E B)))))))
    by (unfold Ev; rewrite <- GT_ren; eapply ty_ren; [exact HGV | apply rok_eve | exact Hg0]).
  assert (Hh : tty (ctxV G) (tren evc (tLam (tLam (C d))))
                 (HT kA kB (Ev A) (tren eve (tLam (tLam (tLam (E B))))) (tren eve (tLam (E d))))).
  { pose proof (EmV _ _ (J_C_h G A B d kA kB HGE HC1 HA HB Hd Hcd)) as H. rewrite HT_ren, Cv_Ec, !evc_ece_tren in H. exact H. }
  pose proof (J_V_F G A B kA kB HGE HJ HA HB HCvB) as HF.
  pose proof (J_V_k G A B d kA kB HGE HJ HV1 HC1 HA HB Hd Hcd HCvB HVd) as Hk.
  pose proof (ty_JV kA kB (ctxV G) (Ev A) (Cv A) _ _ (Ev a) (Ev b) (Ev e) (Cv a) (Cv b) (Cv e) _ (V a) (V b) (V e) _ _
                HGV HEA HCvA Hf Hg HEa HEb HEe HCa HCb HCe Hh Hva Hvb Hve' HF Hk) as HJV.
  assert (HEvJ : Ev (Syntax.tJ kA kB A B d a b e) =
                 JE kA kB (tren eve (tLam (tLam (tLam (E B))))) (tren eve (tLam (E d))) (Ev a) (Ev b) (Ev e))
    by (unfold Ev at 1; rewrite E_J, JE_ren; reflexivity).
  assert (HCvJ : Cv (Syntax.tJ kA kB A B d a b e) =
                 JC kA kB (tren eve (tLam (tLam (tLam (E B))))) (tren eve (tLam (E d))) (Ev a) (Ev b) (Ev e) (Cv a)
                    (tren evc (tLam (tLam (C d)))))
    by (unfold Cv at 1; rewrite C_J, JC_ren, !evc_ece_tren; unfold Ec; rewrite !evc_ece_tren; reflexivity).
  change (V (Syntax.tJ kA kB A B d a b e)) with
    (JV kA kB (Ev A) (Cv A) (tren eve (tLam (tLam (tLam (E B))))) (tren eve (tLam (E d)))
         (Ev a) (Ev b) (Ev e) (Cv a) (Cv b) (Cv e) (tren evc (tLam (tLam (C d)))) (V a) (V b) (V e)
         (lams 9 (Cv B)) (lams 3 (V d))).
  eapply T_conv; [exact HJV |]. rewrite <- HEvJ, <- HCvJ.
  pose proof (J_E G A B d a b e kA kB HGE HA HB Hd Ha Hb He) as HJE.
  pose proof (J_C G A B d a b e kA kB HGE HC1 HA HB Hd Hcd Ha Hb He Hca) as HJC.
  apply (eq_Elv _ _ (Ev (inst3 B a b e))).
  - pose proof HJ as HJ'. unfold Jctx in HJ'. cbn [ctxV] in HJ'.
    pose proof HCvB as HCv'. unfold Jctx in HCv'. cbn [ctxV] in HCv'.
    assert (Hs : sbs (scons (V e) (scons (Cv e) (scons (Ev e) (scons (V b) (scons (Cv b) (scons (Ev b)
                        (scons (V a) (scons (Cv a) (scons (Ev a) tV))))))))) (ctxV G) (ctxV (Jctx G A kA))).
    { unfold Jctx. cbn [ctxV]. repeat apply sbs_scons; try exact HGV; [apply sbs_id, HGV | ..].
      all: rewrite ?Cv_id, ?Ev_id, ?Ev_wk, ?Cv_wk; nrm.
      all: rewrite ?idE_sub, ?idC_sub; cbn [Ev Cv E C tren]; unfold eve; cbn [evc Nat.add tsubst scons]; nrm.
      all: first [exact HEa | exact HCa | exact Hva | exact HEb | exact HCb | exact Hvb | exact HEe0 | exact HCe0 | exact Hve']. }
    lazymatch type of HJ' with twf (?e0 :: ?e1 :: ?e2 :: ?e3 :: ?e4 :: ?e5 :: ?e6 :: ?e7 :: ?e8 :: ctxV G) =>
      pose proof (beta9 [e0; e1; e2; e3; e4; e5; e6; e7; e8] (ctxV G) (ctxV G) _ (Cv B) _ eq_refl HJ' HCv' HGV Hs) as H9 end.
    cbn [scons Nat.add] in H9. rewrite (tsubst_id_ext _ (lams 9 (Cv B))) in H9 by (intros; reflexivity).
    lazymatch type of H9 with teq _ _ (tsubst ?s _) _ =>
      replace (Cv (inst3 B a b e)) with (tsubst s (Cv B));
      [replace (PredTy kB (Ev (inst3 B a b e))) with (tsubst s (PredTy kB (Ev B))); [exact H9 |] |] end.
    + unfold inst3. rewrite PredTy_sub, Ev_subst. f_equal. apply tsubst_ext. intros m.
      do 9 (destruct m as [|m]; [reflexivity |]). symmetry. apply s3_tvar.
    + unfold inst3. rewrite Cv_subst. apply tsubst_ext. intros m.
      do 9 (destruct m as [|m]; [reflexivity |]). symmetry. apply s3_tvar.
  - apply E_refl. apply eV_ty; [exact HGV | exact HJE].
  - apply E_refl. pose proof (EmV _ _ HJC) as H. rewrite Elc_ren, !Cv_Ec in H. exact H.
Qed.

(** ** The soundness cases for [J] *)

Lemma Pwfq_Jctx q G A kA : q <= ph G -> Pwfq q G -> Vty q G A kA -> Pwfq q (Jctx G A kA).
Proof.
  intros Hq HW VA. pose proof (Pwfq_ext _ _ _ _ HW VA) as W1.
  pose proof (Pwfq_ext _ _ _ _ W1 (Vty_wk _ _ _ _ _ _ W1 VA)) as W2.
  unfold Jctx. apply Pwfq_ext; [exact W2 |].
  destruct (s_var (evar (Syntax.wk A) kA :: evar A kA :: G) 1 (Syntax.wk (Syntax.wk A)) kA
              (look_there _ _ _ _ _ _ (look_here _ _ _)) q Hq W2) as (_ & E1 & C1 & _).
  destruct (s_var (evar (Syntax.wk A) kA :: evar A kA :: G) 0 (Syntax.wk (Syntax.wk A)) kA
              (look_here _ _ _) q Hq W2) as (_ & E0 & C0 & _).
  apply Vty_id; [exact W2 | apply Vty_wk; [exact W2 | apply Vty_wk; [exact W1 | exact VA]] | exact E1 | exact E0 |
                 intros; apply C1; lia | intros; apply C0; lia].
Qed.

Lemma s2_tvar m : s2 (fun k => tvar k) m = tV m.
Proof. destruct (split2 m) as [n [->| ->]]; [rewrite s2_even | rewrite s2_odd]; reflexivity. Qed.

Lemma Vty_inst3 q G A B a b e kA kB : Pwfq q G -> Vty q G A kA -> Pwfq q (Jctx G A kA) -> Vty q (Jctx G A kA) B kB ->
  tty (ctxE G) (E a) (Ele kA (E A)) -> tty (ctxE G) (E b) (Ele kA (E A)) ->
  tty (ctxE G) (E e) (Ele (kT (lvl kA)) (E (tid kA A a b))) ->
  (1 <= q -> tty (ctxC G) (C a) (Elc kA (Ec A) (Ec a))) -> (1 <= q -> tty (ctxC G) (C b) (Elc kA (Ec A) (Ec b))) ->
  (1 <= q -> tty (ctxC G) (C e) (Elc (kT (lvl kA)) (Ec (tid kA A a b)) (Ec e))) ->
  Vty q G (inst3 B a b e) kB.
Proof.
  intros HW [EA CA] HWJ [EB CB] Ea Eb Ee Ca Cb Ce. destruct HW as (HwE & HwC & HwV & _).
  destruct HWJ as (_ & HwCJ & _). rewrite E_id in Ee. split.
  - rewrite E_inst3. rewrite <- (codeTy_sub (scons (E e) (scons (E b) (scons (E a) tV))) kB). unfold tinst3.
    eapply subst_ty; [exact HwE | | exact EB].
    unfold Jctx. cbn [ctxE]. repeat apply sbs_scons; try exact HwE; [apply sbs_id, HwE | ..].
    all: rewrite ?E_id, ?E_wk; nrm; rewrite ?idE_sub; cbn [tsubst scons]; nrm.
    all: first [exact Ea | exact Eb | exact Ee].
  - intros Hq2. assert (Hq1 : 1 <= q) by lia. specialize (HwC Hq1). specialize (HwCJ Hq1).
    specialize (Ca Hq1). specialize (Cb Hq1). specialize (Ce Hq1). rewrite Ec_id in Ce.
    assert (HEa : tty (ctxC G) (Ec a) (Ele kA (Ec A))) by (apply eC_ty; auto).
    assert (HEb : tty (ctxC G) (Ec b) (Ele kA (Ec A))) by (apply eC_ty; auto).
    assert (HEe : tty (ctxC G) (Ec e) (Ele (kT (lvl kA)) (idE kA (Ec A) (Ec a) (Ec b)))) by (rewrite <- Ec_id; apply eC_ty; auto; rewrite E_id; exact Ee).
    unfold inst3. rewrite C_subst, Ec_subst, <- PredTy_sub.
    assert (Hs2 : forall X, tsubst (s2 (scons e (scons b (scons a tvar)))) X =
      tsubst (scons (C e) (scons (Ec e) (scons (C b) (scons (Ec b) (scons (C a) (scons (Ec a) tV)))))) X).
    { intros X. apply tsubst_ext. intros m. do 6 (destruct m as [|m]; [reflexivity |]). apply s2_tvar. }
    rewrite !Hs2.
    eapply subst_ty; [exact HwC | | exact (CB Hq2)].
    unfold Jctx. cbn [ctxC]. repeat apply sbs_scons; try exact HwC; [apply sbs_id, HwC | ..].
    all: rewrite ?Ec_id, ?Ec_wk; nrm; rewrite ?idE_sub; cbn [Ec E C tren]; unfold ece; cbn [Nat.add tsubst scons]; nrm.
    all: first [exact HEa | exact Ca | exact HEb | exact Cb | exact HEe | exact Ce].
Qed.

Lemma s_J G A B d a b e kA kB : Pisty G A kA -> Pisty (Jctx G A kA) B kB -> Ptyp (evar A kA :: G) d (reflinst kA B) kB ->
  Ptyp G a A kA -> Ptyp G b A kA -> Ptyp G e (tid kA A a b) (kT (lvl kA)) ->
  Ptyp G (Syntax.tJ kA kB A B d a b e) (inst3 B a b e) kB.
Proof.
  intros IHA IHB IHd IHa IHb IHe q Hq HW.
  pose proof (IHA q Hq HW) as VA. pose proof (Pwfq_ext _ _ _ _ HW VA) as W1.
  pose proof (Pwfq_Jctx q G A kA Hq HW VA) as WJ. pose proof (IHB q Hq WJ) as VB.
  destruct (IHd q Hq W1) as (_ & Ed & Cd & Vd).
  destruct (IHa q Hq HW) as (_ & Ea & Ca & Va). destruct (IHb q Hq HW) as (_ & Eb & Cb & Vb).
  destruct (IHe q Hq HW) as (_ & Ee & Ce & Ve).
  pose proof VA as [EA CA]. pose proof VB as [EB CB].
  pose proof HW as (HwE & HwC & HwV & _). pose proof W1 as (_ & HwC1 & HwV1 & _). pose proof WJ as (_ & _ & HwVJ & _).
  split; [eapply Vty_inst3; eauto |]. split; [apply J_E; auto | split].
  - intros Hq1. apply J_C; auto.
  - intros Hq2. assert (Hq1 : 1 <= q) by lia.
    apply J_V; auto.
Qed.

Lemma E_inst1_reflinst kA B a : E (inst1 (reflinst kA B) a) = E (inst3 B a a (trefl kA a)).
Proof.
  rewrite E_inst1, E_reflinst, E_inst3. unfold tinst, tinst3, reflsub. rewrite tsubst_tsubst. apply tsubst_ext.
  intros [|[|[|n]]]; cbn; try reflexivity. destruct kA; reflexivity.
Qed.

Lemma Ec_inst1_reflinst kA B a : Ec (inst1 (reflinst kA B) a) = Ec (inst3 B a a (trefl kA a)).
Proof. unfold Ec. rewrite E_inst1_reflinst. reflexivity. Qed.

Lemma Ec_refl kA a : Ec (trefl kA a) = tInl (REFL kA). Proof. destruct kA; reflexivity. Qed.

Lemma s_J_beta G A B d a kA kB : Pisty G A kA -> Pisty (Jctx G A kA) B kB -> Ptyp (evar A kA :: G) d (reflinst kA B) kB ->
  Ptyp G a A kA -> Ptmeq G (Syntax.tJ kA kB A B d a a (trefl kA a)) (inst1 d a) (inst3 B a a (trefl kA a)) kB.
Proof.
  intros IHA IHB IHd IHa q Hq HW.
  pose proof (s_refl G A a kA IHA IHa) as IHr.
  destruct (s_J G A B d a a (trefl kA a) kA kB IHA IHB IHd IHa IHa IHr q Hq HW) as (VJ & EJ & CJ & _).
  pose proof (IHA q Hq HW) as VA. pose proof (Pwfq_ext _ _ _ _ HW VA) as W1.
  pose proof (Pwfq_Jctx q G A kA Hq HW VA) as WJ. pose proof (IHB q Hq WJ) as VB.
  destruct (IHd q Hq W1) as (_ & Ed & Cd & _). destruct (IHa q Hq HW) as (_ & Ea & Ca & _).
  pose proof VA as [EA CA]. pose proof VB as [EB CB].
  pose proof HW as (HwE & HwC & _). pose proof W1 as (_ & HwC1 & _).
  pose proof EB as EB'. rewrite ctxE_Jctx in EB'. pose proof Ed as Ed'. cbn [ctxE] in Ed'. rewrite E_reflinst in Ed'.
  pose proof (ji_f _ _ _ _ _ HwE EA EB') as Hf. pose proof (ji_g _ _ _ _ _ _ HwE EA EB' Ed') as Hg.
  assert (Hr : tty (ctxE G) (tInl (REFL kA)) (EIdTy kA (E A) (E a) (E a))) by (unfold REFL; apply ty_refl_E; auto).
  assert (Ed1 : tty (ctxE G) (E (inst1 d a)) (Ele kB (E (inst3 B a a (trefl kA a))))).
  { rewrite <- E_inst1_reflinst. apply (ty_inst1_E G A kA d (reflinst kA B) kB a); auto. }
  (* the erased equation *)
  assert (HEq : teq (ctxE G) (E (Syntax.tJ kA kB A B d a a (trefl kA a))) (E (inst1 d a)) (Ele kB (E (inst3 B a a (trefl kA a))))).
  { change (E (Syntax.tJ kA kB A B d a a (trefl kA a))) with
      (JE kA kB (tLam (tLam (tLam (E B)))) (tLam (E d)) (E a) (E a) (tInl (REFL kA))).
    eapply E_trans.
    - eapply E_conv; [apply (JE_beta _ _ _ (E A)); auto |]. apply eq_Ele; [exact HwE |].
      pose proof (ji_beta (ctxE G) kA kB (E A) (E B) HwE EA EB' (fun n => n) (ctxE G) (E a) (E a) (tInl (REFL kA)) HwE (rok_id _)) as H.
      rewrite !tren_id' in H. replace (tren (upr (upr (upr (fun n => n)))) (E B)) with (E B) in H
        by (symmetry; rewrite <- (tren_id' (E B)) at 2; apply tren_ext; intros [|[|[|n]]]; reflexivity).
      rewrite E_inst3. apply H; auto.
    - rewrite E_inst1. eapply E_conv; [eapply E_beta; [apply ty_Ele; [exact HwE | exact EA] | exact Ed' | exact Ea] |].
      unfold tinst. rewrite Ele_sub. fold (tinst (tsubst (reflsub kA) (E B)) (E a)).
      rewrite <- E_reflinst, <- E_inst1, E_inst1_reflinst. apply E_refl, ty_Ele; [exact HwE | exact (proj1 VJ)]. }
  split; [exact VJ | split; [split; [exact EJ | split; [exact Ed1 | exact HEq]] |]].
  intros Hq1. specialize (HwC Hq1). specialize (HwC1 Hq1). specialize (Cd Hq1). specialize (Ca Hq1).
  specialize (CJ Hq1).
  assert (HcA : tty (ctxC G) (Ec A) (codeTy kA)) by (apply eC_code; auto).
  assert (Hcea : tty (ctxC G) (Ec a) (Ele kA (Ec A))) by (apply eC_ty; auto).
  assert (Hcf : tty (ctxC G) (tren ece (tLam (tLam (tLam (E B))))) (FT kA kB (Ec A))).
  { unfold Ec. rewrite <- FT_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact Hf]. }
  assert (Hcg : tty (ctxC G) (tren ece (tLam (E d))) (GT kA kB (Ec A) (tren ece (tLam (tLam (tLam (E B))))))).
  { unfold Ec. rewrite <- GT_ren. eapply ty_ren; [exact HwC | apply rok_ece | exact Hg]. }
  pose proof (J_C_h G A B d kA kB HwE HwC1 EA EB Ed Cd) as Hch.
  assert (Cd1 : tty (ctxC G) (C (inst1 d a)) (Elc kB (Ec (inst3 B a a (trefl kA a))) (Ec (inst1 d a)))).
  { rewrite <- Ec_inst1_reflinst. apply (ty_inst1_C G A kA d (reflinst kA B) kB a); auto. }
  assert (HrC : tty (ctxC G) (tInl (REFL kA)) (EIdTy kA (Ec A) (Ec a) (Ec a))) by (unfold REFL; apply ty_refl_E; auto).
  split; [exact CJ | split; [exact Cd1 |]].
  rewrite C_J, Ec_refl. eapply E_trans.
  - eapply E_conv; [apply (JC_beta _ _ _ (Ec A)); auto |]. apply eq_Elc; [exact HwC | |].
    + pose proof (ji_beta (ctxE G) kA kB (E A) (E B) HwE EA EB' ece (ctxC G) (Ec a) (Ec a) (tInl (REFL kA)) HwC (rok_ece G) Hcea Hcea HrC) as H.
      rewrite Ec_inst3, Ec_refl. exact H.
    + rewrite Ec_J, Ec_refl. apply E_refl. eapply ty_JE; eauto.
  - eapply E_conv; [| apply eq_Elc; [exact HwC | apply E_refl, eC_code; [exact HwC | exact (proj1 VJ)] |]].
    + rewrite C_inst1. cbn [ctxC] in Cd.
      eapply E_conv; [eapply (eq_beta2 _ _ _ _ _ _ _ (TU (lvl kA)) (TU (lvl kA))); [exact HwC | apply ty_Ele; [exact HwC | exact HcA] | | exact Cd | exact Hcea |] |].
      * apply ty_Elc; [exact (proj1 (twf_inv _ _ HwC1)) | eapply ty_wkcode; [exact HcA | apply ty_Ele; auto] | apply ty_v0E; auto].
      * rewrite inst_Elc_wk. exact Ca.
      * unfold tinst2. rewrite Elc_sub. fold (tinst2 (Ec (reflinst kA B)) (Ec a) (C a)) (tinst2 (Ec d) (Ec a) (C a)).
        rewrite <- !Ec_inst1, Ec_inst1_reflinst. apply E_refl, ty_Elc; [exact HwC | apply eC_code; [exact HwC | exact (proj1 VJ)] |].
        rewrite <- Ec_inst1_reflinst. apply eC_ty; [exact HwC |]. rewrite E_inst1_reflinst. exact Ed1.
    + apply E_sym. apply eC_eq; [exact HwC | exact HEq].
Qed.

(* degho-done *)
