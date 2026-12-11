(** * A verified type checker for the target theory (deep conservativity).

    The deep readback builds many explicit terms of [N] ([TTyping.v]):
    transports, equivalences, relation families. Their typing derivations
    are found by computation: [ck t G e] is a bidirectional checker
    (inference when [e = None], checking against [T] when [e = Some T]),
    and [ck_sound] turns a successful run into a derivation. Types are
    compared syntactically, up to cumulativity of universes; terms built
    for the readback are written so that no other conversion is needed. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import TSyntax TTyping TMeta TFunc TLemmas.

Scheme Equality for tsrt.
Scheme Equality for ttm.

Lemma ttm_eqb_true t u : ttm_beq t u = true -> t = u.
Proof. apply internal_ttm_dec_bl. Qed.

(** Cumulativity of universes, as the checker uses it. *)
Definition subty (T E : ttm) : bool :=
  match T, E with
  | tSort (TU i), tSort (TU j) => Nat.leb i j
  | _, _ => ttm_beq T E
  end.

Lemma subty_sound G T E t : subty T E = true -> tty G t T -> tty G t E.
Proof.
  intros H Ht. unfold subty in H.
  destruct T; try (apply ttm_eqb_true in H; subst; exact Ht).
  destruct s; try (apply ttm_eqb_true in H; subst; exact Ht).
  destruct E; try discriminate. destruct s; try discriminate.
  apply Nat.leb_le in H. eapply T_sub; [exact Ht|]. apply S_univ; [eapply ty_wf; exact Ht | exact H].
Qed.

Definition ret (e : option ttm) (T : ttm) : option ttm :=
  match e with None => Some T | Some E => if subty T E then Some E else None end.

Definition srt_of (o : option ttm) : option tsrt :=
  match o with Some (tSort s) => Some s | _ => None end.

Definition lvl_of (o : option ttm) : option nat :=
  match o with Some (tSort (TU i)) => Some i | _ => None end.

Definition isS (o : option ttm) : bool :=
  match o with Some (tSort TS) => true | _ => false end.

Definition ok {X} (o : option X) : bool := match o with Some _ => true | None => false end.

Fixpoint ck (n : nat) (t : ttm) (G : list ttm) (e : option ttm) {struct n} : option ttm :=
  match n with 0 => None | S n =>
  match t with
  | tV n => match tnth G n with Some T => ret e T | None => None end
  | tSort (TU i) => ret e (tSort (TU (S i)))
  | tSort TS => ret e (tSort (TU 0))
  | tPi A B =>
      match srt_of (ck n A G None), srt_of (ck n B (A :: G) None) with
      | Some s1, Some s2 => ret e (tSort (pimax s1 s2))
      | _, _ => None
      end
  | tLam b =>
      match e with
      | Some (tPi A B) =>
          match srt_of (ck n A G None) with
          | Some _ => if ok (ck n b (A :: G) (Some B)) then Some (tPi A B) else None
          | None => None
          end
      | _ => None
      end
  | tApp f a =>
      match ck n f G None with
      | Some (tPi A B) => if ok (ck n a G (Some A)) then ret e (tinst B a) else None
      | _ => None
      end
  | tSig A B =>
      match lvl_of (ck n A G None), srt_of (ck n B (A :: G) None) with
      | Some i, Some s => ret e (tSort (TU (max i (slvl s))))
      | _, _ =>
          if isS (ck n A G None) && isS (ck n B (A :: G) None) then ret e (tSort TS) else None
      end
  | tPair a b =>
      match e with
      | Some (tSig A B) =>
          if (ok (lvl_of (ck n A G None)) || isS (ck n A G None)) && ok (srt_of (ck n B (A :: G) None))
             && (negb (isS (ck n A G None)) || isS (ck n B (A :: G) None))
             && ok (ck n a G (Some A)) && ok (ck n b G (Some (tinst B a)))
          then Some (tSig A B) else None
      | _ => None
      end
  | tFst p => match ck n p G None with Some (tSig A B) => ret e A | _ => None end
  | tSnd p => match ck n p G None with Some (tSig A B) => ret e (tinst B (tFst p)) | _ => None end
  | tUnit => ret e (tSort (TU 0))
  | tTt => ret e tUnit
  | tSum A B =>
      match lvl_of (ck n A G None), lvl_of (ck n B G None) with
      | Some i, Some j => ret e (tSort (TU (max i j)))
      | _, _ => None
      end
  | tInl a =>
      match e with
      | Some (tSum A B) =>
          if ok (lvl_of (ck n B G None)) && ok (ck n a G (Some A)) then Some (tSum A B) else None
      | _ => None
      end
  | tInr a =>
      match e with
      | Some (tSum A B) =>
          if ok (lvl_of (ck n A G None)) && ok (ck n a G (Some B)) then Some (tSum A B) else None
      | _ => None
      end
  | tCase P l r s =>
      match ck n s G None with
      | Some (tSum A B) =>
          if ok (lvl_of (ck n A G None)) && ok (lvl_of (ck n B G None))
             && ok (srt_of (ck n P (tSum A B :: G) None))
             && ok (ck n l (A :: G) (Some (tsubst sinl P))) && ok (ck n r (B :: G) (Some (tsubst sinr P)))
          then ret e (tinst P s) else None
      | _ => None
      end
  | tId A a b =>
      match lvl_of (ck n A G None) with
      | Some i => if ok (ck n a G (Some A)) && ok (ck n b G (Some A)) then ret e (tSort (TU i)) else None
      | None => None
      end
  | tRefl =>
      match e with
      | Some (tId A a b) =>
          if ttm_beq a b && ok (lvl_of (ck n A G None)) && ok (ck n a G (Some A)) then Some (tId A a b) else None
      | _ => None
      end
  | tJ P d q =>
      match ck n q G None with
      | Some (tId A a b) =>
          if ok (lvl_of (ck n A G None)) && ok (ck n a G (Some A))
             && ok (srt_of (ck n P (tId (twk A) (twk a) (tV 0) :: A :: G) None))
             && ok (ck n d G (Some (tinst2 P a tRefl)))
          then ret e (tinst2 P b q) else None
      | _ => None
      end
  | tTop => ret e (tSort TS)
  | tTtS => ret e tTop
  | tBot => ret e (tSort TS)
  | tBotE A p =>
      if ok (srt_of (ck n A G None)) && ok (ck n p G (Some tBot)) then ret e A else None
  | tSq A => if ok (lvl_of (ck n A G None)) then ret e (tSort TS) else None
  | tSqI a =>
      match e with
      | Some (tSq A) => if ok (lvl_of (ck n A G None)) && ok (ck n a G (Some A)) then Some (tSq A) else None
      | _ => None
      end
  | tSqE P f s =>
      match ck n s G None with
      | Some (tSq A) =>
          if ok (lvl_of (ck n A G None)) && isS (ck n P G None) && ok (ck n f (A :: G) (Some (twk P)))
          then ret e P else None
      | _ => None
      end
  end
  end.

(** ** Soundness *)

Lemma ret_sound G t e T T' : ret e T = Some T' -> tty G t T -> tty G t T' /\ (e = None \/ e = Some T').
Proof.
  destruct e as [E|]; cbn; intros H Ht.
  - destruct (subty T E) eqn:Hs; [|discriminate]. injection H as <-.
    split; [eapply subty_sound; eauto | right; reflexivity].
  - injection H as <-. auto.
Qed.

Lemma srt_of_some o s : srt_of o = Some s -> o = Some (tSort s).
Proof. destruct o as [[]|]; cbn; try discriminate; congruence. Qed.

Lemma lvl_of_some o i : lvl_of o = Some i -> o = Some (tSort (TU i)).
Proof. destruct o as [t|]; cbn; [|discriminate]. destruct t; try discriminate. destruct s; congruence. Qed.

Lemma ok_some {X} (o : option X) : ok o = true -> exists T, o = Some T.
Proof. destruct o; cbn; [eauto | discriminate]. Qed.

Lemma ok_lvl o : ok (lvl_of o) = true -> exists i, o = Some (tSort (TU i)).
Proof. intros H. apply ok_some in H as [i Hi]. apply lvl_of_some in Hi. eauto. Qed.

Lemma ok_srt o : ok (srt_of o) = true -> exists s, o = Some (tSort s).
Proof. intros H. apply ok_some in H as [s Hs]. apply srt_of_some in Hs. eauto. Qed.

Lemma isS_some o : isS o = true -> o = Some (tSort TS).
Proof. destruct o as [t|]; cbn; [|discriminate]. destruct t; try discriminate. destruct s; congruence. Qed.


Definition CkOK (n : nat) : Prop :=
  forall t G e T, twf G -> ck n t G e = Some T -> tty G t T /\ (e = None \/ e = Some T).

Lemma ck_ty n t G e T : CkOK n -> twf G -> ck n t G e = Some T -> tty G t T.
Proof. intros H HG E. exact (proj1 (H t G e T HG E)). Qed.

Lemma ck_ty_e n t G E T : CkOK n -> twf G -> ck n t G (Some E) = Some T -> tty G t E.
Proof. intros H HG Ec. destruct (H t G (Some E) T HG Ec) as [Ht [Hn|Hn]]; [discriminate|]. injection Hn as ->. exact Ht. Qed.

Ltac ck_dec :=
  repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
  | H : (_ || _)%bool = true |- _ => apply orb_prop in H as [?|?]
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : ok (lvl_of ?o) = true |- _ => apply ok_lvl in H as [? ?]
  | H : ok (srt_of ?o) = true |- _ => apply ok_srt in H as [? ?]
  | H : ok ?o = true |- _ => apply ok_some in H as [? ?]
  | H : isS ?o = true |- _ => apply isS_some in H
  | H : lvl_of ?o = Some _ |- _ => apply lvl_of_some in H
  | H : srt_of ?o = Some _ |- _ => apply srt_of_some in H
  | H : ttm_beq _ _ = true |- _ => apply ttm_eqb_true in H; subst
  end.

Ltac ck_tys IH HG :=
  repeat match goal with
  | H : ck _ ?t ?G None = Some ?T |- _ =>
      let h := fresh "Ht" in
      assert (h : tty G t T) by (eapply ck_ty; [exact IH | try exact HG; eauto using twf_cons | exact H]);
      clear H
  | H : ck _ ?t ?G (Some ?E) = Some ?T |- _ =>
      let h := fresh "Ht" in
      assert (h : tty G t E) by (eapply ck_ty_e; [exact IH | try exact HG; eauto using twf_cons | exact H]);
      clear H
  end.

Lemma twf_Jc' G A a i : tty G A (tSort (TU i)) -> tty G a A -> twf (tId (twk A) (twk a) (tV 0) :: A :: G).
Proof.
  intros HA Ha. pose proof (ty_wf _ _ _ HA) as HG.
  assert (HG' : twf (A :: G)) by (eapply twf_cons; eauto).
  eapply twf_cons; [exact HG'|]. eapply T_id.
  - eapply T_wk'; [exact HA | exact HA | reflexivity].
  - eapply T_wk'; [exact Ha | exact HA | reflexivity].
  - eapply T_var; [exact HG' | reflexivity].
Qed.

Lemma ck_sound n : CkOK n.
Proof.
  induction n as [|n IH]; intros t G e T HG H; [discriminate|]. cbn in H.
  destruct t.
  - destruct (tnth G n0) eqn:E; [|discriminate]. eapply ret_sound; [exact H|]. apply T_var; auto.
  - destruct s; eapply ret_sound; try exact H; [apply T_sortU | apply T_sortS]; auto.
  - destruct (srt_of (ck n t1 G None)) as [s1|] eqn:E1; [|discriminate].
    apply srt_of_some in E1. assert (H1 : tty G t1 (tSort s1)) by (eapply ck_ty; eauto).
    destruct (srt_of (ck n t2 (t1 :: G) None)) as [s2|] eqn:E2; [|discriminate].
    apply srt_of_some in E2. assert (H2 : tty (t1 :: G) t2 (tSort s2)) by (eapply ck_ty; eauto using twf_cons).
    eapply ret_sound; [exact H|]. apply T_pi; auto.
  - destruct e as [E|]; [|discriminate]. destruct E; try discriminate.
    destruct (srt_of (ck n E1 G None)) as [s1|] eqn:E1'; [|discriminate].
    apply srt_of_some in E1'. assert (H1 : tty G E1 (tSort s1)) by (eapply ck_ty; eauto).
    destruct (ok (ck n t (E1 :: G) (Some E2))) eqn:Eb; [|discriminate]. injection H as <-.
    ck_dec. split; [|right; reflexivity]. eapply T_lam; [exact H1|]. eapply ck_ty_e; eauto using twf_cons.
  - destruct (ck n t1 G None) as [T1|] eqn:E1; [|discriminate]. destruct T1; try discriminate.
    destruct (ok (ck n t2 G (Some T1_1))) eqn:Eb; [|discriminate]. ck_dec.
    assert (Hf : tty G t1 (tPi T1_1 T1_2)) by (eapply ck_ty; eauto).
    assert (Ha : tty G t2 T1_1) by (eapply ck_ty_e; eauto).
    eapply ret_sound; [exact H|]. eapply T_app; eauto.
  - destruct (lvl_of (ck n t1 G None)) as [i|] eqn:E1.
    + apply lvl_of_some in E1. assert (H1 : tty G t1 (tSort (TU i))) by (eapply ck_ty; eauto).
      destruct (srt_of (ck n t2 (t1 :: G) None)) as [s2|] eqn:E2.
      * apply srt_of_some in E2. assert (H2 : tty (t1 :: G) t2 (tSort s2)) by (eapply ck_ty; eauto using twf_cons).
        eapply ret_sound; [exact H|]. apply T_sig; auto.
      * destruct (isS (ck n t1 G None)) eqn:F; [|discriminate]. apply isS_some in F. congruence.
    + destruct (isS (ck n t1 G None)) eqn:F1; [|discriminate]. apply isS_some in F1.
      assert (H1 : tty G t1 (tSort TS)) by (eapply ck_ty; eauto).
      destruct (srt_of (ck n t2 (t1 :: G) None)) eqn:E2; cbn in H;
      (destruct (isS (ck n t2 (t1 :: G) None)) eqn:F2; [|discriminate]); apply isS_some in F2;
      assert (H2 : tty (t1 :: G) t2 (tSort TS)) by (eapply ck_ty; eauto using twf_cons);
      eapply ret_sound; try exact H; apply TTyping.T_sigS; auto.
  - destruct e as [E|]; [|discriminate]. destruct E; try discriminate.
    match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
    injection H as <-. split; [|right; reflexivity]. ck_dec.
    all: try (match goal with Hx : ck _ ?A ?G0 None = Some _, Hy : isS (ck _ ?A ?G0 None) = false |- _ =>
                rewrite Hx in Hy; discriminate end).
    all: first [ solve [ eapply T_pair; [eapply ck_ty; eauto | eapply ck_ty; [eauto | eapply twf_cons; [eauto | eapply ck_ty; eauto] | eauto]
                                        | eapply ck_ty_e; eauto | eapply ck_ty_e; eauto] ]
               | solve [ eapply TTyping.T_pairS; [eapply ck_ty; eauto | eapply ck_ty; [eauto | eapply twf_cons; [eauto | eapply ck_ty; eauto] | eauto]
                                        | eapply ck_ty_e; eauto | eapply ck_ty_e; eauto] ] ].
  - destruct (ck n t G None) as [P|] eqn:E1; [|discriminate]. destruct P; try discriminate.
    eapply ret_sound; [exact H|]. eapply T_fst. eapply ck_ty; eauto.
  - destruct (ck n t G None) as [P|] eqn:E1; [|discriminate]. destruct P; try discriminate.
    eapply ret_sound; [exact H|]. eapply T_snd. eapply ck_ty; eauto.
  - eapply ret_sound; [exact H|]. apply T_unit; auto.
  - eapply ret_sound; [exact H|]. apply T_tt; auto.
  - destruct (lvl_of (ck n t1 G None)) as [i|] eqn:E1; [|discriminate].
    destruct (lvl_of (ck n t2 G None)) as [j|] eqn:E2; [|discriminate].
    apply lvl_of_some in E1, E2.
    eapply ret_sound; [exact H|]. apply T_sum; eapply ty_lift; try (eapply ck_ty; eauto); lia.
  - destruct e as [E|]; [|discriminate]. destruct E; try discriminate.
    match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
    injection H as <-. split; [|right; reflexivity]. ck_dec.
    eapply T_inl; [eapply ck_ty_e; eauto | eapply ck_ty; eauto].
  - destruct e as [E|]; [|discriminate]. destruct E; try discriminate.
    match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
    injection H as <-. split; [|right; reflexivity]. ck_dec.
    eapply T_inr; [eapply ck_ty_e; eauto | eapply ck_ty; eauto].
  - destruct (ck n t4 G None) as [S0|] eqn:E1; [|discriminate]. destruct S0; try discriminate.
    match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
    ck_dec.
    assert (HA : tty G S0_1 (tSort (TU (max x x0)))) by (eapply ty_lift; [eapply ck_ty; eauto | lia]).
    assert (HB : tty G S0_2 (tSort (TU (max x x0)))) by (eapply ty_lift; [eapply ck_ty; eauto | lia]).
    assert (HS : tty G (tSum S0_1 S0_2) (tSort (TU (max x x0)))) by (apply T_sum; auto).
    eapply ret_sound; [exact H|]. eapply T_case; [exact HA | exact HB | | | | eapply ck_ty; eauto].
    + eapply ck_ty; eauto using twf_cons.
    + eapply ck_ty_e; eauto using twf_cons.
    + eapply ck_ty_e; eauto using twf_cons.
  - destruct (lvl_of (ck n t1 G None)) as [i|] eqn:E1; [|discriminate]. apply lvl_of_some in E1.
    match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
    ck_dec. eapply ret_sound; [exact H|]. eapply T_id; [eapply ck_ty; eauto | eapply ck_ty_e; eauto | eapply ck_ty_e; eauto].
  - destruct e as [E|]; [|discriminate]. destruct E; try discriminate.
    match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
    injection H as <-. split; [|right; reflexivity]. ck_dec.
    eapply T_refl. eapply ck_ty_e; eauto.
  - destruct (ck n t3 G None) as [I0|] eqn:E1; [|discriminate]. destruct I0; try discriminate.
    match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
    ck_dec.
    assert (HA : tty G I0_1 (tSort (TU x))) by (eapply ck_ty; eauto).
    assert (Ha : tty G I0_2 I0_1) by (eapply ck_ty_e; eauto).
    eapply ret_sound; [exact H|]. eapply T_J; [exact HA | exact Ha | | eapply ck_ty_e; eauto | eapply ck_ty; eauto].
    eapply ck_ty; [eauto | | eauto]. eapply twf_Jc'; eauto.
  - eapply ret_sound; [exact H|]. apply T_top; auto.
  - eapply ret_sound; [exact H|]. apply T_ttS; auto.
  - eapply ret_sound; [exact H|]. apply T_bot; auto.
  - match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
    ck_dec. eapply ret_sound; [exact H|]. eapply T_botE; [eapply ck_ty; eauto | eapply ck_ty_e; eauto].
  - match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
    ck_dec. eapply ret_sound; [exact H|]. eapply T_sq. eapply ck_ty; eauto.
  - destruct e as [E|]; [|discriminate]. destruct E; try discriminate.
    match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
    injection H as <-. split; [|right; reflexivity]. ck_dec.
    eapply T_sqI; [eapply ck_ty_e; eauto | eapply ck_ty; eauto].
  - destruct (ck n t3 G None) as [S0|] eqn:E1; [|discriminate]. destruct S0; try discriminate.
    match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
    ck_dec.
    assert (HA : tty G S0 (tSort (TU x))) by (eapply ck_ty; eauto).
    eapply ret_sound; [exact H|]. eapply T_sqE; [exact HA | eapply ck_ty; eauto | eapply ck_ty_e; eauto using twf_cons | eapply ck_ty; eauto].
Qed.

(** The checker's verdict as a typing derivation. *)
Lemma ck_ok n t G T : twf G -> ck n t G (Some T) = Some T -> tty G t T.
Proof. intros HG H. eapply ck_ty_e; [apply ck_sound | exact HG | exact H]. Qed.

(** Closed terms: checking in the empty context, by computation. *)
Lemma ck_closed t T : ck 1000 t [] (Some T) = Some T -> tty [] t T.
Proof. intros H. eapply ck_ok; [constructor | exact H]. Qed.
