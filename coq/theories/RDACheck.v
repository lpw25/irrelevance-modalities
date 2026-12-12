(** * A certified checker for [N] with β/J-β conversion in types.

    [ack n t C e] checks a raw term [t : ttm] of [N] bidirectionally
    (inference when [e = None], checking against [E] when [e = Some E]),
    in a context [C] of *annotated* types, and *elaborates* it: on
    success it returns an annotated term [t'] with [er t' = t], and its
    annotated type. Inferred types are compared by normalising them with
    the certified normaliser [nf] (β, fst/snd-β, case-β, J-β) and then
    comparing erasures syntactically (up to cumulativity of universes at
    the top). Annotations are taken from the types the checker computes,
    so the user writes plain terms of [N].

    Soundness ([ack_sound]): the elaborated term is annotated-typed
    ([aty]), hence its erasure — the input — is typed in [N]. Every
    conversion the checker uses is a chain of [N]'s [E_*]/[C_*] rules,
    whose premises come from annotated typing ([nf_sound]); no inversion
    or injectivity is used.

    The front end ([acheck], [acheck_sound]) takes the named terms of
    [RDNamed.v]. *)

From Coq Require Import List Arith Lia Bool String.
Import ListNotations.
From IGTT Require Import TSyntax TTyping TMeta TFunc TLemmas RDCheck RDNamed RDACheckSyn RDACheckTy RDACheckNf.

(** ** Contexts of annotated types *)

Fixpoint anth (C : list atm) (n : nat) : option atm :=
  match C, n with
  | [], _ => None
  | A :: _, 0 => Some (awk A)
  | _ :: C, S n => option_map awk (anth C n)
  end.

Definition ectx (C : list atm) : list ttm := map er C.

Fixpoint actx (C : list atm) : Prop :=
  match C with [] => True | A :: C => actx C /\ exists s, aty (ectx C) A (tSort s) end.

Lemma actx_wf C : actx C -> twf (ectx C).
Proof.
  induction C as [|A C IH]; cbn; [intros; constructor|]. intros [HC [s HA]].
  eapply twf_cons; [apply IH, HC | exact (aty_sound _ _ _ HA)].
Qed.

Lemma anth_er C n A : anth C n = Some A -> tnth (ectx C) n = Some (er A).
Proof.
  unfold ectx. revert n A; induction C as [|B C IH]; intros n A E; cbn in E |- *; [discriminate|].
  destruct n as [|n].
  - injection E as <-. rewrite er_awk. reflexivity.
  - destruct (anth C n) as [A'|] eqn:E'; cbn in E; [|discriminate]. injection E as <-.
    rewrite (IH _ _ E'). cbn. rewrite er_awk. reflexivity.
Qed.

Lemma anth_valid C n A : actx C -> anth C n = Some A -> exists s, aty (ectx C) A (tSort s).
Proof.
  revert n A; induction C as [|B C IH]; intros n A HC E; cbn in E; [discriminate|].
  destruct HC as [HC [s HB]]. cbn [ectx map]. fold (ectx C).
  destruct n as [|n].
  - injection E as <-. exists s. change (tSort s) with (twk (tSort s)). eapply aty_wk; [exact HB | exact (aty_sound _ _ _ HB)].
  - destruct (anth C n) as [A'|] eqn:E'; cbn in E; [|discriminate]. injection E as <-.
    destruct (IH _ _ HC E') as [s' HA']. exists s'. change (tSort s') with (twk (tSort s')).
    eapply aty_wk; [exact HA' | exact (aty_sound _ _ _ HB)].
Qed.

(** ** Subtyping test: normalise, then compare *)

Definition univ_le (T E : atm) : bool :=
  match T with
  | aSort (TU i) => match E with aSort (TU j) => Nat.leb i j | _ => false end
  | _ => false
  end.

Definition sub_ck (k : nat) (T E : atm) : bool :=
  if cvg (nfl k) T E then true else univ_le (whnf k T) (whnf k E).

Lemma whnf_conv k G T s : aty G T (tSort s) -> aty G (whnf k T) (tSort s) /\ conv G (er T) (er (whnf k T)).
Proof. intros H. destruct (whnf_sound k _ _ _ H) as [H1 H2]. split; [exact H1 | eapply conv_eq; exact H2]. Qed.

Lemma sub_ck_sound k G T E s1 s2 : sub_ck k T E = true -> aty G T (tSort s1) -> aty G E (tSort s2) ->
  conv G (er T) (er E).
Proof.
  unfold sub_ck. intros H HT HE.
  destruct (cvg (nfl k) T E) eqn:E0.
  - apply cvg_true in E0 as [E0|E0]; [rewrite E0; apply conv_refl|].
    destruct (nfl_sound k E _ _ _ HT) as [_ ET]. destruct (nfl_sound k T _ _ _ HE) as [_ EE].
    eapply conv_trans; [eapply conv_eq; exact ET|]. rewrite E0. eapply conv_eqs; exact EE.
  - destruct (whnf_sound k _ _ _ HT) as [_ ET]. destruct (whnf_sound k _ _ _ HE) as [_ EE].
    eapply conv_trans; [eapply conv_eq; exact ET|]. eapply conv_trans; [|eapply conv_eqs; exact EE].
    unfold univ_le in H. destruct (whnf k T); try discriminate. destruct s; try discriminate.
    destruct (whnf k E); try discriminate. destruct s; try discriminate.
    apply Nat.leb_le in H. cbn. apply conv_univ; [eapply aty_wf; eauto | exact H].
Qed.

Definition aret (k : nat) (e : option atm) (t T : atm) : option (atm * atm) :=
  match e with None => Some (t, T) | Some E => if sub_ck k T E then Some (t, E) else None end.

Definition opt_nf (k : nat) (o : option (atm * atm)) : option (atm * atm) :=
  match o with Some (t, T) => Some (t, whnf k T) | None => None end.

(** The substitutions [x ↦ inl x] and [x ↦ inr x], annotated. *)
Definition asinl (A B : atm) : nat -> atm := scons (aInl (awk A) (awk B) (aV 0)) (fun n => aV (S n)).
Definition asinr (A B : atm) : nat -> atm := scons (aInr (awk A) (awk B) (aV 0)) (fun n => aV (S n)).

(** ** Type ascription

    [N] has no ascription, and terms such as a literal [refl] cannot have
    their type inferred. The checker recognises the polymorphic identity
    applied to a type, [tasc T t = (λT. λx. x) T t], an ordinary term of
    [N] of type [T] (when [T : U i]), and elaborates it to the node
    [aAsc], which [nf] drops. *)

Definition asc_view (f : ttm) : option ttm :=
  match f with tApp (tLam (tLam (tV 0))) T => Some T | _ => None end.

Lemma asc_view_some f T : asc_view f = Some T -> f = tApp (tLam (tLam (tV 0))) T.
Proof.
  intros H. destruct f; try discriminate. destruct f1; try discriminate. destruct f1; try discriminate.
  destruct f1; try discriminate. destruct n; try discriminate. injection H as <-. reflexivity.
Qed.

(** ** [J] on a literal [refl]

    For [J P d refl], the type [A] and the endpoint [a] are not given.
    The checker guesses [a] among the subterms (outside binders) of the
    inferred type [D] of [d], as a [c] with [P[c, refl]] syntactically
    equal to [D]. The guess is untrusted: [c] is then elaborated and
    everything is checked as for any [J]. *)

Fixpoint subs0 (t : ttm) : list ttm :=
  t :: match t with
       | tApp f a => subs0 f ++ subs0 a
       | tId A a b => subs0 A ++ subs0 a ++ subs0 b
       | tPi A _ | tSig A _ => subs0 A
       | tSum A B | tPair A B => subs0 A ++ subs0 B
       | tFst p | tSnd p | tInl p | tInr p | tSq p | tSqI p => subs0 p
       | tJ _ d e => subs0 d ++ subs0 e
       | _ => []
       end.

Definition find_cand (P D : ttm) : option ttm := find (fun c => ttm_beq (tinst2 P c tRefl) D) (subs0 D).

Definition is_refl (q : ttm) : bool := match q with tRefl => true | _ => false end.

Lemma is_refl_true q : is_refl q = true -> q = tRefl.
Proof. destruct q; try discriminate. reflexivity. Qed.

(** ** The checker *)

Fixpoint ack (n : nat) (t : ttm) (C : list atm) (e : option atm) {struct n} : option (atm * atm) :=
  match n with 0 => None | S n =>
  match t with
  | tV x => match anth C x with Some T => aret n e (aV x) T | None => None end
  | tSort s => aret n e (aSort s) (aSort (ssucc s))
  | tPi A B =>
      match opt_nf n (ack n A C None) with
      | Some (A', aSort s1) =>
          match opt_nf n (ack n B (A' :: C) None) with
          | Some (B', aSort s2) => aret n e (aPi A' B') (aSort (pimax s1 s2))
          | _ => None
          end
      | _ => None
      end
  | tLam b =>
      match e with
      | Some E =>
          match whnf n E with
          | aPi A B => match ack n b (A :: C) (Some B) with Some (b', _) => Some (aLam A B b', E) | None => None end
          | _ => None
          end
      | None => None
      end
  | tApp f a =>
      match asc_view f with
      | Some X =>
          if clb 0 X && clb 0 a then
            (* closed: elaborated once, in the empty context *)
            match opt_nf n (ack n X [] None) with
            | Some (X', aSort (TU i)) =>
                match ack n a [] (Some X') with
                | Some (a', _) => aret n e (aAsc true X' a') X'
                | None => None
                end
            | _ => None
            end
          else
          match opt_nf n (ack n X C None) with
          | Some (X', aSort (TU i)) =>
              match ack n a C (Some X') with
              | Some (a', _) => aret n e (aAsc false X' a') X'
              | None => None
              end
          | _ => None
          end
      | None =>
          match opt_nf n (ack n f C None) with
          | Some (f', aPi A B) =>
              match ack n a C (Some A) with
              | Some (a', _) => aret n e (aApp A B f' a') (ainst B a')
              | None => None
              end
          | _ => None
          end
      end
  | tSig A B =>
      match opt_nf n (ack n A C None) with
      | Some (A', aSort s1) =>
          match opt_nf n (ack n B (A' :: C) None) with
          | Some (B', aSort s2) =>
              match sigsort s1 s2 with Some s => aret n e (aSig A' B') (aSort s) | None => None end
          | _ => None
          end
      | _ => None
      end
  | tPair a b =>
      match e with
      | Some E =>
          match whnf n E with
          | aSig A B =>
              match ack n a C (Some A) with
              | Some (a', _) =>
                  match ack n b C (Some (ainst B a')) with
                  | Some (b', _) => Some (aPair A B a' b', E)
                  | None => None
                  end
              | None => None
              end
          | _ => None
          end
      | None => None
      end
  | tFst p =>
      match opt_nf n (ack n p C None) with
      | Some (p', aSig A B) => aret n e (aFst A B p') A
      | _ => None
      end
  | tSnd p =>
      match opt_nf n (ack n p C None) with
      | Some (p', aSig A B) => aret n e (aSnd A B p') (ainst B (aFst A B p'))
      | _ => None
      end
  | tUnit => aret n e aUnit (aSort (TU 0))
  | tTt => aret n e aTt aUnit
  | tSum A B =>
      match opt_nf n (ack n A C None) with
      | Some (A', aSort (TU i)) =>
          match opt_nf n (ack n B C None) with
          | Some (B', aSort (TU j)) => aret n e (aSum A' B') (aSort (TU (max i j)))
          | _ => None
          end
      | _ => None
      end
  | tInl a =>
      match e with
      | Some E =>
          match whnf n E with
          | aSum A B => match ack n a C (Some A) with Some (a', _) => Some (aInl A B a', E) | None => None end
          | _ => None
          end
      | None => None
      end
  | tInr a =>
      match e with
      | Some E =>
          match whnf n E with
          | aSum A B => match ack n a C (Some B) with Some (a', _) => Some (aInr A B a', E) | None => None end
          | _ => None
          end
      | None => None
      end
  | tCase P l r s =>
      match opt_nf n (ack n s C None) with
      | Some (s', aSum A B) =>
          match opt_nf n (ack n P (aSum A B :: C) None) with
          | Some (P', aSort _) =>
              match ack n l (A :: C) (Some (asubst (asinl A B) P')) with
              | Some (l', _) =>
                  match ack n r (B :: C) (Some (asubst (asinr A B) P')) with
                  | Some (r', _) => aret n e (aCase A B P' l' r' s') (ainst P' s')
                  | None => None
                  end
              | None => None
              end
          | _ => None
          end
      | _ => None
      end
  | tId A a b =>
      match opt_nf n (ack n A C None) with
      | Some (A', aSort (TU i)) =>
          match ack n a C (Some A') with
          | Some (a', _) =>
              match ack n b C (Some A') with
              | Some (b', _) => aret n e (aId A' a' b') (aSort (TU i))
              | None => None
              end
          | None => None
          end
      | _ => None
      end
  | tRefl =>
      match e with
      | Some E =>
          match whnf n E with
          | aId A a b =>
              if cvg (nfl n) a b then Some (aRefl, E) else None
          | _ => None
          end
      | None => None
      end
  | tJ P d q =>
      if is_refl q then
        match opt_nf n (ack n d C None) with
        | Some (_, D) =>
            match find_cand P (er D) with
            | Some c =>
                match opt_nf n (ack n c C None) with
                | Some (a', A0) =>
                    match opt_nf n (ack n (er A0) C None) with
                    | Some (A', aSort (TU _)) =>
                        match opt_nf n (ack n P (aId (awk A') (awk a') (aV 0) :: A' :: C) None) with
                        | Some (P', aSort _) =>
                            match ack n d C (Some (ainst2 P' a' aRefl)) with
                            | Some (d', _) => aret n e (aJ A' a' a' P' d' aRefl) (ainst2 P' a' aRefl)
                            | None => None
                            end
                        | _ => None
                        end
                    | _ => None
                    end
                | None => None
                end
            | None => None
            end
        | None => None
        end
      else
      match opt_nf n (ack n q C None) with
      | Some (q', aId A a b) =>
          match opt_nf n (ack n P (aId (awk A) (awk a) (aV 0) :: A :: C) None) with
          | Some (P', aSort _) =>
              match ack n d C (Some (ainst2 P' a aRefl)) with
              | Some (d', _) => aret n e (aJ A a b P' d' q') (ainst2 P' b q')
              | None => None
              end
          | _ => None
          end
      | _ => None
      end
  | tTop => aret n e aTop (aSort TS)
  | tTtS => aret n e aTtS aTop
  | tBot => aret n e aBot (aSort TS)
  | tBotE A p =>
      match opt_nf n (ack n A C None) with
      | Some (A', aSort _) =>
          match ack n p C (Some aBot) with
          | Some (p', _) => aret n e (aBotE A' p') A'
          | None => None
          end
      | _ => None
      end
  | tSq A =>
      match opt_nf n (ack n A C None) with
      | Some (A', aSort (TU _)) => aret n e (aSq A') (aSort TS)
      | _ => None
      end
  | tSqI a =>
      match e with
      | Some E =>
          match whnf n E with
          | aSq A => match ack n a C (Some A) with Some (a', _) => Some (aSqI a', E) | None => None end
          | _ => None
          end
      | None => None
      end
  | tSqE P f s =>
      match opt_nf n (ack n s C None) with
      | Some (s', aSq A) =>
          match opt_nf n (ack n P C None) with
          | Some (P', aSort TS) =>
              match ack n f (A :: C) (Some (awk P')) with
              | Some (f', _) => aret n e (aSqE P' f' s') P'
              | None => None
              end
          | _ => None
          end
      | _ => None
      end
  end
  end.

(** ** Soundness *)

Definition evalid (C : list atm) (e : option atm) : Prop :=
  forall E, e = Some E -> exists s, aty (ectx C) E (tSort s).

Definition Res (C : list atm) (t : ttm) (e : option atm) (t' T : atm) : Prop :=
  aty (ectx C) t' (er T) /\ er t' = t /\ (exists s, aty (ectx C) T (tSort s)) /\ (e = None \/ e = Some T).

Definition CkSpec (n : nat) : Prop :=
  forall t C e t' T, actx C -> evalid C e -> ack n t C e = Some (t', T) -> Res C t e t' T.

Lemma evalid_none C : evalid C None.
Proof. intros E H; discriminate. Qed.

Lemma evalid_some C E s : aty (ectx C) E (tSort s) -> evalid C (Some E).
Proof. intros H E' H'. injection H' as <-. eauto. Qed.

Lemma aret_ok k C t e t0 T0 t' T : aret k e t0 T0 = Some (t', T) -> evalid C e ->
  aty (ectx C) t0 (er T0) -> (exists s, aty (ectx C) T0 (tSort s)) -> er t0 = t -> Res C t e t' T.
Proof.
  intros H He Ht [s HT] Er. destruct e as [E|]; cbn in H.
  - destruct (sub_ck k T0 E) eqn:Es; [|discriminate]. injection H as <- <-.
    destruct (He E eq_refl) as [s' HE].
    split; [eapply aty_conv; [exact Ht | eapply sub_ck_sound; eauto]|].
    split; [exact Er|]. split; [eexists; exact HE | right; reflexivity].
  - injection H as <- <-. split; [exact Ht|]. split; [exact Er|]. split; [eexists; exact HT | left; reflexivity].
Qed.

Lemma chk_res C t E t0 : evalid C (Some E) -> aty (ectx C) t0 (er E) -> er t0 = t -> Res C t (Some E) t0 E.
Proof.
  intros He Ht Er. destruct (He E eq_refl) as [s HE].
  split; [exact Ht|]. split; [exact Er|]. split; [eexists; exact HE | right; reflexivity].
Qed.

Lemma inf_ok n C t t' T : CkSpec n -> actx C -> opt_nf n (ack n t C None) = Some (t', T) ->
  aty (ectx C) t' (er T) /\ er t' = t /\ exists s, aty (ectx C) T (tSort s).
Proof.
  intros IH HC H. unfold opt_nf in H. destruct (ack n t C None) as [[t0 T0]|] eqn:E; [|discriminate].
  injection H as <- <-. destruct (IH _ _ _ _ _ HC (evalid_none C) E) as (Ht & Er & [s HT] & _).
  destruct (whnf_conv n _ _ _ HT) as [HT' Hc].
  split; [eapply aty_conv; eauto|]. split; [exact Er|]. eexists; exact HT'.
Qed.

Lemma inf_sort n C t t' s : CkSpec n -> actx C -> opt_nf n (ack n t C None) = Some (t', aSort s) ->
  aty (ectx C) t' (tSort s) /\ er t' = t.
Proof. intros IH HC H. destruct (inf_ok _ _ _ _ _ IH HC H) as (H1 & H2 & _). split; auto. Qed.

Lemma chk_ok n C t E t' T s : CkSpec n -> actx C -> aty (ectx C) E (tSort s) -> ack n t C (Some E) = Some (t', T) ->
  aty (ectx C) t' (er E) /\ er t' = t.
Proof.
  intros IH HC HE H. destruct (IH _ _ _ _ _ HC (evalid_some _ _ _ HE) H) as (Ht & Er & _ & [H'|H']); [discriminate|].
  injection H' as ->. auto.
Qed.

Lemma view_ok n C E : evalid C (Some E) ->
  exists s, aty (ectx C) (whnf n E) (tSort s) /\ conv (ectx C) (er (whnf n E)) (er E).
Proof.
  intros He. destruct (He E eq_refl) as [s0 HE]. destruct (whnf_sound n _ _ _ HE) as [H1 H2].
  exists s0. split; [exact H1 | eapply conv_eqs; exact H2].
Qed.

Lemma valid_inst G A B a s : aty (er A :: G) B (tSort s) -> aty G a (er A) -> aty G (ainst B a) (tSort s).
Proof. intros HB Ha. exact (aty_inst _ _ _ _ _ HB Ha). Qed.

Lemma valid_inst2 G Y Z t a b s : aty (Y :: Z :: G) t (tSort s) -> aty G a Z -> aty G b (tinst Y (er a)) ->
  aty G (ainst2 t a b) (tSort s).
Proof. intros H1 H2 H3. exact (aty_inst2 _ _ _ _ _ _ _ H1 H2 H3). Qed.

Lemma Rsub_wk1 G X s : tty G X (tSort s) -> Rsub (fun n => aV (S n)) (X :: G) G.
Proof.
  intros HX. assert (HG : twf (X :: G)) by (eapply twf_cons; [eapply ty_wf; eauto | exact HX]).
  split; [exact HG|]. intros n A E. cbn. split; [exact HG|]. exists (twk A). split; [rewrite E; reflexivity|].
  left. unfold twk. rewrite tren_as_tsubst. reflexivity.
Qed.

Lemma er_asinl A B P : er (asubst (asinl A B) P) = tsubst sinl (er P).
Proof. rewrite er_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma er_asinr A B P : er (asubst (asinr A B) P) = tsubst sinr (er P).
Proof. rewrite er_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma aty_sinl G A B P s i : aty G A (tSort (TU i)) -> aty G B (tSort (TU i)) ->
  aty (tSum (er A) (er B) :: G) P (tSort s) -> aty (er A :: G) (asubst (asinl A B) P) (tSort s).
Proof.
  intros HA HB HP. pose proof (aty_sound _ _ _ HA) as TA.
  change (tSort s) with (tsubst (esg (asinl A B)) (tSort s)). eapply aty_subst_sub; [exact HP|].
  apply Rsub_scons; [eapply Rsub_wk1; exact TA|]. cbn [aty].
  exists i. split; [change (tSort (TU i)) with (twk (tSort (TU i))); eapply aty_wk; eauto|].
  split; [change (tSort (TU i)) with (twk (tSort (TU i))); eapply aty_wk; eauto|].
  split; [cbn; split; [eapply twf_cons; [eapply ty_wf; eauto | exact TA]|]; exists (twk (er A));
          split; [reflexivity | rewrite er_awk; apply conv_refl]|].
  left. rewrite !er_awk. cbn. unfold twk. rewrite !tren_as_tsubst. reflexivity.
Qed.

Lemma aty_sinr G A B P s i : aty G A (tSort (TU i)) -> aty G B (tSort (TU i)) ->
  aty (tSum (er A) (er B) :: G) P (tSort s) -> aty (er B :: G) (asubst (asinr A B) P) (tSort s).
Proof.
  intros HA HB HP. pose proof (aty_sound _ _ _ HB) as TB.
  change (tSort s) with (tsubst (esg (asinr A B)) (tSort s)). eapply aty_subst_sub; [exact HP|].
  apply Rsub_scons; [eapply Rsub_wk1; exact TB|]. cbn [aty].
  exists i. split; [change (tSort (TU i)) with (twk (tSort (TU i))); eapply aty_wk; eauto|].
  split; [change (tSort (TU i)) with (twk (tSort (TU i))); eapply aty_wk; eauto|].
  split; [cbn; split; [eapply twf_cons; [eapply ty_wf; eauto | exact TB]|]; exists (twk (er B));
          split; [reflexivity | rewrite er_awk; apply conv_refl]|].
  left. rewrite !er_awk. cbn. unfold twk. rewrite !tren_as_tsubst. reflexivity.
Qed.

Lemma Jty_inst A a b : tinst (tId (twk A) (twk a) (tV 0)) b = tId A a b.
Proof. cbn. fold (tinst (twk A) b) (tinst (twk a) b). rewrite !tinst_twk. reflexivity. Qed.

Lemma ectx_J A a C : ectx (aId (awk A) (awk a) (aV 0) :: A :: C) = Jctx (er A) (er a) (ectx C).
Proof. cbn. rewrite !er_awk. reflexivity. Qed.

Lemma actx_J C A a i : actx C -> aty (ectx C) A (tSort (TU i)) -> aty (ectx C) a (er A) ->
  actx (aId (awk A) (awk a) (aV 0) :: A :: C).
Proof.
  intros HC HA Ha. pose proof (aty_sound _ _ _ HA) as TA.
  assert (HG1 : twf (er A :: ectx C)) by (eapply twf_cons; [eapply ty_wf; eauto | exact TA]).
  split; [split; [exact HC | eexists; exact HA]|]. exists (TU i). cbn [aty ectx map].
  exists i. split; [change (tSort (TU i)) with (twk (tSort (TU i))); eapply aty_wk; eauto|].
  split; [rewrite er_awk; eapply aty_wk; eauto|].
  split; [cbn; split; [exact HG1|]; exists (twk (er A)); split; [reflexivity | rewrite er_awk; apply conv_refl]|].
  apply conv_refl.
Qed.

Lemma aty_refl G A a : aty G a A -> aty G aRefl (tId A (er a) (er a)).
Proof. intros H. cbn. exists A, (er a). split; [exact (aty_sound _ _ _ H) | apply conv_refl]. Qed.

Lemma refl_ok_nf G A a b i k : aty G A (tSort (TU i)) -> aty G a (er A) -> aty G b (er A) ->
  er a = er b \/ er (nfl k a b) = er (nfl k b a) -> aty G aRefl (er (aId A a b)).
Proof.
  intros HA Ha Hb Eab.
  assert (E : teq G (er a) (er b) (er A)).
  { destruct Eab as [E|E].
    - rewrite <- E. apply E_refl, (aty_sound _ _ _ Ha).
    - destruct (nfl_sound k b _ _ _ Ha) as [_ Ea]. destruct (nfl_sound k a _ _ _ Hb) as [_ Eb].
      rewrite <- E in Eb. eapply E_trans; [exact Ea | apply E_sym; exact Eb]. }
  eapply aty_conv; [eapply aty_refl; exact Ha|]. cbn [er]. apply (conv_eq _ _ _ (TU i)).
  eapply C_id; [apply E_refl, (aty_sound _ _ _ HA) | apply E_refl, (aty_sound _ _ _ Ha) | exact E].
Qed.

Ltac dmatch :=
  repeat match goal with
  | H : match ?o with _ => _ end = Some _ |- _ =>
      let E := fresh "E" in destruct o eqn:E; try discriminate
  | H : (if ?b then _ else _) = Some _ |- _ =>
      let E := fresh "E" in destruct b eqn:E; try discriminate
  end.

Ltac sat IH :=
  repeat match goal with
  | H : exists _, _ |- _ => destruct H
  | H : _ /\ _ |- _ => destruct H
  | HC : actx ?C, E : opt_nf _ (ack _ _ ?C None) = Some (_, aSort _) |- _ =>
      let h1 := fresh "HS" in let h2 := fresh "ER" in
      destruct (inf_sort _ _ _ _ _ IH HC E) as [h1 h2]; clear E
  | HC : actx ?C, E : opt_nf _ (ack _ _ ?C None) = Some (_, _) |- _ =>
      let h1 := fresh "HI" in let h2 := fresh "ER" in let h3 := fresh "HV" in
      destruct (inf_ok _ _ _ _ _ IH HC E) as (h1 & h2 & h3); clear E
  | HC : actx ?C, E : ack _ _ ?C (Some ?X) = Some _, HX : aty (ectx ?C) ?X (tSort _) |- _ =>
      let h1 := fresh "HK" in let h2 := fresh "ER" in
      destruct (chk_ok _ _ _ _ _ _ _ IH HC HX E) as [h1 h2]; clear E
  | HC : actx (?A :: ?C), E : ack _ _ (?A :: ?C) (Some ?X) = Some _, HX : aty (er ?A :: ectx ?C) ?X (tSort _) |- _ =>
      let h1 := fresh "HK" in let h2 := fresh "ER" in
      destruct (chk_ok _ _ _ _ _ _ _ IH HC HX E) as [h1 h2]; clear E
  | H : aty _ (aPi _ _) (tSort _) |- _ => cbn [aty] in H
  | H : aty _ (aSig _ _) (tSort _) |- _ => cbn [aty] in H
  | H : aty _ (aSum _ _) (tSort _) |- _ => cbn [aty] in H
  | H : aty _ (aId _ _ _) (tSort _) |- _ => cbn [aty] in H
  | H : aty _ (aSq _) (tSort _) |- _ => cbn [aty] in H
  | HC : actx ?C, HA : aty (ectx ?C) ?A (tSort ?s) |- _ =>
      lazymatch goal with
      | _ : actx (A :: C) |- _ => fail
      | _ => assert (actx (A :: C)) by (split; [exact HC | exists s; exact HA])
      end
  end.

Lemma ack_sound n : CkSpec n.
Proof.
  induction n as [|n IH]; intros t C e t' T HC He H; [discriminate|]. cbn [ack] in H.
  assert (HG : twf (ectx C)) by (apply actx_wf, HC).
  destruct t as [x|s|A B|b|f a|A B|a b|p|p| | |A B|a|a|P l r s|A a b| |P d q| | | |A p|A|a|P f s];
    dmatch; sat IH; subst.
  (* variables *)
  - eapply aret_ok; [exact H | exact He | | eapply anth_valid; eauto | reflexivity].
    cbn [aty]. split; [exact HG|]. eexists; split; [apply anth_er; eassumption | apply conv_refl].
  (* sorts *)
  - eapply aret_ok; [exact H | exact He | | | reflexivity]; cbn [aty er].
    + split; [exact HG | apply conv_refl].
    + exists (ssucc (ssucc s)). cbn [aty er]. split; [exact HG | apply conv_refl].
  (* Π *)
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn [aty er]. do 2 eexists. split; [eassumption|]. split; [eassumption | apply conv_refl].
    + eexists. cbn. split; [exact HG | apply conv_refl].
  (* λ *)
  - injection H as <- <-. destruct (view_ok n C _ He) as (s & HV & Hc).
    match goal with E : whnf n _ = _ |- _ => rewrite E in HV, Hc end. sat IH; subst.
    apply chk_res; [exact He | | reflexivity]. cbn [aty]. do 2 eexists.
    split; [eassumption|]. split; [eassumption|]. split; [eassumption | exact Hc].
  (* closed ascription *)
  - match goal with E : asc_view _ = Some _ |- _ => apply asc_view_some in E; subst end.
    assert (H0 : actx []) by exact I. sat IH; subst.
    match goal with E : (clb 0 _ && clb 0 _)%bool = true |- _ => apply andb_prop in E as [Cl1 Cl2] end.
    match goal with HX : aty (ectx []) ?X (tSort (TU ?i)) |- _ =>
      pose proof (aty_closed (ectx C) _ _ HG HX) as HXC end.
    eapply aret_ok; [exact H | exact He | | eexists; exact HXC | cbn [er]; rewrite !cl_closed by assumption; reflexivity].
    cbn [aty]. split; [exact HG|]. split; [assumption|]. split; [assumption|].
    eexists. split; [eassumption|]. split; [eassumption | apply conv_refl].
  (* ascription *)
  - match goal with E : asc_view _ = Some _ |- _ => apply asc_view_some in E; subst end.
    eapply aret_ok; [exact H | exact He | | eexists; eassumption | reflexivity].
    cbn [aty]. eexists. split; [eassumption|]. split; [eassumption | apply conv_refl].
  (* application *)
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn [aty]. do 2 eexists. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|]. rewrite er_ainst. apply conv_refl.
    + eexists. eapply valid_inst; eassumption.
  (* Σ *)
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn [aty er]. do 3 eexists. split; [eassumption|]. split; [eassumption|].
      split; [eassumption | apply conv_refl].
    + eexists. cbn. split; [exact HG | apply conv_refl].
  (* pairs *)
  - injection H as <- <-. destruct (view_ok n C _ He) as (s & HV & Hc).
    match goal with E : whnf n _ = _ |- _ => rewrite E in HV, Hc end. sat IH; subst.
    match goal with E : ack n b C (Some (ainst ?B ?a')) = Some _ |- _ =>
      assert (aty (ectx C) (ainst B a') (tSort x0)) by (eapply valid_inst; eassumption) end.
    sat IH; subst. apply chk_res; [exact He | | reflexivity]. cbn [aty]. do 3 eexists.
    split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [rewrite <- er_ainst; eassumption | exact Hc].
  (* projections *)
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn [aty]. do 3 eexists. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption | apply conv_refl].
    + eexists; eassumption.
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn [aty]. do 3 eexists. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|]. rewrite er_ainst. apply conv_refl.
    + eexists. eapply valid_inst; [eassumption|]. cbn [aty]. do 3 eexists.
      split; [eassumption|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption | apply conv_refl].
  (* unit *)
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn. split; [exact HG | apply conv_refl].
    + exists (TU 1). cbn. split; [exact HG | apply conv_refl].
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn. split; [exact HG | apply conv_refl].
    + exists (TU 0). cbn. split; [exact HG | apply conv_refl].
  (* sums *)
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn [aty er]. eexists. split; [eapply aty_conv; [eassumption | apply conv_univ; [exact HG | apply Nat.le_max_l]]|].
      split; [eapply aty_conv; [eassumption | apply conv_univ; [exact HG | apply Nat.le_max_r]] | apply conv_refl].
    + eexists. cbn. split; [exact HG | apply conv_refl].
  - injection H as <- <-. destruct (view_ok n C _ He) as (s & HV & Hc).
    match goal with E : whnf n _ = _ |- _ => rewrite E in HV, Hc end. sat IH; subst.
    apply chk_res; [exact He | | reflexivity]. cbn [aty]. eexists.
    split; [eassumption|]. split; [eassumption|]. split; [eassumption | exact Hc].
  - injection H as <- <-. destruct (view_ok n C _ He) as (s & HV & Hc).
    match goal with E : whnf n _ = _ |- _ => rewrite E in HV, Hc end. sat IH; subst.
    apply chk_res; [exact He | | reflexivity]. cbn [aty]. eexists.
    split; [eassumption|]. split; [eassumption|]. split; [eassumption | exact Hc].
  (* case *)
  - match goal with HA : aty _ ?A (tSort (TU ?i)), HB : aty _ ?B (tSort (TU ?i)),
                    E : opt_nf n (ack n P (aSum ?A ?B :: C) None) = _ |- _ =>
      assert (actx (aSum A B :: C)) by (split; [exact HC | exists (TU i); cbn [aty]; exists i;
                                                split; [exact HA|]; split; [exact HB | apply conv_refl]]) end.
    sat IH; subst.
    match goal with HA : aty _ ?A (tSort (TU ?i)), HB : aty _ ?B (tSort (TU ?i)),
                    HP : aty (ectx (aSum ?A ?B :: C)) ?P' (tSort ?s0) |- _ =>
      assert (aty (ectx (A :: C)) (asubst (asinl A B) P') (tSort s0)) by (eapply aty_sinl; eassumption);
      assert (aty (ectx (B :: C)) (asubst (asinr A B) P') (tSort s0)) by (eapply aty_sinr; eassumption) end.
    sat IH; subst. eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn [aty]. do 2 eexists. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      rewrite ?er_asinl, ?er_asinr in *. split; [eassumption|]. split; [eassumption|].
      split; [eassumption|]. rewrite er_ainst. apply conv_refl.
    + eexists. eapply valid_inst; [exact HS | exact HI].
  (* identity types *)
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn [aty er]. eexists. split; [eassumption|]. split; [eassumption|]. split; [eassumption | apply conv_refl].
    + eexists. cbn. split; [exact HG | apply conv_refl].
  - injection H as <- <-. destruct (view_ok n C _ He) as (s & HV & Hc).
    match goal with E : whnf n _ = _ |- _ => rewrite E in HV, Hc end. sat IH; subst.
    apply chk_res; [exact He | | reflexivity]. eapply aty_conv; [|exact Hc].
    eapply (refl_ok_nf _ _ _ _ _ n); try eassumption.
    match goal with E : cvg _ _ _ = true |- _ => exact (cvg_true _ _ _ E) end.
  (* J on a literal refl *)
  - match goal with E : is_refl _ = true |- _ => apply is_refl_true in E; subst end.
    match goal with H1 : aty _ ?a (er ?A0), H2 : er ?A' = er ?A0 |- _ => rewrite <- H2 in H1 end.
    match goal with E : opt_nf _ (ack _ _ (aId (awk ?A) (awk ?a) (aV 0) :: _) None) = _ |- _ =>
      assert (actx (aId (awk A) (awk a) (aV 0) :: A :: C)) by (eapply actx_J; eassumption) end.
    sat IH; subst. rewrite ectx_J in *.
    match goal with HA : aty _ ?A (tSort (TU ?i)), Ha : aty _ ?a (er ?A),
                    HP : aty (Jctx (er ?A) (er ?a) _) ?P' (tSort ?s0) |- _ =>
      assert (aty (ectx C) (ainst2 P' a aRefl) (tSort s0))
        by (eapply valid_inst2; [exact HP | exact Ha | rewrite Jty_inst; eapply aty_refl; exact Ha]) end.
    sat IH; subst. eapply aret_ok; [exact H | exact He | | | cbn; congruence].
    + cbn [aty]. do 2 eexists. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      rewrite ?er_ainst2 in *. split; [eassumption|]. split; [eassumption|].
      split; [cbn [er]; eapply aty_refl; eassumption|]. apply conv_refl.
    + eexists; eassumption.
  (* J *)
  - match goal with E : opt_nf _ (ack _ _ (aId (awk ?A) (awk ?a) (aV 0) :: _) None) = _ |- _ =>
      assert (actx (aId (awk A) (awk a) (aV 0) :: A :: C)) by (eapply actx_J; eassumption) end.
    sat IH; subst. rewrite ectx_J in *.
    match goal with HA : aty _ ?A (tSort (TU ?i)), Ha : aty _ ?a (er ?A),
                    HP : aty (Jctx (er ?A) (er ?a) _) ?P' (tSort ?s0) |- _ =>
      assert (aty (ectx C) (ainst2 P' a aRefl) (tSort s0))
        by (eapply valid_inst2; [exact HP | exact Ha | rewrite Jty_inst; eapply aty_refl; exact Ha]) end.
    sat IH; subst. eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn [aty]. do 2 eexists. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      rewrite ?er_ainst2 in *. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
      apply conv_refl.
    + eexists. eapply valid_inst2; [eassumption | eassumption | rewrite Jty_inst; eassumption].
  (* strict propositions *)
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn. split; [exact HG | apply conv_refl].
    + eexists. cbn. split; [exact HG | apply conv_refl].
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn. split; [exact HG | apply conv_refl].
    + eexists. cbn. split; [exact HG | apply conv_refl].
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn. split; [exact HG | apply conv_refl].
    + eexists. cbn. split; [exact HG | apply conv_refl].
  - assert (aty (ectx C) aBot (tSort TS)) by (cbn; split; [exact HG | apply conv_refl]).
    sat IH; subst. eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn [aty]. eexists. split; [eassumption|]. split; [eassumption | apply conv_refl].
    + eexists; eassumption.
  - eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn [aty]. eexists. split; [eassumption | apply conv_refl].
    + eexists. cbn. split; [exact HG | apply conv_refl].
  - injection H as <- <-. destruct (view_ok n C _ He) as (s & HV & Hc).
    match goal with E : whnf n _ = _ |- _ => rewrite E in HV, Hc end. sat IH; subst.
    apply chk_res; [exact He | | reflexivity]. cbn [aty]. do 2 eexists.
    split; [eapply aty_sound; eassumption|]. split; [eassumption | exact Hc].
  - match goal with HA : aty (ectx C) ?A (tSort (TU ?i)), HP : aty (ectx C) ?P' (tSort TS),
                    E : ack n f (?A :: C) (Some (awk ?P')) = _ |- _ =>
      assert (aty (ectx (A :: C)) (awk P') (tSort TS))
        by (change (tSort TS) with (twk (tSort TS)); eapply aty_wk; [exact HP | exact (aty_sound _ _ _ HA)]) end.
    sat IH; subst. eapply aret_ok; [exact H | exact He | | | reflexivity].
    + cbn [aty]. do 2 eexists. split; [eapply aty_sound; eassumption|]. split; [eassumption|].
      split; [rewrite <- er_awk; eassumption|]. split; [eassumption | apply conv_refl].
    + eexists; eassumption.
Qed.

(** ** Closed terms *)

(** Elaborate the type [T] (it must be a type: its type normalises to a
    sort), then check [t] against it. *)
Definition acheck_in (n : nat) (t T : ttm) : bool :=
  match opt_nf n (ack n T [] None) with
  | Some (T', aSort _) => match ack n t [] (Some T') with Some _ => true | None => false end
  | _ => false
  end.

Lemma acheck_in_sound n t T : acheck_in n t T = true -> tty [] t T.
Proof.
  unfold acheck_in. intros H.
  destruct (opt_nf n (ack n T [] None)) as [[T' S]|] eqn:E1; [|discriminate].
  destruct S; try discriminate.
  destruct (ack n t [] (Some T')) as [[t' T0]|] eqn:E2; [|discriminate].
  destruct (inf_sort n [] _ _ _ (ack_sound n) I E1) as [HT ET].
  destruct (chk_ok n [] _ _ _ _ _ (ack_sound n) I HT E2) as [Ht Et].
  pose proof (aty_sound _ _ _ Ht) as H'. rewrite Et, ET in H'. exact H'.
Qed.

(** ** Named front end *)

Definition afuel : nat := 1000.

Definition ackn (t T : nm) : bool :=
  acheck_in afuel (db [] t) (db [] T) && clb 0 (db [] t) && clb 0 (db [] T).

Theorem ackn_sound t T : ackn t T = true -> forall D, twf D -> tty D (db [] t) (db [] T).
Proof.
  unfold ackn. intros H D HD. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply closed_ty; auto. eapply acheck_in_sound; exact H1.
Qed.

Ltac ackn := apply ackn_sound; vm_compute; reflexivity.

(** Ascription in the named front end: [(λT. λx. x) T t : T]. *)
Definition Asc (T t : nm) : nm := App (App (Lam "T" (Lam "x" (V "x"))) T) t.
