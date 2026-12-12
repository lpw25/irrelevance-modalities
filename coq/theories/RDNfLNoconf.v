(** * No-confusion for the normal MLTT codes of [RDNfLx.v] at phase 0.

    [RDN0Obstr.v] shows that at phase 0 a [ph0]-neutral type can be equal
    to a canonical one, through [coe], [unpack] or a relevant [letbox],
    which compute under [¶]. In the MLTT fragment this does not happen
    for the normal forms [neLx]: a neutral of relevant sort is weak-head
    normal at phase c ([neLx_neutral]: its principal arguments are
    relevant, so it contains no [letbox] at the head, the only MLTT
    former that computes under [¶] alone), hence its normal form at
    [Γ, ¶] is neutral, and layer C ([chead_invariant]) separates it from
    every canonical code ([neLx_not_canonical]). Consequently two equal
    normal codes have the same head ([normal_codes_same_head]), which,
    with the injectivity lemmas of [RDN0Inj.v], is what an irrelevance
    lemma for a phase-0 relation indexed by normal types needs.

    The sorts of canonical types are read off layer C as well
    ([isty_canon_sort]): the code normal forms [nfcC] record that the sort
    of a former fits the universe. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing NRed NDecl NLRe CNf CTy CComplete Presup RDN0Inj
  RDExist RDNfL RDNfLx.

(** ** Sorts of canonical types, through layer C *)

Definition csort (X : tm) (k : kind) : Prop :=
  match X with
  | tpi kA kB _ _ => kle (kpi kA kB) k
  | tsig kA kB _ _ => kle (ksig kA kB) k
  | tsum k0 _ _ => sumsort k0 /\ kle k0 k
  | tid kA _ _ _ => kle (kT (lvl kA)) k
  | tclosed _ _ => kle kP k
  | _ => True
  end.

Lemma isty_canon_sort G X k : isty G X k -> whnf phc X -> canonical X -> csort X k.
Proof.
  intros HX Hw Hc.
  destruct (normalise_c (erestr :: G) X (tsort k) (usort k) (hp_here G) (ty_wkr _ _ _ _ (isty_code _ _ _ HX)))
    as [v Nv].
  pose proof (nfC_code_inv _ _ _ _ Hw Hc Nv) as N.
  destruct X; cbn; try exact Logic.I; inversion N; subst; noneu; repeat split; auto.
Qed.

Lemma kle_notP k k' : kle k k' -> notP k -> notP k'.
Proof. destruct k, k'; cbn; tauto. Qed.

(** ** Relevant MLTT neutrals are weak-head normal at phase c *)

Lemma neLx_neutral irrP G n T kn : neLx irrP G n T kn -> notP kn -> neutral phc n.
Proof.
  intros H. revert H.
  apply (neLx_mut irrP (fun _ _ _ _ _ => True) (fun G n T kn _ => notP kn -> neutral phc n));
    intros; try exact Logic.I.
  - split; [exact Logic.I | cbn; tauto].
  - (* app *)
    match goal with N : neLx _ _ _ (tpi ?kA ?kB _ _) ?kn0, IH : notP ?kn0 -> _ |- neutral _ (tapp _ ?m _) =>
      pose proof (isty_canon_sort _ _ _ (typ_isty _ _ _ _ (neLx_typ _ _ _ _ _ N)) Logic.I Logic.I) as S;
      cbn in S; assert (Hm : neutral phc m) by (apply IH; eapply kle_notP; [exact S | destruct kB; cbn in *; tauto]);
      destruct Hm as [Hw Hc]; split; [cbn; split; [exact Hw | destruct m; cbn in *; tauto] | cbn; tauto] end.
  - (* fst *)
    match goal with N : neLx _ _ _ (tsig ?kA ?kB _ _) ?kn0, IH : notP ?kn0 -> _ |- neutral _ (tfst _ _ ?m) =>
      pose proof (isty_canon_sort _ _ _ (typ_isty _ _ _ _ (neLx_typ _ _ _ _ _ N)) Logic.I Logic.I) as S;
      cbn in S; assert (Hm : neutral phc m) by (apply IH; eapply kle_notP; [exact S | destruct kA, kB; cbn in *; tauto]);
      destruct Hm as [Hw Hc]; split; [cbn; split; [exact Hw | destruct m; cbn in *; tauto] | cbn; tauto] end.
  - (* snd *)
    match goal with N : neLx _ _ _ (tsig ?kA ?kB _ _) ?kn0, IH : notP ?kn0 -> _ |- neutral _ (tsnd _ _ ?m) =>
      pose proof (isty_canon_sort _ _ _ (typ_isty _ _ _ _ (neLx_typ _ _ _ _ _ N)) Logic.I Logic.I) as S;
      cbn in S; assert (Hm : neutral phc m) by (apply IH; eapply kle_notP; [exact S | destruct kA, kB; cbn in *; tauto]);
      destruct Hm as [Hw Hc]; split; [cbn; split; [exact Hw | destruct m; cbn in *; tauto] | cbn; tauto] end.
  - (* case *)
    match goal with N : neLx _ _ _ (tsum ?k0 _ _) ?kn0, IH : notP ?kn0 -> _ |- neutral _ (tcase _ _ _ _ _ _ _ ?m) =>
      pose proof (isty_canon_sort _ _ _ (typ_isty _ _ _ _ (neLx_typ _ _ _ _ _ N)) Logic.I Logic.I) as S;
      cbn in S; destruct S as [S1 S]; assert (Hm : neutral phc m) by (apply IH; eapply kle_notP; [exact S | destruct k0; cbn in *; tauto]);
      destruct Hm as [Hw Hc]; split; [cbn; split; [exact Hw | destruct m; cbn in *; tauto] | cbn; tauto] end.
  - (* J *)
    match goal with N : neLx _ _ _ (tid _ _ _ _) ?kn0, IH : notP ?kn0 -> _ |- neutral _ (tJ _ _ _ _ _ _ _ ?m) =>
      pose proof (isty_canon_sort _ _ _ (typ_isty _ _ _ _ (neLx_typ _ _ _ _ _ N)) Logic.I Logic.I) as S;
      assert (Hm : neutral phc m) by (apply IH; exact (kle_notP _ _ S Logic.I));
      destruct Hm as [Hw Hc]; split; [cbn; split; [exact Hw | destruct m; cbn in *; tauto] | cbn; tauto] end.
  - (* exfalso *)
    split; [exact Logic.I | cbn; tauto].
  - (* letbox: of sort ℙ *)
    match goal with H : notP kP |- _ => destruct H end.
Qed.

(** ** Their normal forms at [Γ, ¶] are neutral *)

Lemma nfneC_chead' G n v T k : nfneC G n v T k -> chead v = 0.
Proof. destruct 1; reflexivity. Qed.

Lemma nfcC_chead' G w k v : nfcC G w k v -> canonical w \/ chead v = 0.
Proof. destruct 1; try (left; exact Logic.I). right. eapply nfneC_chead'; eassumption. Qed.

Lemma nfC_neutral_chead G n A k w : neutral phc n -> nfC G n A k w -> chead w = 0.
Proof.
  intros [Hw Hc] H. destruct H; try reflexivity.
  - match goal with R : redTmC _ _ _ _ _, N : nfcC _ _ _ _ |- _ =>
      destruct R as (R & _); apply reds_whnf_eq in R; [subst | exact Hw];
      destruct (nfcC_chead' _ _ _ _ N) as [C | C]; [contradiction | exact C] end.
  - eapply nfneC_chead'; eassumption.
Qed.

(** ** A relevant neutral normal code is equal to no canonical code *)

Theorem neLx_not_canonical irrP G n T kn X k : ~ haspred G -> neLx irrP G n T kn -> notP kn ->
  tyeq G n X k -> whnf phc X -> canonical X -> chead X <> 0 -> False.
Proof.
  intros Hn N Hk E Hw Hc Hh.
  pose proof (neLx_neutral _ _ _ _ _ N Hk) as Ne.
  destruct (normalise_c (erestr :: G) n (tsort k) (usort k) (hp_here G)
              (ty_wkr _ _ _ _ (isty_code _ _ _ (tyeq_isty_l _ _ _ _ E)))) as [w Nw].
  apply Hh. rewrite <- (chead_invariant _ _ _ _ _ Hn E Hw Hc Nw). exact (nfC_neutral_chead _ _ _ _ _ Ne Nw).
Qed.

(** ** Normal codes: canonical or neutral, and equal ones have one head *)

Lemma neLx_chead irrP G n T k : neLx irrP G n T k -> chead n = 0.
Proof. destruct 1; reflexivity. Qed.

Lemma nfLx_code_head irrP G N k' k : nfLx irrP G N (tsort k') k -> notP k ->
  (whnf phc N /\ canonical N /\ chead N <> 0) \/ (exists T kn, neLx irrP G N T kn /\ notP kn).
Proof.
  intros H Hk. inversion H; subst; try (left; cbn; repeat split; discriminate || exact Logic.I).
  - right. match goal with N : neLx _ _ _ ?T ?kn, C : cumL _ _ _ _ _ |- _ =>
      exists T, kn; split; [exact N | destruct C as [S _]; destruct kn, k; cbn in *; tauto] end.
  - destruct Hk.
Qed.

Theorem normal_codes_same_head irrP G N1 N2 k1 k1' k2 k2' k : ~ haspred G ->
  nfLx irrP G N1 (tsort k1) k1' -> nfLx irrP G N2 (tsort k2) k2' -> notP k1' -> notP k2' ->
  tyeq G N1 N2 k -> chead N1 = chead N2.
Proof.
  intros Hn H1 H2 P1 P2 E.
  destruct (nfLx_code_head _ _ _ _ _ H1 P1) as [(w1 & c1 & h1) | (T1 & kn1 & M1 & Q1)];
  destruct (nfLx_code_head _ _ _ _ _ H2 P2) as [(w2 & c2 & h2) | (T2 & kn2 & M2 & Q2)].
  - exact (noconf0 _ _ _ _ Hn E w1 c1 w2 c2).
  - exfalso. exact (neLx_not_canonical _ _ _ _ _ _ _ Hn M2 Q2 (tyeq_sym _ _ _ _ E) w1 c1 h1).
  - exfalso. exact (neLx_not_canonical _ _ _ _ _ _ _ Hn M1 Q1 E w2 c2 h2).
  - rewrite (neLx_chead _ _ _ _ _ M1), (neLx_chead _ _ _ _ _ M2). reflexivity.
Qed.

Print Assumptions normal_codes_same_head.
