(** * Symmetry, transitivity and conversion for the layer-e relation.

    For a reducible type [A] with pack [P]: term equality is symmetric and
    transitive, and if [P] says [A ≡ B] for a reducible [B] with pack [P'],
    then [P'] says [B ≡ A] and the two packs are equivalent. The three are
    proved together, by induction on the derivation for [A] and inversion
    of the one for [B]. *)

From Coq Require Import List Arith Lia Setoid Morphisms.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLift NLRe NLReProps.

Ltac destr := repeat match goal with
                     | H : _ /\ _ |- _ => destruct H
                     | H : exists _, _ |- _ => destruct H
                     end.
Ltac splits := repeat match goal with |- _ /\ _ => split end.

(** ** Declarative conversion, as equivalences *)

Section DeclConv.
  Variables (G : ctx) (A B : tm) (k : kind).
  Hypothesis HAB : tyeq G A B k.

  Lemma typ_iff t : typ G t A k <-> typ G t B k.
  Proof. split; intros; eapply ty_conv; eauto using tyeq_sym. Qed.

  Lemma tmeq_iff t u : tmeq G t u A k <-> tmeq G t u B k.
  Proof. split; intros; eapply eq_conv; eauto using tyeq_sym. Qed.

  Lemma tyeq_iff C : tyeq G A C k <-> tyeq G B C k.
  Proof. split; intros; eapply tyeq_trans; eauto using tyeq_sym. Qed.

  Lemma redTm_iff t u : redTm G t u A k <-> redTm G t u B k.
  Proof. unfold redTm. rewrite typ_iff, typ_iff, tmeq_iff. reflexivity. Qed.

  Lemma wnf_iff t : wnf G t A k <-> wnf G t B k.
  Proof. unfold wnf. setoid_rewrite redTm_iff. reflexivity. Qed.
End DeclConv.

Lemma redTm_det G t w w' A A' k k' :
  redTm G t w A k -> whnf phe w -> redTm G t w' A' k' -> whnf phe w' -> w = w'.
Proof. intros [H _] Hw [H' _] Hw'. eapply reds_whnf_det; eassumption. Qed.

Ltac whnf_of' W :=
  first [ apply canonical_whnf; cbn; exact I
        | match goal with Hn : neutral _ W |- _ => exact (proj1 Hn) end ].

(** Identify the normal forms of a term reached in two ways. *)
Ltac same_whnf_tm :=
  repeat match goal with
  | H1 : redTm ?G ?t ?W _ _, H2 : redTm ?G ?t ?W' _ _ |- _ =>
      let E := fresh "E" in
      assert (E : W = W') by (eapply redTm_det; [exact H1 | whnf_of' W | exact H2 | whnf_of' W']);
      clear H2; try (injection E; clear E; intros; subst); try subst
  end.

(** Rewrite with every equivalence in the context. *)
Ltac rw_iffs :=
  repeat match goal with
         | E : forall _ _, _ <-> _ |- _ => try setoid_rewrite E; clear E
         | E : forall _, _ <-> _ |- _ => try setoid_rewrite E; clear E
         end.

Ltac unpack_PackEq :=
  repeat match goal with
         | H : PackEq _ _ |- _ =>
             let E1 := fresh "E" in let E2 := fresh "E" in let E3 := fresh "E" in
             destruct H as (E1 & E2 & E3)
         end.

(** Symmetric and transitive term equality in a pack. *)
Lemma per_left (R : tm -> tm -> Prop) a a' :
  (forall t u, R t u -> R u t) -> (forall t u v, R t u -> R u v -> R t v) -> R a a' ->
  forall x, R a x <-> R a' x.
Proof. intros Hs Ht H x; split; intros; eauto. Qed.

(** ** Binder predicates under type conversion and pack change *)

Section BinderTyConv.
  Variables (G : ctx) (A B : tm) (k : kind).
  Hypothesis HAB : tyeq G A B k.
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.

  Lemma binderEq_tyconv C mk : binderEq G A k PF PG C mk -> binderEq G B k PF PG C mk.
  Proof. intros [H1 H2]. split; [eapply tyeq_trans; [apply tyeq_sym; exact HAB | exact H1] | exact H2]. Qed.

  Lemma funTm_tyconv elim irr f : funTm G A k PF PG elim irr f -> funTm G B k PF PG elim irr f.
  Proof.
    intros [Ht Hr]. split; [apply (typ_iff _ _ _ _ HAB); exact Ht|]. intros Hk. destruct (Hr Hk) as [Hw R].
    split; [apply (wnf_iff _ _ _ _ HAB); exact Hw | exact R].
  Qed.

  Lemma funTmEq_tyconv elim irr f g : funTmEq G A k PF PG elim irr f g -> funTmEq G B k PF PG elim irr f g.
  Proof.
    intros (Hf & Hg & He & Hr). unfold funTmEq. splits; try (apply funTm_tyconv; assumption); [|exact Hr].
    apply (tmeq_iff _ _ _ _ HAB); exact He.
  Qed.

  Variables (kA kB : kind).

  Lemma sigTm_tyconv p : sigTm G A k PF PG kA kB p -> sigTm G B k PF PG kA kB p.
  Proof.
    intros [Ht Hr]. split; [apply (typ_iff _ _ _ _ HAB); exact Ht|]. intros Hk. destruct (Hr Hk) as [Hw R].
    split; [apply (wnf_iff _ _ _ _ HAB); exact Hw | exact R].
  Qed.

  Lemma sigTmEq_tyconv p q : sigTmEq G A k PF PG kA kB p q -> sigTmEq G B k PF PG kA kB p q.
  Proof.
    intros (Hf & Hg & He & Hr). unfold sigTmEq. splits; try (apply sigTm_tyconv; assumption); [|exact Hr].
    apply (tmeq_iff _ _ _ _ HAB); exact He.
  Qed.
End BinderTyConv.

Section BinderConv.
  Variables (G : ctx) (A B : tm) (k : kind).
  Hypothesis HAB : tyeq G A B k.
  Variables (PF PF' : forall D r, wren D r G -> Pack).
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variable PG' : forall D r (w : wren D r G) a, pTm (PF' D r w) a -> Pack.
  Hypothesis HF : forall D r w, PackEq (PF D r w) (PF' D r w).
  Hypothesis HG : forall D r w a h h', PackEq (PG D r w a h) (PG' D r w a h').

  Let HF' : forall D r w, PackEq (PF' D r w) (PF D r w) := fun D r w => PackEq_sym _ _ (HF D r w).
  Let HG' : forall D r w a h h', PackEq (PG' D r w a h) (PG D r w a h') :=
    fun D r w a h h' => PackEq_sym _ _ (HG D r w a h' h).
  Let HBA : tyeq G B A k := tyeq_sym _ _ _ _ HAB.

  Lemma binder_conv mk tmP tmP' tmE tmE' :
    (forall t, tmP t <-> tmP' t) -> (forall t u, tmE t u <-> tmE' t u) ->
    PackEq (mkPack (fun C => binderEq G A k PF PG C mk) tmP tmE)
           (mkPack (fun C => binderEq G B k PF' PG' C mk) tmP' tmE').
  Proof.
    intros H1 H2. split; [|split]; cbn; auto. intros C; split; intros X.
    - apply binderEq_tyconv with (A := A); [exact HAB|]. exact (binderEq_resp _ _ _ _ _ _ _ HF HG _ _ X).
    - apply binderEq_tyconv with (A := B); [exact HBA|]. exact (binderEq_resp _ _ _ _ _ _ _ HF' HG' _ _ X).
  Qed.

  Lemma funTm_conv elim irr t : funTm G A k PF PG elim irr t <-> funTm G B k PF' PG' elim irr t.
  Proof.
    split; intros X; [apply funTm_tyconv with (A := A) | apply funTm_tyconv with (A := B)]; auto;
      eapply funTm_resp; eauto.
  Qed.

  Lemma funTmEq_conv elim irr t u : funTmEq G A k PF PG elim irr t u <-> funTmEq G B k PF' PG' elim irr t u.
  Proof.
    split; intros X; [apply funTmEq_tyconv with (A := A) | apply funTmEq_tyconv with (A := B)]; auto;
      eapply funTmEq_resp; eauto.
  Qed.

  Variables (kA kB : kind).

  Lemma sigTm_conv t : sigTm G A k PF PG kA kB t <-> sigTm G B k PF' PG' kA kB t.
  Proof.
    split; intros X; [apply sigTm_tyconv with (A := A) | apply sigTm_tyconv with (A := B)]; auto;
      eapply sigTm_resp; eauto.
  Qed.

  Lemma sigTmEq_conv t u : sigTmEq G A k PF PG kA kB t u <-> sigTmEq G B k PF' PG' kA kB t u.
  Proof.
    split; intros X; [apply sigTmEq_tyconv with (A := A) | apply sigTmEq_tyconv with (A := B)]; auto;
      eapply sigTmEq_resp; eauto.
  Qed.
End BinderConv.

(** ** Symmetry and transitivity of binder predicates *)

Section BinderPER.
  Variables (G : ctx) (A : tm) (k : kind).
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Hypothesis SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t.
  Hypothesis TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                          pTmEq (PG D r w a h) t v.

  Lemma funTmEq_sym elim irr f g : funTmEq G A k PF PG elim irr f g -> funTmEq G A k PF PG elim irr g f.
  Proof.
    intros (Hf & Hg & He & Hr). unfold funTmEq.
    splits; [assumption | assumption | apply Typing.eq_sym; assumption | intros Hk D r w a h; apply SG, Hr; auto].
  Qed.

  Lemma funTmEq_trans elim irr f g h : funTmEq G A k PF PG elim irr f g -> funTmEq G A k PF PG elim irr g h ->
    funTmEq G A k PF PG elim irr f h.
  Proof.
    intros (Hf & Hg & He & Hr) (_ & Hh & He' & Hr'). unfold funTmEq.
    splits; [assumption | assumption | eapply Typing.eq_trans; eassumption |].
    intros Hk D r w a ha. eapply TG; [apply Hr | apply Hr']; auto.
  Qed.

  Variables (kA kB : kind).
  Hypothesis SF : forall D r w t u, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u t.
  Hypothesis TF : forall D r w t u v, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u v -> pTmEq (PF D r w) t v.
  Hypothesis CG : forall D r w a (ha : pTm (PF D r w) a) b (hb : pTm (PF D r w) b),
    pTmEq (PF D r w) a b -> PackEq (PG D r w a ha) (PG D r w b hb).

  Lemma sigTmEq_sym p q : sigTmEq G A k PF PG kA kB p q -> sigTmEq G A k PF PG kA kB q p.
  Proof.
    intros (Hp & Hq & He & Hr). unfold sigTmEq.
    splits; [assumption | assumption | apply Typing.eq_sym; assumption |].
    intros Hk D r w. destruct (Hr Hk D r w) as [H1 H2]. split; [apply SF; assumption|].
    intros h. destruct Hp as [_ Hp']. destruct (Hp' Hk) as [_ Hc]. destruct (Hc D r w) as [h0 _].
    apply (CG D r w _ h0 _ h H1). apply SG. apply H2.
  Qed.

  Lemma sigTmEq_trans p q o : sigTmEq G A k PF PG kA kB p q -> sigTmEq G A k PF PG kA kB q o ->
    sigTmEq G A k PF PG kA kB p o.
  Proof.
    intros (Hp & Hq & He & Hr) (_ & Ho & He' & Hr'). unfold sigTmEq.
    splits; [assumption | assumption | eapply Typing.eq_trans; eassumption |].
    intros Hk D r w. destruct (Hr Hk D r w) as [H1 H2]. destruct (Hr' Hk D r w) as [H1' H2'].
    split; [eapply TF; eassumption|].
    intros h. destruct Hq as [_ Hq']. destruct (Hq' Hk) as [_ Hc]. destruct (Hc D r w) as [h1 _].
    eapply TG; [apply H2|]. apply (CG D r w _ h _ h1 H1). apply H2'.
  Qed.
End BinderPER.

(** The domain of [∀]: conversion moves between levels. *)
Lemma ghost_conv G F F0 D r (w : wren D r G) : pEq (ghostDom G F D r w) (ren r F0) ->
  pEq (ghostDom G F0 D r w) (ren r F) /\ PackEq (ghostDom G F D r w) (ghostDom G F0 D r w).
Proof.
  cbn. intros [j Hj]. split; [exists j; apply tyeq_sym; exact Hj|].
  split; [|split]; cbn; intros.
  - split; intros [j' H]; exists (Nat.max j j').
    + eapply tyeq_trans; [apply tyeq_sym; eapply tyeq_liftG_le; [apply Nat.le_max_l | exact Hj]|].
      eapply tyeq_liftG_le; [apply Nat.le_max_r | exact H].
    + eapply tyeq_trans; [eapply tyeq_liftG_le; [apply Nat.le_max_l | exact Hj]|].
      eapply tyeq_liftG_le; [apply Nat.le_max_r | exact H].
  - split; intros [j' H]; exists (Nat.max j j').
    + eapply ty_conv; [eapply typ_liftG_le; [apply Nat.le_max_r | exact H]|].
      eapply tyeq_liftG_le; [apply Nat.le_max_l | exact Hj].
    + eapply ty_conv; [eapply typ_liftG_le; [apply Nat.le_max_r | exact H]|].
      apply tyeq_sym; eapply tyeq_liftG_le; [apply Nat.le_max_l | exact Hj].
  - assert (E1 : tyeq D (ren r F) (ren r F0) (kG (Nat.max j 0)))
      by (eapply tyeq_liftG_le; [apply Nat.le_max_l | exact Hj]).
    split; intros [j' (H1 & H2 & H3)]; exists (Nat.max j j'); splits.
    all: first [ eapply ty_conv; [eapply typ_liftG_le; [apply Nat.le_max_r | eassumption]|]
               | eapply eq_conv; [eapply tmeq_liftG_le; [apply Nat.le_max_r | eassumption]|] ].
    all: first [ eapply tyeq_liftG_le; [apply Nat.le_max_l | exact Hj]
               | apply tyeq_sym; eapply tyeq_liftG_le; [apply Nat.le_max_l | exact Hj] ].
Qed.

Section Conv.
  Variables (l : nat) (rec : ctx -> tm -> kind -> Pack -> Type).
  Hypothesis Hrec_refl : forall G X k P, rec G X k P -> pEq P X.
  Hypothesis Hrec_conv : forall G X k P, rec G X k P -> forall Y P', rec G Y k P' -> pEq P Y ->
    pEq P' X /\ (forall C, pEq P C <-> pEq P' C).

  Definition LRprops G A k P : Prop :=
    (forall t u, pTmEq P t u -> pTmEq P u t) /\
    (forall t u v, pTmEq P t u -> pTmEq P u v -> pTmEq P t v) /\
    (forall B P', LR l rec G B k P' -> pEq P B -> pEq P' A /\ PackEq P P').

  Ltac start := split; [|split]; [intros ?t ?u ?Htu | intros ?t ?u ?v ?Htu ?Huv | intros ?B ?P' ?X ?HB].
  Ltac inv_second := match goal with X : LR _ _ _ _ _ _ |- _ => inversion X; subst; clear X end;
                     destr; kill; try (same_whnf; kill).

  Lemma props_prop G A : isty G A kP -> LRprops G A kP (propPack G A kP).
  Proof.
    intros HA. start; cbn in *; unfold irrTmEq in *; destr.
    - splits; auto using Typing.eq_sym.
    - splits; eauto using Typing.eq_trans.
    - inv_second. cbn in *. split; [split; auto using tyeq_sym|].
      pose proof (tyeq_iff _ _ _ _ H0). pose proof (typ_iff _ _ _ _ H0). pose proof (tmeq_iff _ _ _ _ H0).
      unfold PackEq; cbn; unfold irrTm, irrTmEq. split; [intros ?C | split; [intros ?t | intros ?t ?u]];
      rw_iffs; reflexivity.
  Qed.

  Ltac conv_pack HAB :=
    pose proof (tyeq_iff _ _ _ _ HAB); pose proof (typ_iff _ _ _ _ HAB); pose proof (tmeq_iff _ _ _ _ HAB);
    pose proof (redTm_iff _ _ _ _ HAB); pose proof (wnf_iff _ _ _ _ HAB);
    unfold PackEq; cbn; unfold irrTm, irrTmEq;
    split; [intros ?C | split; [intros ?t | intros ?t ?u]]; rw_iffs; try reflexivity.

  Lemma props_U G A k k' : notP k -> redTy G A (tsort k') k -> LRprops G A k (uPack G A k rec k').
  Proof.
    intros Hk0 HA. start; cbn in *; destr.
    - splits; [assumption | assumption | apply Typing.eq_sym; assumption |].
      intros Hk. match goal with H : rel k -> _ |- _ => destruct (H Hk) as (Hn1 & Hn2 & Hu) end.
      splits; [exact Hn2 | exact Hn1 |]. intros Ek. destruct (Hu Ek) as [P0 [[X1] [[P1 [X2]] HE]]].
      exists P1. splits; [constructor; exact X2 | exists P0; constructor; exact X1 |].
      exact (proj1 (Hrec_conv _ _ _ _ X1 _ _ X2 HE)).
    - splits; [assumption | assumption | eapply Typing.eq_trans; eassumption |].
      intros Hk.
      match goal with H1 : rel k -> hasnf t /\ _, H2 : rel k -> hasnf u /\ hasnf v /\ _ |- _ =>
        destruct (H1 Hk) as (Hn1 & _ & Hu1); destruct (H2 Hk) as (_ & Hn3 & Hu2) end.
      splits; [exact Hn1 | exact Hn3 |]. intros Ek.
      destruct (Hu1 Ek) as [Pt [[Xt] [[Pu [Xu]] E1]]]. destruct (Hu2 Ek) as [Pu' [[Xu'] [[Pv [Xv]] E2]]].
      exists Pt; splits; [constructor; exact Xt | exists Pv; constructor; exact Xv |].
      apply (proj2 (Hrec_conv _ _ _ _ Xt _ _ Xu E1)).
      apply (proj2 (Hrec_conv _ _ _ _ Xu' _ _ Xu (Hrec_refl _ _ _ _ Xu'))). exact E2.
    - inv_second. cbn in *. split; [split; auto using tyeq_sym|]. conv_pack H.
  Qed.

  Lemma props_ne G A k N : notP k -> redTy G A N k -> neutral phe N -> LRprops G A k (nePack G A k N).
  Proof.
    intros Hk0 HA HN. start; cbn in *; destr.
    - splits; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr. do 2 eexists; splits; eassumption.
    - splits; eauto using Typing.eq_trans. intros Hk. specialize (H6 Hk). specialize (H2 Hk). destr.
      do 2 eexists; splits; eassumption.
    - inv_second. cbn in *. split.
      + split; [auto using tyeq_sym|]. exists N. splits; auto using tyeq_sym.
      + pose proof (tyeq_iff _ _ _ _ H2). conv_pack H.
  Qed.

  Lemma props_unit G A k : notP k -> redTy G A tunitT k -> LRprops G A k (unitPack G A k).
  Proof.
    intros Hk0 HA. start; cbn in *; destr.
    - splits; auto using Typing.eq_sym; intros Hk; specialize (H2 Hk); destr; split; assumption.
    - splits; eauto using Typing.eq_trans; intros Hk; specialize (H2 Hk); specialize (H6 Hk); destr;
        split; assumption.
    - inv_second. cbn in *. split; [split; auto using tyeq_sym|]. conv_pack H.
  Qed.

  Ltac use_conv :=
    repeat match goal with
           | C : forall B P', LR _ _ ?G B ?k P' -> pEq ?P B -> _, X : LR _ _ ?G ?B ?k ?Q, E : pEq ?P ?B |- _ =>
               destruct (C _ _ X E); clear C
           end.

  Lemma props_sum G A k k0 A1 A2 P1 P2 : notP k -> redTy G A (tsum k0 A1 A2) k ->
    LR l rec G A1 k0 P1 -> LRprops G A1 k0 P1 -> LR l rec G A2 k0 P2 -> LRprops G A2 k0 P2 ->
    LRprops G A k (sumPack G A k P1 k0 P2 A1 A2).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1) X2 (S2 & T2 & C2). start; cbn in *; destr.
    - splits; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr.
      do 2 eexists; splits; try eassumption.
      match goal with H : _ \/ _ |- _ => destruct H as [H5 | [H5 | H5]] end; destr; subst.
      + left. do 4 eexists; splits; [reflexivity | reflexivity | auto].
      + right; left. do 4 eexists; splits; [reflexivity | reflexivity | auto].
      + right; right; split; assumption.
    - splits; eauto using Typing.eq_trans. intros Hk. specialize (H2 Hk). specialize (H6 Hk). destr.
      repeat match goal with H : _ \/ _ |- _ => destruct H end; destr; subst;
        same_whnf_tm; kill.
      + do 2 eexists; splits; try eassumption. left. do 4 eexists; splits; [reflexivity | reflexivity | eauto].
      + do 2 eexists; splits; try eassumption. right; left. do 4 eexists; splits; [reflexivity | reflexivity | eauto].
      + do 2 eexists; splits; try eassumption. right; right; split; assumption.
    - inv_second. cbn in *. use_conv. split.
      + split; [auto using tyeq_sym|]. do 2 eexists; splits; eassumption.
      + unpack_PackEq. conv_pack H.
  Qed.

  Lemma props_id G A k kA A0 a b PA : notP k -> redTy G A (tid kA A0 a b) k ->
    LR l rec G A0 kA PA -> LRprops G A0 kA PA -> pTm PA a -> pTm PA b ->
    LRprops G A k (idPack G A k PA kA A0 a b).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1) Ha Hb. start; cbn in *; destr.
    - splits; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr.
      do 2 eexists; splits; try eassumption.
      match goal with H : _ \/ _ |- _ => destruct H as [H5 | H5] end; destr; subst.
      + left. do 4 eexists; splits; [reflexivity | reflexivity | auto ..].
      + right; split; assumption.
    - splits; eauto using Typing.eq_trans. intros Hk. specialize (H2 Hk). specialize (H6 Hk). destr.
      repeat match goal with H : _ \/ _ |- _ => destruct H end; destr; subst; same_whnf_tm; kill.
      + do 2 eexists; splits; try eassumption. left. do 4 eexists; splits; [reflexivity | reflexivity | eauto ..].
      + do 2 eexists; splits; try eassumption. right; split; assumption.
    - inv_second. cbn in *. use_conv. unpack_PackEq.
      match goal with Ha' : pTmEq PA a ?a', Hb' : pTmEq PA b ?b', E1 : forall t u, pTmEq PA t u <-> pTmEq ?Q t u |- _ =>
        assert (Ea : forall x, pTmEq Q a x <-> pTmEq Q a' x)
          by (intros; rewrite <- !E1; apply per_left; auto);
        assert (Eb : forall x, pTmEq Q b x <-> pTmEq Q b' x)
          by (intros; rewrite <- !E1; apply per_left; auto);
        split; [split; [auto using tyeq_sym|]; do 3 eexists; splits; try eassumption;
                apply E1, S1; assumption |]
      end.
      + conv_pack H.
  Qed.

  Lemma props_open G A k P k0 A0 PA : notP k -> redTy G A (topen P k0 A0) k ->
    LR l rec G A0 k0 PA -> LRprops G A0 k0 PA -> LRprops G A k (openPack G A k PA k0 P A0).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1). start; cbn in *; destr.
    - splits; auto using Typing.eq_sym. intros Hk. specialize (H2 Hk). destr. splits; auto.
    - splits; eauto using Typing.eq_trans. intros Hk. specialize (H2 Hk). specialize (H6 Hk). destr.
      splits; eauto.
    - inv_second. cbn in *. use_conv. split.
      + split; [auto using tyeq_sym|]. eexists; splits; eassumption.
      + unpack_PackEq. conv_pack H.
  Qed.

  Lemma props_closed G A k P k0 A0 PA : notP k -> redTy G A (tclosed P k0 A0) k ->
    LR l rec G A0 k0 PA -> LRprops G A0 k0 PA -> LRprops G A k (closedPack G A k PA k0 P A0).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1). start; cbn in *; unfold irrTmEq in *; destr.
    - splits; auto using Typing.eq_sym.
    - splits; eauto using Typing.eq_trans.
    - inv_second. cbn in *. use_conv. split.
      + split; [auto using tyeq_sym|]. eexists; splits; eassumption.
      + unpack_PackEq. conv_pack H.
  Qed.

  Lemma props_ext G A k P k0 A0 b PA : notP k -> redTy G A (text P k0 A0 b) k ->
    LR l rec G A0 k0 PA -> LRprops G A0 k0 PA -> pTm PA b ->
    LRprops G A k (extPack G A k PA k0 P A0 b).
  Proof.
    intros Hk0 HA X1 (S1 & T1 & C1) Hb. start; cbn in *; unfold irrTmEq in *; destr.
    - splits; auto using Typing.eq_sym.
    - splits; eauto using Typing.eq_trans.
    - inv_second. cbn in *. use_conv. unpack_PackEq.
      match goal with Hb' : pTmEq PA b ?b', E1 : forall t u, pTmEq PA t u <-> pTmEq ?Q t u |- _ =>
        assert (Eb : forall x, pTmEq Q b x <-> pTmEq Q b' x)
          by (intros; rewrite <- !E1; apply per_left; auto);
        split; [split; [auto using tyeq_sym|]; do 2 eexists; splits; try eassumption;
                apply E1, S1; assumption |]
      end.
      conv_pack H.
  Qed.

  Ltac binder_facts IF IG :=
    assert (SG : forall D r w a h t u, pTmEq (_ D r w a h) t u -> pTmEq (_ D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption);
    assert (TG : forall D r w a h t u v, pTmEq (_ D r w a h) t u -> pTmEq (_ D r w a h) u v -> pTmEq (_ D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).

  Lemma props_pi G A k kA kB F Gc PF PG : notP k -> redTy G A (tpi kA kB F Gc) k ->
    (forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), LRprops D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRprops D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    LRprops G A k (mkPack (fun B => binderEq G A k PF PG B (tpi kA kB))
                          (funTm G A k PF PG (tapp kB) False) (funTmEq G A k PF PG (tapp kB) False)).
  Proof.
    intros Hk0 HA XF IF XG IG.
    assert (SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption).
    assert (TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                         pTmEq (PG D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).
    start; cbn in *.
    - eapply funTmEq_sym; eauto.
    - eapply funTmEq_trans; eauto.
    - unfold binderEq in HB. inv_second.
      match goal with
      | H1 : forall D r w, pEq (PF D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XF' : forall D r w, LR _ _ D (ren r ?F0) _ (?PF' D r w),
        XG' : forall D r w a h, LR _ _ D (inst1 (ren (upr r) ?G0) a) _ (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r F) /\ PackEq (PF D r w) (PF' D r w))
            by (intros; eapply (proj2 (proj2 (IF D r w))); [apply XF' | apply H1]);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros; eapply (proj2 (proj2 (IG D r w a h))); [apply XG' | apply H2])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. splits; [assumption | intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (h : pTm (PF D0 r0 w0) a0) by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 h h')).
      + apply binder_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply funTm_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _))].
        * apply funTmEq_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _))].
  Qed.

  Lemma props_fall G A k kB F Gc PG : notP k -> redTy G A (tfall kB F Gc) k ->
    (forall D r (w : wren D r G) a (h : pTm (ghostDom G F D r w) a),
       LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (ghostDom G F D r w) a),
       LRprops D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    LRprops G A k (mkPack (fun B => binderEq G A k (ghostDom G F) PG B (tfall kB))
                          (funTm G A k (ghostDom G F) PG (tinst kB) True)
                          (funTmEq G A k (ghostDom G F) PG (tinst kB) True)).
  Proof.
    intros Hk0 HA XG IG.
    assert (SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption).
    assert (TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                         pTmEq (PG D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).
    start; cbn in *.
    - eapply funTmEq_sym; eauto.
    - eapply funTmEq_trans; eauto.
    - unfold binderEq in HB. inv_second.
      match goal with
      | H1 : forall D r w, pEq (ghostDom G F D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XG' : forall D r w a h, LR _ _ D (inst1 (ren (upr r) ?G0) a) _ (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (ghostDom G F0 D r w) (ren r F) /\
                                     PackEq (ghostDom G F D r w) (ghostDom G F0 D r w))
            by (intros; apply ghost_conv; apply H1);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros; eapply (proj2 (proj2 (IG D r w a h))); [apply XG' | apply H2])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. splits; [assumption | intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (h : pTm (ghostDom G F D0 r0 w0) a0)
          by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 h h')).
      + apply binder_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply funTm_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _))].
        * apply funTmEq_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _))].
  Qed.

  Lemma props_sig G A k kA kB F Gc PF PG : notP k -> redTy G A (tsig kA kB F Gc) k ->
    (forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G), LRprops D (ren r F) kA (PF D r w)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRprops D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h)) ->
    (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) ->
    LRprops G A k (mkPack (fun B => binderEq G A k PF PG B (tsig kA kB))
                          (sigTm G A k PF PG kA kB) (sigTmEq G A k PF PG kA kB)).
  Proof.
    intros Hk0 HA XF IF XG IG HGeq.
    assert (SG : forall D r w a h t u, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u t)
      by (intros; apply (proj1 (IG _ _ _ _ _)); assumption).
    assert (TG : forall D r w a h t u v, pTmEq (PG D r w a h) t u -> pTmEq (PG D r w a h) u v ->
                                         pTmEq (PG D r w a h) t v)
      by (intros; eapply (proj1 (proj2 (IG _ _ _ _ _))); eassumption).
    assert (SF : forall D r w t u, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u t)
      by (intros; apply (proj1 (IF _ _ _)); assumption).
    assert (TF : forall D r w t u v, pTmEq (PF D r w) t u -> pTmEq (PF D r w) u v -> pTmEq (PF D r w) t v)
      by (intros; eapply (proj1 (proj2 (IF _ _ _))); eassumption).
    assert (CG0 : forall D r w a (ha : pTm (PF D r w) a) b (hb : pTm (PF D r w) b),
               pTmEq (PF D r w) a b -> PackEq (PG D r w a ha) (PG D r w b hb))
      by (intros; eapply (proj2 (proj2 (IG _ _ _ _ _))); [apply XG | apply HGeq; assumption]).
    start; cbn in *.
    - eapply sigTmEq_sym; eauto.
    - eapply sigTmEq_trans; eauto.
    - unfold binderEq in HB. inv_second.
      match goal with
      | H1 : forall D r w, pEq (PF D r w) (ren r ?F0),
        H2 : forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) ?G0) a),
        XF' : forall D r w, LR _ _ D (ren r ?F0) _ (?PF' D r w),
        XG' : forall D r w a h, LR _ _ D (inst1 (ren (upr r) ?G0) a) _ (?PG' D r w a h) |- _ =>
          assert (CF : forall D r w, pEq (PF' D r w) (ren r F) /\ PackEq (PF D r w) (PF' D r w))
            by (intros; eapply (proj2 (proj2 (IF D r w))); [apply XF' | apply H1]);
          assert (CG : forall D r w a h h', pEq (PG' D r w a h') (inst1 (ren (upr r) Gc) a) /\
                                            PackEq (PG D r w a h) (PG' D r w a h'))
            by (intros; eapply (proj2 (proj2 (IG D r w a h))); [apply XG' | apply H2])
      end.
      split.
      + split; [apply tyeq_sym; assumption|]. exists F, Gc. splits; [assumption | intros; apply (proj1 (CF _ _ _)) |].
        intros D0 r0 w0 a0 h'. assert (h : pTm (PF D0 r0 w0) a0)
          by (apply (proj1 (proj2 (proj2 (CF D0 r0 w0)))); exact h').
        apply (proj1 (CG D0 r0 w0 a0 h h')).
      + apply binder_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _)) | intros | intros].
        * apply sigTm_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _))].
        * apply sigTmEq_conv; [assumption | intros; apply (proj2 (CF _ _ _)) | intros; apply (proj2 (CG _ _ _ _ _ _))].
  Qed.

  Theorem LR_props G A k P : LR l rec G A k P -> LRprops G A k P.
  Proof.
    induction 1.
    - apply props_prop; assumption.
    - eapply props_U; eassumption.
    - eapply props_ne; eassumption.
    - eapply props_unit; eassumption.
    - eapply props_pi; eassumption.
    - eapply props_fall; eassumption.
    - eapply props_sig; eassumption.
    - eapply props_sum; eassumption.
    - eapply props_id; eassumption.
    - eapply props_open; eassumption.
    - eapply props_closed; eassumption.
    - eapply props_ext; eassumption.
  Qed.
End Conv.

(** ** At every level *)

From IGTT Require Import NLReRefl.

Definition LRlprops (l : nat) G A k P : Prop :=
  (forall t u, pTmEq P t u -> pTmEq P u t) /\
  (forall t u v, pTmEq P t u -> pTmEq P u v -> pTmEq P t v) /\
  (forall B P', LRl l G B k P' -> pEq P B -> pEq P' A /\ PackEq P P').

Lemma LRl_tyrefl l : forall G A k P, LRl l G A k P -> pEq P A.
Proof.
  induction l; cbn; intros G A k P X; eapply LR_tyrefl; try exact X.
  - intros; contradiction.
  - exact IHl.
Qed.

Theorem LRl_props l : forall G A k P, LRl l G A k P -> LRlprops l G A k P.
Proof.
  induction l; intros G A k P X.
  - cbn in X. apply (LR_props 0 (fun _ _ _ _ => False)); [intros; contradiction | intros; contradiction | exact X].
  - cbn in X. apply (LR_props (S l) (LRl l)); [exact (LRl_tyrefl l) | | exact X].
    intros G0 X0 k0 P0 H0 Y P' H1 H2. destruct (IHl _ _ _ _ H0) as (_ & _ & C).
    destruct (C _ _ H1 H2) as [S [E _]]. split; [exact S | exact E].
Qed.

Corollary LRl_tmsym l G A k P t u : LRl l G A k P -> pTmEq P t u -> pTmEq P u t.
Proof. intros X; apply (proj1 (LRl_props l _ _ _ _ X)). Qed.

Corollary LRl_tmtrans l G A k P t u v : LRl l G A k P -> pTmEq P t u -> pTmEq P u v -> pTmEq P t v.
Proof. intros X; apply (proj1 (proj2 (LRl_props l _ _ _ _ X))). Qed.

Corollary LRl_conv l G A B k P P' : LRl l G A k P -> LRl l G B k P' -> pEq P B -> PackEq P P'.
Proof. intros X Y E; exact (proj2 (proj2 (proj2 (LRl_props l _ _ _ _ X)) _ _ Y E)). Qed.

Corollary LRl_tysym l G A B k P P' : LRl l G A k P -> LRl l G B k P' -> pEq P B -> pEq P' A.
Proof. intros X Y E; exact (proj1 (proj2 (proj2 (LRl_props l _ _ _ _ X)) _ _ Y E)). Qed.
