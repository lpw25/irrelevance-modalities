(** * The fundamental lemma: packs of normal codes (milestone 4d).

    Packs for normal codes built from packs of their components
    ([Pi_pack], [Sig_pack], [Sum_pack], [Id_pack], ...), with the
    families given by the canonical predicates [Sem]; and universe
    elements from normal codes with packs ([code_el]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CNfSound CTy Functionality NFund1 RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen
  RDNfLGen2 RDNfLRel RDNfLRel2 RDNfLIrr RDNfLClos RDNfLUp RDNfLReflect RDNfLSem RDNfLFund0 RDNfLFund1.

Lemma code_el D X k' N' P' : W D -> typ D X (tsort k') (usort k') -> mlttS X -> NTup D N' k' ->
  TmC D X N' (tsort k') (usort k') -> R (rank k') D N' k' P' -> Sem D X (tsort k') (usort k').
Proof.
  intros w T m nt E HR. exists (S (rank k')), (tsort k'), (usort k'), (PU (Rb (S (rank k'))) D k' (usort k')).
  split; [apply samecls_refl |].
  split; [eapply LRU; [exact w | lia | apply kle_refl0 | intros; reflexivity] |].
  split; [apply tyeqk_refl, isty_sort, (proj1 w) |].
  split; [apply TypC_of, T | split; [exact m |]].
  exists N', k', P'. split; [apply kle_refl0 | split; [exact nt | split; [exact E |]]].
  apply (proj2 (Rb_spec (S (rank k')) (rank k') ltac:(lia) _ _ _ _)). exact HR.
Qed.

Lemma NTup_of D N k'' : ~ haspred D -> typ D N (tsort k'') (usort k'') -> mlttS N ->
  (forall j kN, kle k'' j -> kle (usort j) kN -> typ D N (tsort j) kN -> nfLx True D N (tsort j) kN) -> NTup D N k''.
Proof.
  intros Hn T m H. split; [exact m |]. intros j kN L1 L2. apply H; [exact L1 | exact L2 |].
  exact (typ_code_move _ _ _ _ _ _ Hn T L1 L2).
Qed.

Lemma NT_typ D N k : NT D N k -> typ D N (tsort k) (usort k).
Proof. intros [H _]. exact (nfLx_typ _ _ _ _ _ H). Qed.

(** Packs for semantic predicates. *)
Lemma R_sem l D N k P : R l D N k P -> R l D N k (fun t => Sem D t N k).
Proof.
  intros H. apply (LR_ext _ _ _ _ _ _ _ H). intros t. split.
  - intros h. exact (Sem_of _ _ _ _ _ _ _ _ H h (tyeqk_refl _ _ _ (LR_isty _ _ _ _ _ _ H)) (samecls_refl _)).
  - intros h. exact (Sem_in _ _ _ _ _ _ _ _ H h (samecls_refl _) (tyeqk_refl _ _ _ (LR_isty _ _ _ _ _ _ H))).
Qed.

Lemma R_sem_at l D N k P T : R l D N k P -> tyeqk D T N k -> R l D N k (fun t => Sem D t T k).
Proof.
  intros H E. apply (LR_ext _ _ _ _ _ _ _ H). intros t. split.
  - intros h. exact (Sem_of _ _ _ _ _ _ _ _ H h E (samecls_refl _)).
  - intros h. exact (Sem_in _ _ _ _ _ _ _ _ H h (samecls_refl _) E).
Qed.

Definition PFs (NA : tm) (kA : kind) : ctx -> (nat -> nat) -> tm -> Prop :=
  fun D' r a => Sem D' a (ren r NA) kA.
Definition PGs (NB : tm) (kB : kind) : ctx -> (nat -> nat) -> tm -> tm -> Prop :=
  fun D' r a b => Sem D' b (inst1 (ren (upr r) NB) a) kB.

Definition FamOK (D : ctx) (NA NB : tm) (kA kB : kind) : Prop :=
  forall D' r a, Wr D' r D -> Sem D' a (ren r NA) kA ->
    exists NB' PB, NT D' NB' kB /\ tyeqk D' (inst1 (ren (upr r) NB) a) NB' kB /\ R (rank kB) D' NB' kB PB.

Lemma fam_packs D NA NB kA kB PA l : W D -> rank kA <= l -> rank kB <= l -> R (rank kA) D NA kA PA -> FamOK D NA NB kA kB ->
  (forall D' r, Wr D' r D -> LR l (Rb l) D' (ren r NA) kA (PFs NA kA D' r)) /\
  (forall D' r a, Wr D' r D -> PFs NA kA D' r a -> exists NB', NT D' NB' kB /\
     tyeqk D' (inst1 (ren (upr r) NB) a) NB' kB /\ LR l (Rb l) D' NB' kB (PGs NB kB D' r a)).
Proof.
  intros w La Lb HA HF. split.
  - intros D' r w'. destruct (R_wk _ _ _ _ _ HA _ _ w') as (Q & HQ & _).
    exact (R_low _ _ _ _ _ (R_sem _ _ _ _ _ HQ) _ La).
  - intros D' r a w' h. destruct (HF _ _ _ w' h) as (NB' & PB & nt & E & HB).
    exists NB'. split; [exact nt | split; [exact E |]].
    exact (R_low _ _ _ _ _ (R_sem_at _ _ _ _ _ _ HB E) _ Lb).
Qed.

Lemma notP_kpi kA kB : notP kB -> notP (kpi kA kB).
Proof. destruct kB; cbn; tauto. Qed.

Lemma Pi_pack D kA kB NA NB PA : W D -> notP kB -> NT D NA kA -> R (rank kA) D NA kA PA ->
  NT (evar NA kA :: D) NB kB -> FamOK D NA NB kA kB ->
  R (rank (kpi kA kB)) D (tpi kA kB NA NB) (kpi kA kB) (Ppi D (tpi kA kB NA NB) (kpi kA kB) kB (PFs NA kA) (PGs NB kB)).
Proof.
  intros w nB nA HA nB' HF. pose proof (notP_kpi kA _ nB) as nk.
  destruct (rank_pi _ _ _ (kle_refl0 _) nk) as [ra rb].
  destruct (fam_packs _ _ _ _ _ _ _ w ra rb HA HF) as [H1 H2].
  eapply LRpi; [exact w | exact nk | apply kle_refl0 | | | exact (proj2 nA) | exact (proj2 nB') | exact H1 | exact H2 |].
  - apply isty_pi_c; [exact (NT_isty _ _ _ nA) | exact (NT_isty _ _ _ nB')].
  - apply HNpi; [exact nk | exact (NT_isty _ _ _ nA) | exact (NT_HN _ _ _ nA) | exact (NT_HN _ _ _ nB')].
  - intros; reflexivity.
Qed.

Lemma notP_ksig kA kB : notP kB -> notP (ksig kA kB).
Proof. destruct kA, kB; cbn; tauto. Qed.

Lemma Sig_pack D kA kB NA NB PA : W D -> notP (ksig kA kB) -> NT D NA kA -> R (rank kA) D NA kA PA ->
  NT (evar NA kA :: D) NB kB -> FamOK D NA NB kA kB ->
  R (rank (ksig kA kB)) D (tsig kA kB NA NB) (ksig kA kB) (Psig D (tsig kA kB NA NB) (ksig kA kB) kA kB (PFs NA kA) (PGs NB kB)).
Proof.
  intros w nk nA HA nB' HF.
  destruct (rank_sig _ _ _ (kle_refl0 _) nk) as [ra rb].
  destruct (fam_packs _ _ _ _ _ _ _ w ra rb HA HF) as [H1 H2].
  eapply LRsig; [exact w | exact nk | apply kle_refl0 | | | exact (proj2 nA) | exact (proj2 nB') | exact H1 | exact H2 |].
  - apply isty_sig_c; [exact (NT_isty _ _ _ nA) | exact (NT_isty _ _ _ nB')].
  - apply HNsig; [exact nk | exact (NT_isty _ _ _ nA) | exact (NT_HN _ _ _ nA) | exact (NT_HN _ _ _ nB')].
  - intros; reflexivity.
Qed.

Lemma Sum_pack D k0 A1 A2 P1 P2 : W D -> sumsort k0 -> NT D A1 k0 -> NT D A2 k0 ->
  R (rank k0) D A1 k0 P1 -> R (rank k0) D A2 k0 P2 ->
  R (rank k0) D (tsum k0 A1 A2) k0 (Psum D (tsum k0 A1 A2) k0 k0 P1 P2).
Proof.
  intros w s0 n1 n2 H1 H2. assert (nk : notP k0) by (destruct k0; cbn in s0 |- *; tauto).
  eapply LRsum; [exact w | exact nk | exact s0 | apply kle_refl0 | | | exact (proj2 n1) | exact (proj2 n2)
                | exact H1 | exact H2 | intros; reflexivity].
  - apply isty_sum_c; [exact s0 | exact (NT_isty _ _ _ n1) | exact (NT_isty _ _ _ n2)].
  - apply HNsum; [exact nk | exact (NT_HN _ _ _ n1) | exact (NT_HN _ _ _ n2)].
Qed.

Lemma Id_pack D kA A0 a b PA : W D -> NT D A0 kA -> R (rank kA) D A0 kA PA -> PA a -> PA b ->
  R (rank (kT (lvl kA))) D (tid kA A0 a b) (kT (lvl kA)) (Pid D (tid kA A0 a b) (kT (lvl kA)) kA PA).
Proof.
  intros w n0 H0 pa pb.
  pose proof (rank_id kA _ (kle_refl0 (kT (lvl kA)))) as Lr.
  eapply LRid; [exact w | exact Logic.I | apply kle_refl0 | | | exact (proj2 n0)
               | exact (proj2 (LR_el _ _ _ _ _ _ _ H0 pa)) | exact (proj2 (LR_el _ _ _ _ _ _ _ H0 pb))
               | exact (R_low _ _ _ _ _ H0 _ Lr) | exact pa | exact pb | intros; reflexivity].
  - apply isty_id_c; [exact (NT_isty _ _ _ n0) | exact (typ_of_el _ _ _ _ _ _ H0 pa) | exact (typ_of_el _ _ _ _ _ _ H0 pb)].
  - apply HNid; [exact Logic.I | exact (NT_HN _ _ _ n0)].
Qed.

Lemma UnitT_pack D : W D -> R 1 D tunitT (kT 0) (PunitT D (kT 0)).
Proof. intros w. eapply LRunitT; [exact w | apply kle_refl0 | intros; reflexivity]. Qed.

Lemma Sort_pack D k0 : W D -> R (rank (usort k0)) D (tsort k0) (usort k0) (PU (Rb (rank (usort k0))) D k0 (usort k0)).
Proof.
  intros w. eapply LRU; [exact w | destruct k0; cbn; lia | apply kle_refl0 | intros; reflexivity].
Qed.

Lemma Prop_pack D N : W D -> isty D N kP -> R 0 D N kP (Pprop D N).
Proof. intros w i. eapply LRprop; [exact w | exact i | intros; reflexivity]. Qed.

Print Assumptions Pi_pack.
