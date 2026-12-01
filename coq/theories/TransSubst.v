(** * The translation commutes with renaming and substitution. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax TSyntax Translation.

(** ** Index arithmetic for the contracted and valid layers *)

(** The action of an IGTT renaming on contracted indices: [2n+j ↦ 2(r n)+j]. *)
Fixpoint r2 (r : nat -> nat) (m : nat) : nat :=
  match m with
  | 0 => r 0 + r 0
  | 1 => S (r 0 + r 0)
  | S (S m) => r2 (fun n => r (S n)) m
  end.

(** On valid indices: [3n+j ↦ 3(r n)+j]. *)
Fixpoint r3 (r : nat -> nat) (m : nat) : nat :=
  match m with
  | 0 => r 0 + r 0 + r 0
  | 1 => S (r 0 + r 0 + r 0)
  | 2 => S (S (r 0 + r 0 + r 0))
  | S (S (S m)) => r3 (fun n => r (S n)) m
  end.

Lemma r2_SS r m : r2 r (S (S m)) = r2 (fun n => r (S n)) m.
Proof. reflexivity. Qed.
Lemma r3_SSS r m : r3 r (S (S (S m))) = r3 (fun n => r (S n)) m.
Proof. reflexivity. Qed.
Lemma evc_SS m : evc (S (S m)) = S (S (S (evc m))).
Proof. reflexivity. Qed.

Lemma r2_ext r r' m : (forall n, r n = r' n) -> r2 r m = r2 r' m.
Proof.
  revert r r'. induction m as [m IH] using lt_wf_ind. intros r r' H.
  destruct m as [|[|m]]; cbn; rewrite ?H; auto; try (apply IH; [lia | intros; apply H]).
Qed.

Lemma r3_ext r r' m : (forall n, r n = r' n) -> r3 r m = r3 r' m.
Proof.
  revert r r'. induction m as [m IH] using lt_wf_ind. intros r r' H.
  destruct m as [|[|[|m]]]; cbn; rewrite ?H; auto; try (apply IH; [lia | intros; apply H]).
Qed.

Lemma r2_even r n : r2 r (n + n) = r n + r n.
Proof.
  revert r. induction n; intros r; [reflexivity|].
  replace (S n + S n) with (S (S (n + n))) by lia. rewrite r2_SS. apply IHn.
Qed.

Lemma r2_odd r n : r2 r (S (n + n)) = S (r n + r n).
Proof.
  revert r. induction n; intros r; [reflexivity|].
  replace (S (S n + S n)) with (S (S (S (n + n)))) by lia. rewrite r2_SS. apply IHn.
Qed.

Lemma r3_0 r n : r3 r (n + n + n) = r n + r n + r n.
Proof.
  revert r. induction n; intros r; [reflexivity|].
  replace (S n + S n + S n) with (S (S (S (n + n + n)))) by lia. rewrite r3_SSS. apply IHn.
Qed.

Lemma r3_1 r n : r3 r (S (n + n + n)) = S (r n + r n + r n).
Proof.
  revert r. induction n; intros r; [reflexivity|].
  replace (S (S n + S n + S n)) with (S (S (S (S (n + n + n))))) by lia. rewrite r3_SSS. apply IHn.
Qed.

Lemma r3_2 r n : r3 r (S (S (n + n + n))) = S (S (r n + r n + r n)).
Proof.
  revert r. induction n; intros r; [reflexivity|].
  replace (S (S (S n + S n + S n))) with (S (S (S (S (S (n + n + n)))))) by lia. rewrite r3_SSS. apply IHn.
Qed.

(** Every index is [2n] or [2n+1], resp. [3n], [3n+1] or [3n+2]. *)
Lemma split2 m : exists n, m = n + n \/ m = S (n + n).
Proof.
  induction m as [|m [n [H|H]]]; [exists 0; now left| exists n; right; lia | exists (S n); left; lia].
Qed.

Lemma split3 m : exists n, m = n + n + n \/ m = S (n + n + n) \/ m = S (S (n + n + n)).
Proof.
  induction m as [|m [n [H|[H|H]]]];
    [exists 0; now left | exists n; right; left; lia | exists n; right; right; lia | exists (S n); left; lia].
Qed.

Lemma r2_upr r m : r2 (Syntax.upr r) m = TSyntax.upr (TSyntax.upr (r2 r)) m.
Proof.
  destruct m as [|[|m]]; [reflexivity|reflexivity|]. rewrite r2_SS.
  destruct (split2 m) as [n [->| ->]];
    cbn [TSyntax.upr]; rewrite ?r2_even, ?r2_odd; cbn [Syntax.upr]; lia.
Qed.

Lemma r3_upr r m : r3 (Syntax.upr r) m = TSyntax.upr (TSyntax.upr (TSyntax.upr (r3 r))) m.
Proof.
  destruct m as [|[|[|m]]]; try reflexivity. rewrite r3_SSS.
  destruct (split3 m) as [n [->|[->| ->]]];
    cbn [TSyntax.upr]; rewrite ?r3_0, ?r3_1, ?r3_2; cbn [Syntax.upr]; lia.
Qed.

Lemma ece_r2 r n : r2 r (ece n) = ece (r n).
Proof. apply r2_odd. Qed.

Lemma eve_r3 r n : r3 r (eve n) = eve (r n).
Proof. apply r3_2. Qed.

Lemma evc_even n : evc (n + n) = S (n + n + n).
Proof.
  induction n; [reflexivity|]. replace (S n + S n) with (S (S (n + n))) by lia. rewrite evc_SS, IHn. lia.
Qed.

Lemma evc_odd n : evc (S (n + n)) = S (S (n + n + n)).
Proof.
  induction n; [reflexivity|]. replace (S (S n + S n)) with (S (S (S (n + n)))) by lia. rewrite evc_SS, IHn. lia.
Qed.

Lemma evc_r r m : evc (r2 r m) = r3 r (evc m).
Proof.
  destruct (split2 m) as [n [->| ->]].
  - rewrite r2_even, !evc_even, r3_1. reflexivity.
  - rewrite r2_odd, !evc_odd, r3_2. reflexivity.
Qed.

(** ** Tactics *)

Ltac kdestr :=
  repeat match goal with k : kind |- _ => destruct k end;
  repeat match goal with P : pred |- _ => destruct P end.

Ltac unf :=
  unfold piE, fallE, EIdTy, downE, mkT, mkG, Ele, Elc, erre, errc, Elv, cE, ce0, cC, cc0,
         PredTy, TCodeTy, GCodeTy, errT, truePred, piC, fallC, idC, transp, tApp2, tApp3, isT, isP, twk in *.

Ltac pw_nat := intros [|[|[|[|[|[|n]]]]]]; reflexivity.

(** Solve an equation between target terms that agree up to renamings and
    substitutions acting the same way pointwise. *)
Ltac tsolve pw :=
  match goal with
  | |- @eq ttm _ _ =>
      first [ reflexivity
            | apply tren_ext; pw
            | apply tsubst_ext; pw
            | f_equal; tsolve pw ]
  end.

(** ** The erased layer *)

Lemma E_ren t : forall r, E (ren r t) = tren r (E t).
Proof.
  induction t; intros r; kdestr; cbn [ren E]; unf;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5; cbn;
    rewrite ?tren_tren; try tsolve pw_nat.
Qed.

Ltac pw_sub :=
  intros [|[|[|[|[|[|n]]]]]]; cbn; unfold Syntax.wk, twk;
  rewrite ?E_ren, ?tren_tren, ?tsubst_tren, ?tren_tsubst;
  first [ reflexivity | apply tren_ext; reflexivity | apply tsubst_ext; reflexivity
        | apply tsubst_ext; intros; cbn; unfold twk; rewrite ?tren_tren; reflexivity ].

Lemma E_subst t : forall sg, E (subst sg t) = tsubst (fun n => E (sg n)) (E t).
Proof.
  induction t; intros sg; kdestr; cbn [subst E]; unf;
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5; cbn;
    rewrite ?tsubst_tren, ?tren_tsubst, ?tren_tren, ?tsubst_tsubst; try tsolve pw_sub.
Qed.

(** ** Commutation of the helper combinators with target renaming and substitution *)

Arguments plus : simpl never.
Arguments rC : simpl never.
Arguments rfac : simpl never.
Arguments rgc : simpl never.

Definition tsh : nat -> nat := fun n => match n with 0 => 1 | S n => S (S n) end.
Arguments tsh : simpl never.

Lemma transp_unfold Fam q u : transp Fam q u = tJ (tren tsh Fam) u q.
Proof. reflexivity. Qed.

Ltac pwn := rewrite !tren_tren; apply tren_ext; unfold plus, rC, rfac, rgc, tsh;
            intros [|[|[|[|[|[|n]]]]]]; reflexivity.
Ltac pws := rewrite !tsubst_tren, !tren_tsubst; apply tsubst_ext; unfold plus, rC, rfac, rgc, tsh;
            intros [|[|[|[|[|[|n]]]]]]; cbn; unfold twk; rewrite ?tren_tren; try reflexivity;
            apply tren_ext; reflexivity.

(** Shifts commute with renamings and substitutions under the right
    number of binders. *)
Lemma sh_wk r X : tren (upr r) (twk X) = twk (tren r X). Proof. unfold twk; pwn. Qed.
Lemma sh_p2 r X : tren (upr (upr r)) (tren (plus 2) X) = tren (plus 2) (tren r X). Proof. pwn. Qed.
Lemma sh_p3 r X : tren (upr (upr (upr r))) (tren (plus 3) X) = tren (plus 3) (tren r X). Proof. pwn. Qed.
Lemma sh_p4 r X : tren (upr (upr (upr (upr r)))) (tren (plus 4) X) = tren (plus 4) (tren r X). Proof. pwn. Qed.
Lemma sh_rC3 r X : tren (upr (upr (upr r))) (tren (rC 3) X) = tren (rC 3) (tren (upr (upr r)) X). Proof. pwn. Qed.
Lemma sh_rC4 r X : tren (upr (upr (upr (upr r)))) (tren (rC 4) X) = tren (rC 4) (tren (upr (upr r)) X). Proof. pwn. Qed.
Lemma sh_rC5 r X : tren (upr (upr (upr (upr (upr r))))) (tren (rC 5) X) = tren (rC 5) (tren (upr (upr r)) X). Proof. pwn. Qed.
Lemma sh_rfac r X : tren (upr (upr (upr r))) (tren rfac X) = tren rfac (tren (upr r) X). Proof. pwn. Qed.
Lemma sh_rgc r X : tren (upr (upr r)) (tren rgc X) = tren rgc (tren (upr r) X). Proof. pwn. Qed.
Lemma sh_uprS r X : tren (upr (upr r)) (tren (upr S) X) = tren (upr S) (tren (upr r) X). Proof. pwn. Qed.
Lemma sh_tsh r X : tren (upr (upr r)) (tren tsh X) = tren tsh (tren (upr r) X). Proof. pwn. Qed.

Lemma ss_wk s X : tsubst (ups s) (twk X) = twk (tsubst s X). Proof. apply tsubst_twk. Qed.
Lemma ss_p2 s X : tsubst (ups (ups s)) (tren (plus 2) X) = tren (plus 2) (tsubst s X). Proof. pws. Qed.
Lemma ss_p3 s X : tsubst (ups (ups (ups s))) (tren (plus 3) X) = tren (plus 3) (tsubst s X). Proof. pws. Qed.
Lemma ss_p4 s X : tsubst (ups (ups (ups (ups s)))) (tren (plus 4) X) = tren (plus 4) (tsubst s X). Proof. pws. Qed.
Lemma ss_rC3 s X : tsubst (ups (ups (ups s))) (tren (rC 3) X) = tren (rC 3) (tsubst (ups (ups s)) X). Proof. pws. Qed.
Lemma ss_rC4 s X : tsubst (ups (ups (ups (ups s)))) (tren (rC 4) X) = tren (rC 4) (tsubst (ups (ups s)) X). Proof. pws. Qed.
Lemma ss_rC5 s X : tsubst (ups (ups (ups (ups (ups s))))) (tren (rC 5) X) = tren (rC 5) (tsubst (ups (ups s)) X). Proof. pws. Qed.
Lemma ss_rfac s X : tsubst (ups (ups (ups s))) (tren rfac X) = tren rfac (tsubst (ups s) X). Proof. pws. Qed.
Lemma ss_rgc s X : tsubst (ups (ups s)) (tren rgc X) = tren rgc (tsubst (ups s) X). Proof. pws. Qed.
Lemma ss_uprS s X : tsubst (ups (ups s)) (tren (upr S) X) = tren (upr S) (tsubst (ups s) X). Proof. pws. Qed.
Lemma ss_tsh s X : tsubst (ups (ups s)) (tren tsh X) = tren tsh (tsubst (ups s) X). Proof. pws. Qed.

Ltac shrw := rewrite ?sh_wk, ?sh_p2, ?sh_p3, ?sh_p4, ?sh_rC3, ?sh_rC4, ?sh_rC5, ?sh_rfac, ?sh_rgc, ?sh_uprS, ?sh_tsh.
Ltac ssrw := rewrite ?ss_wk, ?ss_p2, ?ss_p3, ?ss_p4, ?ss_rC3, ?ss_rC4, ?ss_rC5, ?ss_rfac, ?ss_rgc, ?ss_uprS, ?ss_tsh.

Lemma Ele_ren k a r : tren r (Ele k a) = Ele k (tren r a). Proof. destruct k; reflexivity. Qed.
Lemma Elc_ren k a x r : tren r (Elc k a x) = Elc k (tren r a) (tren r x). Proof. destruct k; reflexivity. Qed.
Lemma erre_ren k a r : tren r (erre k a) = erre k (tren r a). Proof. destruct k; reflexivity. Qed.
Lemma errc_ren k a x r : tren r (errc k a x) = errc k (tren r a) (tren r x). Proof. destruct k; reflexivity. Qed.
Lemma Elv_ren k p x y r : tren r (Elv k p x y) = Elv k (tren r p) (tren r x) (tren r y). Proof. destruct k; reflexivity. Qed.
Lemma truePred_ren k r : tren r (truePred k) = truePred k. Proof. destruct k; reflexivity. Qed.

Lemma Ele_sub k a s : tsubst s (Ele k a) = Ele k (tsubst s a). Proof. destruct k; reflexivity. Qed.
Lemma Elc_sub k a x s : tsubst s (Elc k a x) = Elc k (tsubst s a) (tsubst s x). Proof. destruct k; reflexivity. Qed.
Lemma erre_sub k a s : tsubst s (erre k a) = erre k (tsubst s a). Proof. destruct k; reflexivity. Qed.
Lemma errc_sub k a x s : tsubst s (errc k a x) = errc k (tsubst s a) (tsubst s x). Proof. destruct k; reflexivity. Qed.
Lemma Elv_sub k p x y s : tsubst s (Elv k p x y) = Elv k (tsubst s p) (tsubst s x) (tsubst s y). Proof. destruct k; reflexivity. Qed.
Lemma truePred_sub k s : tsubst s (truePred k) = truePred k. Proof. destruct k; reflexivity. Qed.

Arguments Ele : simpl never.
Arguments Elc : simpl never.
Arguments erre : simpl never.
Arguments errc : simpl never.
Arguments Elv : simpl never.
Arguments truePred : simpl never.

Ltac elrw := rewrite ?Ele_ren, ?Elc_ren, ?erre_ren, ?errc_ren, ?Elv_ren, ?truePred_ren.
Ltac elsb := rewrite ?Ele_sub, ?Elc_sub, ?erre_sub, ?errc_sub, ?Elv_sub, ?truePred_sub.

Lemma piC_ren kA kB EcA CA CB r :
  tren r (piC kA kB EcA CA CB) = piC kA kB (tren r EcA) (tren r CA) (tren (upr (upr r)) CB).
Proof. destruct kB; cbn; elrw; shrw; reflexivity. Qed.

Lemma piC_sub kA kB EcA CA CB s :
  tsubst s (piC kA kB EcA CA CB) = piC kA kB (tsubst s EcA) (tsubst s CA) (tsubst (ups (ups s)) CB).
Proof. destruct kB; cbn; elsb; ssrw; reflexivity. Qed.

Lemma fallC_ren kB EcA CA CB r :
  tren r (fallC kB EcA CA CB) = fallC kB (tren r EcA) (tren r CA) (tren (upr (upr r)) CB).
Proof. destruct kB; cbn; elrw; shrw; reflexivity. Qed.

Lemma fallC_sub kB EcA CA CB s :
  tsubst s (fallC kB EcA CA CB) = fallC kB (tsubst s EcA) (tsubst s CA) (tsubst (ups (ups s)) CB).
Proof. destruct kB; cbn; elsb; ssrw; reflexivity. Qed.

Lemma idC_ren kA EcA Eca Ecb Ca Cb r :
  tren r (idC kA EcA Eca Ecb Ca Cb) = idC kA (tren r EcA) (tren r Eca) (tren r Ecb) (tren r Ca) (tren r Cb).
Proof. destruct kA; cbn; rewrite ?transp_unfold; cbn; do 3 (elrw; shrw; cbn [tren]); reflexivity. Qed.

Lemma idC_sub kA EcA Eca Ecb Ca Cb s :
  tsubst s (idC kA EcA Eca Ecb Ca Cb) = idC kA (tsubst s EcA) (tsubst s Eca) (tsubst s Ecb) (tsubst s Ca) (tsubst s Cb).
Proof. destruct kA; cbn; rewrite ?transp_unfold; cbn; do 3 (elsb; ssrw; cbn [tsubst]); reflexivity. Qed.


Lemma errsub_ren EcA X r :
  tren (upr r) (tsubst (errsub EcA) X) = tsubst (errsub (tren r EcA)) (tren (upr (upr r)) X).
Proof.
  rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|n]]; cbn; unfold twk;
  rewrite ?tren_tren; reflexivity.
Qed.

Lemma errsub_sub EcA X s :
  tsubst (ups s) (tsubst (errsub EcA) X) = tsubst (errsub (tsubst s EcA)) (tsubst (ups (ups s)) X).
Proof.
  rewrite !tsubst_tsubst. apply tsubst_ext. intros [|[|n]]; cbn.
  - rewrite tsubst_twk. reflexivity.
  - reflexivity.
  - unfold twk. rewrite !tsubst_tren, tren_as_tsubst. reflexivity.
Qed.

(** ** The contracted layer *)

Lemma Ec_ren t r : Ec (ren r t) = tren (r2 r) (Ec t).
Proof.
  unfold Ec. rewrite E_ren, !tren_tren. apply tren_ext. intros n. symmetry. apply ece_r2.
Qed.

Lemma r2_S m : r2 S m = S (S m).
Proof. destruct (split2 m) as [n [->| ->]]; [rewrite r2_even | rewrite r2_odd]; lia. Qed.

Arguments r2 : simpl never.
Arguments r3 : simpl never.

Lemma tren_r2_upr r X : tren (r2 (Syntax.upr r)) X = tren (upr (upr (r2 r))) X.
Proof. apply tren_ext. apply r2_upr. Qed.

Lemma lbC_ren Cb Ca r : tren r (lbC Cb Ca) = lbC (tren (upr (upr r)) Cb) (tren r Ca).
Proof. unfold lbC. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma lbC_sub Cb Ca s : tsubst s (lbC Cb Ca) = lbC (tsubst (ups (ups s)) Cb) (tsubst s Ca).
Proof.
  unfold lbC. rewrite !tsubst_tsubst. apply tsubst_ext. intros [|[|n]]; cbn; try reflexivity.
  unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. reflexivity.
Qed.

Lemma lbVe_ren Vb Va Cva r : tren r (lbVe Vb Va Cva) = lbVe (tren (upr (upr (upr r))) Vb) (tren r Va) (tren r Cva).
Proof. unfold lbVe. rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|[|n]]]; reflexivity. Qed.

Lemma lbVe_sub Vb Va Cva s : tsubst s (lbVe Vb Va Cva) = lbVe (tsubst (ups (ups (ups s))) Vb) (tsubst s Va) (tsubst s Cva).
Proof.
  unfold lbVe. rewrite !tsubst_tsubst. apply tsubst_ext. intros [|[|[|n]]]; cbn; try reflexivity.
  unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. reflexivity.
Qed.

Lemma lbVc_ren CvB Va Cva Eva Vb r : tren r (lbVc CvB Va Cva Eva Vb) =
  lbVc (tren (upr (upr (upr r))) CvB) (tren r Va) (tren r Cva) (tren r Eva) (tren (upr (upr (upr r))) Vb).
Proof.
  unfold lbVc. cbn [tren]. f_equal.
  - rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|[|n]]]; reflexivity.
  - rewrite tren_tsubst, tsubst_tren. apply tsubst_ext. intros [|[|[|n]]]; reflexivity.
Qed.

Lemma lbVc_sub CvB Va Cva Eva Vb s : tsubst s (lbVc CvB Va Cva Eva Vb) =
  lbVc (tsubst (ups (ups (ups s))) CvB) (tsubst s Va) (tsubst s Cva) (tsubst s Eva) (tsubst (ups (ups (ups s))) Vb).
Proof.
  unfold lbVc. cbn [tsubst]. f_equal.
  - rewrite !tsubst_tsubst. apply tsubst_ext. intros [|[|[|n]]]; cbn; try reflexivity.
    unfold twk. rewrite !tsubst_tren. cbn. rewrite tsubst_id. reflexivity.
  - rewrite !tsubst_tsubst. apply tsubst_ext. intros [|[|[|n]]]; cbn; try reflexivity.
    unfold twk. rewrite !tsubst_tren, tren_as_tsubst. apply tsubst_ext. intros; reflexivity.
Qed.

Ltac crw :=
  rewrite ?piC_ren, ?fallC_ren, ?idC_ren, ?errsub_ren, ?lbC_ren, ?Ele_ren, ?Elc_ren, ?erre_ren, ?errc_ren,
          ?Elv_ren, ?truePred_ren.

Lemma C_ren t : forall r, C (ren r t) = tren (r2 r) (C t).
Proof.
  induction t; intros r; kdestr; cbn [ren C];
    rewrite ?Ec_ren, ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5;
    cbn [isP tren]; crw; elrw; rewrite ?tren_r2_upr, ?r2_even; try reflexivity.
  all: shrw; cbn [tren]; elrw; shrw; try reflexivity.
Qed.

(** The contracted action of an IGTT substitution. *)
Fixpoint s2 (sg : nat -> tm) (m : nat) : ttm :=
  match m with
  | 0 => C (sg 0)
  | 1 => Ec (sg 0)
  | S (S m) => s2 (fun n => sg (S n)) m
  end.

Lemma s2_SS sg m : s2 sg (S (S m)) = s2 (fun n => sg (S n)) m. Proof. reflexivity. Qed.

Lemma s2_even sg n : s2 sg (n + n) = C (sg n).
Proof.
  revert sg. induction n; intros sg; [reflexivity|].
  replace (S n + S n) with (S (S (n + n))) by lia. rewrite s2_SS. apply (IHn (fun k => sg (S k))).
Qed.

Lemma s2_odd sg n : s2 sg (S (n + n)) = Ec (sg n).
Proof.
  revert sg. induction n; intros sg; [reflexivity|].
  replace (S (S n + S n)) with (S (S (S (n + n)))) by lia. rewrite s2_SS. apply (IHn (fun k => sg (S k))).
Qed.

Arguments s2 : simpl never.

Lemma C_wk u : C (Syntax.wk u) = twk (twk (C u)).
Proof.
  unfold Syntax.wk, twk. rewrite C_ren, tren_tren. apply tren_ext. intros. apply r2_S.
Qed.

Lemma Ec_wk u : Ec (Syntax.wk u) = twk (twk (Ec u)).
Proof.
  unfold Syntax.wk, twk. rewrite Ec_ren, tren_tren. apply tren_ext. intros. apply r2_S.
Qed.

Lemma s2_ups sg m : s2 (Syntax.ups sg) m = ups (ups (s2 sg)) m.
Proof.
  destruct m as [|[|m]]; [reflexivity|reflexivity|]. rewrite s2_SS. cbn [ups].
  destruct (split2 m) as [n [->| ->]].
  - rewrite s2_even, s2_even. cbn. apply C_wk.
  - rewrite s2_odd, s2_odd. cbn. apply Ec_wk.
Qed.

Lemma tsubst_s2_ups sg X : tsubst (s2 (Syntax.ups sg)) X = tsubst (ups (ups (s2 sg))) X.
Proof. apply tsubst_ext. apply s2_ups. Qed.

Lemma Ec_subst t sg : Ec (subst sg t) = tsubst (s2 sg) (Ec t).
Proof.
  unfold Ec. rewrite E_subst, tren_tsubst, tsubst_tren. apply tsubst_ext. intros n.
  unfold ece. rewrite s2_odd. reflexivity.
Qed.

Ltac csb := rewrite ?piC_sub, ?fallC_sub, ?idC_sub, ?errsub_sub, ?lbC_sub.

Lemma C_subst t : forall sg, C (subst sg t) = tsubst (s2 sg) (C t).
Proof.
  induction t; intros sg; kdestr; cbn [subst C];
    rewrite ?Ec_subst, ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5;
    cbn [isP tsubst]; csb; elsb; rewrite ?tsubst_s2_ups; try reflexivity.
  all: try (rewrite s2_even; reflexivity).
  all: ssrw; cbn [tsubst]; elsb; ssrw; try reflexivity.
Qed.

(** ** The validity layer *)

Lemma evc_ece n : evc (ece n) = eve n.
Proof. unfold ece, eve. apply evc_odd. Qed.

Lemma Ev_ren t r : Ev (ren r t) = tren (r3 r) (Ev t).
Proof.
  unfold Ev. rewrite E_ren, !tren_tren. apply tren_ext. intros n. symmetry. apply eve_r3.
Qed.

Lemma Cv_ren t r : Cv (ren r t) = tren (r3 r) (Cv t).
Proof.
  unfold Cv. rewrite C_ren, !tren_tren. apply tren_ext. intros m. apply evc_r.
Qed.

Lemma Cv_Ec t : tren evc (Ec t) = Ev t.
Proof. unfold Ec, Ev. rewrite tren_tren. apply tren_ext. apply evc_ece. Qed.

Lemma tren_r3_upr r X : tren (r3 (Syntax.upr r)) X = tren (upr (upr (upr (r3 r)))) X.
Proof. apply tren_ext. apply r3_upr. Qed.

Lemma tApp3_ren f a b c r : tren r (tApp3 f a b c) = tApp3 (tren r f) (tren r a) (tren r b) (tren r c).
Proof. reflexivity. Qed.

Lemma V_ren t : forall r, V (ren r t) = tren (r3 r) (V t).
Proof.
  induction t; intros r; kdestr; cbn [ren V];
    rewrite ?Ev_ren, ?Cv_ren, ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5;
    cbn [tren]; elrw; rewrite ?lbVc_ren, ?lbVe_ren, ?tren_r3_upr, ?r3_0; try reflexivity.
Qed.

(** The validity action of an IGTT substitution. *)
Fixpoint s3 (sg : nat -> tm) (m : nat) : ttm :=
  match m with
  | 0 => V (sg 0)
  | 1 => Cv (sg 0)
  | 2 => Ev (sg 0)
  | S (S (S m)) => s3 (fun n => sg (S n)) m
  end.

Lemma s3_SSS sg m : s3 sg (S (S (S m))) = s3 (fun n => sg (S n)) m. Proof. reflexivity. Qed.

Lemma s3_0 sg n : s3 sg (n + n + n) = V (sg n).
Proof.
  revert sg. induction n; intros sg; [reflexivity|].
  replace (S n + S n + S n) with (S (S (S (n + n + n)))) by lia. rewrite s3_SSS. apply (IHn (fun k => sg (S k))).
Qed.

Lemma s3_1 sg n : s3 sg (S (n + n + n)) = Cv (sg n).
Proof.
  revert sg. induction n; intros sg; [reflexivity|].
  replace (S (S n + S n + S n)) with (S (S (S (S (n + n + n))))) by lia. rewrite s3_SSS.
  apply (IHn (fun k => sg (S k))).
Qed.

Lemma s3_2 sg n : s3 sg (S (S (n + n + n))) = Ev (sg n).
Proof.
  revert sg. induction n; intros sg; [reflexivity|].
  replace (S (S (S n + S n + S n))) with (S (S (S (S (S (n + n + n)))))) by lia. rewrite s3_SSS.
  apply (IHn (fun k => sg (S k))).
Qed.

Arguments s3 : simpl never.

Lemma r3_S m : r3 S m = S (S (S m)).
Proof.
  destruct (split3 m) as [n [->|[->| ->]]]; [rewrite r3_0 | rewrite r3_1 | rewrite r3_2]; lia.
Qed.

Lemma shift3 X : tren (r3 S) X = twk (twk (twk X)).
Proof. unfold twk. rewrite !tren_tren. apply tren_ext. intros. apply r3_S. Qed.

Lemma s3_ups sg m : s3 (Syntax.ups sg) m = ups (ups (ups (s3 sg))) m.
Proof.
  destruct m as [|[|[|m]]]; try reflexivity. rewrite s3_SSS. cbn [ups].
  destruct (split3 m) as [n [->|[->| ->]]].
  - rewrite !s3_0. cbn [Syntax.ups ups]. unfold Syntax.wk. rewrite V_ren. apply shift3.
  - rewrite !s3_1. cbn [Syntax.ups ups]. unfold Syntax.wk. rewrite Cv_ren. apply shift3.
  - rewrite !s3_2. cbn [Syntax.ups ups]. unfold Syntax.wk. rewrite Ev_ren. apply shift3.
Qed.

Lemma tsubst_s3_ups sg X : tsubst (s3 (Syntax.ups sg)) X = tsubst (ups (ups (ups (s3 sg)))) X.
Proof. apply tsubst_ext. apply s3_ups. Qed.

Lemma Ev_subst t sg : Ev (subst sg t) = tsubst (s3 sg) (Ev t).
Proof.
  unfold Ev. rewrite E_subst, tren_tsubst, tsubst_tren. apply tsubst_ext. intros n.
  unfold eve. rewrite s3_2. reflexivity.
Qed.

Lemma s3_evc sg m : s3 sg (evc m) = tren evc (s2 sg m).
Proof.
  destruct (split2 m) as [n [->| ->]].
  - rewrite evc_even, s3_1, s2_even. reflexivity.
  - rewrite evc_odd, s3_2, s2_odd. symmetry. apply Cv_Ec.
Qed.

Lemma Cv_subst t sg : Cv (subst sg t) = tsubst (s3 sg) (Cv t).
Proof.
  unfold Cv. rewrite C_subst, tren_tsubst, tsubst_tren. apply tsubst_ext. intros m.
  symmetry. apply s3_evc.
Qed.

Lemma V_subst t : forall sg, V (subst sg t) = tsubst (s3 sg) (V t).
Proof.
  induction t; intros sg; kdestr; cbn [subst V];
    rewrite ?Ev_subst, ?Cv_subst, ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5;
    cbn [tsubst]; elsb; rewrite ?lbVc_sub, ?lbVe_sub, ?tsubst_s3_ups; try reflexivity.
  all: rewrite s3_0; reflexivity.
Qed.
