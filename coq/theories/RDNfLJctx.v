(** * Conversion of the context of the motive of [J], and substitutions. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp Presup CTy.

Lemma ren_upr3_id t : ren (upr (upr (upr (fun n => n)))) t = t.
Proof. rewrite (ren_ext t _ (fun n => n)); [apply ren_id | intros [|[|[|n]]]; reflexivity]. Qed.

Lemma ren_upr2_id t : ren (upr (upr (fun n => n))) t = t.
Proof. rewrite (ren_ext t _ (fun n => n)); [apply ren_id | intros [|[|n]]; reflexivity]. Qed.

Lemma Jconv D A A' kA : tmeq D A' A (tsort kA) (usort kA) ->
  wrenc (Jctx D A' kA) (upr (upr (upr (fun n => n)))) (Jctx D A kA).
Proof.
  intros E. pose proof (decode _ _ _ (tmeq_typ_l _ _ _ _ _ E)) as iA'.
  pose proof (isty_wf _ _ _ iA') as w.
  pose proof (wrenc_ext A A' kA D D (fun n => n) (wrenc_id _ w) iA' ltac:(rewrite ren_id; exact (tyeq_decode _ _ _ _ E))) as w1.
  pose proof (isty_wk _ _ _ _ _ iA' iA') as iwA'.
  assert (E1 : tyeq (evar A' kA :: D) (wk A') (ren (upr (fun n => n)) (wk A)) kA).
  { rewrite ren_upr_id'. exact (tyeq_wk _ _ _ _ _ _ (tyeq_decode _ _ _ _ E) iA'). }
  pose proof (wrenc_ext _ _ _ _ _ _ w1 iwA' E1) as w2.
  pose proof (isty_wk _ _ _ _ _ iwA' iwA') as iwwA'.
  assert (wf2 : wf (evar (wk A') kA :: evar A' kA :: D)) by (apply wf_var; [apply wf_var; assumption | exact iwA']).
  assert (T1 : typ (evar (wk A') kA :: evar A' kA :: D) (tvar 1) (wk (wk A')) kA).
  { apply ty_var; [exact wf2 | apply look_there, look_here]. }
  assert (T0 : typ (evar (wk A') kA :: evar A' kA :: D) (tvar 0) (wk (wk A')) kA).
  { apply ty_var; [exact wf2 | apply look_here]. }
  pose proof (isty_id_c _ _ _ _ _ iwwA' T1 T0) as iI'.
  assert (E2 : tyeq (evar (wk A') kA :: evar A' kA :: D) (tid kA (wk (wk A')) (tvar 1) (tvar 0))
                 (ren (upr (upr (fun n => n))) (tid kA (wk (wk A)) (tvar 1) (tvar 0))) (kT (lvl kA))).
  { rewrite ren_upr2_id. apply tyeq_decode, cong_id; [| apply eq_refl', T1 | apply eq_refl', T0].
    pose proof (eq_wk _ _ _ _ _ _ _ E iA') as E'. pose proof (eq_wk _ _ _ _ _ _ _ E' iwA') as E''. exact E''. }
  exact (wrenc_ext _ _ _ _ _ _ w2 iI' E2).
Qed.

Lemma Jconv_tyeq D A A' kA B B' k : tmeq D A' A (tsort kA) (usort kA) -> tyeq (Jctx D A kA) B B' k ->
  tyeq (Jctx D A' kA) B B' k.
Proof. intros E H. pose proof (renc_tyeq _ _ _ _ _ _ H (Jconv _ _ _ _ E)) as X. rewrite !ren_upr3_id in X. exact X. Qed.

Lemma Jconv_typ D A A' kA t T k : tmeq D A' A (tsort kA) (usort kA) -> typ (Jctx D A kA) t T k ->
  typ (Jctx D A' kA) t T k.
Proof. intros E H. pose proof (renc_typ _ _ _ _ _ _ H (Jconv _ _ _ _ E)) as X. rewrite !ren_upr3_id in X. exact X. Qed.

Lemma wsub_renc D s G D' r : wsub D s G -> wrenc D' r D -> wsub D' (fun x => ren r (s x)) G.
Proof.
  intros (Hwf & Hl & Hp & Hc) w. pose proof w as (Hwf' & Hl' & Hp' & Hc').
  split; [exact Hwf' | split; [| split]].
  - intros n A k L. rewrite <- ren_subst. exact (renc_typ _ _ _ _ _ _ (Hl _ _ _ L) w).
  - intros h. exact (Hp' (Hp h)).
  - intros n A k L. rewrite <- ren_subst. exact (renc_typ _ _ _ _ _ _ (Hc _ _ _ L) (wrenc_lock _ _ _ _ w)).
Qed.

Lemma wsub_ext D s s' G : wsub D s G -> (forall x, s x = s' x) -> wsub D s' G.
Proof.
  intros (h1 & h2 & h3 & h4) E. split; [exact h1 | split; [| split; [exact h3 |]]].
  - intros x A k L. rewrite <- E, <- (subst_ext A s s' E). apply h2, L.
  - intros x A k L. rewrite <- E, <- (subst_ext A s s' E). apply h4, L.
Qed.

Print Assumptions Jconv.
