(** * Phase c: inversion of packs.

    A pack for a type whose weak-head normal form is a given former is
    equivalent to the pack of that former. *)

From Coq Require Import List Arith Lia Setoid Morphisms.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLRe NNfE
  MLReProps CTy CNf CLR CLRProps.

Ltac inv_start X :=
  let P0 := fresh "P0" in let X0 := fresh "X0" in let E0 := fresh "E0" in
  destruct (LRC_LRC0 _ _ _ _ X) as [P0 [X0 E0]];
  inversion X0; subst; killC; try (same_whnfC; subst; killC).

Tactic Notation "inv_fin" int_or_var(n) :=
  intros ? ?; match goal with X : LRC _ _ _ _ |- _ => inv_start X end;
  do n eexists; repeat match goal with |- _ /\ _ => split end;
  [eassumption .. | apply PackEq_sym2; eassumption].

Section Inv.
  Variables (G : ctx) (A : tm) (k : kind) (P : Pack) (X : LRC G A k P).

  Lemma inv_piC kA kB F B : notP k -> redTy G A (tpi kA kB F B) k ->
    exists PF PG,
      (forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w)) /\
      (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) B) a) kB (PG D r w a h)) /\
      (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
         pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) B) b)) /\
      PackEq P (mkPack (fun C => binderEqC G A k PF PG C (tpi kA kB))
                       (funTmC G A k PF PG (tapp kB) B kB False) (funTmEqC G A k PF PG (tapp kB) B kB False)).
  Proof. inv_fin 2. Qed.

  Lemma inv_fallC kA kB F B : notP k -> redTy G A (tfall kA kB F B) k ->
    exists PF PG,
      (forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w)) /\
      (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) B) a) kB (PG D r w a h)) /\
      (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
         pEq (PG D r w a ha) (inst1 (ren (upr r) B) b)) /\
      PackEq P (mkPack (fun C => binderEqC G A k PF PG C (tfall kA kB))
                       (funTmC G A k PF PG (tinst kB) B kB True)
                       (funTmEqC G A k PF PG (tinst kB) B kB True)).
  Proof. inv_fin 2. Qed.

  Lemma inv_existsC kA kB F B : notP k -> redTy G A (texists kA kB F B) k ->
    exists PF PG,
      (forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w)) /\
      (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) B) a) kB (PG D r w a h)) /\
      (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
         pEq (PG D r w a ha) (inst1 (ren (upr r) B) b)) /\
      PackEq P (mkPack (fun C => binderEqC G A k PF PG C (texists kA kB))
                       (exTmC G A k PF PG kA kB) (exTmEqC G A k PF PG kA kB)).
  Proof. inv_fin 2. Qed.

  Lemma inv_sigC kA kB F B : notP k -> redTy G A (tsig kA kB F B) k ->
    exists PF PG,
      (forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w)) /\
      (forall D r (w : wren D r G) a (h : pTm (PF D r w) a), LRC D (inst1 (ren (upr r) B) a) kB (PG D r w a h)) /\
      (forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
         pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) B) b)) /\
      PackEq P (mkPack (fun C => binderEqC G A k PF PG C (tsig kA kB))
                       (sigTmC G A k PF PG B kB kA F) (sigTmEqC G A k PF PG B kB kA F)).
  Proof. inv_fin 2. Qed.

  Lemma inv_sumC k0 A1 A2 : notP k -> redTy G A (tsum k0 A1 A2) k ->
    exists P1 P2, LRC G A1 k0 P1 /\ LRC G A2 k0 P2 /\ PackEq P (sumPackC G A k P1 k0 P2 A1 A2).
  Proof. inv_fin 2. Qed.

  Lemma inv_idC kA A0 a b : notP k -> redTy G A (tid kA A0 a b) k ->
    exists PA, LRC G A0 kA PA /\ PackEq P (idPackC G A k PA kA A0 a b).
  Proof. inv_fin 1. Qed.

  Lemma inv_opencC k0 A0 : notP k -> redTy G A (topen Pc k0 A0) k ->
    exists PA, LRC G A0 k0 PA /\ PackEq P (opencPackC G A k PA k0 A0).
  Proof. inv_fin 1. Qed.

  Lemma inv_openeC k0 A0 : notP k -> redTy G A (topen Pe k0 A0) k -> PackEq P (openePackC G A k A0 k0).
  Proof. inv_fin 0. Qed.

  Lemma inv_closedC k0 A0 : notP k -> redTy G A (tclosed Pe k0 A0) k ->
    exists PA, LRC G A0 k0 PA /\ PackEq P (closedPackC G A k PA k0 A0).
  Proof. inv_fin 1. Qed.

  Lemma inv_flatC k0 A0 : notP k -> redTy G A (tflat k0 A0) k ->
    exists PA, LRC (elock Mflat :: G) A0 k0 PA /\ PackEq P (flatPackC G A k PA k0 A0).
  Proof. inv_fin 1. Qed.

  Lemma inv_sharpC k0 A0 : notP k -> redTy G A (tsharp k0 A0) k ->
    exists PA, LRC G A0 k0 PA /\ PackEq P (sharpPackC G A k PA k0 A0).
  Proof. inv_fin 1. Qed.

  Lemma inv_UC k' : notP k -> redTy G A (tsort k') k -> PackEq P (uPackC G A k k').
  Proof. inv_fin 0. Qed.

  Lemma inv_unitC : notP k -> redTy G A tunitT k -> PackEq P (unitPackC G A k).
  Proof. inv_fin 0. Qed.

  Lemma inv_propC : k = kP -> PackEq P (propPack G A kP).
  Proof. intros ->. inv_start X; try (destruct n). apply PackEq_sym2. exact E0. Qed.
End Inv.
