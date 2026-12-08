(** * Fundamental lemma, layer e: helpers and structural rules. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NTyping NSubst NRen NRed NDecl NLift NLRe NLReProps NLReWk
  NLReRefl NLReConv NLReReflect NLReAnti NLReLevel NLReCumul NValid.

(** ** Substitution algebra *)

Lemma subst_scons a s t : subst (scons a s) t = inst1 (subst (ups s) t) a.
Proof.
  unfold inst1. rewrite subst_subst. apply subst_ext. intros [|n]; cbn; [reflexivity|].
  unfold wk. rewrite subst_ren. symmetry. apply subst_var_id. reflexivity.
Qed.

Lemma subst_wk1 s t : subst s (wk t) = subst (shift s) t.
Proof. unfold wk. rewrite subst_ren. reflexivity. Qed.

Lemma subst_inst1' s t a : subst s (inst1 t a) = subst (scons (subst s a) s) t.
Proof. rewrite subst_inst1, subst_scons. reflexivity. Qed.

Lemma shift_scons a s : shift (scons a s) = s.
Proof. reflexivity. Qed.

(** ** Extending a substitution *)

Lemma VSubEq_ext D s s' G A k a a' P P' :
  VSubEq D s s' G -> LRl (rank k) D (subst s A) k P -> LRl (rank k) D (subst s' A) k P' ->
  pEq P (subst s' A) -> pTmEq P a a' -> VSubEq D (scons a s) (scons a' s') (evar A k :: G).
Proof. intros V X X' E H. cbn. split; [exact V|]. exists P, P'. repeat split; assumption. Qed.

(** ** Packs at the same type are interchangeable *)

Lemma pEq_irr l G A k P Q B : LRl l G A k P -> LRl l G A k Q -> pEq P B -> pEq Q B.
Proof. intros X Y E. apply (LRl_irrel _ _ _ _ _ _ X Y). exact E. Qed.

Lemma pTm_irr l G A k P Q t : LRl l G A k P -> LRl l G A k Q -> pTm P t -> pTm Q t.
Proof. intros X Y E. apply (LRl_irrel _ _ _ _ _ _ X Y). exact E. Qed.

Lemma pTmEq_irr l G A k P Q t u : LRl l G A k P -> LRl l G A k Q -> pTmEq P t u -> pTmEq Q t u.
Proof. intros X Y E. apply (LRl_irrel _ _ _ _ _ _ X Y). exact E. Qed.

(** Transport along reducible type equality. *)
Lemma pTmEq_conv l G A B k P Q t u : LRl l G A k P -> LRl l G B k Q -> pEq P B -> pTmEq P t u -> pTmEq Q t u.
Proof. intros X Y E H. apply (LRl_conv _ _ _ _ _ _ _ X Y E). exact H. Qed.

Lemma pEq_conv l G A B C k P Q : LRl l G A k P -> LRl l G B k Q -> pEq P B -> pEq P C -> pEq Q C.
Proof. intros X Y E H. apply (LRl_conv _ _ _ _ _ _ _ X Y E). exact H. Qed.

(* degho-done *)
