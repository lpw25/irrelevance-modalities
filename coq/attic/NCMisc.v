(** * Fundamental lemma at phase c: units, exfalso, restrictions, substitution. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NCode NLRe NLReProps NLReWk
  NLReConv NLReLevel NValid NFund0 NFund1 NFund3 NFundMain NEInv
  NLRg NLRgProps NLRgWk NLRgRefl NLRgConv NLRgReflect NLRgAnti NLRgLevel NLRgCumul NLRgPack NLRgSum
  NCValid NCFund1 NCAux.

Lemma v_exfalso G a B k : typ G a tempty kP -> isty G B k -> VT G (texfalso k B a) B k.
Proof.
  intros Ha HB. apply v_neutral; [exact (ty_exfalso _ _ _ _ Ha HB)|].
  intros s. split; [exact I | intros []].
Qed.

Lemma v_starT G : wf G -> VT G tstarT tunitT (kT 0).
Proof.
  intros HG. vstart. cbn [subst].
  assert (Hi : isty D tunitT (kT 0)) by exact (decode _ _ _ (ty_unitTform _ Hw)).
  pose proof (ty_starT _ Hw) as T.
  assert (X : L (rank (kT 0)) D tunitT (kT 0) (unitPackg phc D tunitT (kT 0))).
  { apply LRgl_recg. apply LRgunit; [exact Hw | exact Hp | exact I | apply redTy_refl_g, Hi | apply kle_refl]. }
  exists (unitPackg phc D tunitT (kT 0)). split; [exact X|]. cbn. splits; [exact T | exact T | apply eq_refl'; exact T |].
  intros _. split; exists tstarT; split; first [apply redTm0_refl; exact T | exact I].
Qed.

Lemma v_wkr G P t A k : VT G t A k -> VT (erestr P :: G) t A k.
Proof. intros Vt. vstart. destruct V as [V _]. exact (Vt D s s' Hw Hp V). Qed.

Lemma v_discharge G P t A k : VT (erestr P :: G) t A k -> VT G t A k.
Proof. intros Vt. vstart. apply Vt; try assumption. split; [exact V | apply haspred_any_g; exact Hp]. Qed.

Lemma v_subst G A k t B k' a : typ G a A k -> VT (evar A k :: G) t B k' -> VT G a A k ->
  VT G (inst1 t a) (inst1 B a) k'.
Proof.
  intros Ta Vt Va. vstart. rewrite !subst_inst1'.
  destruct (Va D s s' Hw Hp V) as [P (X & H)].
  exact (Vt D _ _ Hw Hp (VS_ext _ _ _ _ _ _ _ _ _ V X H)).
Qed.
