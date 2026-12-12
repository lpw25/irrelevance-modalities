(** * D4: head expansion of a stuck [unpack] of a [Π]-code, unconditional.

    [RDHeadExp.unpack_pi_expand] proves

    [unpack s as [i]x in Π(y : D).E
       ≡ Π(y : unpack s as [i]x in D). (unpack s as [i]x in λy.E) y]

    from the constancy of the body *componentwise* (hypotheses [cD] and
    [cE]: [D] and [E] constant in the index [i] under [🔒♯, ¶]). The
    typing rule of [unpack] gives only the constancy of the whole body
    [Π(y : D).E]. This file closes that gap: under [¶], [Π]-codes are
    injective (layer C, [pi_inj_c]), so the constancy of the [Π]-code
    gives the constancy of its components ([pi_cst_split]). The result
    [unpack_pi_expand_typed] needs only the typing of the [unpack]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NDecl NLift NRed Presup DeclAdm
  CNf CNfRen CComplete CNfSoundMain RDN0Inj RDNfLRel2 RDHeadExp.

(** ** Injectivity of [Π]-codes where [¶] holds *)
Theorem pi_inj_c G kD kE D E D' E' kU : haspred G ->
  tmeq G (tpi kD kE D E) (tpi kD kE D' E') (tsort kU) (usort kU) ->
  tmeq G D D' (tsort kD) (usort kD) /\ tmeq (evar D kD :: G) E E' (tsort kE) (usort kE).
Proof.
  intros Hp Eq.
  destruct (comps_pi _ _ _ _ _ _ (decode _ _ _ (tmeq_typ_l _ _ _ _ _ Eq))) as [TD TE].
  destruct (comps_pi _ _ _ _ _ _ (decode _ _ _ (tmeq_typ_r _ _ _ _ _ Eq))) as [TD' TE'].
  destruct (complete_c _ _ _ _ _ Hp Eq) as (v & N1 & N2).
  apply nfC_code_inv in N1; [| exact Logic.I | exact Logic.I].
  apply nfC_code_inv in N2; [| exact Logic.I | exact Logic.I].
  destruct (nfcC_pi_inv _ _ _ _ _ _ _ N1) as (vF & vB & -> & NF & NB).
  destruct (nfcC_pi_inv _ _ _ _ _ _ _ N2) as (vF' & vB' & Ev & NF' & NB').
  injection Ev as <- <-.
  pose proof (nfC_sound' _ _ _ _ _ _ Hp NF NF') as ED. split; [exact ED |].
  pose proof (nfC_ctx _ _ _ _ _ _ _ _ NB' Hp (decode _ _ _ TD) (tyeq_decode _ _ _ _ ED)) as NB''.
  exact (nfC_sound' _ _ _ _ _ _ (hp_var _ _ _ Hp) NB NB'').
Qed.

(** ** The constancy of a [Π]-body splits into its components *)
Section Split.
Variables (G : ctx) (A B D E : tm) (kA k kD kE : kind).
Let Gc := erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G.

Lemma pi_cst_split :
  tmeq Gc (ren (upr S) (tpi kD kE D E)) (ren (upr (upr S)) (tpi kD kE D E)) (tsort (kpi kD kE)) (usort (kpi kD kE)) ->
  tmeq Gc (ren (upr S) D) (ren (upr (upr S)) D) (tsort kD) (usort kD) /\
  tmeq (evar (ren (upr S) D) kD :: Gc) (ren (upr (upr S)) E) (ren (upr (upr (upr S))) E) (tsort kE) (usort kE).
Proof.
  intros H. cbn [ren] in H. exact (pi_inj_c _ _ _ _ _ _ _ _ (hp_here _) H).
Qed.
End Split.

(** ** Head expansion from the typing of the [unpack] alone *)

(** The premises of [ty_unpack] at the motive [𝕋] and the body
    [Π(y : D).E] give those of [RDHeadExp.unpack_pi_expand]. *)
Theorem unpack_pi_expand_typed G A B D E s kA k kD kE :
  isty G A kA -> isty (evar A kA :: G) B k ->
  tyeq (erestr :: elock Msharp :: evar (wk A) kA :: evar A kA :: G) (wk B) (ren (upr S) B) k ->
  typ G s (texists kA k A B) (kpi kA k) ->
  typ (evar B k :: evar A kA :: G) (tpi kD kE D E) (tsort (kpi kD kE)) (usort (kpi kD kE)) ->
  tmeq (erestr :: elock Msharp :: evar (wk B) k :: evar (wk A) kA :: evar A kA :: G)
    (ren (upr S) (tpi kD kE D E)) (ren (upr (upr S)) (tpi kD kE D E)) (tsort (kpi kD kE)) (usort (kpi kD kE)) ->
  tmeq G (tunpack kA k (usort (kpi kD kE)) A B (tsort (kpi kD kE)) (tpi kD kE D E) s)
    (tpi kD kE (tunpack kA k (usort kD) A B (tsort kD) D s)
       (tapp (usort kE) (wk (tunpack kA k (kpi kD (usort kE)) A B (CF A B D kA k kD kE) (cF D E kE) s)) (tvar 0)))
    (tsort (kpi kD kE)) (usort (kpi kD kE)).
Proof.
  intros HA HB Hc Hs Hb Hcb.
  destruct (comps_pi _ _ _ _ _ _ (decode _ _ _ Hb)) as [HD HE].
  destruct (pi_cst_split _ _ _ _ _ _ _ _ _ Hcb) as [cD cE].
  exact (unpack_pi_expand G A B D E s kA k kD kE HA HB Hc Hs HD HE cD cE).
Qed.
