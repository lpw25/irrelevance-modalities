(** * [nfLx] normal forms are presupposition complete (obstruction O4, part 2).

    - [nfLp_ren], [neLp_ren], [ctyLp_ren]: renaming of [nfLp] derivations
      (as functions in [Type]).
    - [nctxLp_lookup]: the type of a variable has a [ctyLp] derivation,
      obtained from the context derivation by weakening.
    - [nfLx_to_nfLp]: an [nfLx] derivation in a context with an [nctxLp]
      derivation, at a type with an [nfLp] derivation, gives an [nfLp]
      derivation (and a neutral gives a [neLp] derivation, which carries
      its inferred type). No substitution lemma is needed: every instance
      type is already a premise of [nfLx], and every other type used is
      inside the derivation of the type of a premise.
    - [nctxLx_to_nctxLp], and the normalisation theorem for [nfLp]:
      [NormalisationLx_Lp] (from [NormalisationLx]) and
      [NormalisationLp_True]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRed NLRe CNf RDExist RDNfL RDNfLx
  RDNfLRen RDNfLMain2 RDNfLp.

Section Conv.
Variable irrP : Prop.

Notation nfLp := (nfLp irrP).
Notation neLp := (neLp irrP).
Notation ctyLp := (ctyLp irrP).
Notation nctxLp := (nctxLp irrP).

(** ** Renaming *)

Lemma cumL_ren G T A kn k D r : cumL G T A kn k -> wren D r G -> cumL D (ren r T) (ren r A) kn k.
Proof.
  intros [S [[j E] | (i & j' & Hij & E1 & E2)]] w.
  - split; [exact S | left; exists j; exact (ren_tyeq _ _ _ _ _ _ E w)].
  - split; [exact S | right; exists i, j'; split; [exact Hij | split]].
    + exact (ren_tyeq _ _ _ _ _ _ E1 w).
    + exact (ren_tyeq _ _ _ _ _ _ E2 w).
Qed.

Ltac mk_wrensp :=
  repeat match goal with
  | Hn : RDNfLp.nfLp _ (evar ?Y ?kY :: ?G) _ _ _, w : wren ?D ?r ?G |- _ =>
      lazymatch goal with
      | _ : wren _ (upr r) (evar Y kY :: G) |- _ => fail
      | _ => pose proof (wren_upw _ _ _ _ _ (nfLp_wf _ _ _ _ _ Hn) w)
      end
  | Hn : RDNfLp.nfLp _ (Jctx ?G ?A ?kA) _ _ _, w : wren ?D ?r ?G |- _ =>
      lazymatch goal with
      | _ : wren _ (upr_n 3 r) (Jctx G A kA) |- _ => fail
      | _ => pose proof (wren_Jctxw _ _ _ _ _ (nfLp_wf _ _ _ _ _ Hn) w)
      end
  end.

Ltac ren_goalp :=
  first
    [ assumption
    | apply baseL_ren; assumption
    | match goal with IH : forall D r, wren D r _ -> _ |- _ => eapply IH; eassumption end
    | match goal with
      | H : typ ?G _ _ _, w : wren ?D ?r ?G |- typ ?D _ _ _ =>
          let HH := fresh in pose proof (ren_typ _ _ _ _ _ _ H w) as HH; ren_rw_in HH; exact HH
      | H : tyeq ?G _ _ _, w : wren ?D ?r ?G |- tyeq ?D _ _ _ =>
          let HH := fresh in pose proof (ren_tyeq _ _ _ _ _ _ H w) as HH; ren_rw_in HH; exact HH
      | H : cumL ?G _ _ _ _, w : wren ?D ?r ?G |- cumL ?D _ _ _ _ => exact (cumL_ren _ _ _ _ _ _ _ H w)
      end
    | match goal with w : wren ?D _ _ |- wf ?D => exact (wren_wf _ _ _ w) end
    | match goal with w : wren _ _ _, L : lookup _ _ _ _ |- lookup _ _ _ _ => exact (proj1 (proj2 w) _ _ _ L) end ].

Ltac ren_one :=
  first
    [ solve [eapply nfLp_sort; ren_goalp] | solve [eapply nfLp_cpi; ren_goalp] | solve [eapply nfLp_csig; ren_goalp]
    | solve [eapply nfLp_csum; ren_goalp] | solve [eapply nfLp_cid; ren_goalp] | solve [eapply nfLp_cunit; ren_goalp]
    | solve [eapply nfLp_cempty; ren_goalp] | solve [eapply nfLp_cunitT; ren_goalp]
    | solve [eapply nfLp_cclosed; ren_goalp] | solve [eapply nfLp_lam; ren_goalp]
    | solve [eapply nfLp_pair; ren_goalp] | solve [eapply nfLp_starT; ren_goalp]
    | solve [eapply nfLp_star; ren_goalp] | solve [eapply nfLp_inl; ren_goalp]
    | solve [eapply nfLp_inr; ren_goalp] | solve [eapply nfLp_refl; ren_goalp]
    | solve [eapply nfLp_cbox; ren_goalp] | solve [eapply nfLp_ne; ren_goalp]
    | solve [eapply nfLp_prf; ren_goalp]
    | solve [eapply neLp_var; ren_goalp] | solve [eapply neLp_app; ren_goalp]
    | solve [eapply neLp_fst; ren_goalp] | solve [eapply neLp_snd; ren_goalp]
    | solve [eapply neLp_case; ren_goalp] | solve [eapply neLp_J; ren_goalp]
    | solve [eapply neLp_exfalso; ren_goalp] | solve [eapply neLp_letbox; ren_goalp]
    | solve [eapply cty_nf; ren_goalp] | solve [eapply cty_Jid; ren_goalp] ].

Let Pn G v A k (_ : nfLp G v A k) := forall D r, wren D r G -> nfLp D (ren r v) (ren r A) k.
Let Pe G n T k (_ : neLp G n T k) := forall D r, wren D r G -> neLp D (ren r n) (ren r T) k.
Let Pc G T k (_ : ctyLp G T k) := forall D r, wren D r G -> ctyLp D (ren r T) k.

Definition nfLp_ren : forall G v A k (d : nfLp G v A k), Pn G v A k d.
Proof.
  apply (nfLp_rectm irrP Pn Pe Pc); unfold Pn, Pe, Pc; intros; cbn [ren] in *; mk_wrensp; ren_one.
Qed.

Definition neLp_ren : forall G n T k (d : neLp G n T k), Pe G n T k d.
Proof.
  apply (neLp_rectm irrP Pn Pe Pc); unfold Pn, Pe, Pc; intros; cbn [ren] in *; mk_wrensp; ren_one.
Qed.

Definition ctyLp_ren : forall G T k (d : ctyLp G T k), Pc G T k d.
Proof.
  apply (ctyLp_rectm irrP Pn Pe Pc); unfold Pn, Pe, Pc; intros; cbn [ren] in *; mk_wrensp; ren_one.
Qed.

Definition nfLp_wk G B kB T k (d : nfLp G T (tsort k) (usort k)) (w : wf (evar B kB :: G)) :
  nfLp (evar B kB :: G) (wk T) (tsort k) (usort k) :=
  nfLp_ren G T (tsort k) (usort k) d (evar B kB :: G) S (wren_wk1 _ _ _ w).

Definition ctyLp_wk G B kB T k (d : ctyLp G T k) (w : wf (evar B kB :: G)) : ctyLp (evar B kB :: G) (wk T) k :=
  ctyLp_ren G T k d (evar B kB :: G) S (wren_wk1 _ _ _ w).

(** ** The types of variables *)

Lemma lookup_var_inv B kB G x T k : lookup (evar B kB :: G) x T k ->
  (x = 0 /\ T = wk B /\ k = kB) \/ (exists n T', x = S n /\ T = wk T' /\ lookup G n T' k).
Proof. intros L. inversion L; subst; [left; auto | right; eauto]. Qed.

Lemma nctxLp_lookup G (dG : nctxLp G) : forall x T k, lookup G x T k -> inhabited (ctyLp G T k).
Proof.
  induction dG as [| G A k0 dG IH dA | G A k0 dG IH dA wJ]; intros x T k L.
  - inversion L.
  - assert (w : wf (evar A k0 :: G)) by (apply wf_var; [exact (nctxLp_wf _ _ dG) | apply decode, (nfLp_typ _ _ _ _ _ dA)]).
    destruct (lookup_var_inv _ _ _ _ _ _ L) as [(-> & -> & ->) | (n & T' & -> & -> & L')].
    + exact (inhabits (cty_nf _ _ _ _ (nfLp_wk _ _ _ _ _ dA w))).
    + destruct (IH _ _ _ L') as [dT]. exact (inhabits (ctyLp_wk _ _ _ _ _ dT w)).
  - pose proof wJ as w3. unfold Jctx in w3.
    pose proof (proj1 (wf_inv_var _ _ _ w3)) as w2. pose proof (proj1 (wf_inv_var _ _ _ w2)) as w1.
    pose (dA1 := nfLp_wk _ _ _ _ _ dA w1). pose (dA2 := nfLp_wk _ _ _ _ _ dA1 w2).
    pose (dA3 := nfLp_wk _ _ _ _ _ dA2 w3).
    unfold Jctx in L.
    destruct (lookup_var_inv _ _ _ _ _ _ L) as [(-> & -> & ->) | (n & T' & -> & -> & L')].
    + cbn [wk ren]. constructor. apply cty_Jid; [exact dA3 | |].
      * apply look_there, look_there, look_here.
      * apply look_there, look_here.
    + destruct (lookup_var_inv _ _ _ _ _ _ L') as [(-> & -> & ->) | (n' & T'' & -> & -> & L'')].
      * exact (inhabits (cty_nf _ _ _ _ dA3)).
      * destruct (lookup_var_inv _ _ _ _ _ _ L'') as [(-> & -> & ->) | (n'' & T3 & -> & -> & L3)].
        -- exact (inhabits (cty_nf _ _ _ _ dA3)).
        -- destruct (IH _ _ _ L3) as [dT].
           exact (inhabits (ctyLp_wk _ _ _ _ _ (ctyLp_wk _ _ _ _ _ (ctyLp_wk _ _ _ _ _ dT w1) w2) w3)).
Qed.

(** ** From [nfLx] to [nfLp] *)

Definition SD {G} (dG : nctxLp G) k : nfLp G (tsort k) (tsort (usort k)) (usort (usort k)) :=
  sortd irrP G k (nctxLp_wf _ _ dG).

Theorem nfLx_to_nfLp :
  (forall G v A k, nfLx irrP G v A k ->
     forall dG : nctxLp G, nfLp G A (tsort k) (usort k) -> inhabited (nfLp G v A k)) /\
  (forall G n T k, neLx irrP G n T k -> forall dG : nctxLp G, inhabited (neLp G n T k)).
Proof.
  apply nfLx_ind2.
  - (* sort *) intros G k0 k' k l1 l2 t dG _. exact (inhabits (nfLp_sort _ G k0 k' k l1 l2 t)).
  - (* Π *) intros G k' k kA kB F B l1 l2 _ IHF _ IHB t dG _.
    destruct (IHF dG (SD dG _)) as [dF]. destruct (let c := (nctxLp_var _ _ _ _ dG dF) in IHB c (SD c _)) as [dB].
    exact (inhabits (nfLp_cpi _ _ _ _ _ _ _ _ l1 l2 dF dB t)).
  - (* Σ *) intros G k' k kA kB F B l1 l2 _ IHF _ IHB t dG _.
    destruct (IHF dG (SD dG _)) as [dF]. destruct (let c := (nctxLp_var _ _ _ _ dG dF) in IHB c (SD c _)) as [dB].
    exact (inhabits (nfLp_csig _ _ _ _ _ _ _ _ l1 l2 dF dB t)).
  - (* + *) intros G k' k k0 A1 A2 s l1 l2 _ IH1 _ IH2 t dG _.
    destruct (IH1 dG (SD dG _)) as [d1]. destruct (IH2 dG (SD dG _)) as [d2].
    exact (inhabits (nfLp_csum _ _ _ _ _ _ _ s l1 l2 d1 d2 t)).
  - (* Id *) intros G k' k kA A0 a b l1 l2 _ IHA _ IHa _ IHb t dG _.
    destruct (IHA dG (SD dG _)) as [dA]. destruct (IHa dG dA) as [da]. destruct (IHb dG dA) as [db].
    exact (inhabits (nfLp_cid _ _ _ _ _ _ _ _ l1 l2 dA da db t)).
  - intros G k' k l1 l2 t _ _. exact (inhabits (nfLp_cunit _ _ _ _ l1 l2 t)).
  - intros G k' k l1 l2 t _ _. exact (inhabits (nfLp_cempty _ _ _ _ l1 l2 t)).
  - intros G k' k l1 l2 t _ _. exact (inhabits (nfLp_cunitT _ _ _ _ l1 l2 t)).
  - (* ● *) intros G k' k k0 A0 l1 l2 _ IH t dG _.
    destruct (IH dG (SD dG _)) as [d0]. exact (inhabits (nfLp_cclosed _ _ _ _ _ _ l1 l2 d0 t)).
  - (* λ *) intros G k kA kB F B X b _ IHb t dG dP.
    destruct (inv_pi dP) as [[dF dB] _]. destruct (IHb (nctxLp_var _ _ _ _ dG dF) dB) as [db].
    exact (inhabits (nfLp_lam _ _ _ _ _ _ _ _ _ db t)).
  - (* pair *) intros G k kA kB F B a b TB _ IHa _ IHT e _ IHb t dG dS.
    destruct (inv_sig dS) as [[dF dB] _]. destruct (IHa dG dF) as [da]. destruct (IHT dG (SD dG _)) as [dT].
    destruct (IHb dG dT) as [db]. exact (inhabits (nfLp_pair _ _ _ _ _ _ _ _ _ _ da dT e db t)).
  - intros G k t _ _. exact (inhabits (nfLp_starT _ _ _ t)).
  - intros G k t _ _. exact (inhabits (nfLp_star _ _ _ t)).
  - (* inl *) intros G k k0 A1 A2 a _ IHa t dG dS.
    destruct (inv_sum dS) as [[d1 d2] _]. destruct (IHa dG d1) as [da].
    exact (inhabits (nfLp_inl _ _ _ _ _ _ _ da t)).
  - (* inr *) intros G k k0 A1 A2 b _ IHb t dG dS.
    destruct (inv_sum dS) as [[d1 d2] _]. destruct (IHb dG d2) as [db].
    exact (inhabits (nfLp_inr _ _ _ _ _ _ _ db t)).
  - (* refl *) intros G k kA A0 a b x _ IHx t dG dI.
    destruct (inv_id dI) as [[[dA _] _] _]. destruct (IHx dG dA) as [dx].
    exact (inhabits (nfLp_refl _ _ _ _ _ _ _ _ dx t)).
  - (* cbox *) intros G k k0 A0 a _ IHa t dG dC.
    destruct (inv_closed dC) as [dA _]. destruct (IHa dG dA) as [da].
    exact (inhabits (nfLp_cbox _ _ _ _ _ _ da t)).
  - (* the switch *) intros G n T kn A k _ IHn bA c t dG dA.
    destruct (IHn dG) as [dn]. exact (inhabits (nfLp_ne _ _ _ _ _ _ _ dn dA bA c t)).
  - (* proofs *) intros G t A i ty _ _. exact (inhabits (nfLp_prf _ _ _ _ i ty)).
  - (* variable *) intros G x T k w L dG.
    destruct (nctxLp_lookup G dG x T k L) as [dT]. exact (inhabits (neLp_var _ _ _ _ _ w L dT)).
  - (* app *) intros G kn kA kB n a F B TB _ IHn _ IHa _ IHT e t dG.
    destruct (IHn dG) as [dn]. destruct (cinv_pi (neLp_ty dn)) as [[dF dB] _].
    destruct (IHa dG dF) as [da]. destruct (IHT dG (SD dG _)) as [dT].
    exact (inhabits (neLp_app _ _ _ _ _ _ _ _ _ _ dn da dT e t)).
  - (* fst *) intros G kn kA kB n F B _ IHn t dG.
    destruct (IHn dG) as [dn]. destruct (cinv_sig (neLp_ty dn)) as [[dF dB] _].
    exact (inhabits (neLp_fst _ _ _ _ _ _ _ _ dn dF t)).
  - (* snd *) intros G kn kA kB n F B TB _ IHn _ IHT e t dG.
    destruct (IHn dG) as [dn]. destruct (IHT dG (SD dG _)) as [dT].
    exact (inhabits (neLp_snd _ _ _ _ _ _ _ _ _ dn dT e t)).
  - (* case *) intros G kn k kC A B C l r n TL TR TC _ IHn HC IHC _ IHTL eL _ IHl _ IHTR eR _ IHr _ IHTC eC t dG.
    destruct (IHn dG) as [dn]. destruct (cinv_sum (neLp_ty dn)) as [[dA dB] _].
    destruct (resum (neLp_ty dn) (wf_of_nfLx _ _ _ _ _ HC)) as [dS _].
    destruct (let c := (nctxLp_var _ _ _ _ dG dS) in IHC c (SD c _)) as [dC].
    destruct (let c := (nctxLp_var _ _ _ _ dG dA) in IHTL c (SD c _)) as [dTL].
    destruct (IHl (nctxLp_var _ _ _ _ dG dA) dTL) as [dl].
    destruct (let c := (nctxLp_var _ _ _ _ dG dB) in IHTR c (SD c _)) as [dTR].
    destruct (IHr (nctxLp_var _ _ _ _ dG dB) dTR) as [dr].
    destruct (IHTC dG (SD dG _)) as [dTC].
    exact (inhabits (neLp_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ dn dC dTL eL dl dTR eR dr dTC eC t)).
  - (* J *) intros G kn kA kB A B d a b e TD TR _ IHe HB IHB _ IHTD eD _ IHd _ IHTR eR t dG.
    destruct (IHe dG) as [de]. destruct (cinv_id (neLp_ty de)) as [dA _].
    destruct (let c := (nctxLp_J _ _ _ _ dG dA (wf_of_nfLx _ _ _ _ _ HB)) in IHB c (SD c _)) as [dB].
    destruct (let c := (nctxLp_var _ _ _ _ dG dA) in IHTD c (SD c _)) as [dTD].
    destruct (IHd (nctxLp_var _ _ _ _ dG dA) dTD) as [dd].
    destruct (IHTR dG (SD dG _)) as [dTR].
    exact (inhabits (neLp_J _ _ _ _ _ _ _ _ _ _ _ _ _ de dB dTD eD dd dTR eR t)).
  - (* exfalso *) intros G k B a _ IHa _ IHB t dG.
    destruct (IHa dG (emptyd _ _ (nctxLp_wf _ _ dG))) as [da]. destruct (IHB dG (SD dG _)) as [dB].
    exact (inhabits (neLp_exfalso _ _ _ _ _ da dB t)).
  - (* letbox *) intros G kn kA A B a b TB TR _ IHa HB IHB _ IHTB eB _ IHb _ IHTR eR t dG.
    destruct (IHa dG) as [da]. destruct (cinv_closed (neLp_ty da)) as [dA _].
    destruct (reclosed (neLp_ty da) (wf_of_nfLx _ _ _ _ _ HB)) as [dC _].
    destruct (let c := (nctxLp_var _ _ _ _ dG dC) in IHB c (SD c _)) as [dB].
    destruct (let c := (nctxLp_var _ _ _ _ dG dA) in IHTB c (SD c _)) as [dTB].
    destruct (IHb (nctxLp_var _ _ _ _ dG dA) dTB) as [db].
    destruct (IHTR dG (SD dG _)) as [dTR].
    exact (inhabits (neLp_letbox _ _ _ _ _ _ _ _ _ _ da dB dTB eB db dTR eR t)).
Qed.

Lemma nfLx_to_nfLp_ty G A k (dG : nctxLp G) : nfLx irrP G A (tsort k) (usort k) ->
  inhabited (nfLp G A (tsort k) (usort k)).
Proof. intros H. exact (proj1 nfLx_to_nfLp _ _ _ _ H dG (SD dG _)). Qed.

Theorem nctxLx_to_nctxLp G : nctxLx irrP G -> inhabited (nctxLp G).
Proof.
  induction 1 as [| G A k nG IH mA nA]; [exact (inhabits (nctxLp_nil _)) |].
  destruct IH as [dG]. destruct (nfLx_to_nfLp_ty G A k dG nA) as [dA].
  exact (inhabits (nctxLp_var _ _ _ _ dG dA)).
Qed.

(** ** Normalisation into presupposition-complete normal forms *)

Definition NormalisationLp : Prop :=
  forall G t A k, nctxLx irrP G -> ~ haspred G -> mlttS t -> mlttS A -> nfLx irrP G A (tsort k) (usort k) ->
    typ G t A k ->
    exists v, mlttS v /\ tmeq G t v A k /\ nfLx irrP G v A k /\
      inhabited (nctxLp G * nfLp G A (tsort k) (usort k) * nfLp G v A k)%type.

Theorem NormalisationLx_Lp : NormalisationLx irrP -> NormalisationLp.
Proof.
  intros N G t A k nG Hn mt mA nA Ht.
  destruct (N G t A k nG Hn mt mA nA Ht) as (v & nv & mv & E).
  destruct (nctxLx_to_nctxLp G nG) as [dG]. destruct (nfLx_to_nfLp_ty G A k dG nA) as [dA].
  destruct (proj1 nfLx_to_nfLp _ _ _ _ nv dG dA) as [dv].
  exists v. split; [exact mv | split; [exact E | split; [exact nv | exact (inhabits (dG, dA, dv))]]].
Qed.

End Conv.

Theorem NormalisationLp_True : NormalisationLp True.
Proof. exact (NormalisationLx_Lp True NormalisationLx_True). Qed.

Print Assumptions NormalisationLp_True.
