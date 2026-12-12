(** * The measure of the coherence tower (obstruction O4, part 3).

    [notes/tower.md] §8: the tower recurses on [(D, k)] lexicographically,
    where [D] is the size of a presupposition-complete derivation. Here:

    - [TJ]: the judgements the tower is called on, with their
      derivations: checking [Jc] ([v ⇐ A], with derivations of the
      context, of [A] and of [v]), inference [Ji] ([n ⇒ T], with the
      context; [T]'s derivation is inside [n]'s), and type [Jt]
      ([T ⇐ U], with the context and a [ctyLp] derivation of [T]).
    - [Dm]: the measure [D] of one corner.
    - [children]: every call that [fund^k] makes, one step down, on a
      corner (the cases of §6), including the calls that the [σ^k] cells
      of an elimination make on the substituted family and on its
      instance type (§7, the non-hereditary part).
    - [children_lt] (facts (a), (b), (c) at once): every child has a
      strictly smaller [Dm]. Named instances: [switch_lt] (a),
      [lam_lt]/[pi_lt] (b, samples), [app_sigma_lt], [J_sigma_lt] (c).
    - [step_wf]: [D] alone is well founded on [children];
      [tcall_wf]: the lexicographic recursion on [(D, k)], with switches
      raising [k] and degenerate cubes lowering it, is well founded.

    The cube measure is the maximum over corners; since every corner's
    child is smaller than that corner, the maximum decreases too. *)

From Coq Require Import List Arith Lia Wellfounded.
Import ListNotations.
From IGTT Require Import Syntax Typing NLRe CNf RDNfL RDNfLx RDNfLp.

Section Measure.
Variable irrP : Prop.

Notation nfLp := (nfLp irrP).
Notation neLp := (neLp irrP).
Notation ctyLp := (ctyLp irrP).
Notation nctxLp := (nctxLp irrP).

Inductive TJ : Type :=
| Jc G v A k (dG : nctxLp G) (dA : nfLp G A (tsort k) (usort k)) (dv : nfLp G v A k)
| Ji G n T k (dG : nctxLp G) (dn : neLp G n T k)
| Jt G T k (dG : nctxLp G) (dT : ctyLp G T k).

Arguments Jc {G v A k} dG dA dv.
Arguments Ji {G n T k} dG dn.
Arguments Jt {G T k} dG dT.

Definition Dm (j : TJ) : nat :=
  match j with
  | Jc dG dA dv => sz_nf dv + sz_nf dA + sz_ctx dG
  | Ji dG dn => sz_ne dn + sz_ctx dG
  | Jt dG dT => S (sz_cty dT + sz_ctx dG)
  end.

Definition ext {G A k} (dG : nctxLp G) (dA : nfLp G A (tsort k) (usort k)) : nctxLp (evar A k :: G) :=
  nctxLp_var irrP G A k dG dA.

Definition ty {G T k} (d : nfLp G T (tsort k) (usort k)) : ctyLp G T k := cty_nf irrP G T k d.

(** ** The calls of [fund^k], one step down *)

Definition nf_children {G v A k} (dv : nfLp G v A k) : nctxLp G -> nfLp G A (tsort k) (usort k) -> list TJ :=
  match dv in RDNfLp.nfLp _ G v A k return nctxLp G -> nfLp G A (tsort k) (usort k) -> list TJ with
  | nfLp_sort _ _ _ _ _ _ _ _ => fun _ _ => []
  | nfLp_cpi _ _ _ _ _ _ _ _ _ _ dF dB _ => fun dG _ => [Jt dG (ty dF); Jt (ext dG dF) (ty dB)]
  | nfLp_csig _ _ _ _ _ _ _ _ _ _ dF dB _ => fun dG _ => [Jt dG (ty dF); Jt (ext dG dF) (ty dB)]
  | nfLp_csum _ _ _ _ _ _ _ _ _ _ d1 d2 _ => fun dG _ => [Jt dG (ty d1); Jt dG (ty d2)]
  | nfLp_cid _ _ _ _ _ _ _ _ _ _ d0 da db _ => fun dG _ => [Jt dG (ty d0); Jc dG d0 da; Jc dG d0 db]
  | nfLp_cunit _ _ _ _ _ _ _ => fun _ _ => []
  | nfLp_cempty _ _ _ _ _ _ _ => fun _ _ => []
  | nfLp_cunitT _ _ _ _ _ _ _ => fun _ _ => []
  | nfLp_cclosed _ _ _ _ _ _ _ _ d0 _ => fun dG _ => [Jt dG (ty d0)]
  | nfLp_lam _ _ _ _ _ _ _ _ _ db _ => fun dG dP =>
      let p := projT1 (inv_pi dP) in [Jc (ext dG (fst p)) (snd p) db]
  | nfLp_pair _ _ _ _ _ _ _ _ _ _ da dT _ db _ => fun dG dS =>
      [Jc dG (fst (projT1 (inv_sig dS))) da; Jt dG (ty dT); Jc dG dT db]
  | nfLp_starT _ _ _ _ => fun _ _ => []
  | nfLp_star _ _ _ _ => fun _ _ => []
  | nfLp_inl _ _ _ _ _ _ _ da _ => fun dG dS => [Jc dG (fst (projT1 (inv_sum dS))) da]
  | nfLp_inr _ _ _ _ _ _ _ db _ => fun dG dS => [Jc dG (snd (projT1 (inv_sum dS))) db]
  | nfLp_refl _ _ _ _ _ _ _ _ dx _ => fun dG dI => [Jc dG (fst (fst (projT1 (inv_id dI)))) dx]
  | nfLp_cbox _ _ _ _ _ _ da _ => fun dG dC => [Jc dG (projT1 (inv_closed dC)) da]
  (* the switch: the neutral, and the two corners of the new cube [Z] *)
  | nfLp_ne _ _ _ _ _ _ _ dn dA _ _ _ => fun dG _ => [Ji dG dn; Jt dG (neLp_ty dn); Jt dG (ty dA)]
  | nfLp_prf _ _ _ _ _ _ => fun _ _ => []
  end.

Definition ne_children {G n T k} (dn : neLp G n T k) : nctxLp G -> list TJ :=
  match dn in RDNfLp.neLp _ G n T k return nctxLp G -> list TJ with
  | neLp_var _ _ _ _ _ _ _ _ => fun _ => []
  (* application: the head, the argument, and the calls of [σ^k(B; a)]:
     the family [B] (in [Γ, x : F]) and the instance type [TB = nf B[a]] *)
  | neLp_app _ _ _ _ _ _ _ _ _ _ dn da dT _ _ => fun dG =>
      let p := projT1 (cinv_pi (neLp_ty dn)) in
      [Ji dG dn; Jc dG (fst p) da; Jt (ext dG (fst p)) (ty (snd p)); Jt dG (ty dT)]
  | neLp_fst _ _ _ _ _ _ _ _ dn dF _ => fun dG => [Ji dG dn; Jt dG (ty dF)]
  | neLp_snd _ _ _ _ _ _ _ _ _ dn dT _ _ => fun dG =>
      let p := projT1 (cinv_sig (neLp_ty dn)) in
      [Ji dG dn; Jt (ext dG (fst p)) (ty (snd p)); Jt dG (ty dT)]
  | neLp_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ dn dC dTL _ dl dTR _ dr dTC _ _ => fun dG =>
      let s := neLp_ty dn in
      let p := projT1 (cinv_sum s) in
      let dS := projT1 (resum s (nfLp_wf _ _ _ _ _ dC)) in
      [Ji dG dn; Jt (ext dG dS) (ty dC);
       Jt (ext dG (fst p)) (ty dTL); Jc (ext dG (fst p)) dTL dl;
       Jt (ext dG (snd p)) (ty dTR); Jc (ext dG (snd p)) dTR dr; Jt dG (ty dTC)]
  | neLp_J _ _ _ _ _ _ _ _ _ _ _ _ _ de dB dTD _ dd dTR _ _ => fun dG =>
      let dA := projT1 (cinv_id (neLp_ty de)) in
      [Ji dG de; Jt (nctxLp_J irrP _ _ _ dG dA (nfLp_wf _ _ _ _ _ dB)) (ty dB);
       Jt (ext dG dA) (ty dTD); Jc (ext dG dA) dTD dd; Jt dG (ty dTR)]
  | neLp_exfalso _ _ _ _ _ da dB _ => fun dG => [Jc dG (emptyd irrP _ (nfLp_wf _ _ _ _ _ da)) da; Jt dG (ty dB)]
  | neLp_letbox _ _ _ _ _ _ _ _ _ _ da dB dTB _ db dTR _ _ => fun dG =>
      let s := neLp_ty da in
      let dA := projT1 (cinv_closed s) in
      let dC := projT1 (reclosed s (nfLp_wf _ _ _ _ _ dB)) in
      [Ji dG da; Jt (ext dG dC) (ty dB); Jt (ext dG dA) (ty dTB); Jc (ext dG dA) dTB db; Jt dG (ty dTR)]
  end.

(** A type judgement [T ⇐ U] is the checking judgement of the code [T]
    against the universe, whose (canonical) derivation [sortd] has size 1;
    the path type of a [J] motive calls only the code [X]. *)
Definition cty_children {G T k} (dT : ctyLp G T k) : nctxLp G -> list TJ :=
  match dT in RDNfLp.ctyLp _ G T k return nctxLp G -> list TJ with
  | cty_nf _ _ _ _ d => fun dG => nf_children d dG (sortd irrP _ _ (nctxLp_wf _ _ dG))
  | cty_Jid _ _ _ _ _ _ dX _ _ => fun dG => [Jt dG (ty dX)]
  end.

Definition children (j : TJ) : list TJ :=
  match j with
  | Jc dG dA dv => nf_children dv dG dA
  | Ji dG dn => ne_children dn dG
  | Jt dG dT => cty_children dT dG
  end.

Definition step (c p : TJ) : Prop := In c (children p).

(** ** Every call is strictly smaller *)

Ltac pos_all :=
  repeat match goal with
  | d : RDNfLp.nfLp _ _ _ _ _ |- _ =>
      lazymatch goal with _ : 1 <= sz_nf d |- _ => fail | _ => pose proof (sz_nf_pos _ _ _ _ _ d) end
  | d : RDNfLp.neLp _ _ _ _ _ |- _ =>
      lazymatch goal with _ : 1 <= sz_ne d |- _ => fail | _ => pose proof (sz_ne_pos _ _ _ _ _ d) end
  end.

Ltac in_cases H := cbn [In] in H; repeat (destruct H as [<- | H]); [.. | contradiction].

Lemma nf_children_lt G v A k (dv : nfLp G v A k) dG dA c :
  In c (nf_children dv dG dA) -> Dm c < sz_nf dv + sz_nf dA + sz_ctx dG.
Proof.
  pose proof (sz_nf_pos _ _ _ _ _ dA) as PA.
  destruct dv; cbn [nf_children]; intros H; try contradiction.
  - in_cases H; simpl; lia.
  - in_cases H; simpl; lia.
  - in_cases H; simpl; lia.
  - in_cases H; simpl; lia.
  - in_cases H; simpl; lia.
  - (* λ *) destruct (inv_pi dA) as [[dF dB] L]; cbn in *. in_cases H; simpl; lia.
  - (* pair *) destruct (inv_sig dA) as [[dF dB] L]; cbn in *. in_cases H; simpl; lia.
  - destruct (inv_sum dA) as [[d1 d2] [L s]]; cbn in *. in_cases H; simpl; lia.
  - destruct (inv_sum dA) as [[d1 d2] [L s]]; cbn in *. in_cases H; simpl; lia.
  - destruct (inv_id dA) as [[[d0 da] db] L]; cbn in *. in_cases H; simpl; lia.
  - destruct (inv_closed dA) as [d0 L]; cbn in *. in_cases H; simpl; lia.
  - (* the switch *) pose proof (neLp_ty_lt _ _ _ _ _ n0). in_cases H; simpl; lia.
Qed.

Lemma ne_children_lt G n T k (dn : neLp G n T k) dG c :
  In c (ne_children dn dG) -> Dm c < sz_ne dn + sz_ctx dG.
Proof.
  destruct dn; cbn [ne_children]; intros H; try contradiction.
  - (* app *) pose proof (neLp_ty_lt _ _ _ _ _ dn).
    destruct (cinv_pi (neLp_ty dn)) as [[dF dB] L]; cbn in *. in_cases H; simpl; lia.
  - pose proof (sz_ne_pos _ _ _ _ _ dn). in_cases H; simpl; lia.
  - (* snd *) pose proof (neLp_ty_lt _ _ _ _ _ dn).
    destruct (cinv_sig (neLp_ty dn)) as [[dF dB] L]; cbn in *. in_cases H; simpl; lia.
  - (* case *) pose proof (neLp_ty_lt _ _ _ _ _ dn).
    destruct (resum (neLp_ty dn) (nfLp_wf _ _ _ _ _ n0)) as [dS LS].
    destruct (cinv_sum (neLp_ty dn)) as [[d1 d2] [L s]]; cbn in *. in_cases H; simpl; lia.
  - (* J *) pose proof (neLp_ty_lt _ _ _ _ _ dn).
    destruct (cinv_id (neLp_ty dn)) as [dA L]; cbn in *. in_cases H; simpl; lia.
  - pos_all. in_cases H; simpl; lia.
  - (* letbox *) pose proof (neLp_ty_lt _ _ _ _ _ dn).
    destruct (reclosed (neLp_ty dn) (nfLp_wf _ _ _ _ _ n)) as [dC LC].
    destruct (cinv_closed (neLp_ty dn)) as [dA L]; cbn in *. in_cases H; simpl; lia.
Qed.

Theorem children_lt c p : step c p -> Dm c < Dm p.
Proof.
  unfold step. destruct p as [G v A k dG dA dv | G n T k dG dn | G T k dG dT]; cbn [children Dm].
  - apply nf_children_lt.
  - apply ne_children_lt.
  - destruct dT as [G T k d | G kA X i j dX L1 L2]; cbn [cty_children sz_cty].
    + intros H. pose proof (nf_children_lt _ _ _ _ d dG _ c H). cbn in *. lia.
    + intros H. in_cases H. cbn. lia.
Qed.

Theorem step_wf : well_founded step.
Proof.
  apply (wf_incl _ _ (fun c p => Dm c < Dm p)); [intros c p; apply children_lt |].
  exact (wf_inverse_image _ _ lt Dm lt_wf).
Qed.

(** ** The lexicographic recursion on [(D, k)]

    A call goes to a child at the same dimension (structural cases), to a
    child at dimension [k + 1] (a switch: the cube [Z] over [T_ε], [A_ε]),
    or to the same judgement at dimension [k - 1] (case (D), a cube
    degenerate in its last direction). *)

Inductive tcall : TJ * nat -> TJ * nat -> Prop :=
| tc_struct c p k : step c p -> tcall (c, k) (p, k)
| tc_up c p k : step c p -> tcall (c, S k) (p, k)
| tc_deg p k : tcall (p, k) (p, S k).

Theorem tcall_wf : well_founded tcall.
Proof.
  assert (H : forall n p, Dm p < n -> forall k, Acc tcall (p, k)).
  { induction n as [| n IHn]; intros p Lp k; [lia |].
    induction k as [| k IHk]; constructor; intros [c k'] Hc; inversion Hc; subst.
    - apply IHn. match goal with h : step _ _ |- _ => pose proof (children_lt _ _ h) end. lia.
    - apply IHn. match goal with h : step _ _ |- _ => pose proof (children_lt _ _ h) end. lia.
    - apply IHn. match goal with h : step _ _ |- _ => pose proof (children_lt _ _ h) end. lia.
    - apply IHn. match goal with h : step _ _ |- _ => pose proof (children_lt _ _ h) end. lia.
    - exact IHk. }
  intros [p k]. exact (H (S (Dm p)) p ltac:(lia) k).
Qed.

(** ** Named instances *)

(** (a) The switch: the derivations of [T] (the neutral's inferred type)
    and of [A] are strictly inside the switch, and the corners of the new
    cube [Z] (in the same context, against the universe) have strictly
    smaller [D] than the switch, whatever the derivation [dA'] of the
    expected type that the parent supplies. *)
Theorem switch_lt G n T kn A k dG (dA' : nfLp G A (tsort k) (usort k)) (dn : neLp G n T kn)
  (dA : nfLp G A (tsort k) (usort k)) bA c t :
  let sw := nfLp_ne irrP G n T kn A k dn dA bA c t in
  sz_cty (neLp_ty dn) < sz_nf sw /\ sz_nf dA < sz_nf sw /\
  Dm (Jt dG (neLp_ty dn)) < Dm (Jc dG dA' sw) /\ Dm (Jt dG (ty dA)) < Dm (Jc dG dA' sw) /\
  Dm (Ji dG dn) < Dm (Jc dG dA' sw).
Proof.
  intros sw. pose proof (neLp_ty_lt _ _ _ _ _ dn). pose proof (sz_nf_pos _ _ _ _ _ dA').
  cbn. repeat split; lia.
Qed.

(** (b) Structural cases, two samples ([children_lt] has them all). *)
Theorem lam_lt G k kA kB F B X b dG (dP : nfLp G (tpi kA kB F B) (tsort k) (usort k))
  (db : nfLp (evar F kA :: G) b B kB) t :
  let p := projT1 (inv_pi dP) in
  Dm (Jc (ext dG (fst p)) (snd p) db) < Dm (Jc dG dP (nfLp_lam irrP G k kA kB F B X b db t)).
Proof. apply children_lt. left. reflexivity. Qed.

Theorem pi_lt G k' k kA kB F B l1 l2 dG (dU : nfLp G (tsort k') (tsort k) (usort k))
  (dF : nfLp G F (tsort kA) (usort kA)) (dB : nfLp (evar F kA :: G) B (tsort kB) (usort kB)) t :
  let d := nfLp_cpi irrP G k' k kA kB F B l1 l2 dF dB t in
  Dm (Jt dG (ty dF)) < Dm (Jc dG dU d) /\ Dm (Jt (ext dG dF) (ty dB)) < Dm (Jc dG dU d).
Proof. split; apply children_lt; cbn; auto. Qed.

(** (c) The [σ] calls of an application [n a ⇒ nf B[a]]: the derivation of
    the instance type [TB = nf B[a]] and that of the family [B] are
    strictly inside the application, and the calls on them (in [Γ] and
    in [Γ, x : F]) have strictly smaller [D]. *)
Theorem app_sigma_lt G kn kA kB n a F B TB dG (dn : neLp G n (tpi kA kB F B) kn) (da : nfLp G a F kA)
  (dT : nfLp G TB (tsort kB) (usort kB)) e t :
  let d := neLp_app irrP G kn kA kB n a F B TB dn da dT e t in
  let p := projT1 (cinv_pi (neLp_ty dn)) in
  sz_nf dT < sz_ne d /\ sz_nf (snd p) < sz_ne d /\ sz_nf da < sz_ne d /\
  Dm (Jt dG (ty dT)) < Dm (Ji dG d) /\ Dm (Jt (ext dG (fst p)) (ty (snd p))) < Dm (Ji dG d) /\
  Dm (Jc dG (fst p) da) < Dm (Ji dG d).
Proof.
  intros d p. subst d p. pose proof (neLp_ty_lt _ _ _ _ _ dn). pose proof (projT2 (cinv_pi (neLp_ty dn))) as L.
  cbv beta in L.
  split; [simpl; lia | split; [simpl; lia | split; [simpl; lia |]]].
  split; [| split]; apply children_lt; cbn; tauto.
Qed.

(** (c) The [σ] calls of [J_B(d, a, b, e) ⇒ nf B[a, b, e]]: the instance
    type [TR], the motive [B] (in [Jctx Γ A]) and the type [A] of the
    endpoints are strictly inside the [J] node. *)
Theorem J_sigma_lt G kn kA kB A B d a b e TD TR dG (de : neLp G e (tid kA A a b) kn)
  (dB : nfLp (Jctx G A kA) B (tsort kB) (usort kB)) (dTD : nfLp (evar A kA :: G) TD (tsort kB) (usort kB))
  eD (dd : nfLp (evar A kA :: G) d TD kB) (dTR : nfLp G TR (tsort kB) (usort kB)) eR t :
  let j := neLp_J irrP G kn kA kB A B d a b e TD TR de dB dTD eD dd dTR eR t in
  let dA := projT1 (cinv_id (neLp_ty de)) in
  sz_nf dTR < sz_ne j /\ sz_nf dB < sz_ne j /\ sz_nf dA < sz_ne j /\
  Dm (Jt dG (ty dTR)) < Dm (Ji dG j) /\
  Dm (Jt (nctxLp_J irrP _ _ _ dG dA (nfLp_wf _ _ _ _ _ dB)) (ty dB)) < Dm (Ji dG j).
Proof.
  intros j dA. subst j dA. pose proof (neLp_ty_lt _ _ _ _ _ de). pose proof (projT2 (cinv_id (neLp_ty de))) as L.
  cbv beta in L.
  split; [simpl; lia | split; [simpl; lia | split; [simpl; lia |]]].
  split; apply children_lt; cbn; tauto.
Qed.

End Measure.

Print Assumptions tcall_wf.
Print Assumptions switch_lt.
