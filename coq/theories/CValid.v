(** * Layer C: validity.

    A judgement is valid when every pair of reducibly equal substitutions
    into a [¶]-world sends it to a reducible one, as in layer S
    ([NValid]). For terms, reducible means related by the packs of layer
    C. For types, whose packs come from layer S by packability, it means
    having a common shape: a type has one shape at related substitutions,
    and equal types have the same one. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NDecl NLift NLRe NLReProps NLReWk
  NValid NFund0 NFundMain NEInv CTy CNf CNfDet CNfAux CNfRen CLR CLRProps CLRWk CLRRefl CLRConv CLRReflect
  CLRPack CLRAnti.

(** ** Substitutions

    As in layer S, behind a [♭]-lock outside [¶] only the crisply
    accessible variables are constrained ([VSubCr]). *)

Definition VEntC (D : ctx) (s s' : nat -> tm) (A : tm) (k : kind) : Prop :=
  exists P, LRC D (subst (shift s) A) k P /\ pEq P (subst (shift s') A) /\ pTmEq P (s 0) (s' 0).

Fixpoint VSubC (D : ctx) (s s' : nat -> tm) (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => VSubC D (shift s) (shift s') G /\ VEntC D s s' A k
  | ecrisp A k :: G => VSubC D (shift s) (shift s') G /\ VEntC D s s' A k
  | erestr :: G => VSubC D s s' G /\ haspred D
  | elock Msharp :: G => VSubC D s s' G
  | elock Mflat :: G => if hasp G then VSubC D s s' G else VSubCr D s s' G
  end
with VSubCr (D : ctx) (s s' : nat -> tm) (G : ctx) : Prop :=
  match G with
  | [] => True
  | evar A k :: G => VSubCr D (shift s) (shift s') G
  | ecrisp A k :: G => VSubCr D (shift s) (shift s') G /\ VEntC D s s' A k
  | erestr :: G => VSubCr D s s' G /\ haspred D
  | elock Msharp :: G => VSubC D s s' G
  | elock Mflat :: G => VSubCr D s s' G
  end.

(** Entries. *)
Lemma VEntC_refl_l D s s' A k : VEntC D s s' A k -> VEntC D s s A k.
Proof.
  intros [P (X & E & H)]. exists P. split; [exact X|]. split; [exact (LRC_tyrefl _ _ _ _ X)|].
  apply (LRC_tmrefl _ _ _ _ X). exact (proj1 (LRC_pTmEq_pTm _ _ _ _ X _ _ H)).
Qed.

Lemma VEntC_sym D s s' A k : VEntC D s s' A k -> VEntC D s' s A k.
Proof.
  intros [P (X & E & H)]. destruct (LRC_wf _ _ _ _ X) as (_ & Hp & _).
  pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp (LRC_pEq _ _ _ _ _ X E))) as Hi.
  pose proof (packability _ _ _ Hp Hi) as X'.
  eexists. split; [exact X'|]. split; [exact (LRC_tysym _ _ _ _ _ _ X X' E)|].
  apply (LRC_conv _ _ _ _ _ _ X X' E). exact (LRC_tmsym _ _ _ _ _ _ X H).
Qed.

Lemma VEntC_wk E r D s s' A k : wren E r D -> VEntC D s s' A k ->
  VEntC E (fun n => ren r (s n)) (fun n => ren r (s' n)) A k.
Proof.
  intros w [P (X & Eq & H)].
  destruct (LRC_wk _ _ _ _ X _ _ w) as [P1 [X1 (W1 & W2 & W3)]].
  rewrite ren_subst in X1. exists P1. split; [exact X1|].
  split; [| apply W3; exact H]. specialize (W1 _ Eq). rewrite ren_subst in W1. exact W1.
Qed.

Lemma VEntC_var D s s' A k : VEntC D s s' A k ->
  exists P, LRC D (subst s (wk A)) k P /\ pEq P (subst s' (wk A)) /\ pTmEq P (s 0) (s' 0).
Proof. intros [P (X & E & H)]. unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption]. Qed.

Lemma VSubC_haspred D s s' G : VSubC D s s' G -> haspred G -> haspred D.
Proof.
  intros V H. revert s s' V. induction H; intros s s' V; cbn in V;
    first [ exact (proj2 V) | exact (IHhaspred _ _ (proj1 V)) | idtac ].
  destruct m; [| exact (IHhaspred _ _ V)].
  rewrite (haspred_hasp _ H) in V. exact (IHhaspred _ _ V).
Qed.

Lemma VSubC_refl_both D G : forall s s',
  (VSubC D s s' G -> VSubC D s s G) /\ (VSubCr D s s' G -> VSubCr D s s G).
Proof.
  induction G as [|[A k| |A k|[|]] G IH]; intros s s'; cbn; split; intros V.
  - exact Logic.I.
  - exact Logic.I.
  - destruct V as [V E]. split; [exact (proj1 (IH _ _) V) | exact (VEntC_refl_l _ _ _ _ _ E)].
  - exact (proj2 (IH _ _) V).
  - destruct V as [V H]. split; [exact (proj1 (IH _ _) V) | exact H].
  - destruct V as [V H]. split; [exact (proj2 (IH _ _) V) | exact H].
  - destruct V as [V E]. split; [exact (proj1 (IH _ _) V) | exact (VEntC_refl_l _ _ _ _ _ E)].
  - destruct V as [V E]. split; [exact (proj2 (IH _ _) V) | exact (VEntC_refl_l _ _ _ _ _ E)].
  - destruct (hasp G); [exact (proj1 (IH _ _) V) | exact (proj2 (IH _ _) V)].
  - exact (proj2 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
Qed.

Lemma VSubC_refl_l D s s' G : VSubC D s s' G -> VSubC D s s G.
Proof. exact (proj1 (VSubC_refl_both D G s s')). Qed.

Lemma VSubC_sym_both D G : forall s s',
  (VSubC D s s' G -> VSubC D s' s G) /\ (VSubCr D s s' G -> VSubCr D s' s G).
Proof.
  induction G as [|[A k| |A k|[|]] G IH]; intros s s'; cbn; split; intros V.
  - exact Logic.I.
  - exact Logic.I.
  - destruct V as [V E]. split; [exact (proj1 (IH _ _) V) | exact (VEntC_sym _ _ _ _ _ E)].
  - exact (proj2 (IH _ _) V).
  - destruct V as [V H]. split; [exact (proj1 (IH _ _) V) | exact H].
  - destruct V as [V H]. split; [exact (proj2 (IH _ _) V) | exact H].
  - destruct V as [V E]. split; [exact (proj1 (IH _ _) V) | exact (VEntC_sym _ _ _ _ _ E)].
  - destruct V as [V E]. split; [exact (proj2 (IH _ _) V) | exact (VEntC_sym _ _ _ _ _ E)].
  - destruct (hasp G); [exact (proj1 (IH _ _) V) | exact (proj2 (IH _ _) V)].
  - exact (proj2 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
Qed.

Lemma VSubC_sym D s s' G : VSubC D s s' G -> VSubC D s' s G.
Proof. exact (proj1 (VSubC_sym_both D G s s')). Qed.

Lemma VSubC_refl_r D s s' G : VSubC D s s' G -> VSubC D s' s' G.
Proof. intros V. apply (VSubC_refl_l _ _ s). apply VSubC_sym. exact V. Qed.

Lemma VSubC_wk_both E r D G : wren E r D -> forall s s',
  (VSubC D s s' G -> VSubC E (fun n => ren r (s n)) (fun n => ren r (s' n)) G) /\
  (VSubCr D s s' G -> VSubCr E (fun n => ren r (s n)) (fun n => ren r (s' n)) G).
Proof.
  intros w. induction G as [|[A k| |A k|[|]] G IH]; intros s s'; cbn; split; intros V.
  - exact Logic.I.
  - exact Logic.I.
  - destruct V as [V Ee]. split; [exact (proj1 (IH _ _) V) | exact (VEntC_wk _ _ _ _ _ _ _ w Ee)].
  - exact (proj2 (IH _ _) V).
  - destruct V as [V H]. split; [exact (proj1 (IH _ _) V) | eapply wren_haspred; eassumption].
  - destruct V as [V H]. split; [exact (proj2 (IH _ _) V) | eapply wren_haspred; eassumption].
  - destruct V as [V Ee]. split; [exact (proj1 (IH _ _) V) | exact (VEntC_wk _ _ _ _ _ _ _ w Ee)].
  - destruct V as [V Ee]. split; [exact (proj2 (IH _ _) V) | exact (VEntC_wk _ _ _ _ _ _ _ w Ee)].
  - destruct (hasp G); [exact (proj1 (IH _ _) V) | exact (proj2 (IH _ _) V)].
  - exact (proj2 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
Qed.

Lemma VSubC_wk E r D s s' G : wren E r D -> VSubC D s s' G ->
  VSubC E (fun n => ren r (s n)) (fun n => ren r (s' n)) G.
Proof. intros w. exact (proj1 (VSubC_wk_both E r D G w s s')). Qed.

(** A full substitution is also a crisp one. *)
Lemma VSubC_Cr_both D G : forall s s', (VSubC D s s' G -> VSubCr D s s' G) /\ (VSubCr D s s' G -> VSubCr D s s' G).
Proof.
  induction G as [|[A k| |A k|[|]] G IH]; intros s s'; cbn; split; intros V; try exact V.
  - exact (proj1 (IH _ _) (proj1 V)).
  - split; [exact (proj1 (IH _ _) (proj1 V)) | exact (proj2 V)].
  - split; [exact (proj1 (IH _ _) (proj1 V)) | exact (proj2 V)].
  - destruct (hasp G); [exact (proj1 (IH _ _) V) | exact V].
Qed.

Lemma VSubC_Cr D s s' G : VSubC D s s' G -> VSubCr D s s' G.
Proof. exact (proj1 (VSubC_Cr_both D G s s')). Qed.

(** Locks: a substitution for [G] is one for [G, ♭] and [G, ♯]. *)
Lemma VSubC_lock m D s s' G : VSubC D s s' G -> VSubC D s s' (elock m :: G).
Proof. intros V. destruct m; cbn; [destruct (hasp G); [exact V | exact (VSubC_Cr _ _ _ _ V)] | exact V]. Qed.

Lemma VSubC_ext D s s' G A k a a' P :
  VSubC D s s' G -> LRC D (subst s A) k P -> pEq P (subst s' A) -> pTmEq P a a' ->
  VSubC D (scons a s) (scons a' s') (evar A k :: G).
Proof. intros V X E H. cbn. split; [exact V|]. exists P. repeat split; assumption. Qed.

Lemma VSubC_cext D s s' G A k a a' P :
  VSubC D s s' G -> LRC D (subst s A) k P -> pEq P (subst s' A) -> pTmEq P a a' ->
  VSubC D (scons a s) (scons a' s') (ecrisp A k :: G).
Proof. intros V X E H. cbn. split; [exact V|]. exists P. repeat split; assumption. Qed.

(** ** Variables, by the accessibility judgement *)

Definition VSIC (D : ctx) (s s' : nat -> tm) (G : ctx) : Prop :=
  if hasp G then VSubC D s s' G else VSubCr D s s' G.

Lemma VSIC_there D s s' B k G : VSIC D s s' (evar B k :: G) -> VSIC D (shift s) (shift s') G.
Proof. unfold VSIC; cbn. destruct (hasp G); intros V; [exact (proj1 V) | exact V]. Qed.
Lemma VSIC_cthere D s s' B k G : VSIC D s s' (ecrisp B k :: G) -> VSIC D (shift s) (shift s') G.
Proof. unfold VSIC; cbn. destruct (hasp G); intros V; exact (proj1 V). Qed.
Lemma VSIC_cent D s s' A k G : VSIC D s s' (ecrisp A k :: G) -> VEntC D s s' A k.
Proof. unfold VSIC; cbn. destruct (hasp G); intros V; exact (proj2 V). Qed.
Lemma VSIC_restr D s s' G : VSIC D s s' (erestr :: G) -> VSIC D s s' G.
Proof.
  unfold VSIC. cbn. intros V.
  destruct (hasp G); [exact (proj1 V) | exact (VSubC_Cr _ _ _ _ (proj1 V))].
Qed.
Lemma VSIC_flat D s s' G : VSIC D s s' (elock Mflat :: G) -> VSIC D s s' G.
Proof. unfold VSIC; cbn. destruct (hasp G); intros V; exact V. Qed.
Lemma VSIC_sharp D s s' G : VSIC D s s' (elock Msharp :: G) -> VSubC D s s' G.
Proof. unfold VSIC; cbn. destruct (hasp G); intros V; exact V. Qed.
Lemma VSIC_phase D s s' G : haspred G -> VSIC D s s' G -> VSubC D s s' G.
Proof. unfold VSIC. intros H. rewrite (proj2 (hasp_haspred _) H). exact (fun V => V). Qed.

Lemma VSubC_var_both :
  (forall G n A k, lookup G n A k -> forall D s s', VSubC D s s' G ->
     exists P, LRC D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (s n) (s' n)) /\
  (forall G n A k, clookup G n A k -> forall D s s', VSIC D s s' G ->
     exists P, LRC D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (s n) (s' n)).
Proof.
  apply look_mut; intros.
  - exact (VEntC_var _ _ _ _ _ (proj2 H)).
  - destruct (H _ _ _ (proj1 H0)) as [P (X & E & Hn)].
    unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
  - exact (H _ _ _ (proj1 H0)).
  - exact (VEntC_var _ _ _ _ _ (proj2 H)).
  - destruct (H _ _ _ (proj1 H0)) as [P (X & E & Hn)].
    unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
  - exact (H _ _ _ H0).
  - exact (H _ _ _ H0).
  - exact (VEntC_var _ _ _ _ _ (VSIC_cent _ _ _ _ _ _ H)).
  - destruct (H _ _ _ (VSIC_there _ _ _ _ _ _ H0)) as [P (X & E & Hn)].
    unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
  - destruct (H _ _ _ (VSIC_cthere _ _ _ _ _ _ H0)) as [P (X & E & Hn)].
    unfold wk. rewrite !subst_ren. exists P. split; [exact X | split; assumption].
  - exact (H _ _ _ (VSIC_restr _ _ _ _ H0)).
  - exact (H _ _ _ (VSIC_flat _ _ _ _ H0)).
  - exact (H _ _ _ (VSIC_sharp _ _ _ _ H0)).
  - exact (H _ _ _ (VSIC_phase _ _ _ _ h H0)).
Qed.

Lemma VSubC_var D s s' G n A k : VSubC D s s' G -> lookup G n A k ->
  exists P, LRC D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (s n) (s' n).
Proof. intros V H. exact (proj1 VSubC_var_both _ _ _ _ H _ _ _ V). Qed.

(** ** Renamings are valid substitutions *)

Lemma VEntC_ren D r A k : wf D -> haspred D -> lookup D (r 0) (ren r (wk A)) k ->
  VEntC D (fun n => tvar (r n)) (fun n => tvar (r n)) A k.
Proof.
  intros Hw Hp Hl. unfold wk in Hl. rewrite ren_ren, ren_as_subst in Hl.
  pose proof (packability _ _ _ Hp (lookup_isty _ _ _ _ Hw Hl)) as X.
  eexists. split; [exact X|]. split; [exact (LRC_tyrefl _ _ _ _ X)|].
  apply (LRC_tmrefl _ _ _ _ X). exact (LRC_var _ _ _ _ X _ Hl).
Qed.

Lemma VSubC_ren_both D : wf D -> haspred D -> forall G,
  (forall r, wren D r G -> VSubC D (fun n => tvar (r n)) (fun n => tvar (r n)) G) /\
  (forall r, hasp G = false -> (forall n A k, clookup G n A k -> clookup D (r n) (ren r A) k) ->
     VSubCr D (fun n => tvar (r n)) (fun n => tvar (r n)) G).
Proof.
  intros Hw Hp. induction G as [|[A k| |A k|[|]] G IH]; split; intros r; cbn.
  - intros _. exact Logic.I.
  - intros _ _. exact Logic.I.
  - (* evar *) intros w. split; [exact (proj1 IH _ (wren_shift _ _ _ _ _ w))|].
    destruct w as (_ & Hl & _). exact (VEntC_ren _ _ _ _ Hw Hp (Hl 0 (wk A) k (look_here A k G))).
  - intros Hn Hc. apply (proj2 IH); [exact Hn|]. intros n B k' Hl.
    specialize (Hc (S n) (wk B) k' (cl_there _ _ _ _ _ _ Hl)). unfold wk in Hc. rewrite ren_ren in Hc. exact Hc.
  - (* restriction *) intros w. split; [exact (proj1 IH _ (wren_unrestr _ _ _ w)) |].
    destruct w as (_ & _ & Hq & _). apply Hq. constructor.
  - intros Hn. discriminate Hn.
  - (* crisp *) intros w. split; [exact (proj1 IH _ (wren_cshift _ _ _ _ _ w))|].
    destruct w as (_ & Hl & _). exact (VEntC_ren _ _ _ _ Hw Hp (Hl 0 (wk A) k (look_chere A k G))).
  - intros Hn Hc.
    assert (Hc' : forall n B k', clookup G n B k' -> clookup D (r (S n)) (ren (fun n => r (S n)) B) k').
    { intros n B k' Hl. specialize (Hc (S n) (wk B) k' (cl_cthere _ _ _ _ _ _ Hl)).
      unfold wk in Hc. rewrite ren_ren in Hc. exact Hc. }
    split; [exact (proj2 IH _ Hn Hc')|].
    exact (VEntC_ren _ _ _ _ Hw Hp (clookup_lookup _ _ _ _ (Hc 0 (wk A) k (cl_here A k G)))).
  - (* ♭-lock *) intros w. destruct (hasp G) eqn:E.
    + exact (proj1 IH _ (wren_unlock Mflat _ _ _ (fun _ => proj1 (hasp_haspred _) E) w)).
    + apply (proj2 IH); [reflexivity|]. intros n B k' Hl. destruct w as (_ & _ & _ & Hc).
      exact (Hc _ _ _ (cl_flat _ _ _ _ Hl)).
  - intros Hn Hc. exact (proj2 IH _ Hn (fun n B k' Hl => Hc _ _ _ (cl_flat _ _ _ _ Hl))).
  - (* ♯-lock *) intros w. exact (proj1 IH _ (wren_unlock Msharp _ _ _ (fun E => ltac:(discriminate)) w)).
  - intros Hn Hc. apply (proj1 IH). repeat split; [exact Hw | | |].
    + intros n B k' Hl. exact (clookup_lookup _ _ _ _ (Hc _ _ _ (cl_sharp _ _ _ _ Hl))).
    + intros HP. exfalso. exact (hasp_false_haspred _ Hn HP).
    + intros n B k' Hl. exact (Hc _ _ _ (cl_sharp _ _ _ _ (clookup_lookup _ _ _ _ Hl))).
Qed.

Lemma VSubC_ren D r G : wf D -> haspred D -> wren D r G ->
  VSubC D (fun n => tvar (r n)) (fun n => tvar (r n)) G.
Proof. intros Hw Hp w. exact (proj1 (VSubC_ren_both D Hw Hp G) r w). Qed.

Lemma VSubC_id G : wf G -> haspred G -> VSubC G tvar tvar G.
Proof. intros Hw Hp. exact (VSubC_ren G (fun n => n) G Hw Hp (wren_id _ Hw)). Qed.

(** ** The bridge to layer S *)

Lemma VEntC_S D s s' A k : VEntC D s s' A k -> VEnt D s s' A k.
Proof.
  intros [P (X & E & H)]. destruct (LRC_wf _ _ _ _ X) as (_ & Hp & Hi).
  pose proof (LRC_pEq _ _ _ _ _ X E) as EA. pose proof (proj2 (c_tyeq_isty _ _ _ _ Hp EA)) as Hi'.
  destruct (e_ty _ _ _ Hp Hi) as [P0 X0]. destruct (e_ty _ _ _ Hp Hi') as [P1 X1].
  exists P0, P1. split; [exact X0|]. split; [exact X1|].
  split; [exact (e_tyeq _ _ _ _ _ _ X0 (le_n _) EA) | exact (e_tmeq _ _ _ _ _ _ _ X0 (le_n _) (LRC_pTmEq _ _ _ _ _ _ X H))].
Qed.

Lemma VSubC_S_both D G : forall s s',
  (VSubC D s s' G -> VSubEq D s s' G) /\ (VSubCr D s s' G -> NValid.VSubEqC D s s' G).
Proof.
  induction G as [|[A k| |A k|[|]] G IH]; intros s s'; cbn; split; intros V.
  - exact Logic.I.
  - exact Logic.I.
  - destruct V as [V Ee]. split; [exact (proj1 (IH _ _) V) | exact (VEntC_S _ _ _ _ _ Ee)].
  - exact (proj2 (IH _ _) V).
  - destruct V as [V H]. split; [exact (proj1 (IH _ _) V) | exact H].
  - destruct V as [V H]. split; [exact (proj2 (IH _ _) V) | exact H].
  - destruct V as [V Ee]. split; [exact (proj1 (IH _ _) V) | exact (VEntC_S _ _ _ _ _ Ee)].
  - destruct V as [V Ee]. split; [exact (proj2 (IH _ _) V) | exact (VEntC_S _ _ _ _ _ Ee)].
  - destruct (hasp G); [exact (proj1 (IH _ _) V) | exact (proj2 (IH _ _) V)].
  - exact (proj2 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
  - exact (proj1 (IH _ _) V).
Qed.

Lemma VSubC_S D s s' G : VSubC D s s' G -> VSubEq D s s' G.
Proof. exact (proj1 (VSubC_S_both D G s s')). Qed.

(** Judgements at a substitution, by layer S. *)
Section Subst.
  Variables (D : ctx) (s s' : nat -> tm) (Hw : wf D) (Hp : haspred D).

  Lemma subst_isty_c G A k : isty G A k -> VSubC D s s' G ->
    isty D (subst s A) k /\ tyeq D (subst s A) (subst s' A) k.
  Proof.
    intros HA V. destruct (proj1 (proj2 fundamental) _ _ _ HA _ s s' Hw Hp (VSubC_S _ _ _ _ V)) as (P & X & E).
    split; [exact (proj2 (proj2 (LRl_wf _ _ _ _ _ X))) | exact (LRl_escEq _ _ _ _ _ _ X E)].
  Qed.

  Lemma subst_tyeq_c G A B k : tyeq G A B k -> VSubC D s s' G -> tyeq D (subst s A) (subst s' B) k.
  Proof.
    intros HA V. destruct (proj1 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ HA _ s s' Hw Hp (VSubC_S _ _ _ _ V))
      as (P & Q & X & Y & E).
    exact (LRl_escEq _ _ _ _ _ _ X E).
  Qed.

  Lemma subst_typ_c G t A k : typ G t A k -> VSubC D s s' G ->
    typ D (subst s t) (subst s A) k /\ tmeq D (subst s t) (subst s' t) (subst s A) k.
  Proof.
    intros H V. destruct (proj1 (proj2 (proj2 fundamental)) _ _ _ _ H _ s s' Hw Hp (VSubC_S _ _ _ _ V))
      as (P & X & _ & E).
    split; [exact (LRl_escTm _ _ _ _ _ _ X (proj1 (LRl_pTmEq_pTm _ _ _ _ _ _ _ X E))) | exact (LRl_escTmEq _ _ _ _ _ _ _ X E)].
  Qed.

  Lemma subst_tmeq_c G t u A k : tmeq G t u A k -> VSubC D s s' G ->
    tmeq D (subst s t) (subst s' u) (subst s A) k.
  Proof.
    intros H V. destruct (proj2 (proj2 (proj2 (proj2 fundamental))) _ _ _ _ _ H _ s s' Hw Hp (VSubC_S _ _ _ _ V))
      as (P & X & _ & E). exact (LRl_escTmEq _ _ _ _ _ _ _ X E).
  Qed.

  (** Packs of substituted types. *)
  Lemma ty_pack_c G A k : isty G A k -> VSubC D s s' G ->
    LRC D (subst s A) k (canonC D (subst s A) k) /\ pEq (canonC D (subst s A) k) (subst s' A).
  Proof.
    intros HA V. destruct (subst_isty_c _ _ _ HA V) as [Hi E].
    pose proof (packability _ _ _ Hp Hi) as X. split; [exact X | exact (LRC_pEq_complete _ _ _ _ X _ E)].
  Qed.

  Lemma tyeq_pack_c G A B k : tyeq G A B k -> VSubC D s s' G ->
    LRC D (subst s A) k (canonC D (subst s A) k) /\ pEq (canonC D (subst s A) k) (subst s' B).
  Proof.
    intros HAB V. pose proof (subst_tyeq_c _ _ _ _ HAB V) as E.
    pose proof (packability _ _ _ Hp (proj1 (c_tyeq_isty _ _ _ _ Hp E))) as X.
    split; [exact X | exact (LRC_pEq_complete _ _ _ _ X _ E)].
  Qed.
End Subst.

(** ** Valid judgements *)

Definition VTyC (G : ctx) (A : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D -> VSubC D s s' G ->
    exists v, nfT D (subst s A) k v /\ nfT D (subst s' A) k v.

Definition VTyEqC (G : ctx) (A B : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D -> VSubC D s s' G ->
    exists v, nfT D (subst s A) k v /\ nfT D (subst s' B) k v.

Definition VTmEqC (G : ctx) (t u A : tm) (k : kind) : Prop :=
  forall D s s', wf D -> haspred D -> VSubC D s s' G ->
    exists P, LRC D (subst s A) k P /\ pEq P (subst s' A) /\ pTmEq P (subst s t) (subst s' u).

Definition VTmC (G : ctx) (t A : tm) (k : kind) : Prop := VTmEqC G t t A k.

(** Results at a given pack. *)
Lemma VTmEqC_at G t u A k D s s' P : VTmEqC G t u A k -> wf D -> haspred D ->
  VSubC D s s' G -> LRC D (subst s A) k P -> pTmEq P (subst s t) (subst s' u).
Proof.
  intros V Hw Hp Vs X. destruct (V D s s' Hw Hp Vs) as (P0 & X0 & _ & H).
  apply (LRC_irrel _ _ _ _ X0 _ X). exact H.
Qed.

(** Shapes at every weakening. *)
Lemma VTyC_K G A k D s s' : VTyC G A k -> wf D -> haspred D -> VSubC D s s' G ->
  nfTK2 D (subst s A) (subst s' A) k.
Proof.
  intros V Hw Hp Vs E r w. rewrite !ren_subst.
  exact (V E _ _ (wren_wf _ _ _ w) (wren_haspred _ _ _ w Hp) (VSubC_wk _ _ _ _ _ _ w Vs)).
Qed.

Lemma VTyEqC_K G A B k D s s' : VTyEqC G A B k -> wf D -> haspred D -> VSubC D s s' G ->
  nfTK2 D (subst s A) (subst s' B) k.
Proof.
  intros V Hw Hp Vs E r w. rewrite !ren_subst.
  exact (V E _ _ (wren_wf _ _ _ w) (wren_haspred _ _ _ w Hp) (VSubC_wk _ _ _ _ _ _ w Vs)).
Qed.
