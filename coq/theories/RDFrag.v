(** * The MLTT + SProp fragment of SepTT, translated into the target theory.

    [Extension.v] defines MLTT + SProp as a fragment of SepTT's syntax
    (judgements [mwf], [misty], [mtyp], [mtyeq], [mtmeq]). This file gives
    a direct, syntax-directed translation [nt] of SepTT terms into the
    target theory [N] ([TSyntax.v], [TTyping.v]) and proves it sound for
    the fragment ([nt_sound], [nt_sound_strong]): every derivable
    judgement of the fragment translates to a derivable judgement of [N],
    with no axioms.

    The translation is the evident one on every former, except where [N]
    lacks a rule for a *proposition* in a position where the fragment
    allows one. [N]'s identity types, [J], [‖-‖], and the first component
    of a relevant Σ all require a type in some [U i], whereas the fragment
    also allows an [SProp] there. Those cases are translated as follows,
    using the sort annotations that SepTT terms carry:
    - [Id] at a proposition is the relevant unit [tUnit] (any two proofs are
      equal), [refl] is [tTt], and [J] at a proposition is [d[a/z]];
    - [Σ(x : P). B] with [P] a proposition and [B] relevant is
      [Σ(u : R P). B[snd u/x]], where [R P := Σ(_ : 1). P] is a relevant
      wrapper of [P] with [P ≅ R P] ([fst] becomes [snd ∘ fst]);
    - the truncation [‖A‖] is [‖R A‖] for every [A] (the introduction
      [cbox a] carries no sort annotation, so the wrapper is uniform),
      with [cbox a := |(⋆, a)|] and the body of [letbox] precomposed
      with [snd].
    Every non-fragment former is sent to the constant [tTop], so that the
    translation commutes with renaming and substitution on all terms.

    Contexts are translated entrywise ([nctx]); locks and restrictions,
    which do not bind, are dropped. The unbased [J] of the fragment
    becomes [N]'s based [J] with the motive's [x] instantiated by [a]
    ([Jsub]).

    The soundness theorem is proved for a strengthened statement
    ([nt_sound_strong]: both sides of an equation, and the type of a
    term, are well typed), since [N] has no presupposition lemma while
    some of its rules ([⊥]-congruence, [‖-‖]-introduction, [inl]/[inr])
    need these typings; [nt_sound] is the plain statement. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing Extension.
From IGTT Require Import TSyntax TTyping TMeta TFunc TLemmas.

(** ** Sorts *)

Definition srt (k : kind) : tsrt := match k with kT i => TU i | kP => TS end.

(** ** Target combinators for the special cases *)

(** The relevant wrapper [R A := Σ(_ : 1). A] of a (possibly
    propositional) type, and the substitution [x ↦ snd u]. *)
Definition R (A : ttm) : ttm := tSig tUnit (twk A).
Definition pS : nat -> ttm := scons (tSnd (tV 0)) (fun n => tV (S n)).

(** The motive of the based [J]: [x] (index 2 of the unbased motive)
    instantiated by [a]. *)
Definition Jsub (a : ttm) : nat -> ttm :=
  scons (tV 0) (scons (tV 1) (scons (twk (twk a)) (fun n => tV (S (S n))))).

Definition idT (kA : kind) (A a b : ttm) : ttm :=
  match kA with kP => tUnit | kT _ => tId A a b end.
Definition reflT (kA : kind) : ttm := match kA with kP => tTt | kT _ => tRefl end.
Definition JT (kA : kind) (B d a e : ttm) : ttm :=
  match kA with kP => tinst d a | kT _ => tJ (tsubst (Jsub a) B) (tinst d a) e end.

Definition isPT (kA kB : kind) : bool :=
  match kA, kB with kP, kT _ => true | _, _ => false end.
Definition sigT (kA kB : kind) (A B : ttm) : ttm :=
  if isPT kA kB then tSig (R A) (tsubst pS B) else tSig A B.
Definition pairT (kA kB : kind) (a b : ttm) : ttm :=
  if isPT kA kB then tPair (tPair tTt a) b else tPair a b.
Definition fstT (kA kB : kind) (p : ttm) : ttm :=
  if isPT kA kB then tSnd (tFst p) else tFst p.

(** ** The translation *)

Fixpoint nt (t : tm) : ttm :=
  match t with
  | tvar n => tV n
  | tsort k => tSort (srt k)
  | tpi _ _ A B => tPi (nt A) (nt B)
  | tlam _ _ b => tLam (nt b)
  | tapp _ f a => tApp (nt f) (nt a)
  | tunit => tTop
  | tstar => tTtS
  | tempty => tBot
  | texfalso _ B a => tBotE (nt B) (nt a)
  | tid kA A a b => idT kA (nt A) (nt a) (nt b)
  | trefl kA _ => reflT kA
  | Syntax.tJ kA _ _ B d a _ e => JT kA (nt B) (nt d) (nt a) (nt e)
  | tunitT => tUnit
  | tstarT => tTt
  | tsig kA kB A B => sigT kA kB (nt A) (nt B)
  | tpair kA kB a b => pairT kA kB (nt a) (nt b)
  | tfst kA kB p => fstT kA kB (nt p)
  | tsnd _ _ p => tSnd (nt p)
  | tsum _ A B => tSum (nt A) (nt B)
  | tinl _ a => tInl (nt a)
  | tinr _ b => tInr (nt b)
  | tcase _ _ _ _ C l r s => tCase (nt C) (nt l) (nt r) (nt s)
  | tclosed _ A => tSq (R (nt A))
  | tcbox a => tSqI (tPair tTt (nt a))
  | tletbox _ _ _ B a b => tSqE (tinst (nt B) (nt a)) (tsubst pS (nt b)) (nt a)
  | _ => tTop
  end.

Fixpoint nctx (G : ctx) : list ttm :=
  match G with
  | [] => []
  | evar A _ :: G => nt A :: nctx G
  | ecrisp A _ :: G => nt A :: nctx G
  | _ :: G => nctx G
  end.

(** ** σ-calculus of the target *)

Lemma reflT_sub sg kA : tsubst sg (reflT kA) = reflT kA.
Proof. destruct kA; reflexivity. Qed.

Ltac tnorm :=
  unfold tinst, tinst2, twk, Jsub, pS, R, sinl, sinr in *;
  repeat first [ rewrite tren_as_tsubst | rewrite tsubst_tsubst | rewrite reflT_sub ].

Ltac tbase :=
  first [ reflexivity
        | apply tsubst_ext; intros [|[|[|?]]]; cbn; reflexivity
        | symmetry; apply tsubst_id_ext; intros [|[|[|?]]]; cbn; reflexivity
        | apply tsubst_id_ext; intros [|[|[|?]]]; cbn; reflexivity ].

Ltac tclose := first [ tbase | apply tsubst_ext; intros [|[|[|[|?]]]]; cbn; tnorm; cbn; tbase ].

(** Proves equations between target terms built from substitutions,
    renamings and instantiations of the same subterms. *)
Ltac tsig1 := first [ tclose | apply tsubst_ext; intros [|[|[|[|?]]]]; cbn; tnorm; cbn; tclose ].

Ltac tsig :=
  tnorm; cbn;
  first [ tsig1
        | lazymatch goal with
          | |- tsubst _ _ = _ => fail
          | |- _ = tsubst _ _ => fail
          | |- @eq ttm _ _ => f_equal; tsig
          end ].

(** Commutation of the combinators with substitution and renaming. *)

Lemma R_sub sg A : tsubst sg (R A) = R (tsubst sg A).
Proof. unfold R. cbn. now rewrite tsubst_twk. Qed.

Lemma pS_sub sg B : tsubst (ups sg) (tsubst pS B) = tsubst pS (tsubst (ups sg) B).
Proof. tsig. Qed.

Lemma Jsub_sub sg a B :
  tsubst (ups (ups sg)) (tsubst (Jsub a) B) = tsubst (Jsub (tsubst sg a)) (tsubst (ups (ups (ups sg))) B).
Proof. tsig. Qed.

Lemma idT_sub sg kA A a b : tsubst sg (idT kA A a b) = idT kA (tsubst sg A) (tsubst sg a) (tsubst sg b).
Proof. destruct kA; reflexivity. Qed.

Lemma JT_sub sg kA B d a e :
  tsubst sg (JT kA B d a e) = JT kA (tsubst (ups (ups (ups sg))) B) (tsubst (ups sg) d) (tsubst sg a) (tsubst sg e).
Proof. destruct kA; cbn; rewrite ?tsubst_tinst, ?Jsub_sub; reflexivity. Qed.

Lemma sigT_sub sg kA kB A B : tsubst sg (sigT kA kB A B) = sigT kA kB (tsubst sg A) (tsubst (ups sg) B).
Proof. unfold sigT. destruct (isPT kA kB); cbn [tsubst]; rewrite ?R_sub, ?pS_sub; reflexivity. Qed.

Lemma pairT_sub sg kA kB a b : tsubst sg (pairT kA kB a b) = pairT kA kB (tsubst sg a) (tsubst sg b).
Proof. unfold pairT. destruct (isPT kA kB); reflexivity. Qed.

Lemma fstT_sub sg kA kB p : tsubst sg (fstT kA kB p) = fstT kA kB (tsubst sg p).
Proof. unfold fstT. destruct (isPT kA kB); reflexivity. Qed.

Lemma ups_tV r n : ups (fun m => tV (r m)) n = tV (upr r n).
Proof. destruct n; reflexivity. Qed.

Lemma tren_ups r t : tsubst (ups (fun m => tV (r m))) t = tren (upr r) t.
Proof. rewrite tren_as_tsubst. apply tsubst_ext, ups_tV. Qed.

Lemma tren_ups2 r t : tsubst (ups (ups (fun m => tV (r m)))) t = tren (upr (upr r)) t.
Proof. rewrite tren_as_tsubst. apply tsubst_ext. intros [|[|n]]; reflexivity. Qed.

Lemma tren_ups3 r t : tsubst (ups (ups (ups (fun m => tV (r m))))) t = tren (upr (upr (upr r))) t.
Proof. rewrite tren_as_tsubst. apply tsubst_ext. intros [|[|[|n]]]; reflexivity. Qed.

Ltac ren_from_sub L :=
  intros; rewrite !tren_as_tsubst, L; rewrite ?tren_ups, ?tren_ups2, ?tren_ups3, <- ?tren_as_tsubst; reflexivity.

Lemma idT_ren r kA A a b : tren r (idT kA A a b) = idT kA (tren r A) (tren r a) (tren r b).
Proof. destruct kA; reflexivity. Qed.
Lemma reflT_ren r kA : tren r (reflT kA) = reflT kA.
Proof. destruct kA; reflexivity. Qed.
Lemma JT_ren r kA B d a e :
  tren r (JT kA B d a e) = JT kA (tren (upr (upr (upr r))) B) (tren (upr r) d) (tren r a) (tren r e).
Proof. ren_from_sub JT_sub. Qed.
Lemma sigT_ren r kA kB A B : tren r (sigT kA kB A B) = sigT kA kB (tren r A) (tren (upr r) B).
Proof. ren_from_sub sigT_sub. Qed.
Lemma pairT_ren r kA kB a b : tren r (pairT kA kB a b) = pairT kA kB (tren r a) (tren r b).
Proof. unfold pairT. destruct (isPT kA kB); reflexivity. Qed.
Lemma fstT_ren r kA kB p : tren r (fstT kA kB p) = fstT kA kB (tren r p).
Proof. unfold fstT. destruct (isPT kA kB); reflexivity. Qed.
Lemma letbox_sub sg B a b :
  tsubst sg (tSqE (tinst B a) (tsubst pS b) a) = tSqE (tinst (tsubst (ups sg) B) (tsubst sg a)) (tsubst pS (tsubst (ups sg) b)) (tsubst sg a).
Proof. cbn [tsubst]. rewrite tsubst_tinst, pS_sub. reflexivity. Qed.
Lemma letbox_ren r B a b :
  tren r (tSqE (tinst B a) (tsubst pS b) a) = tSqE (tinst (tren (upr r) B) (tren r a)) (tsubst pS (tren (upr r) b)) (tren r a).
Proof. ren_from_sub letbox_sub. Qed.

(** ** The translation commutes with renaming and substitution *)

Lemma nt_ren t : forall r, nt (ren r t) = tren r (nt t).
Proof.
  induction t; intros r; cbn [ren nt];
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5, ?IHt6;
    rewrite ?idT_ren, ?reflT_ren, ?JT_ren, ?sigT_ren, ?pairT_ren, ?fstT_ren, ?letbox_ren, ?R_sub;
    try reflexivity.
  cbn. unfold R. rewrite !tren_as_tsubst. cbn. tsig.
Qed.

Lemma nt_wk t : nt (wk t) = twk (nt t).
Proof. apply nt_ren. Qed.

Lemma nt_ups_ext s n : nt (Syntax.ups s n) = ups (fun m => nt (s m)) n.
Proof. destruct n; cbn; [reflexivity|]. apply nt_wk. Qed.

Lemma nt_ups1 s t : tsubst (fun n => nt (Syntax.ups s n)) t = tsubst (ups (fun n => nt (s n))) t.
Proof. apply tsubst_ext, nt_ups_ext. Qed.

Lemma nt_ups2 s t :
  tsubst (fun n => nt (Syntax.ups (Syntax.ups s) n)) t = tsubst (ups (ups (fun n => nt (s n)))) t.
Proof. apply tsubst_ext. intros n. rewrite nt_ups_ext. apply ups_ext, nt_ups_ext. Qed.

Lemma nt_ups3 s t :
  tsubst (fun n => nt (Syntax.ups (Syntax.ups (Syntax.ups s)) n)) t = tsubst (ups (ups (ups (fun n => nt (s n))))) t.
Proof.
  apply tsubst_ext. intros n. rewrite nt_ups_ext. apply ups_ext. intros m.
  rewrite nt_ups_ext. apply ups_ext, nt_ups_ext.
Qed.

Lemma nt_subst t : forall s, nt (subst s t) = tsubst (fun n => nt (s n)) (nt t).
Proof.
  induction t; intros s; cbn [subst nt ups_n];
    rewrite ?IHt, ?IHt1, ?IHt2, ?IHt3, ?IHt4, ?IHt5, ?IHt6;
    cbn [tsubst];
    rewrite ?idT_sub, ?reflT_sub, ?JT_sub, ?sigT_sub, ?pairT_sub, ?fstT_sub, ?letbox_sub, ?R_sub,
      ?tsubst_tinst, ?pS_sub;
    rewrite ?nt_ups3, ?nt_ups2, ?nt_ups1; reflexivity.
Qed.

(** Corollaries for the substitutions used by the rules. *)

Lemma nt_inst1 B a : nt (inst1 B a) = tinst (nt B) (nt a).
Proof. unfold inst1, tinst. rewrite nt_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

(** [t[e/0, b/1, a/2]]. *)
Definition s3 (e b a : ttm) : nat -> ttm := scons e (scons b (scons a tV)).

Lemma nt_inst3 B a b e : nt (inst3 B a b e) = tsubst (s3 (nt e) (nt b) (nt a)) (nt B).
Proof. unfold inst3. rewrite nt_subst. apply tsubst_ext. intros [|[|[|n]]]; reflexivity. Qed.

(** The substitution [z ↦ (z, z, refl z)]. *)
Definition rfs (kA : kind) : nat -> ttm := scons (reflT kA) (scons (tV 0) (scons (tV 0) (fun n => tV (S n)))).

Lemma nt_reflinst kA B : nt (reflinst kA B) = tsubst (rfs kA) (nt B).
Proof. unfold reflinst. rewrite nt_subst. apply tsubst_ext. intros [|[|[|n]]]; reflexivity. Qed.

(** The substitution [y ↦ |(⋆, x)|]. *)
Definition bxs : nat -> ttm := scons (tSqI (tPair tTt (tV 0))) (fun n => tV (S n)).

Lemma nt_boxinst B : nt (boxinst B) = tsubst bxs (nt B).
Proof. unfold boxinst. rewrite nt_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma nt_sinl k C : nt (subst (sinlI k) C) = tsubst sinl (nt C).
Proof. rewrite nt_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma nt_sinr k C : nt (subst (sinrI k) C) = tsubst sinr (nt C).
Proof. rewrite nt_subst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

(** The translated context of a [J] motive. *)
Definition Jctx_t (G : list ttm) (A : ttm) (kA : kind) : list ttm :=
  idT kA (twk (twk A)) (tV 1) (tV 0) :: twk A :: A :: G.

Lemma nctx_Jctx G A kA : nctx (Jctx G A kA) = Jctx_t (nctx G) (nt A) kA.
Proof. unfold Jctx, Jctx_t. cbn [nctx nt]. now rewrite !nt_wk. Qed.

(** ** Variables *)

Lemma nt_lookup :
  (forall G n A k, lookup G n A k -> tnth (nctx G) n = Some (nt A)) /\
  (forall G n A k, clookup G n A k -> tnth (nctx G) n = Some (nt A)).
Proof.
  apply look_mut; intros; cbn [nctx tnth]; rewrite ?nt_wk; try assumption; try reflexivity;
    match goal with H : tnth _ _ = _ |- _ => rewrite H; reflexivity end.
Qed.

(** ** Derived rules of the target *)

Lemma shift_twk X : tsubst (fun n => tV (S n)) X = twk X.
Proof. unfold twk. symmetry. apply tren_as_tsubst. Qed.

Lemma wf_inv G A : twf (A :: G) -> twf G /\ exists s, tty G A (tSort s).
Proof. intros H. inversion H; subst. eauto. Qed.

Lemma ty_dom G A t T : tty (A :: G) t T -> exists s, tty G A (tSort s).
Proof. intros H. apply ty_wf, wf_inv in H. tauto. Qed.

Lemma sbs_id G : twf G -> sbs tV G G.
Proof. intros HG n A E. rewrite tsubst_id. apply T_var; assumption. Qed.

Lemma sbs_wk1 G X : twf (X :: G) -> sbs (fun n => tV (S n)) (X :: G) G.
Proof. intros HG n A E. rewrite shift_twk. apply T_var; [exact HG|]. cbn. rewrite E. reflexivity. Qed.

Lemma sbs_wk2 G X Y : twf (X :: Y :: G) -> sbs (fun n => tV (S (S n))) (X :: Y :: G) G.
Proof.
  intros HG n A E. replace (tsubst _ A) with (twk (twk A)) by tsig.
  apply T_var; [exact HG|]. cbn. rewrite E. reflexivity.
Qed.

Lemma seqs_refl sg G D : sbs sg G D -> seqs sg sg G D.
Proof. intros H n A E. apply E_refl, H, E. Qed.

(** A single-variable substitution below a new last variable [Z]. *)
Lemma sbs_shift G Z Y x : twf (Z :: G) -> tty (Z :: G) x (twk Y) ->
  sbs (scons x (fun n => tV (S n))) (Z :: G) (Y :: G).
Proof. intros HG Hx. apply sbs_scons; [exact HG | apply sbs_wk1, HG | now rewrite shift_twk]. Qed.

Lemma func_shift G Z Y t T x x' : twf (Z :: G) -> tty (Y :: G) t T ->
  tty (Z :: G) x (twk Y) -> tty (Z :: G) x' (twk Y) -> teq (Z :: G) x x' (twk Y) ->
  teq (Z :: G) (tsubst (scons x (fun n => tV (S n))) t) (tsubst (scons x' (fun n => tV (S n))) t)
      (tsubst (scons x (fun n => tV (S n))) T).
Proof.
  intros HG Ht Hx Hx' Hxx. eapply func_ty; [exact HG | apply sbs_shift; eauto | apply sbs_shift; eauto | | exact Ht].
  apply seqs_scons; [apply seqs_refl, sbs_wk1, HG | now rewrite shift_twk].
Qed.

Lemma T_wkS G A s X s' : tty G A (tSort s) -> tty G X (tSort s') -> tty (X :: G) (twk A) (tSort s).
Proof. intros. change (tSort s) with (twk (tSort s)). eapply T_wk; eauto. Qed.

Lemma E_wkS G A B s X s' : teq G A B (tSort s) -> tty G X (tSort s') -> teq (X :: G) (twk A) (twk B) (tSort s).
Proof. intros. change (tSort s) with (twk (tSort s)). eapply E_wk; eauto. Qed.

(** Context conversion at the last variable. *)
Lemma sbs_conv G A A' s : twf G -> tty G A' (tSort s) -> teq G A A' (tSort s) -> sbs tV (A' :: G) (A :: G).
Proof.
  intros HG HA' HAA. assert (HG' : twf (A' :: G)) by (eapply twf_cons; eauto).
  intros [|n] B E; cbn in E; rewrite tsubst_id.
  - injection E as <-. eapply (T_conv _ _ _ _ s); [apply T_var; [exact HG' | reflexivity] |].
    eapply E_wkS; [apply E_sym, HAA | exact HA'].
  - apply T_var; [exact HG'|]. exact E.
Qed.

Lemma ctx_conv G A A' s t T : twf G -> tty G A' (tSort s) -> teq G A A' (tSort s) ->
  tty (A :: G) t T -> tty (A' :: G) t T.
Proof.
  intros HG HA' HAA Ht. assert (HG' : twf (A' :: G)) by (eapply twf_cons; eauto).
  pose proof (subst_ty _ _ _ _ _ HG' (sbs_conv _ _ _ _ HG HA' HAA) Ht) as H.
  rewrite !tsubst_id in H. exact H.
Qed.

(** Sorts. *)

Lemma srt_kpi kA kB : pimax (srt kA) (srt kB) = srt (kpi kA kB).
Proof. destruct kA, kB; reflexivity. Qed.

Lemma T_sort_u G k : twf G -> tty G (tSort (srt k)) (tSort (srt (usort k))).
Proof. destruct k; cbn; intros; [apply T_sortU | apply T_sortS]; assumption. Qed.

(** ** The relevant wrapper [R A = Σ(_ : 1). A] *)

Lemma R_ty G A s : tty G A (tSort s) -> tty G (R A) (tSort (TU (slvl s))).
Proof.
  intros HA. pose proof (ty_wf _ _ _ HA) as HG. unfold R.
  change (TU (slvl s)) with (TU (max 0 (slvl s))).
  eapply T_sig; [apply T_unit, HG | eapply T_wkS; [exact HA | apply T_unit, HG]].
Qed.

Lemma R_pair_ty G A s a : tty G A (tSort s) -> tty G a A -> tty G (tPair tTt a) (R A).
Proof.
  intros HA Ha. pose proof (ty_wf _ _ _ HA) as HG. unfold R.
  eapply T_pair with (i := 0) (s := s);
    [apply T_unit, HG | eapply T_wkS; [exact HA | apply T_unit, HG] | apply T_tt, HG | rewrite tinst_twk; exact Ha].
Qed.

Lemma R_snd_ty G A p : tty G p (R A) -> tty G (tSnd p) A.
Proof. intros H. unfold R in H. eapply T_snd'; [exact H | apply tinst_twk]. Qed.

Lemma R_eq G A A' s : tty G A (tSort s) -> teq G A A' (tSort s) -> teq G (R A) (R A') (tSort (TU (slvl s))).
Proof.
  intros HA HAA. pose proof (ty_wf _ _ _ HA) as HG. unfold R.
  change (TU (slvl s)) with (TU (max 0 (slvl s))).
  eapply C_sig; [apply T_unit, HG | apply E_refl, T_unit, HG | eapply E_wkS; [exact HAA | apply T_unit, HG]].
Qed.

Lemma sbs_pS G A s : twf G -> tty G A (tSort s) -> sbs pS (R A :: G) (A :: G).
Proof.
  intros HG HA. assert (HG' : twf (R A :: G)) by (eapply twf_cons; [exact HG | eapply R_ty; eauto]).
  apply sbs_shift; [exact HG'|]. apply R_snd_ty. apply T_var; [exact HG'|]. cbn. f_equal. tsig.
Qed.

(** [B[snd (⋆, a)/x]] is [B[a/x]] when [x] ranges over a proposition. *)
Lemma pS_inst_eq G A B s a : tty G A (tSort TS) -> tty (A :: G) B (tSort s) -> tty G a A ->
  teq G (tinst (tsubst pS B) (tPair tTt a)) (tinst B a) (tSort s).
Proof.
  intros HA HB Ha. replace (tinst (tsubst pS B) (tPair tTt a)) with (tinst B (tSnd (tPair tTt a))) by tsig.
  change (tSort s) with (tinst (tSort s) (tSnd (tPair tTt a))).
  eapply E_func; [exact HA | exact HB |]. apply E_irr; [exact HA | | exact Ha].
  eapply R_snd_ty, R_pair_ty; eauto.
Qed.

(** ** Sums *)

Lemma sbs_sinl G A B i : twf G -> tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) ->
  sbs sinl (A :: G) (tSum A B :: G).
Proof.
  intros HG HA HB. assert (HG' : twf (A :: G)) by (eapply twf_cons; eauto).
  apply sbs_shift; [exact HG'|]. cbn. eapply T_inl with (i := i).
  - apply T_var; [exact HG' | reflexivity].
  - eapply T_wkS; eauto.
Qed.

Lemma sbs_sinr G A B i : twf G -> tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) ->
  sbs sinr (B :: G) (tSum A B :: G).
Proof.
  intros HG HA HB. assert (HG' : twf (B :: G)) by (eapply twf_cons; eauto).
  apply sbs_shift; [exact HG'|]. cbn. eapply T_inr with (i := i).
  - apply T_var; [exact HG' | reflexivity].
  - eapply T_wkS; eauto.
Qed.

(** ** Σ-types, by the sorts of their components *)

Lemma sig_form G A B kA kB : tty G A (tSort (srt kA)) -> tty (A :: G) B (tSort (srt kB)) ->
  tty G (sigT kA kB A B) (tSort (srt (ksig kA kB))).
Proof.
  intros HA HB. pose proof (ty_wf _ _ _ HA) as HG.
  destruct kA as [i|], kB as [j|]; unfold sigT; cbn [isPT srt ksig lvl] in *.
  - exact (T_sig _ _ _ i (TU j) HA HB).
  - exact (T_sig _ _ _ i TS HA HB).
  - exact (T_sig _ _ _ 0 (TU j) (R_ty _ _ _ HA) (subst_ty _ _ _ _ _ (twf_cons _ _ _ HG (R_ty _ _ _ HA)) (sbs_pS _ _ _ HG HA) HB)).
  - exact (TTyping.T_sigS _ _ _ HA HB).
Qed.

Lemma pair_ty G A B kA kB a b : tty G A (tSort (srt kA)) -> tty (A :: G) B (tSort (srt kB)) ->
  tty G a A -> tty G b (tinst B a) -> tty G (pairT kA kB a b) (sigT kA kB A B).
Proof.
  intros HA HB Ha Hb. pose proof (ty_wf _ _ _ HA) as HG.
  destruct kA as [i|], kB as [j|]; unfold sigT, pairT; cbn [isPT srt] in *.
  - eapply T_pair; eauto.
  - eapply T_pair; eauto.
  - assert (HG' : twf (R A :: G)) by (eapply twf_cons; [exact HG | eapply R_ty; eauto]).
    eapply T_pair with (i := 0) (s := TU j); [exact (R_ty _ _ _ HA) | | eapply R_pair_ty; eauto |].
    + exact (subst_ty _ _ _ _ _ HG' (sbs_pS _ _ _ HG HA) HB).
    + eapply T_conv; [exact Hb | apply E_sym; eapply pS_inst_eq; eauto].
  - eapply T_pairS; eauto.
Qed.

Lemma fst_ty G A B kA kB p : tty G p (sigT kA kB A B) -> tty G (fstT kA kB p) A.
Proof.
  intros Hp. destruct kA as [i|], kB as [j|]; unfold sigT, fstT in *; cbn [isPT] in *;
    try (eapply T_fst; exact Hp). eapply R_snd_ty, T_fst, Hp.
Qed.

Lemma snd_ty G A B kA kB p : tty G p (sigT kA kB A B) -> tty G (tSnd p) (tinst B (fstT kA kB p)).
Proof.
  intros Hp. destruct kA as [i|], kB as [j|]; unfold sigT, fstT in *; cbn [isPT] in *;
    try (eapply T_snd; exact Hp). eapply T_snd'; [exact Hp | tsig].
Qed.

Lemma sig_beta1 G A B kA kB a b : tty G A (tSort (srt kA)) -> tty (A :: G) B (tSort (srt kB)) ->
  tty G a A -> tty G b (tinst B a) -> teq G (fstT kA kB (pairT kA kB a b)) a A.
Proof.
  intros HA HB Ha Hb. destruct kA as [i|].
  - destruct kB; unfold fstT, pairT; cbn [isPT srt] in *; eapply E_fst; eauto.
  - apply E_irr; [exact HA | | exact Ha]. eapply fst_ty, pair_ty; eauto.
Qed.

Lemma sig_beta2 G A B kA kB a b : tty G A (tSort (srt kA)) -> tty (A :: G) B (tSort (srt kB)) ->
  tty G a A -> tty G b (tinst B a) -> teq G (tSnd (pairT kA kB a b)) b (tinst B a).
Proof.
  intros HA HB Ha Hb. pose proof (ty_wf _ _ _ HA) as HG.
  destruct kA as [i|], kB as [j|]; unfold pairT; cbn [isPT srt] in *.
  - eapply E_snd; eauto.
  - eapply E_snd; eauto.
  - assert (HG' : twf (R A :: G)) by (eapply twf_cons; [exact HG | eapply R_ty; eauto]).
    assert (HE := pS_inst_eq _ _ _ _ _ HA HB Ha).
    eapply E_conv; [ eapply E_snd with (i := 0) (s := TU j) | exact HE].
    + exact (R_ty _ _ _ HA).
    + exact (subst_ty _ _ _ _ _ HG' (sbs_pS _ _ _ HG HA) HB).
    + eapply R_pair_ty; eauto.
    + eapply T_conv; [exact Hb | apply E_sym, HE].
  - apply E_irr; [ | | exact Hb].
    + change (tSort TS) with (tinst (tSort TS) a). eapply T_subst; eauto.
    + eapply (T_conv _ _ _ _ TS); [ apply (snd_ty _ A B kP kP), (pair_ty _ A B kP kP); eauto |].
      change (tSort TS) with (tinst (tSort TS) (fstT kP kP (pairT kP kP a b))).
      eapply E_func; [exact HA | exact HB | apply (sig_beta1 _ A B kP kP); eauto].
Qed.

Lemma sig_eta G A B kA kB p : tty G A (tSort (srt kA)) -> tty (A :: G) B (tSort (srt kB)) ->
  tty G p (sigT kA kB A B) -> teq G p (pairT kA kB (fstT kA kB p) (tSnd p)) (sigT kA kB A B).
Proof.
  intros HA HB Hp. pose proof (ty_wf _ _ _ HA) as HG.
  destruct kA as [i|], kB as [j|]; unfold sigT, pairT, fstT in *; cbn [isPT srt] in *;
    try (apply E_sig_eta; exact Hp).
  assert (HG' : twf (R A :: G)) by (eapply twf_cons; [exact HG | eapply R_ty; eauto]).
  eapply E_trans; [apply E_sig_eta, Hp |].
  eapply C_pair with (i := 0) (s := TU j); [exact (R_ty _ _ _ HA) | exact (subst_ty _ _ _ _ _ HG' (sbs_pS _ _ _ HG HA) HB) | |].
  - pose proof (T_fst _ _ _ _ Hp) as Hf. unfold R in *.
    eapply E_trans; [apply E_sig_eta, Hf |].
    eapply C_pair with (i := 0) (s := TS); [apply T_unit, HG | eapply T_wkS; [exact HA | apply T_unit, HG] | |].
    + apply E_unit_eta. eapply T_fst, Hf.
    + apply E_refl. eapply T_snd, Hf.
  - apply E_refl. eapply T_snd, Hp.
Qed.

Lemma sig_cong G A A' B B' kA kB : tty G A (tSort (srt kA)) -> teq G A A' (tSort (srt kA)) ->
  teq (A :: G) B B' (tSort (srt kB)) -> teq G (sigT kA kB A B) (sigT kA kB A' B') (tSort (srt (ksig kA kB))).
Proof.
  intros HA HAA HBB. pose proof (ty_wf _ _ _ HA) as HG.
  destruct kA as [i|], kB as [j|]; unfold sigT; cbn [isPT srt ksig lvl] in *.
  - exact (C_sig _ _ _ _ _ i (TU j) HA HAA HBB).
  - exact (C_sig _ _ _ _ _ i TS HA HAA HBB).
  - assert (HG' : twf (R A :: G)) by (eapply twf_cons; [exact HG | eapply R_ty; eauto]).
    exact (C_sig _ _ _ _ _ 0 (TU j) (R_ty _ _ _ HA) (R_eq _ _ _ _ HA HAA)
             (subst_eq _ _ _ _ _ _ HG' (sbs_pS _ _ _ HG HA) HBB)).
  - exact (C_sigS _ _ _ _ _ HA HAA HBB).
Qed.

Lemma pair_cong G A B kA kB a a' b b' : tty G A (tSort (srt kA)) -> tty (A :: G) B (tSort (srt kB)) ->
  tty G a A -> tty G a' A -> teq G a a' A -> tty G b (tinst B a) -> tty G b' (tinst B a) ->
  teq G b b' (tinst B a) -> teq G (pairT kA kB a b) (pairT kA kB a' b') (sigT kA kB A B).
Proof.
  intros HA HB Ha Ha' Haa Hb Hb' Hbb. pose proof (ty_wf _ _ _ HA) as HG.
  destruct kA as [i|], kB as [j|]; unfold sigT, pairT; cbn [isPT srt] in *.
  - eapply C_pair; eauto.
  - eapply C_pair; eauto.
  - assert (HG' : twf (R A :: G)) by (eapply twf_cons; [exact HG | eapply R_ty; eauto]).
    eapply C_pair with (i := 0) (s := TU j); [exact (R_ty _ _ _ HA) | exact (subst_ty _ _ _ _ _ HG' (sbs_pS _ _ _ HG HA) HB) | |].
    + unfold R. eapply C_pair with (i := 0) (s := TS); [apply T_unit, HG | eapply T_wkS; [exact HA | apply T_unit, HG] | |].
      * apply E_refl, T_tt, HG.
      * rewrite tinst_twk. exact Haa.
    + eapply E_conv; [exact Hbb | apply E_sym; eapply pS_inst_eq; eauto].
  - apply E_irr; [eapply TTyping.T_sigS; eauto | eapply (pair_ty _ A B kP kP); eauto |].
    eapply (pair_ty _ A B kP kP); eauto. eapply (T_conv _ _ _ _ TS); [exact Hb' |].
    change (tSort TS) with (tinst (tSort TS) a). eapply E_func; eauto.
Qed.

Lemma fst_cong G A B kA kB p p' : teq G p p' (sigT kA kB A B) -> teq G (fstT kA kB p) (fstT kA kB p') A.
Proof.
  intros Hp. destruct kA as [i|], kB as [j|]; unfold sigT, fstT in *; cbn [isPT] in *;
    try (eapply C_fst; exact Hp).
  pose proof (C_fst _ _ _ _ _ Hp) as H. unfold R in H. rewrite <- (tinst_twk A (tFst (tFst p))).
  eapply C_snd, H.
Qed.

Lemma snd_cong G A B kA kB p p' : teq G p p' (sigT kA kB A B) ->
  teq G (tSnd p) (tSnd p') (tinst B (fstT kA kB p)).
Proof.
  intros Hp. destruct kA as [i|], kB as [j|]; unfold sigT, fstT in *; cbn [isPT] in *;
    try (eapply C_snd; exact Hp).
  replace (tinst B (tSnd (tFst p))) with (tinst (tsubst pS B) (tFst p)) by tsig.
  eapply C_snd, Hp.
Qed.

(** ** Identity types and [J] *)

Lemma idT_form G A a b k : tty G A (tSort (srt k)) -> tty G a A -> tty G b A ->
  tty G (idT k A a b) (tSort (srt (kT (lvl k)))).
Proof.
  intros HA Ha Hb. destruct k as [i|]; cbn.
  - eapply T_id; eauto.
  - apply T_unit. eapply ty_wf, HA.
Qed.

Lemma reflT_ty G A a k : tty G a A -> tty G (reflT k) (idT k A a a).
Proof. intros Ha. destruct k; cbn; [eapply T_refl, Ha | apply T_tt; eapply ty_wf, Ha]. Qed.

Lemma idT_cong G A A' a a' b b' k : tty G A (tSort (srt k)) -> teq G A A' (tSort (srt k)) ->
  teq G a a' A -> teq G b b' A -> teq G (idT k A a b) (idT k A' a' b') (tSort (srt (kT (lvl k)))).
Proof.
  intros HA HAA Haa Hbb. destruct k as [i|]; cbn.
  - eapply C_id; [exact HAA | exact Haa | exact Hbb].
  - apply E_refl, T_unit. eapply ty_wf, HA.
Qed.

(** The context [Γ, y : A, p : Id(A, a, y)] of the based [J] of the target. *)
Definition JctxA (G : list ttm) (A a : ttm) : list ttm := tId (twk A) (twk a) (tV 0) :: A :: G.

Lemma JctxA_head G A a i : tty G A (tSort (TU i)) -> tty G a A ->
  tty (A :: G) (tId (twk A) (twk a) (tV 0)) (tSort (TU i)).
Proof.
  intros HA Ha. assert (HG1 : twf (A :: G)) by (eapply twf_cons; [eapply ty_wf, HA | exact HA]).
  eapply T_id; [eapply T_wkS; eauto | eapply T_wk; eauto | apply T_var; [exact HG1 | reflexivity]].
Qed.

Lemma twf_JctxA G A a i : tty G A (tSort (TU i)) -> tty G a A -> twf (JctxA G A a).
Proof.
  intros HA Ha. eapply twf_cons; [eapply twf_cons; [eapply ty_wf, HA | exact HA] | eapply JctxA_head; eauto].
Qed.

Lemma sbs_Jsub G A a a' i : tty G A (tSort (TU i)) -> tty G a A -> tty G a' A -> teq G a a' A ->
  sbs (Jsub a') (JctxA G A a) (Jctx_t G A (kT i)).
Proof.
  intros HA Ha Ha' Haa. pose proof (twf_JctxA _ _ _ _ HA Ha) as HJ. pose proof (JctxA_head _ _ _ _ HA Ha) as HX.
  unfold Jsub, Jctx_t, JctxA in *.
  apply sbs_scons; [exact HJ | apply sbs_scons; [exact HJ | apply sbs_scons; [exact HJ | apply sbs_wk2, HJ |] |] |].
  - replace (tsubst _ A) with (twk (twk A)) by tsig.
    eapply T_wk; [eapply T_wk; [exact Ha' | exact HA] | exact HX].
  - replace (tsubst _ (twk A)) with (twk (twk A)) by tsig. apply T_var; [exact HJ | reflexivity].
  - replace (tsubst _ (idT (kT i) (twk (twk A)) (tV 1) (tV 0))) with (tId (twk (twk A)) (twk (twk a')) (tV 1)) by tsig.
    eapply (T_conv _ _ _ _ (TU i)); [apply T_var; [exact HJ | reflexivity] |].
    change (twk (tId (twk A) (twk a) (tV 0))) with (tId (twk (twk A)) (twk (twk a)) (tV 1)).
    eapply C_id.
    + apply E_refl. eapply T_wkS; [eapply T_wkS; [exact HA | exact HA] | exact HX].
    + eapply E_wk; [eapply E_wk; [exact Haa | exact HA] | exact HX].
    + apply E_refl. apply T_var; [exact HJ | reflexivity].
Qed.

Lemma seqs_Jsub G A a a' i : tty G A (tSort (TU i)) -> tty G a A -> tty G a' A -> teq G a a' A ->
  seqs (Jsub a) (Jsub a') (JctxA G A a) (Jctx_t G A (kT i)).
Proof.
  intros HA Ha Ha' Haa. pose proof (sbs_Jsub _ _ _ _ _ HA Ha Ha (E_refl _ _ _ Ha)) as Hs.
  pose proof (JctxA_head _ _ _ _ HA Ha) as HX.
  intros [|[|[|n]]] T E; try (apply E_refl; exact (Hs _ _ E)).
  cbn in E. injection E as <-. unfold Jsub. cbn [scons].
  replace (tsubst _ (twk (twk (twk A)))) with (twk (twk A)) by tsig.
  eapply E_wk; [eapply E_wk; [exact Haa | exact HA] | exact HX].
Qed.

Lemma sbs_s3 G A a b e kA : twf G -> tty G a A -> tty G b A -> tty G e (idT kA A a b) ->
  sbs (s3 e b a) G (Jctx_t G A kA).
Proof.
  intros HG Ha Hb He. unfold s3, Jctx_t.
  apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_id, HG |] |] |].
  - rewrite tsubst_id. exact Ha.
  - change (tsubst (scons a tV) (twk A)) with (tinst (twk A) a). rewrite tinst_twk. exact Hb.
  - rewrite idT_sub. replace (tsubst _ (twk (twk A))) with A by tsig. exact He.
Qed.

Lemma seqs_s3 G A a b e a' b' e' kA : twf G -> teq G a a' A -> teq G b b' A -> teq G e e' (idT kA A a b) ->
  seqs (s3 e b a) (s3 e' b' a') G (Jctx_t G A kA).
Proof.
  intros HG Ha Hb He. unfold s3, Jctx_t.
  apply seqs_scons; [apply seqs_scons; [apply seqs_scons; [apply seqs_refl, sbs_id, HG |] |] |].
  - rewrite tsubst_id. exact Ha.
  - change (tsubst (scons a tV) (twk A)) with (tinst (twk A) a). rewrite tinst_twk. exact Hb.
  - rewrite idT_sub. replace (tsubst _ (twk (twk A))) with A by tsig. exact He.
Qed.

Lemma sbs_rfs G A kA : twf (A :: G) -> sbs (rfs kA) (A :: G) (Jctx_t G A kA).
Proof.
  intros HG. unfold rfs, Jctx_t.
  apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_scons; [exact HG | apply sbs_wk1, HG |] |] |].
  - rewrite shift_twk. apply T_var; [exact HG | reflexivity].
  - replace (tsubst _ (twk A)) with (twk A) by tsig. apply T_var; [exact HG | reflexivity].
  - rewrite idT_sub. replace (tsubst _ (twk (twk A))) with (twk A) by tsig.
    apply reflT_ty. apply T_var; [exact HG | reflexivity].
Qed.

(** At a proposition, all instances of the motive agree. *)
Lemma J_conv_P G A B s a b e a' b' e' :
  tty G A (tSort TS) -> tty (Jctx_t G A kP) B (tSort s) ->
  tty G a A -> tty G b A -> tty G e tUnit -> tty G a' A -> tty G b' A -> tty G e' tUnit ->
  teq G (tsubst (s3 e b a) B) (tsubst (s3 e' b' a') B) (tSort s).
Proof.
  intros HA HB Ha Hb He Ha' Hb' He'. pose proof (ty_wf _ _ _ HA) as HG.
  change (tSort s) with (tsubst (s3 e b a) (tSort s)).
  eapply func_ty; [exact HG | apply (sbs_s3 G A a b e kP); auto | apply (sbs_s3 G A a' b' e' kP); auto | | exact HB].
  apply (seqs_s3 G A a b e a' b' e' kP); [exact HG | apply E_irr; auto | apply E_irr; auto |].
  cbn. eapply E_trans; [apply E_unit_eta, He | apply E_sym, E_unit_eta, He'].
Qed.

Lemma J_ty G A B d a b e kA s :
  tty G A (tSort (srt kA)) -> tty (Jctx_t G A kA) B (tSort s) -> tty (A :: G) d (tsubst (rfs kA) B) ->
  tty G a A -> tty G b A -> tty G e (idT kA A a b) -> tty G (JT kA B d a e) (tsubst (s3 e b a) B).
Proof.
  intros HA HB Hd Ha Hb He. pose proof (ty_wf _ _ _ HA) as HG. destruct kA as [i|]; cbn [JT srt] in *.
  - replace (tsubst (s3 e b a) B) with (tinst2 (tsubst (Jsub a) B) b e) by tsig.
    eapply T_J with (i := i) (s := s); [exact HA | exact Ha | | | exact He].
    + change (tSort s) with (tsubst (Jsub a) (tSort s)).
      eapply subst_ty; [eapply twf_JctxA; eauto | eapply sbs_Jsub; eauto using E_refl | exact HB].
    + replace (tinst2 (tsubst (Jsub a) B) a tRefl) with (tinst (tsubst (rfs (kT i)) B) a) by tsig.
      eapply T_subst; eauto.
  - eapply (T_conv _ _ _ _ s); [eapply T_subst; eauto |].
    replace (tinst (tsubst (rfs kP) B) a) with (tsubst (s3 tTt a a) B) by tsig.
    eapply J_conv_P; eauto. apply T_tt, HG.
Qed.

Lemma J_beta G A B d a kA s :
  tty G A (tSort (srt kA)) -> tty (Jctx_t G A kA) B (tSort s) -> tty (A :: G) d (tsubst (rfs kA) B) ->
  tty G a A -> teq G (JT kA B d a (reflT kA)) (tinst d a) (tsubst (s3 (reflT kA) a a) B).
Proof.
  intros HA HB Hd Ha. pose proof (ty_wf _ _ _ HA) as HG. destruct kA as [i|]; cbn [JT srt reflT] in *.
  - replace (tsubst (s3 tRefl a a) B) with (tinst2 (tsubst (Jsub a) B) a tRefl) by tsig.
    eapply E_J_beta with (i := i) (s := s); [exact HA | exact Ha | |].
    + change (tSort s) with (tsubst (Jsub a) (tSort s)).
      eapply subst_ty; [eapply twf_JctxA; eauto | eapply sbs_Jsub; eauto using E_refl | exact HB].
    + replace (tinst2 (tsubst (Jsub a) B) a tRefl) with (tinst (tsubst (rfs (kT i)) B) a) by tsig.
      eapply T_subst; eauto.
  - apply E_refl. replace (tsubst (s3 tTt a a) B) with (tinst (tsubst (rfs kP) B) a) by tsig.
    eapply T_subst; eauto.
Qed.

Lemma J_cong G A B B' d d' a a' b b' e e' kA s :
  tty G A (tSort (srt kA)) -> tty (Jctx_t G A kA) B (tSort s) -> tty (Jctx_t G A kA) B' (tSort s) ->
  teq (Jctx_t G A kA) B B' (tSort s) ->
  tty (A :: G) d (tsubst (rfs kA) B) -> tty (A :: G) d' (tsubst (rfs kA) B) -> teq (A :: G) d d' (tsubst (rfs kA) B) ->
  tty G a A -> tty G a' A -> teq G a a' A -> tty G b A -> tty G b' A -> teq G b b' A ->
  tty G e (idT kA A a b) -> tty G e' (idT kA A a b) -> teq G e e' (idT kA A a b) ->
  teq G (JT kA B d a e) (JT kA B' d' a' e') (tsubst (s3 e b a) B) /\
  tty G (JT kA B' d' a' e') (tsubst (s3 e b a) B).
Proof.
  intros HA HB HB' HBB Hd Hd' Hdd Ha Ha' Haa Hb Hb' Hbb He He' Hee.
  pose proof (ty_wf _ _ _ HA) as HG. assert (HG1 : twf (A :: G)) by (eapply twf_cons; eauto).
  (* [d[a/z] ≡ d'[a'/z]] *)
  assert (Hda : teq G (tinst d a) (tinst d' a') (tinst (tsubst (rfs kA) B) a)).
  { eapply E_trans; [eapply E_subst; eauto | eapply E_func; eauto]. }
  assert (He'2 : tty G e' (idT kA A a' b')).
  { eapply (T_conv _ _ _ _ (srt (kT (lvl kA)))); [exact He' | apply idT_cong; auto using E_refl]. }
  assert (Hd'2 : tty (A :: G) d' (tsubst (rfs kA) B')).
  { eapply (T_conv _ _ _ _ s); [exact Hd' |].
    change (tSort s) with (tsubst (rfs kA) (tSort s)). eapply subst_eq; [exact HG1 | apply sbs_rfs, HG1 | exact HBB]. }
  (* the type of the right-hand side *)
  assert (Hty : teq G (tsubst (s3 e' b' a') B') (tsubst (s3 e b a) B) (tSort s)).
  { assert (Hs : sbs (s3 e b a) G (Jctx_t G A kA)) by (apply sbs_s3; auto).
    assert (Hs' : sbs (s3 e' b' a') G (Jctx_t G A kA)) by (apply sbs_s3; auto).
    eapply E_trans; [apply E_sym | apply E_sym].
    - change (tSort s) with (tsubst (s3 e' b' a') (tSort s)). eapply subst_eq; eauto.
    - change (tSort s) with (tsubst (s3 e b a) (tSort s)). eapply func_ty; eauto. apply seqs_s3; auto. }
  split.
  2: { eapply (T_conv _ _ _ _ s); [eapply J_ty; eauto | exact Hty]. }
  destruct kA as [i|]; cbn [JT srt reflT idT] in *.
  - replace (tsubst (s3 e b a) B) with (tinst2 (tsubst (Jsub a) B) b e) by tsig.
    eapply C_J with (i := i) (s := s); [exact HA | exact Ha | | | exact Hee].
    + pose proof (twf_JctxA _ _ _ _ HA Ha) as HJ.
      eapply E_trans; change (tSort s) with (tsubst (Jsub a) (tSort s)).
      * eapply subst_eq; [exact HJ | eapply sbs_Jsub; eauto using E_refl | exact HBB].
      * eapply func_ty; [exact HJ | eapply sbs_Jsub; eauto using E_refl | eapply sbs_Jsub; eauto |
                         eapply seqs_Jsub; eauto | exact HB'].
    + replace (tinst2 (tsubst (Jsub a) B) a tRefl) with (tinst (tsubst (rfs (kT i)) B) a) by tsig. exact Hda.
  - eapply E_conv; [exact Hda |].
    replace (tinst (tsubst (rfs kP) B) a) with (tsubst (s3 tTt a a) B) by tsig.
    eapply J_conv_P; eauto. apply T_tt, HG.
Qed.

(** ** The truncation [‖R A‖] *)

Lemma sq_form G A s : tty G A (tSort s) -> tty G (tSq (R A)) (tSort TS).
Proof. intros HA. eapply T_sq, R_ty, HA. Qed.

Lemma sqI_ty G A s a : tty G A (tSort s) -> tty G a A -> tty G (tSqI (tPair tTt a)) (tSq (R A)).
Proof. intros HA Ha. eapply T_sqI; [eapply R_pair_ty; eauto | eapply R_ty, HA]. Qed.

Lemma sq_cong G A A' s : tty G A (tSort s) -> teq G A A' (tSort s) -> teq G (tSq (R A)) (tSq (R A')) (tSort TS).
Proof. intros HA HAA. eapply C_sq, R_eq; eauto. Qed.

Lemma sqE_ty G A s B a b :
  tty G A (tSort s) -> tty (tSq (R A) :: G) B (tSort TS) -> tty (A :: G) b (tsubst bxs B) ->
  tty G a (tSq (R A)) -> tty G (tSqE (tinst B a) (tsubst pS b) a) (tinst B a).
Proof.
  intros HA HB Hb Ha. pose proof (ty_wf _ _ _ HA) as HG. pose proof (R_ty _ _ _ HA) as HR.
  assert (HG1 : twf (R A :: G)) by (eapply twf_cons; eauto).
  assert (HQ : tty G (tSq (R A)) (tSort TS)) by (eapply sq_form; eauto).
  eapply T_sqE with (A := R A) (i := slvl s); [exact HR | | | exact Ha].
  - change (tSort TS) with (tinst (tSort TS) a). eapply T_subst; eauto.
  - eapply (T_conv _ _ _ _ TS); [exact (subst_ty _ _ _ _ _ HG1 (sbs_pS _ _ _ HG HA) Hb) |].
    replace (tsubst pS (tsubst bxs B)) with (tsubst (scons (tSqI (tPair tTt (tSnd (tV 0)))) (fun n => tV (S n))) B)
      by (unfold bxs; tsig).
    replace (twk (tinst B a)) with (tsubst (scons (twk a) (fun n => tV (S n))) B) by tsig.
    change (tSort TS) with (tsubst (scons (tSqI (tPair tTt (tSnd (tV 0)))) (fun n => tV (S n))) (tSort TS)).
    assert (HwA : tty (R A :: G) (twk A) (tSort s)) by (eapply T_wkS; eauto).
    assert (Hx : tty (R A :: G) (tSqI (tPair tTt (tSnd (tV 0)))) (twk (tSq (R A)))).
    { change (twk (tSq (R A))) with (tSq (twk (R A))). replace (twk (R A)) with (R (twk A)) by tsig.
      eapply sqI_ty; [exact HwA |]. apply R_snd_ty. apply T_var; [exact HG1 |]. cbn. f_equal. tsig. }
    assert (Hx' : tty (R A :: G) (twk a) (twk (tSq (R A)))) by (eapply T_wk; eauto).
    eapply func_shift; [exact HG1 | exact HB | exact Hx | exact Hx' |].
    apply E_irr; [eapply T_wkS; eauto | exact Hx | exact Hx'].
Qed.

(** ** Soundness *)

Ltac prep :=
  cbn [nt nctx srt usort lvl] in *;
  rewrite ?nt_inst1, ?nt_inst3, ?nt_wk, ?nt_reflinst, ?nt_boxinst, ?nt_sinl, ?nt_sinr, ?nctx_Jctx in *;
  cbn [nt nctx srt usort lvl] in *.

Ltac sumk k Hk := destruct k as [?i|]; [|destruct Hk].

Lemma T_substS G A t a s s' : tty G A (tSort s') -> tty (A :: G) t (tSort s) -> tty G a A ->
  tty G (tinst t a) (tSort s).
Proof. intros. change (tSort s) with (tinst (tSort s) a). eapply T_subst; eauto. Qed.

Lemma E_substS G A t u a s s' : tty G A (tSort s') -> teq (A :: G) t u (tSort s) -> tty G a A ->
  teq G (tinst t a) (tinst u a) (tSort s).
Proof. intros. change (tSort s) with (tinst (tSort s) a). eapply E_subst; eauto. Qed.

Lemma E_funcS G A t a a' s s' : tty G A (tSort s') -> tty (A :: G) t (tSort s) -> teq G a a' A ->
  teq G (tinst t a) (tinst t a') (tSort s).
Proof. intros. change (tSort s) with (tinst (tSort s) a). eapply E_func; eauto. Qed.

Ltac tsubS := eapply T_substS.

Theorem nt_sound_strong :
  (forall G, mwf G -> twf (nctx G) /\
     (forall n A k, lookup G n A k -> tty (nctx G) (nt A) (tSort (srt k)))) /\
  (forall G A k, misty G A k -> tty (nctx G) (nt A) (tSort (srt k))) /\
  (forall G t A k, mtyp G t A k ->
     tty (nctx G) (nt t) (nt A) /\ tty (nctx G) (nt A) (tSort (srt k))) /\
  (forall G A B k, mtyeq G A B k ->
     teq (nctx G) (nt A) (nt B) (tSort (srt k)) /\
     tty (nctx G) (nt A) (tSort (srt k)) /\ tty (nctx G) (nt B) (tSort (srt k))) /\
  (forall G a b A k, mtmeq G a b A k ->
     teq (nctx G) (nt a) (nt b) (nt A) /\ tty (nctx G) (nt a) (nt A) /\ tty (nctx G) (nt b) (nt A)).
Proof.
  apply mltt_mut.
  (* ---- mwf ---- *)
  - split; [constructor | intros n A k H; inversion H].
  - intros G A k _ [HG HL] _ HA. prep. split; [eapply twf_cons; eauto |].
    intros n B k' H. inversion H; subst; prep.
    + eapply T_wkS; eauto.
    + eapply T_wkS; [eapply HL; eauto | exact HA].
  (* ---- misty ---- *)
  - intros G A k _ [HA _]. exact HA.
  - intros G A k B k' _ HA _ HB. prep. eapply T_wkS; eauto.
  - intros G A k B k' a _ HB _ [Ha HA]. prep. tsubS; eauto.
  (* ---- mtyp ---- *)
  - (* var *) intros G n A k _ [HG HL] HlA. split; [apply T_var; [exact HG | apply (proj1 nt_lookup _ _ _ _ HlA)] | eauto].
  - (* conv *) intros G a A B k _ [Ha HA] _ [HAB [_ HB]]. split; [eapply T_conv; eauto | exact HB].
  - (* wk *) intros G t A k B k' _ [Ht HA] _ HB. prep. split; [eapply T_wk; eauto | eapply T_wkS; eauto].
  - (* typeform *) intros G i _ [HG _]. prep. split; apply T_sortU, HG.
  - (* propform *) intros G _ [HG _]. prep. split; [apply T_sortS, HG | apply T_sortU, HG].
  - (* cumul *) intros G A i _ [HA _]. prep. split; [eapply ty_lift; [exact HA | lia] | apply T_sortU; eapply ty_wf, HA].
  - (* lift *) intros G t A i _ [Ht HA]. prep. split; [exact Ht | eapply ty_lift; [exact HA | lia]].
  - (* piform *) intros G A B kA kB _ [HA _] _ [HB _]. prep. split.
    + rewrite <- srt_kpi. eapply T_pi; eauto.
    + apply T_sort_u. eapply ty_wf, HA.
  - (* lam *) intros G A b B kA kB _ HA _ [Hb HB]. prep. split; [eapply T_lam; eauto | rewrite <- srt_kpi; eapply T_pi; eauto].
  - (* app *) intros G f a A B kA kB _ [Hf _] _ [Ha HA] _ HB. prep. split; [eapply T_app; eauto | tsubS; eauto].
  - (* unitform *) intros G _ [HG _]. split; [apply T_top, HG | apply T_sortS, HG].
  - (* star *) intros G _ [HG _]. split; [apply T_ttS, HG | apply T_top, HG].
  - (* emptyform *) intros G _ [HG _]. split; [apply T_bot, HG | apply T_sortS, HG].
  - (* exfalso *) intros G a B k _ [Ha _] _ HB. prep. split; [eapply T_botE; eauto | exact HB].
  - (* idform *) intros G A a b k _ [HA _] _ [Ha _] _ [Hb _]. prep.
    split; [apply idT_form; auto | apply T_sortU; eapply ty_wf, HA].
  - (* refl *) intros G A a k _ HA _ [Ha _]. prep. split; [apply reflT_ty, Ha | apply idT_form; auto].
  - (* J *) intros G A B d a b e kA kB _ HA _ HB _ [Hd _] _ [Ha _] _ [Hb _] _ [He _]. prep. split.
    + eapply J_ty; eauto.
    + change (tSort (srt kB)) with (tsubst (s3 (nt e) (nt b) (nt a)) (tSort (srt kB))).
      eapply subst_ty; [eapply ty_wf, HA | apply sbs_s3; [eapply ty_wf, HA | exact Ha | exact Hb | exact He] | exact HB].
  - (* unitTform *) intros G _ [HG _]. split; [apply T_unit, HG | apply T_sortU, HG].
  - (* starT *) intros G _ [HG _]. split; [apply T_tt, HG | apply T_unit, HG].
  - (* sigform *) intros G A B kA kB _ [HA _] _ [HB _]. prep. split; [apply sig_form; auto | apply T_sort_u; eapply ty_wf, HA].
  - (* pair *) intros G A B a b kA kB _ HA _ HB _ [Ha _] _ [Hb _]. prep. split; [apply pair_ty; auto | apply sig_form; auto].
  - (* fst *) intros G A B p kA kB _ [Hp _] _ HA _ HB. prep. split; [eapply fst_ty; eauto | exact HA].
  - (* snd *) intros G A B p kA kB _ [Hp _] _ HA _ HB. prep. split; [eapply snd_ty; eauto | tsubS; [exact HA | exact HB | eapply fst_ty; eauto]].
  - (* sumform *) intros G A B k Hk _ [HA _] _ [HB _]. sumk k Hk. prep.
    split; [apply T_sum; auto | apply T_sortU; eapply ty_wf, HA].
  - (* inl *) intros G A B a k Hk _ HB _ [Ha HA]. sumk k Hk. prep. split; [eapply T_inl; eauto | apply T_sum; auto].
  - (* inr *) intros G A B b k Hk _ HA _ [Hb HB]. sumk k Hk. prep. split; [eapply T_inr; eauto | apply T_sum; auto].
  - (* case *) intros G A B C l r s k kC Hk _ HA _ HB _ HC _ [Hl _] _ [Hr _] _ [Hs _]. sumk k Hk. prep.
    split; [eapply T_case with (A := nt A) (B := nt B); eauto | eapply T_substS with (A := tSum (nt A) (nt B)); [apply T_sum | ..]; eauto].
  - (* subst *) intros G A k t B k' a _ [Ht HB] _ [Ha HA]. prep. split; [eapply T_subst; eauto | tsubS; eauto].
  - (* sqform *) intros G A k _ [HA _]. prep. split; [eapply sq_form; eauto | apply T_sortS; eapply ty_wf, HA].
  - (* sqI *) intros G a A k _ [Ha HA]. prep. split; [eapply sqI_ty; eauto | eapply sq_form; eauto].
  - (* sqE *) intros G A B a b k _ HA _ [Ha _] _ HB _ [Hb _]. prep.
    split; [eapply sqE_ty; eauto | eapply T_substS with (A := tSq (R (nt A))); [eapply sq_form; eauto | eauto ..]].
  (* ---- mtyeq ---- *)
  - intros G A B k _ [H [HA HB]]. prep. auto.
  - intros G A k _ HA. auto using E_refl.
  - intros G A B k _ [H [HA HB]]. auto using E_sym.
  - intros G A B C k _ [H1 [HA _]] _ [H2 [_ HC]]. split; [eapply E_trans; eauto | auto].
  - intros G A B k C k' _ [H [HA HB]] _ HC. prep. split; [eapply E_wkS; eauto | split; eapply T_wkS; eauto].
  - intros G A k B B' k' a _ [H [HB HB']] _ [Ha HA]. prep.
    split; [eapply E_substS; eauto | split; tsubS; eauto].
  (* ---- mtmeq ---- *)
  - (* refl *) intros G a A k _ [Ha _]. auto using E_refl.
  - (* sym *) intros G a b A k _ [H [Ha Hb]]. auto using E_sym.
  - (* trans *) intros G a b c A k _ [H1 [Ha _]] _ [H2 [_ Hc]]. split; [eapply E_trans; eauto | auto].
  - (* conv *) intros G a b A B k _ [H [Ha Hb]] _ [HAB _].
    split; [eapply E_conv; eauto | split; eapply T_conv; eauto].
  - (* wk *) intros G a b A k B k' _ [H [Ha Hb]] _ HB. prep. split; [eapply E_wk; eauto | split; eapply T_wk; eauto].
  - (* cumul *) intros G A B i _ [H [HA HB]]. prep.
    split; [eapply eq_lift; [exact H | lia] | split; eapply ty_lift; eauto].
  - (* lift *) intros G a b A i _ H. exact H.
  - (* sprop_irr *) intros G a b A _ [HA _] _ [Ha _] _ [Hb _]. prep. split; [apply E_irr; auto | auto].
  - (* pi_beta *) intros G A b B a kA kB _ [Hb HB] _ [Ha HA]. prep. split; [| split].
    + eapply E_beta; eauto.
    + eapply T_app; [eapply T_lam; eauto | exact Ha].
    + eapply T_subst; eauto.
  - (* pi_eta *) intros G A B f g kA kB _ HA _ [Hf _] _ [Hg _] _ [H _]. prep. split; [| auto].
    eapply E_trans; [apply E_eta, Hf |]. eapply E_trans; [| apply E_sym, E_eta, Hg].
    eapply C_lam; eauto.
  - (* J_beta *) intros G A B d a kA kB _ HA _ HB _ [Hd _] _ [Ha _]. prep. split; [| split].
    + eapply J_beta; eauto.
    + eapply J_ty; eauto. apply reflT_ty, Ha.
    + replace (tsubst (s3 (reflT kA) (nt a) (nt a)) (nt B)) with (tinst (tsubst (rfs kA) (nt B)) (nt a)) by (unfold rfs; tsig).
      eapply T_subst; eauto.
  - (* cong_pi *) intros G A A' B B' kA kB _ [HAA [HA HA']] _ [HBB [HB HB']]. prep. rewrite <- srt_kpi.
    split; [| split].
    + eapply C_pi; eauto.
    + eapply T_pi; eauto.
    + eapply T_pi; [exact HA' |]. eapply ctx_conv; eauto. eapply ty_wf, HA.
  - (* cong_app *) intros G f f' a a' A B kA kB _ [Hff [Hf Hf']] _ [Haa [Ha Ha']] _ HB. prep.
    destruct (ty_dom _ _ _ _ HB) as [sA HA].
    split; [| split].
    + eapply C_app; eauto.
    + eapply T_app; eauto.
    + eapply (T_conv _ _ _ _ (srt kB)); [eapply T_app; eauto |].
      change (tSort (srt kB)) with (tinst (tSort (srt kB)) (nt a)). apply E_sym. eapply E_func; eauto.
  - (* cong_id *) intros G A A' a a' b b' k _ [HAA [HA HA']] _ [Haa [Ha Ha']] _ [Hbb [Hb Hb']]. prep.
    split; [| split].
    + apply idT_cong; auto.
    + apply idT_form; auto.
    + apply idT_form; auto; eapply T_conv; eauto.
  - (* cong_lam *) intros G A A' b b' B kA kB _ [HAA [HA _]] _ [Hbb [Hb Hb']]. prep.
    split; [eapply C_lam; eauto | split; eapply T_lam; eauto].
  - (* cong_exfalso *) intros G B B' a a' k _ [HBB [HB HB']] _ [Haa [Ha Ha']]. prep. split; [| split].
    + eapply C_botE; eauto.
    + eapply T_botE; eauto.
    + eapply T_conv; [eapply T_botE; eauto | apply E_sym; eauto].
  - (* cong_refl *) intros G A a a' k _ HA _ [Haa [Ha _]]. prep.
    pose proof (reflT_ty _ _ _ k Ha). auto using E_refl.
  - (* cong_J *) intros G A A' B B' d d' a a' b b' e e' kA kB _ [_ [HA _]] _ [HBB [HB HB']] _ [Hdd [Hd Hd']]
      _ [Haa [Ha Ha']] _ [Hbb [Hb Hb']] _ [Hee [He He']]. prep.
    destruct (J_cong _ _ _ _ _ _ _ _ _ _ _ _ kA _ HA HB HB' HBB Hd Hd' Hdd Ha Ha' Haa Hb Hb' Hbb He He' Hee) as [H1 H2].
    split; [exact H1 | split; [eapply J_ty; eauto | exact H2]].
  - (* cong_sq *) intros G A A' k _ [HAA [HA HA']]. prep.
    split; [eapply sq_cong; eauto | split; eapply sq_form; eauto].
  - (* unitT_eta *) intros G a _ [Ha _]. prep. split; [apply E_unit_eta, Ha | split; [exact Ha | apply T_tt; eapply ty_wf, Ha]].
  - (* sig_beta1 *) intros G A B a b kA kB _ HA _ HB _ [Ha _] _ [Hb _]. prep.
    split; [eapply sig_beta1; eauto | split; [eapply fst_ty, pair_ty; eauto | exact Ha]].
  - (* sig_beta2 *) intros G A B a b kA kB _ HA _ HB _ [Ha _] _ [Hb _]. prep.
    split; [eapply sig_beta2; eauto | split; [| exact Hb]].
    eapply (T_conv _ _ _ _ (srt kB)); [eapply snd_ty, pair_ty; eauto |].
    change (tSort (srt kB)) with (tinst (tSort (srt kB)) (fstT kA kB (pairT kA kB (nt a) (nt b)))).
    eapply E_func; eauto. eapply sig_beta1; eauto.
  - (* sig_eta *) intros G A B p kA kB _ [Hp _] _ HA _ HB. prep.
    split; [eapply sig_eta; eauto | split; [exact Hp | apply pair_ty; auto]].
    + eapply fst_ty; eauto.
    + eapply snd_ty; eauto.
  - (* sum_beta_inl *) intros G A B C l r a k kC Hk _ HA _ HB _ HC _ [Hl _] _ [Hr _] _ [Ha _]. sumk k Hk. prep.
    split; [| split].
    + eapply E_case_inl with (A := nt A) (B := nt B); eauto.
    + eapply T_case with (A := nt A) (B := nt B); eauto. eapply T_inl; eauto.
    + replace (tinst (nt C) (tInl (nt a))) with (tinst (tsubst sinl (nt C)) (nt a)) by tsig. eapply T_subst with (A := nt A); eauto.
  - (* sum_beta_inr *) intros G A B C l r b k kC Hk _ HA _ HB _ HC _ [Hl _] _ [Hr _] _ [Hb _]. sumk k Hk. prep.
    split; [| split].
    + eapply E_case_inr with (A := nt A) (B := nt B); eauto.
    + eapply T_case with (A := nt A) (B := nt B); eauto. eapply T_inr; eauto.
    + replace (tinst (nt C) (tInr (nt b))) with (tinst (tsubst sinr (nt C)) (nt b)) by tsig. eapply T_subst with (A := nt B); eauto.
  - (* cong_sig *) intros G A A' B B' kA kB _ [HAA [HA HA']] _ [HBB [HB HB']]. prep. split; [| split].
    + apply sig_cong; auto.
    + apply sig_form; auto.
    + apply sig_form; auto. eapply ctx_conv; eauto. eapply ty_wf, HA.
  - (* cong_pair *) intros G A B a a' b b' kA kB _ HA _ HB _ [Haa [Ha Ha']] _ [Hbb [Hb Hb']]. prep.
    split; [| split].
    + apply pair_cong; auto.
    + apply pair_ty; auto.
    + apply pair_ty; auto. eapply (T_conv _ _ _ _ (srt kB)); [exact Hb' |].
      change (tSort (srt kB)) with (tinst (tSort (srt kB)) (nt a)). eapply E_func; eauto.
  - (* cong_fst *) intros G A B p p' kA kB _ [Hpp [Hp Hp']] _ HA _ HB. prep.
    split; [eapply fst_cong; eauto | split; eapply fst_ty; eauto].
  - (* cong_snd *) intros G A B p p' kA kB _ [Hpp [Hp Hp']] _ HA _ HB. prep. split; [| split].
    + eapply snd_cong; eauto.
    + eapply snd_ty; eauto.
    + eapply (T_conv _ _ _ _ (srt kB)); [eapply snd_ty; eauto |].
      change (tSort (srt kB)) with (tinst (tSort (srt kB)) (fstT kA kB (nt p))).
      apply E_sym. eapply E_func; eauto. eapply fst_cong; eauto.
  - (* cong_sum *) intros G A A' B B' k Hk _ [HAA [HA HA']] _ [HBB [HB HB']]. sumk k Hk. prep.
    split; [eapply C_sum; eauto | split; apply T_sum; auto].
  - (* cong_inl *) intros G A B a a' k Hk _ HB _ [Haa [Ha Ha']]. sumk k Hk. prep.
    split; [eapply C_inl; eauto | split; eapply T_inl; eauto].
  - (* cong_inr *) intros G A B b b' k Hk _ HA _ [Hbb [Hb Hb']]. sumk k Hk. prep.
    split; [eapply C_inr; eauto | split; eapply T_inr; eauto].
  - (* cong_case *) intros G A A' B B' C C' l l' r r' s s' k kC Hk _ [_ [HA _]] _ [_ [HB _]] _ [HCC [HC HC']]
      _ [Hll [Hl Hl']] _ [Hrr [Hr Hr']] _ [Hss [Hs Hs']]. sumk k Hk. prep.
    pose proof (ty_wf _ _ _ HA) as HG.
    assert (HSum : tty (nctx G) (tSum (nt A) (nt B)) (tSort (TU i))) by (apply T_sum; auto).
    split; [| split].
    + eapply C_case with (A := nt A) (B := nt B); eauto.
    + eapply T_case with (A := nt A) (B := nt B); eauto.
    + eapply (T_conv _ _ _ _ (srt kC)); [eapply T_case with (A := nt A) (B := nt B); eauto | ].
      * eapply (T_conv _ _ _ _ (srt kC)); [exact Hl' |].
        change (tSort (srt kC)) with (tsubst sinl (tSort (srt kC))).
        eapply subst_eq; [exact (twf_cons _ _ _ HG HA) | exact (sbs_sinl _ _ _ _ HG HA HB) | exact HCC].
      * eapply (T_conv _ _ _ _ (srt kC)); [exact Hr' |].
        change (tSort (srt kC)) with (tsubst sinr (tSort (srt kC))).
        eapply subst_eq; [exact (twf_cons _ _ _ HG HB) | exact (sbs_sinr _ _ _ _ HG HA HB) | exact HCC].
      * change (tSort (srt kC)) with (tinst (tSort (srt kC)) (nt s')).
        eapply E_trans; [apply E_sym; eapply E_subst; eauto |].
        change (tinst (tSort (srt kC)) (nt s')) with (tinst (tSort (srt kC)) (nt s)).
        apply E_sym. eapply E_func; eauto.
  - (* eq_subst *) intros G A k t u B k' a _ [H [Ht Hu]] _ [Ha HA]. prep.
    split; [eapply E_subst; eauto | split; eapply T_subst; eauto].
Qed.

(** The translation is sound for the MLTT + SProp fragment. *)
Theorem nt_sound :
  (forall G, mwf G -> twf (nctx G)) /\
  (forall G A k, misty G A k -> tty (nctx G) (nt A) (tSort (srt k))) /\
  (forall G t A k, mtyp G t A k -> tty (nctx G) (nt t) (nt A)) /\
  (forall G A B k, mtyeq G A B k -> teq (nctx G) (nt A) (nt B) (tSort (srt k))) /\
  (forall G a b A k, mtmeq G a b A k -> teq (nctx G) (nt a) (nt b) (nt A)).
Proof.
  destruct nt_sound_strong as (H1 & H2 & H3 & H4 & H5).
  repeat split; intros.
  - exact (proj1 (H1 _ H)).
  - exact (H2 _ _ _ H).
  - exact (proj1 (H3 _ _ _ _ H)).
  - exact (proj1 (H4 _ _ _ _ H)).
  - exact (proj1 (H5 _ _ _ _ _ H)).
Qed.

Print Assumptions nt_sound.
Print Assumptions nt_sound_strong.
