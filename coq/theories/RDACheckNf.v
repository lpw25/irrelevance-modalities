(** * A certified normaliser for annotated terms.

    [nfx full k t] reduces [t] with fuel [k]: [nf = nfx true] normalises
    the subterms of every node (not the annotations, which are erased
    anyway); [whnf = nfx false] only reduces head positions. Both contract
    β, fst/snd-β, case-β and J-β redexes, and drop ascriptions.
    [nfl k t u] reduces [t] guided by [u]: weak head normal forms first,
    and inside only where the two differ syntactically. Conversion tests
    ([cvg]) are syntactic, then after [whnf], then after [nfl] on both
    sides, so that large subterms that already agree are never
    normalised. A redex is
    contracted only when the annotations of the eliminator and of the
    introduction form agree after erasure (and, for [J], when the two
    endpoints [a] and [b] of the annotation agree), where the
    annotations are compared up to [cvg]: then the premises of
    the computation rule of [N] are available from the annotated typing
    of the redex, without inversion or injectivity.

    [nfxl_sound] (and [nf_sound], [whnf_sound], [nfl_sound]): if
    [aty G t T] then the reduct [t'] has [aty G t' T] and
    [teq G (er t) (er t') T]. Running out of fuel only leaves
    redexes in place. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import TSyntax TTyping TMeta TFunc TLemmas RDCheck RDACheckSyn RDACheckTy.

Definition eqa (A B : atm) : bool := ttm_beq (er A) (er B).

Lemma eqa_true A B : eqa A B = true -> er A = er B.
Proof. apply ttm_eqb_true. Qed.

Lemma eqb_t_refl t : ttm_beq t t = true.
Proof. apply internal_ttm_dec_lb. reflexivity. Qed.

Lemma eqa_sym A B : eqa A B = eqa B A.
Proof.
  unfold eqa. destruct (ttm_beq (er A) (er B)) eqn:E1, (ttm_beq (er B) (er A)) eqn:E2; auto.
  - apply ttm_eqb_true in E1. rewrite E1, eqb_t_refl in E2. discriminate.
  - apply ttm_eqb_true in E2. rewrite E2, eqb_t_refl in E1. discriminate.
Qed.

(** ** Head reduction of normalised nodes *)

Definition fst_red (A B p : atm) : option atm :=
  match p with
  | aPair A' B' a _ => if eqa A' A && eqa B' B then Some a else None
  | _ => None
  end.

Definition snd_red (A B p : atm) : option atm :=
  match p with
  | aPair A' B' _ b => if eqa A' A && eqa B' B then Some b else None
  | _ => None
  end.

Definition case_red (A B l r s : atm) : option atm :=
  match s with
  | aInl A' B' a => if eqa A' A && eqa B' B then Some (ainst l a) else None
  | aInr A' B' a => if eqa A' A && eqa B' B then Some (ainst r a) else None
  | _ => None
  end.

Definition lam_view (f : atm) : option (atm * atm * atm) :=
  match f with aLam A B b => Some (A, B, b) | _ => None end.

Lemma lam_view_some f A B b : lam_view f = Some (A, B, b) -> f = aLam A B b.
Proof. destruct f; try discriminate. intros H; injection H as <- <- <-. reflexivity. Qed.

Definition is_arefl (e : atm) : bool := match e with aRefl => true | _ => false end.

Lemma is_arefl_true e : is_arefl e = true -> e = aRefl.
Proof. destruct e; try discriminate. reflexivity. Qed.

(** ** Rebuilding a node from its subterms

    [amap h t] applies [h i] to the [i]-th immediate subterm of [t] at the
    positions where [N] has a congruence rule, keeping annotations.
    [amap_ok]: if every [h i] is a sound reduction, so is [amap h]. *)

Definition amap (h : nat -> atm -> atm) (t : atm) : atm :=
  match t with
  | aPi A B => aPi (h 0 A) (h 1 B)
  | aLam A B b => aLam A B (h 2 b)
  | aApp A B f a => aApp A B (h 2 f) (h 3 a)
  | aSig A B => aSig (h 0 A) (h 1 B)
  | aPair A B a b => aPair A B (h 2 a) (h 3 b)
  | aFst A B p => aFst A B (h 2 p)
  | aSnd A B p => aSnd A B (h 2 p)
  | aSum A B => aSum (h 0 A) (h 1 B)
  | aInl A B a => aInl A B (h 2 a)
  | aInr A B a => aInr A B (h 2 a)
  | aCase A B P l r s => aCase A B (h 2 P) (h 3 l) (h 4 r) (h 5 s)
  | aId A a b => aId (h 0 A) (h 1 a) (h 2 b)
  | aJ A a b P d e => aJ A a b (h 3 P) (h 4 d) (h 5 e)
  | aSq A => aSq (h 0 A)
  | _ => t
  end.

(** The immediate subterms, in the order of [amap]'s indices. *)
Definition kids (t : atm) : list atm :=
  match t with
  | aPi A B | aSig A B | aSum A B => [A; B]
  | aLam A B b | aFst A B b | aSnd A B b | aInl A B b | aInr A B b => [A; B; b]
  | aApp A B f a | aPair A B f a => [A; B; f; a]
  | aCase A B P l r s => [A; B; P; l; r; s]
  | aId A a b => [A; a; b]
  | aJ A a b P d e => [A; a; b; P; d; e]
  | aSq A => [A]
  | _ => []
  end.

Definition kid (i : nat) (u : atm) : atm := nth i (kids u) u.

(** Equality up to weak head normalisation [w] and a guided normaliser
    [g]: syntactic; else after [w]; else after reducing each weak head
    normal form guided by the other. *)
Definition cvg (w : atm -> atm) (g : atm -> atm -> atm) (a b : atm) : bool :=
  if eqa a b then true else
  let a' := w a in let b' := w b in
  if eqa a' b' then true else eqa (g a' b') (g b' a').

Definition sbx (f : atm -> atm) (full : bool) (x : atm) : atm := if full then f x else x.

(** [nfx true] normalises; [nfx false] only reduces head positions (weak
    head normalisation), which is all the checker needs to see the head
    of a type. Comparisons of annotations always use [nfx true]. *)
Fixpoint nfx (full : bool) (k : nat) (t : atm) {struct k} : atm :=
  match k with 0 => t | S k =>
  let sb := sbx (nfx full k) full in
  match t with
  | aPi A B => aPi (sb A) (sb B)
  | aLam A B b => aLam A B (sb b)
  | aApp A B f a =>
      let f' := nfx full k f in let a' := sb a in
      match lam_view f' with
      | Some (A', B', b) =>
          if cvg (nfx false k) (nfl k) A' A then
            (if cvg (nfx false k) (nfl k) B' B then nfx full k (ainst b a') else aApp A B f' a')
          else aApp A B f' a'
      | None => aApp A B f' a'
      end
  | aSig A B => aSig (sb A) (sb B)
  | aPair A B a b => aPair A B (sb a) (sb b)
  | aFst A B p =>
      let p' := nfx full k p in match fst_red A B p' with Some u => nfx full k u | None => aFst A B p' end
  | aSnd A B p =>
      let p' := nfx full k p in match snd_red A B p' with Some u => nfx full k u | None => aSnd A B p' end
  | aSum A B => aSum (sb A) (sb B)
  | aInl A B a => aInl A B (sb a)
  | aInr A B a => aInr A B (sb a)
  | aCase A B P l r s =>
      let P' := sb P in let l' := sb l in let r' := sb r in let s' := nfx full k s in
      match case_red A B l' r' s' with Some u => nfx full k u | None => aCase A B P' l' r' s' end
  | aId A a b => aId (sb A) (sb a) (sb b)
  | aJ A a b P d e =>
      let P' := sb P in let d' := sb d in let e' := nfx full k e in
      if is_arefl e' then
        (if cvg (nfx false k) (nfl k) a b then nfx full k d' else aJ A a b P' d' e')
      else aJ A a b P' d' e'
  | aSq A => aSq (sb A)
  | aAsc _ _ a => nfx full k a
  | _ => t
  end end

(** [nfl k t u]: reduce [t], guided by [u]. Both are put in weak head
    normal form; where they agree syntactically, nothing more is done;
    otherwise the subterms of [t] are reduced guided by those of [u]. The
    guide only steers the work: [nfl k t u] is a sound reduct of [t]
    whatever [u] is. *)
with nfl (k : nat) (t u : atm) {struct k} : atm :=
  match k with 0 => t | S k =>
  if eqa t u then t else
  let t' := nfx false k t in let u' := nfx false k u in
  if eqa t' u' then t' else amap (fun i x => nfl k x (kid i u')) t'
  end.

Definition nf (k : nat) (t : atm) : atm := nfx true k t.
Definition whnf (k : nat) (t : atm) : atm := nfx false k t.

(** ** Inversion of the head-reduction functions (on syntax) *)

Ltac red_inv :=
  intros H; repeat match goal with
  | H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate
  | H : (_ && _)%bool = true |- _ => apply andb_prop in H as [? ?]
  | H : eqa _ _ = true |- _ => apply eqa_true in H
  end;
  match goal with H : Some _ = Some _ |- _ => injection H as <- end;
  repeat eexists; eauto.

Lemma fst_red_some A B p u : fst_red A B p = Some u ->
  exists A' B' b, p = aPair A' B' u b /\ er A' = er A /\ er B' = er B.
Proof. unfold fst_red. red_inv. Qed.

Lemma snd_red_some A B p u : snd_red A B p = Some u ->
  exists A' B' a, p = aPair A' B' a u /\ er A' = er A /\ er B' = er B.
Proof. unfold snd_red. red_inv. Qed.

Lemma case_red_some A B l r s u : case_red A B l r s = Some u ->
  (exists A' B' a, s = aInl A' B' a /\ er A' = er A /\ er B' = er B /\ u = ainst l a) \/
  (exists A' B' a, s = aInr A' B' a /\ er A' = er A /\ er B' = er B /\ u = ainst r a).
Proof.
  unfold case_red. intros H. destruct s; try discriminate;
    destruct (eqa s1 A) eqn:E1; destruct (eqa s2 B) eqn:E2; cbn in H; try discriminate;
    injection H as <-; apply eqa_true in E1, E2; [left | right]; repeat eexists; eauto.
Qed.

(** ** Derived rules of [N] used by the normaliser *)

Lemma func_sort G A B a a' s1 s2 : tty G A (tSort s1) -> tty (A :: G) B (tSort s2) -> teq G a a' A ->
  teq G (tinst B a) (tinst B a') (tSort s2).
Proof. intros HA HB Ha. exact (E_func G A B (tSort s2) a a' s1 HA HB Ha). Qed.

Lemma C_sig_gen G A A' B B' s1 s2 s : tty G A (tSort s1) -> teq G A A' (tSort s1) -> teq (A :: G) B B' (tSort s2) ->
  sigsort s1 s2 = Some s -> teq G (tSig A B) (tSig A' B') (tSort s).
Proof.
  intros HA EA EB E. destruct s1, s2; cbn in E; try discriminate; injection E as <-.
  - exact (C_sig _ _ _ _ _ _ _ HA EA EB).
  - exact (C_sig _ _ _ _ _ _ _ HA EA EB).
  - eapply C_sigS; eauto.
Qed.

Lemma C_pair_gen G A B a a' b b' s1 s2 s : tty G A (tSort s1) -> tty (A :: G) B (tSort s2) -> sigsort s1 s2 = Some s ->
  teq G a a' A -> teq G b b' (tinst B a) -> tty G a A -> tty G b (tinst B a) -> tty G a' A -> tty G b' (tinst B a') ->
  teq G (tPair a b) (tPair a' b') (tSig A B).
Proof.
  intros HA HB E Ea Eb Ha Hb Ha' Hb'. destruct s1, s2; cbn in E; try discriminate.
  - eapply C_pair; eauto.
  - eapply C_pair; eauto.
  - apply E_irr; [eapply TTyping.T_sigS; eauto | eapply TTyping.T_pairS; eauto | eapply TTyping.T_pairS; eauto].
Qed.

Lemma E_fst_gen G A B a b s1 s2 s : tty G A (tSort s1) -> tty (A :: G) B (tSort s2) -> sigsort s1 s2 = Some s ->
  tty G a A -> tty G b (tinst B a) -> teq G (tFst (tPair a b)) a A.
Proof.
  intros HA HB E Ha Hb. destruct s1, s2; cbn in E; try discriminate.
  - eapply E_fst; eauto.
  - eapply E_fst; eauto.
  - apply E_irr; [exact HA | eapply T_fst; eapply TTyping.T_pairS; eauto | exact Ha].
Qed.

Lemma E_snd_gen G A B a b s1 s2 s : tty G A (tSort s1) -> tty (A :: G) B (tSort s2) -> sigsort s1 s2 = Some s ->
  tty G a A -> tty G b (tinst B a) -> teq G (tSnd (tPair a b)) b (tinst B (tFst (tPair a b))).
Proof.
  intros HA HB E Ha Hb.
  pose proof (E_fst_gen _ _ _ _ _ _ _ _ HA HB E Ha Hb) as Ef.
  pose proof (func_sort _ _ _ _ _ _ _ HA HB Ef) as EB.
  destruct s1, s2; cbn in E; try discriminate.
  - eapply E_conv; [eapply E_snd; eauto | apply E_sym; exact EB].
  - eapply E_conv; [eapply E_snd; eauto | apply E_sym; exact EB].
  - assert (Hp : tty G (tPair a b) (tSig A B)) by (eapply TTyping.T_pairS; eauto).
    apply E_irr.
    + exact (T_subst G A B (tSort TS) _ _ HA HB (T_fst _ _ _ _ Hp)).
    + eapply T_snd; exact Hp.
    + eapply T_conv; [exact Hb | apply E_sym; exact EB].
Qed.

Lemma sbs_id G : twf G -> sbs tV G G.
Proof. intros HG n A E. rewrite tsubst_id. apply T_var; auto. Qed.

Lemma sbs_inst G A a : twf G -> tty G a A -> sbs (scons a tV) G (A :: G).
Proof. intros HG Ha. apply sbs_scons; [exact HG | apply sbs_id, HG | rewrite tsubst_id; exact Ha]. Qed.

Lemma sbs_J G A a b e : twf G -> tty G b A -> tty G e (tId A a b) -> sbs (scons e (scons b tV)) G (Jctx A a G).
Proof.
  intros HG Hb He. apply sbs_scons; [exact HG | apply sbs_inst; auto |].
  cbn. unfold twk. rewrite !tsubst_tren. rewrite !(tsubst_id_ext (fun n => scons b tV (S n))) by reflexivity.
  exact He.
Qed.

Lemma sbs_sinl G A B i : tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) -> sbs sinl (A :: G) (tSum A B :: G).
Proof.
  intros HA HB. assert (HG : twf (A :: G)) by (eapply twf_cons; [eapply ty_wf; eauto | exact HA]).
  apply sbs_scons; [exact HG | eapply sbs_wk; eauto |].
  rewrite <- tren_as_tsubst. fold (twk (tSum A B)). cbn.
  eapply T_inl; [eapply T_var; [exact HG | reflexivity] | eapply T_wk'; [exact HB | exact HA | reflexivity]].
Qed.

Lemma sbs_sinr G A B i : tty G A (tSort (TU i)) -> tty G B (tSort (TU i)) -> sbs sinr (B :: G) (tSum A B :: G).
Proof.
  intros HA HB. assert (HG : twf (B :: G)) by (eapply twf_cons; [eapply ty_wf; eauto | exact HB]).
  apply sbs_scons; [exact HG | eapply sbs_wk; eauto |].
  rewrite <- tren_as_tsubst. fold (twk (tSum A B)). cbn.
  eapply T_inr; [eapply T_var; [exact HG | reflexivity] | eapply T_wk'; [exact HA | exact HB | reflexivity]].
Qed.

Lemma sinl_inst P a : tinst (tsubst sinl P) a = tinst P (tInl a).
Proof. unfold tinst. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma sinr_inst P a : tinst (tsubst sinr P) a = tinst P (tInr a).
Proof. unfold tinst. rewrite tsubst_tsubst. apply tsubst_ext. intros [|n]; reflexivity. Qed.

Lemma seqs_id G : twf G -> seqs tV tV G G.
Proof. intros HG n A E. rewrite tsubst_id. apply E_refl, T_var; auto. Qed.

(** ** Soundness of the normaliser *)

Lemma refl_ok G t T : aty G t T -> aty G t T /\ teq G (er t) (er t) T.
Proof. intros H. split; [exact H | apply E_refl, aty_sound, H]. Qed.

Ltac ty_of H := exact (aty_sound _ _ _ H).

Lemma seqs_J G A a b e e' : twf G -> tty G b A -> teq G e e' (tId A a b) ->
  seqs (scons e (scons b tV)) (scons e' (scons b tV)) G (Jctx A a G).
Proof.
  intros HG Hb Ee. apply seqs_scons; [apply seqs_scons; [apply seqs_id, HG | rewrite tsubst_id; apply E_refl, Hb]|].
  cbn. unfold twk. rewrite !tsubst_tren. rewrite !(tsubst_id_ext (fun n => scons b tV (S n))) by reflexivity.
  exact Ee.
Qed.

Lemma Jfam_endpoints G A a b P s i : tty G A (tSort (TU i)) -> tty G a A -> tty G b A ->
  tty (Jctx A a G) P (tSort s) -> teq G a b A -> teq G (tinst2 P a tRefl) (tinst2 P b tRefl) (tSort s).
Proof.
  intros HA Ha Hb HP Eab. pose proof (ty_wf _ _ _ HA) as HG.
  assert (Hr : tty G tRefl (tId A a b)).
  { eapply T_conv; [eapply T_refl; exact Ha|]. eapply C_id; [apply E_refl; exact HA | apply E_refl; exact Ha | exact Eab]. }
  change (tSort s) with (tsubst (scons tRefl (scons a tV)) (tSort s)).
  eapply func_ty; [exact HG | eapply sbs_J; [exact HG | exact Ha | eapply T_refl; exact Ha]
                  | eapply sbs_J; [exact HG | exact Hb | exact Hr] | | exact HP].
  apply seqs_scons; [apply seqs_scons; [apply seqs_id, HG | rewrite tsubst_id; exact Eab]|].
  cbn. unfold twk. rewrite !tsubst_tren. rewrite !(tsubst_id_ext (fun n => scons a tV (S n))) by reflexivity.
  apply E_refl, T_refl, Ha.
Qed.

Definition RedOK (h : atm -> atm) : Prop :=
  forall x G X, aty G x X -> aty G (h x) X /\ teq G (er x) (er (h x)) X.

Lemma cvg_teq w g G a b X : RedOK w -> (forall u, RedOK (fun t => g t u)) ->
  aty G a X -> aty G b X -> cvg w g a b = true -> teq G (er a) (er b) X.
Proof.
  intros Hw Hg Ha Hb. unfold cvg.
  destruct (eqa a b) eqn:E1; [intros _; apply eqa_true in E1; rewrite <- E1; apply E_refl, (aty_sound _ _ _ Ha)|].
  destruct (Hw _ _ _ Ha) as [Ha' Ea]. destruct (Hw _ _ _ Hb) as [Hb' Eb].
  destruct (eqa (w a) (w b)) eqn:E2.
  - intros _. apply eqa_true in E2. rewrite E2 in Ea. eapply E_trans; [exact Ea | apply E_sym; exact Eb].
  - intros E3. apply eqa_true in E3.
    destruct (Hg (w b) _ _ _ Ha') as [_ Ea2]. destruct (Hg (w a) _ _ _ Hb') as [_ Eb2].
    rewrite E3 in Ea2. eapply E_trans; [exact Ea|]. eapply E_trans; [exact Ea2|].
    apply E_sym. eapply E_trans; [exact Eb | exact Eb2].
Qed.

Lemma cvg_conv w g G a b s1 s2 : RedOK w -> (forall u, RedOK (fun t => g t u)) ->
  aty G a (tSort s1) -> aty G b (tSort s2) -> cvg w g a b = true -> conv G (er a) (er b).
Proof.
  intros Hw Hg Ha Hb. unfold cvg.
  destruct (eqa a b) eqn:E1; [intros _; apply eqa_true in E1; rewrite E1; apply conv_refl|].
  destruct (Hw _ _ _ Ha) as [Ha' Ea]. destruct (Hw _ _ _ Hb) as [Hb' Eb].
  destruct (eqa (w a) (w b)) eqn:E2.
  - intros _. apply eqa_true in E2.
    eapply conv_trans; [eapply conv_eq; exact Ea|]. rewrite E2. eapply conv_eqs; exact Eb.
  - intros E3. apply eqa_true in E3.
    destruct (Hg (w b) _ _ _ Ha') as [_ Ea2]. destruct (Hg (w a) _ _ _ Hb') as [_ Eb2].
    eapply conv_trans; [eapply conv_eq; exact Ea|]. eapply conv_trans; [eapply conv_eq; exact Ea2|].
    rewrite E3. eapply conv_trans; [eapply conv_eqs; exact Eb2 | eapply conv_eqs; exact Eb].
Qed.

Lemma cvg_conv_sym w g G a b s1 s2 : RedOK w -> (forall u, RedOK (fun t => g t u)) ->
  aty G a (tSort s1) -> aty G b (tSort s2) -> cvg w g a b = true -> conv G (er b) (er a).
Proof.
  intros Hw Hg Ha Hb. unfold cvg.
  destruct (eqa a b) eqn:E1; [intros _; apply eqa_true in E1; rewrite E1; apply conv_refl|].
  destruct (Hw _ _ _ Ha) as [Ha' Ea]. destruct (Hw _ _ _ Hb) as [Hb' Eb].
  destruct (eqa (w a) (w b)) eqn:E2.
  - intros _. apply eqa_true in E2.
    eapply conv_trans; [eapply conv_eq; exact Eb|]. rewrite <- E2. eapply conv_eqs; exact Ea.
  - intros E3. apply eqa_true in E3.
    destruct (Hg (w b) _ _ _ Ha') as [_ Ea2]. destruct (Hg (w a) _ _ _ Hb') as [_ Eb2].
    eapply conv_trans; [eapply conv_eq; exact Eb|]. eapply conv_trans; [eapply conv_eq; exact Eb2|].
    rewrite <- E3. eapply conv_trans; [eapply conv_eqs; exact Ea2 | eapply conv_eqs; exact Ea].
Qed.

Lemma amap_ok h t G T : (forall i, RedOK (h i)) -> aty G t T -> aty G (amap h t) T /\ teq G (er t) (er (amap h t)) T.
Proof.
  intros Hh H. destruct t; cbn [amap]; try (apply refl_ok, H); cbn [aty] in H.
  (* Π *)
  - destruct H as (s1 & s2 & HA & HB & Hc).
    destruct (Hh 0 _ _ _ HA) as [HA' EA]. destruct (Hh 1 _ _ _ HB) as [HB' EB]. split.
    + exists s1, s2. split; [exact HA'|]. split; [|exact Hc].
      eapply aty_ctx; [exact HB' | ty_of HA' | eapply conv_eqs; exact EA].
    + eapply eq_c; [eapply C_pi; [ty_of HA | exact EA | exact EB] | exact Hc].
  (* λ *)
  - destruct H as (s1 & s2 & HA & HB & Hb & Hc).
    destruct (Hh 2 _ _ _ Hb) as [Hb' Eb]. split.
    + exists s1, s2. repeat split; assumption.
    + eapply eq_c; [eapply C_lam; [ty_of HA | exact Eb] | exact Hc].
  (* application *)
  - destruct H as (s1 & s2 & HA & HB & Hf & Ha & Hc).
    destruct (Hh 2 _ _ _ Hf) as [Hf' Ef]. destruct (Hh 3 _ _ _ Ha) as [Ha' Ea].
    split.
    + exists s1, s2. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
      eapply conv_trans; [eapply conv_eqs, func_sort; [ty_of HA | ty_of HB | exact Ea] | exact Hc].
    + eapply eq_c; [eapply C_app; [exact Ef | exact Ea] | exact Hc].
  (* Σ *)
  - destruct H as (s1 & s2 & s & HA & HB & Hs & Hc).
    destruct (Hh 0 _ _ _ HA) as [HA' EA]. destruct (Hh 1 _ _ _ HB) as [HB' EB]. split.
    + exists s1, s2, s. split; [exact HA'|]. split; [|split; assumption].
      eapply aty_ctx; [exact HB' | ty_of HA' | eapply conv_eqs; exact EA].
    + eapply eq_c; [eapply C_sig_gen; [ty_of HA | exact EA | exact EB | exact Hs] | exact Hc].
  (* pairs *)
  - destruct H as (s1 & s2 & s & HA & HB & Hs & Ha & Hb & Hc).
    destruct (Hh 2 _ _ _ Ha) as [Ha' Ea]. destruct (Hh 3 _ _ _ Hb) as [Hb' Eb].
    assert (Hb'' : aty G (h 3 t4) (tinst (er t2) (er (h 2 t3)))).
    { eapply aty_conv; [exact Hb' | eapply conv_eq, func_sort; [ty_of HA | ty_of HB | exact Ea]]. }
    split.
    + exists s1, s2, s. repeat split; assumption.
    + eapply eq_c; [eapply C_pair_gen; [ty_of HA | ty_of HB | exact Hs | exact Ea | exact Eb | ty_of Ha | ty_of Hb
                                         | ty_of Ha' | ty_of Hb''] | exact Hc].
  (* projections *)
  - destruct H as (s1 & s2 & s & HA & HB & Hs & Hp & Hc). destruct (Hh 2 _ _ _ Hp) as [Hp' Ep]. split.
    + exists s1, s2, s. repeat split; assumption.
    + eapply eq_c; [eapply C_fst; exact Ep | exact Hc].
  - destruct H as (s1 & s2 & s & HA & HB & Hs & Hp & Hc). destruct (Hh 2 _ _ _ Hp) as [Hp' Ep].
    assert (Ef : teq G (tFst (er t3)) (tFst (er (h 2 t3))) (er t1)) by (eapply C_fst; exact Ep).
    split.
    + exists s1, s2, s. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
      eapply conv_trans; [eapply conv_eqs, func_sort; [ty_of HA | ty_of HB | exact Ef] | exact Hc].
    + eapply eq_c; [eapply C_snd; exact Ep | exact Hc].
  (* sums *)
  - destruct H as (i & HA & HB & Hc).
    destruct (Hh 0 _ _ _ HA) as [HA' EA]. destruct (Hh 1 _ _ _ HB) as [HB' EB]. split.
    + exists i. repeat split; assumption.
    + eapply eq_c; [eapply C_sum; [exact EA | exact EB] | exact Hc].
  - destruct H as (i & HA & HB & Ha & Hc). destruct (Hh 2 _ _ _ Ha) as [Ha' Ea]. split.
    + exists i. repeat split; assumption.
    + eapply eq_c; [eapply C_inl; [exact Ea | ty_of HB] | exact Hc].
  - destruct H as (i & HA & HB & Ha & Hc). destruct (Hh 2 _ _ _ Ha) as [Ha' Ea]. split.
    + exists i. repeat split; assumption.
    + eapply eq_c; [eapply C_inr; [exact Ea | ty_of HA] | exact Hc].
  (* case *)
  - destruct H as (i & s0 & HA & HB & HP & Hl & Hr & Hs & Hc).
    destruct (Hh 2 _ _ _ HP) as [HP' EP]. destruct (Hh 3 _ _ _ Hl) as [Hl' El].
    destruct (Hh 4 _ _ _ Hr) as [Hr' Er]. destruct (Hh 5 _ _ _ Hs) as [Hs' Es].
    pose proof (aty_sound _ _ _ HA) as TA. pose proof (aty_sound _ _ _ HB) as TB.
    assert (TS : tty G (tSum (er t1) (er t2)) (tSort (TU i))) by (apply T_sum; auto).
    split.
    + exists i, s0. split; [exact HA|]. split; [exact HB|]. split; [exact HP'|].
      split; [eapply aty_conv; [exact Hl'|]; apply (conv_eq _ _ _ s0); change (tSort s0) with (tsubst sinl (tSort s0));
              eapply subst_eq; [eapply twf_cons; [eapply ty_wf; exact TA | exact TA] | exact (sbs_sinl _ _ _ i TA TB) | exact EP]|].
      split; [eapply aty_conv; [exact Hr'|]; apply (conv_eq _ _ _ s0); change (tSort s0) with (tsubst sinr (tSort s0));
              eapply subst_eq; [eapply twf_cons; [eapply ty_wf; exact TB | exact TB] | exact (sbs_sinr _ _ _ i TA TB) | exact EP]|].
      split; [exact Hs'|].
      eapply conv_trans; [|exact Hc]. eapply conv_trans.
      * eapply conv_eqs. exact (E_subst _ _ _ _ (tSort s0) _ _ TS EP (aty_sound _ _ _ Hs')).
      * eapply conv_eqs, func_sort; [exact TS | ty_of HP | exact Es].
    + eapply eq_c; [eapply C_case; [exact TA | exact TB | exact EP | exact El | exact Er | exact Es] | exact Hc].
  (* identity types *)
  - destruct H as (i & HA & Ha & Hb & Hc).
    destruct (Hh 0 _ _ _ HA) as [HA' EA]. destruct (Hh 1 _ _ _ Ha) as [Ha' Ea]. destruct (Hh 2 _ _ _ Hb) as [Hb' Eb].
    split.
    + exists i. split; [exact HA'|].
      split; [eapply aty_conv; [exact Ha' | eapply conv_eq; exact EA]|].
      split; [eapply aty_conv; [exact Hb' | eapply conv_eq; exact EA] | exact Hc].
    + eapply eq_c; [eapply C_id; [exact EA | exact Ea | exact Eb] | exact Hc].
  (* J *)
  - destruct H as (i & s & HA & Ha & Hb & HP & Hd & He & Hc).
    destruct (Hh 3 _ _ _ HP) as [HP' EP]. destruct (Hh 4 _ _ _ Hd) as [Hd' Ed]. destruct (Hh 5 _ _ _ He) as [He' Ee].
    pose proof (aty_sound _ _ _ HA) as TA.
    assert (HG : twf G) by (eapply ty_wf; exact TA).
    split.
    + exists i, s. split; [exact HA|]. split; [exact Ha|]. split; [exact Hb|]. split; [exact HP'|].
      split; [eapply aty_conv; [exact Hd'|]; apply (conv_eq _ _ _ s);
              change (tSort s) with (tsubst (scons tRefl (scons (er t2) tV)) (tSort s));
              eapply subst_eq; [exact HG | eapply sbs_J; [exact HG | ty_of Ha | eapply T_refl; ty_of Ha] | exact EP]|].
      split; [exact He'|].
      eapply conv_trans; [|exact Hc]. eapply conv_trans.
      * apply (conv_eqs _ _ _ s). change (tSort s) with (tsubst (scons (er (h 5 t6)) (scons (er t3) tV)) (tSort s)).
        eapply subst_eq; [exact HG | eapply sbs_J; [exact HG | ty_of Hb | ty_of He'] | exact EP].
      * apply (conv_eqs _ _ _ s). change (tSort s) with (tsubst (scons (er t6) (scons (er t3) tV)) (tSort s)).
        eapply func_ty; [exact HG | eapply sbs_J; [exact HG | ty_of Hb | ty_of He]
                        | eapply sbs_J; [exact HG | ty_of Hb | ty_of He'] | eapply seqs_J; [exact HG | ty_of Hb | exact Ee]
                        | ty_of HP].
    + eapply eq_c; [eapply C_J; [exact TA | ty_of Ha | exact EP | exact Ed | exact Ee] | exact Hc].
  (* squash *)
  - destruct H as (i & HA & Hc). destruct (Hh 0 _ _ _ HA) as [HA' EA]. split.
    + exists i. split; assumption.
    + eapply eq_c; [eapply C_sq; exact EA | exact Hc].
Qed.

Theorem nfxl_sound k :
  (forall full t G T, aty G t T -> aty G (nfx full k t) T /\ teq G (er t) (er (nfx full k t)) T) /\
  (forall u, RedOK (fun t => nfl k t u)).
Proof.
  induction k as [|k [IH IHl]].
  { split; [intros full t G T H; apply refl_ok, H | intros u t G T H; apply refl_ok, H]. }
  assert (HL : forall u, RedOK (fun t => nfl (S k) t u)).
  { intros u t G T H. cbn [nfl]. destruct (eqa t u); [apply refl_ok, H|].
    destruct (IH false _ _ _ H) as [H1 E1]. destruct (eqa (nfx false k t) (nfx false k u)); [split; assumption|].
    destruct (amap_ok (fun i x => nfl k x (kid i (nfx false k u))) _ _ _ (fun i => IHl _) H1) as [H2 E2].
    split; [exact H2 | eapply E_trans; [exact E1 | exact E2]]. }
  split; [|exact HL]. intros full t G T H.
  assert (Hsb : forall x G T, aty G x T ->
            aty G (sbx (nfx full k) full x) T /\ teq G (er x) (er (sbx (nfx full k) full x)) T).
  { intros x G' T' Hx. destruct full; cbn [sbx]; [apply IH, Hx | apply refl_ok, Hx]. }
  destruct t; cbn [nfx]; try (apply refl_ok, H); cbn [aty] in H; set (sb := sbx (nfx full k) full) in *.
  (* Π *)
  - destruct H as (s1 & s2 & HA & HB & Hc).
    destruct (Hsb _ _ _ HA) as [HA' EA]. destruct (Hsb _ _ _ HB) as [HB' EB]. split.
    + exists s1, s2. split; [exact HA'|]. split; [|exact Hc].
      eapply aty_ctx; [exact HB' | ty_of HA' | eapply conv_eqs; exact EA].
    + eapply eq_c; [eapply C_pi; [ty_of HA | exact EA | exact EB] | exact Hc].
  (* λ *)
  - destruct H as (s1 & s2 & HA & HB & Hb & Hc).
    destruct (Hsb _ _ _ Hb) as [Hb' Eb]. split.
    + exists s1, s2. repeat split; assumption.
    + eapply eq_c; [eapply C_lam; [ty_of HA | exact Eb] | exact Hc].
  (* application *)
  - destruct H as (s1 & s2 & HA & HB & Hf & Ha & Hc).
    destruct (IH full _ _ _ Hf) as [Hf' Ef]. destruct (Hsb _ _ _ Ha) as [Ha' Ea].
    assert (Hc' : conv G (tinst (er t2) (er (sb t4))) T).
    { eapply conv_trans; [eapply conv_eqs, func_sort; [ty_of HA | ty_of HB | exact Ea] | exact Hc]. }
    assert (E1 : teq G (er (aApp t1 t2 t3 t4)) (er (aApp t1 t2 (nfx full k t3) (sb t4))) T).
    { eapply eq_c; [eapply C_app; [exact Ef | exact Ea] | exact Hc]. }
    assert (Hno : aty G (aApp t1 t2 (nfx full k t3) (sb t4)) T /\
                  teq G (er (aApp t1 t2 t3 t4)) (er (aApp t1 t2 (nfx full k t3) (sb t4))) T).
    { split; [|exact E1]. exists s1, s2. repeat split; assumption. }
    (* the contraction, once the body is typed at the application's codomain *)
    assert (Hred : forall A' B' b, nfx full k t3 = aLam A' B' b -> aty (er t1 :: G) b (er t2) ->
              aty G (nfx full k (ainst b (sb t4))) T /\
              teq G (er (aApp t1 t2 t3 t4)) (er (nfx full k (ainst b (sb t4)))) T).
    { intros A' B' b Ef' Hb. rewrite Ef' in E1.
      pose proof (aty_inst _ _ _ _ _ Hb Ha') as Hu.
      destruct (IH full _ _ _ Hu) as [Hu' Eu].
      split; [eapply aty_conv; [exact Hu' | exact Hc']|].
      eapply E_trans; [exact E1|]. eapply E_trans; [|eapply eq_c; [exact Eu | exact Hc']].
      eapply eq_c; [|exact Hc']. cbn [er]. rewrite er_ainst.
      eapply E_beta; [ty_of HA | ty_of Hb | ty_of Ha']. }
    destruct (lam_view (nfx full k t3)) as [[[A' B'] b]|] eqn:Ev; [|exact Hno].
    apply lam_view_some in Ev. pose proof Hf' as Hf2. rewrite Ev in Hf2. cbn [aty] in Hf2.
    destruct Hf2 as (s1' & s2' & HA' & HB' & Hb & _).
    (* annotations equal up to normalisation: convert the body *)
    assert (Hw : RedOK (nfx false k)) by (intros x G' X Hx; apply IH, Hx).
    destruct (cvg (nfx false k) (nfl k) A' t1) eqn:E2; [|exact Hno].
    destruct (cvg (nfx false k) (nfl k) B' t2) eqn:E3; [|exact Hno].
    apply (Hred A' B' b Ev).
    assert (cA : conv G (er t1) (er A'))
      by (eapply cvg_conv_sym; [exact Hw | exact IHl | exact HA' | exact HA | exact E2]).
    pose proof (aty_ctx _ _ _ _ _ _ Hb (aty_sound _ _ _ HA) cA) as Hb1.
    pose proof (aty_ctx _ _ _ _ _ _ HB' (aty_sound _ _ _ HA) cA) as HB1.
    eapply aty_conv; [exact Hb1|].
    eapply cvg_conv; [exact Hw | exact IHl | exact HB1 | exact HB | exact E3].
  (* Σ *)
  - destruct H as (s1 & s2 & s & HA & HB & Hs & Hc).
    destruct (Hsb _ _ _ HA) as [HA' EA]. destruct (Hsb _ _ _ HB) as [HB' EB]. split.
    + exists s1, s2, s. split; [exact HA'|]. split; [|split; assumption].
      eapply aty_ctx; [exact HB' | ty_of HA' | eapply conv_eqs; exact EA].
    + eapply eq_c; [eapply C_sig_gen; [ty_of HA | exact EA | exact EB | exact Hs] | exact Hc].
  (* pairs *)
  - destruct H as (s1 & s2 & s & HA & HB & Hs & Ha & Hb & Hc).
    destruct (Hsb _ _ _ Ha) as [Ha' Ea]. destruct (Hsb _ _ _ Hb) as [Hb' Eb].
    assert (Hb'' : aty G (sb t4) (tinst (er t2) (er (sb t3)))).
    { eapply aty_conv; [exact Hb' | eapply conv_eq, func_sort; [ty_of HA | ty_of HB | exact Ea]]. }
    split.
    + exists s1, s2, s. repeat split; assumption.
    + eapply eq_c; [eapply C_pair_gen; [ty_of HA | ty_of HB | exact Hs | exact Ea | exact Eb | ty_of Ha | ty_of Hb
                                         | ty_of Ha' | ty_of Hb''] | exact Hc].
  (* first projection *)
  - destruct H as (s1 & s2 & s & HA & HB & Hs & Hp & Hc). destruct (IH full _ _ _ Hp) as [Hp' Ep].
    assert (E1 : teq G (er (aFst t1 t2 t3)) (er (aFst t1 t2 (nfx full k t3))) T).
    { eapply eq_c; [eapply C_fst; exact Ep | exact Hc]. }
    destruct (fst_red t1 t2 (nfx full k t3)) as [u|] eqn:Er.
    + apply fst_red_some in Er as (A' & B' & b & Ep' & EA' & EB').
      rewrite Ep' in Hp', E1. cbn [aty] in Hp'. destruct Hp' as (s1' & s2' & s' & HA2 & HB2 & Hs2 & Hu & Hb & _).
      pose proof (aty_sound _ _ _ HA2) as TA. pose proof (aty_sound _ _ _ HB2) as TB.
      rewrite EA' in TA, TB, Hu. rewrite EB' in TB, Hb.
      assert (Hu0 : aty G u T) by (eapply aty_conv; [exact Hu | exact Hc]).
      destruct (IH full _ _ _ Hu0) as [Hu' Eu]. split; [exact Hu'|].
      eapply E_trans; [exact E1|]. eapply E_trans; [|exact Eu]. eapply eq_c; [|exact Hc]. cbn [er].
      eapply E_fst_gen; [exact TA | exact TB | exact Hs2 | ty_of Hu | ty_of Hb].
    + split; [|exact E1]. exists s1, s2, s. repeat split; assumption.
  (* second projection *)
  - destruct H as (s1 & s2 & s & HA & HB & Hs & Hp & Hc). destruct (IH full _ _ _ Hp) as [Hp' Ep].
    assert (Ef : teq G (tFst (er t3)) (tFst (er (nfx full k t3))) (er t1)) by (eapply C_fst; exact Ep).
    assert (Hc' : conv G (tinst (er t2) (tFst (er (nfx full k t3)))) T).
    { eapply conv_trans; [eapply conv_eqs, func_sort; [ty_of HA | ty_of HB | exact Ef] | exact Hc]. }
    assert (E1 : teq G (er (aSnd t1 t2 t3)) (er (aSnd t1 t2 (nfx full k t3))) T).
    { eapply eq_c; [eapply C_snd; exact Ep | exact Hc]. }
    destruct (snd_red t1 t2 (nfx full k t3)) as [u|] eqn:Er.
    + apply snd_red_some in Er as (A' & B' & a & Ep' & EA' & EB').
      rewrite Ep' in Hp', E1, Hc'. cbn [aty] in Hp'. destruct Hp' as (s1' & s2' & s' & HA2 & HB2 & Hs2 & Ha & Hu & _).
      pose proof (aty_sound _ _ _ HA2) as TA. pose proof (aty_sound _ _ _ HB2) as TB.
      rewrite EA' in TA, TB, Ha. rewrite EB' in TB, Hu. cbn [er] in Hc', E1.
      pose proof (E_fst_gen _ _ _ _ _ _ _ _ TA TB Hs2 (aty_sound _ _ _ Ha) (aty_sound _ _ _ Hu)) as Efst.
      assert (Hu0 : aty G u T).
      { eapply aty_conv; [exact Hu|]. eapply conv_trans; [|exact Hc'].
        eapply conv_eqs, func_sort; [exact TA | exact TB | exact Efst]. }
      destruct (IH full _ _ _ Hu0) as [Hu' Eu]. split; [exact Hu'|].
      eapply E_trans; [exact E1|]. eapply E_trans; [|exact Eu]. eapply eq_c; [|exact Hc'].
        eapply E_snd_gen; [exact TA | exact TB | exact Hs2 | ty_of Ha | ty_of Hu].
    + split; [|exact E1]. exists s1, s2, s. repeat split; assumption.
  (* sums *)
  - destruct H as (i & HA & HB & Hc).
    destruct (Hsb _ _ _ HA) as [HA' EA]. destruct (Hsb _ _ _ HB) as [HB' EB]. split.
    + exists i. repeat split; assumption.
    + eapply eq_c; [eapply C_sum; [exact EA | exact EB] | exact Hc].
  - destruct H as (i & HA & HB & Ha & Hc). destruct (Hsb _ _ _ Ha) as [Ha' Ea]. split.
    + exists i. repeat split; assumption.
    + eapply eq_c; [eapply C_inl; [exact Ea | ty_of HB] | exact Hc].
  - destruct H as (i & HA & HB & Ha & Hc). destruct (Hsb _ _ _ Ha) as [Ha' Ea]. split.
    + exists i. repeat split; assumption.
    + eapply eq_c; [eapply C_inr; [exact Ea | ty_of HA] | exact Hc].
  (* case *)
  - destruct H as (i & s0 & HA & HB & HP & Hl & Hr & Hs & Hc).
    destruct (Hsb _ _ _ HP) as [HP' EP]. destruct (Hsb _ _ _ Hl) as [Hl' El].
    destruct (Hsb _ _ _ Hr) as [Hr' Er]. destruct (IH full _ _ _ Hs) as [Hs' Es].
    pose proof (aty_sound _ _ _ HA) as TA. pose proof (aty_sound _ _ _ HB) as TB.
    assert (TS : tty G (tSum (er t1) (er t2)) (tSort (TU i))) by (apply T_sum; auto).
    assert (Hl'' : aty (er t1 :: G) (sb t4) (tsubst sinl (er (sb t3)))).
    { eapply aty_conv; [exact Hl'|]. apply (conv_eq _ _ _ s0). change (tSort s0) with (tsubst sinl (tSort s0)).
      eapply subst_eq; [eapply twf_cons; [eapply ty_wf; exact TA | exact TA] | exact (sbs_sinl _ _ _ i TA TB) | exact EP]. }
    assert (Hr'' : aty (er t2 :: G) (sb t5) (tsubst sinr (er (sb t3)))).
    { eapply aty_conv; [exact Hr'|]. apply (conv_eq _ _ _ s0). change (tSort s0) with (tsubst sinr (tSort s0)).
      eapply subst_eq; [eapply twf_cons; [eapply ty_wf; exact TB | exact TB] | exact (sbs_sinr _ _ _ i TA TB) | exact EP]. }
    assert (Hc' : conv G (tinst (er (sb t3)) (er (nfx full k t6))) T).
    { eapply conv_trans; [|exact Hc]. eapply conv_trans.
      - eapply conv_eqs. exact (E_subst _ _ _ _ (tSort s0) _ _ TS EP (aty_sound _ _ _ Hs')).
      - eapply conv_eqs, func_sort; [exact TS | ty_of HP | exact Es]. }
    assert (E1 : teq G (er (aCase t1 t2 t3 t4 t5 t6)) (er (aCase t1 t2 (sb t3) (sb t4) (sb t5) (nfx full k t6))) T).
    { eapply eq_c; [eapply C_case; [exact TA | exact TB | exact EP | exact El | exact Er | exact Es] | exact Hc]. }
    destruct (case_red t1 t2 (sb t4) (sb t5) (nfx full k t6)) as [u|] eqn:Ecr.
    + apply case_red_some in Ecr as [(A' & B' & a & Es' & EA' & EB' & ->) | (A' & B' & a & Es' & EA' & EB' & ->)].
      * rewrite Es' in Hs', E1, Hc'. cbn [aty] in Hs'. destruct Hs' as (j & _ & _ & Ha & _). rewrite EA' in Ha.
        pose proof (aty_inst _ _ _ _ _ Hl'' Ha) as Hu. rewrite sinl_inst in Hu.
        destruct (IH full _ _ _ Hu) as [Hu' Eu]. cbn [er] in Hc'.
        split; [eapply aty_conv; [exact Hu' | exact Hc']|].
        eapply E_trans; [exact E1|]. eapply E_trans; [|eapply eq_c; [exact Eu | exact Hc']].
        eapply eq_c; [|exact Hc']. cbn [er]. rewrite er_ainst.
        eapply E_case_inl; [exact TA | ty_of HP' | ty_of Hl'' | ty_of Hr'' | ty_of Ha | exact TB].
      * rewrite Es' in Hs', E1, Hc'. cbn [aty] in Hs'. destruct Hs' as (j & _ & _ & Ha & _). rewrite EB' in Ha.
        pose proof (aty_inst _ _ _ _ _ Hr'' Ha) as Hu. rewrite sinr_inst in Hu.
        destruct (IH full _ _ _ Hu) as [Hu' Eu]. cbn [er] in Hc'.
        split; [eapply aty_conv; [exact Hu' | exact Hc']|].
        eapply E_trans; [exact E1|]. eapply E_trans; [|eapply eq_c; [exact Eu | exact Hc']].
        eapply eq_c; [|exact Hc']. cbn [er]. rewrite er_ainst.
        eapply E_case_inr; [exact TB | ty_of HP' | ty_of Hl'' | ty_of Hr'' | ty_of Ha | exact TA].
    + split; [|exact E1]. exists i, s0. repeat split; assumption.
  (* identity types *)
  - destruct H as (i & HA & Ha & Hb & Hc).
    destruct (Hsb _ _ _ HA) as [HA' EA]. destruct (Hsb _ _ _ Ha) as [Ha' Ea]. destruct (Hsb _ _ _ Hb) as [Hb' Eb].
    split.
    + exists i. split; [exact HA'|].
      split; [eapply aty_conv; [exact Ha' | eapply conv_eq; exact EA]|].
      split; [eapply aty_conv; [exact Hb' | eapply conv_eq; exact EA] | exact Hc].
    + eapply eq_c; [eapply C_id; [exact EA | exact Ea | exact Eb] | exact Hc].
  (* J *)
  - destruct H as (i & s & HA & Ha & Hb & HP & Hd & He & Hc).
    destruct (Hsb _ _ _ HP) as [HP' EP]. destruct (Hsb _ _ _ Hd) as [Hd' Ed]. destruct (IH full _ _ _ He) as [He' Ee].
    pose proof (aty_sound _ _ _ HA) as TA.
    assert (HG : twf G) by (eapply ty_wf; exact TA).
    assert (Hd'' : aty G (sb t5) (tinst2 (er (sb t4)) (er t2) tRefl)).
    { eapply aty_conv; [exact Hd'|]. apply (conv_eq _ _ _ s).
      change (tSort s) with (tsubst (scons tRefl (scons (er t2) tV)) (tSort s)).
      eapply subst_eq; [exact HG | eapply sbs_J; [exact HG | ty_of Ha | eapply T_refl; ty_of Ha] | exact EP]. }
    assert (Hc' : conv G (tinst2 (er (sb t4)) (er t3) (er (nfx full k t6))) T).
    { eapply conv_trans; [|exact Hc]. eapply conv_trans.
      - apply (conv_eqs _ _ _ s). change (tSort s) with (tsubst (scons (er (nfx full k t6)) (scons (er t3) tV)) (tSort s)).
        eapply subst_eq; [exact HG | eapply sbs_J; [exact HG | ty_of Hb | ty_of He'] | exact EP].
      - apply (conv_eqs _ _ _ s). change (tSort s) with (tsubst (scons (er t6) (scons (er t3) tV)) (tSort s)).
        eapply func_ty; [exact HG | eapply sbs_J; [exact HG | ty_of Hb | ty_of He]
                        | eapply sbs_J; [exact HG | ty_of Hb | ty_of He'] | eapply seqs_J; [exact HG | ty_of Hb | exact Ee]
                        | ty_of HP]. }
    assert (E1 : teq G (er (aJ t1 t2 t3 t4 t5 t6)) (er (aJ t1 t2 t3 (sb t4) (sb t5) (nfx full k t6))) T).
    { eapply eq_c; [eapply C_J; [exact TA | ty_of Ha | exact EP | exact Ed | exact Ee] | exact Hc]. }
    assert (Hno : aty G (aJ t1 t2 t3 (sb t4) (sb t5) (nfx full k t6)) T /\
                  teq G (er (aJ t1 t2 t3 t4 t5 t6)) (er (aJ t1 t2 t3 (sb t4) (sb t5) (nfx full k t6))) T).
    { split; [|exact E1]. exists i, s. repeat split; assumption. }
    assert (Hred : teq G (er t2) (er t3) (er t1) -> nfx full k t6 = aRefl ->
                   aty G (nfx full k (sb t5)) T /\ teq G (er (aJ t1 t2 t3 t4 t5 t6)) (er (nfx full k (sb t5))) T).
    { intros Eab Ee'. rewrite Ee' in Hc', E1. cbn [er] in Hc'.
      assert (Hc'' : conv G (tinst2 (er (sb t4)) (er t2) tRefl) T).
      { eapply conv_trans; [|exact Hc']. apply (conv_eq _ _ _ s).
        eapply Jfam_endpoints; [exact TA | ty_of Ha | ty_of Hb | ty_of HP' | exact Eab]. }
      assert (Hd0 : aty G (sb t5) T) by (eapply aty_conv; [exact Hd'' | exact Hc'']).
      destruct (IH full _ _ _ Hd0) as [Hd3 Ed3]. split; [exact Hd3|].
      eapply E_trans; [exact E1|]. eapply E_trans; [|exact Ed3]. eapply eq_c; [|exact Hc'']. cbn [er].
      eapply E_J_beta; [exact TA | ty_of Ha | ty_of HP' | ty_of Hd'']. }
    destruct (is_arefl (nfx full k t6)) eqn:Er; [apply is_arefl_true in Er|exact Hno].
    destruct (cvg (nfx false k) (nfl k) t2 t3) eqn:E2; [|exact Hno].
    apply Hred; [|exact Er].
    eapply cvg_teq; [intros x G' X Hx; apply IH, Hx | exact IHl | exact Ha | exact Hb | exact E2].
  (* squash *)
  - destruct H as (i & HA & Hc). destruct (Hsb _ _ _ HA) as [HA' EA]. split.
    + exists i. split; assumption.
    + eapply eq_c; [eapply C_sq; exact EA | exact Hc].
  (* ascription *)
  - match goal with c : bool |- _ => destruct c end.
    + destruct H as (HG & Cl1 & Cl2 & i & HA & Ha & Hc).
      pose proof (aty_closed _ _ _ HG HA) as HA1. pose proof (aty_closed _ _ _ HG Ha) as Ha1.
      destruct (IH full _ _ _ Ha1) as [Ha' Ea]. split.
      * eapply aty_conv; [exact Ha' | exact Hc].
      * eapply eq_c; [|exact Hc]. eapply E_trans; [|exact Ea]. cbn [er]. rewrite !cl_closed by assumption.
        exact (E_asc _ _ _ _ (aty_sound _ _ _ HA1) (aty_sound _ _ _ Ha1)).
    + destruct H as (i & HA & Ha & Hc). destruct (IH full _ _ _ Ha) as [Ha' Ea]. split.
      * eapply aty_conv; [exact Ha' | exact Hc].
      * eapply eq_c; [|exact Hc]. eapply E_trans; [|exact Ea].
        exact (E_asc _ _ _ _ (aty_sound _ _ _ HA) (aty_sound _ _ _ Ha)).
Qed.

Theorem nfx_sound k full t G T : aty G t T -> aty G (nfx full k t) T /\ teq G (er t) (er (nfx full k t)) T.
Proof. apply (proj1 (nfxl_sound k)). Qed.

Theorem nfl_sound k u t G T : aty G t T -> aty G (nfl k t u) T /\ teq G (er t) (er (nfl k t u)) T.
Proof. apply (proj2 (nfxl_sound k)). Qed.

Theorem nf_sound k t G T : aty G t T -> aty G (nf k t) T /\ teq G (er t) (er (nf k t)) T.
Proof. apply nfx_sound. Qed.

Theorem whnf_sound k t G T : aty G t T -> aty G (whnf k t) T /\ teq G (er t) (er (whnf k t)) T.
Proof. apply nfx_sound. Qed.
