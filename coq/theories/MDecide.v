(** * Decidability of conversion at [¶ₑ].

    A normaliser with fuel mirrors the normal-form judgement [nfE]; it is
    complete (every derivation is computed, given enough fuel) and
    monotone in the fuel. Since every well-typed term has a normal form,
    a search over the fuel finds it, and conversion is decided by
    comparing normal forms (completeness and soundness of [nfE]). *)

From Coq Require Import List Arith Lia ConstructiveEpsilon.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRed NDecl NLRe NNfE NNfEDet NNfESound NValid NCode MComplete.

(** ** Decidable equality of syntax *)

Definition kind_eq_dec (k k' : kind) : {k = k'} + {k <> k'}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition pred_eq_dec (P Q : pred) : {P = Q} + {P <> Q}.
Proof. decide equality. Defined.

Definition tm_eq_dec (t u : tm) : {t = u} + {t <> u}.
Proof. decide equality; first [apply Nat.eq_dec | apply kind_eq_dec | apply pred_eq_dec]. Defined.

(** ** One step of weak-head reduction, computed *)

Notation "'let?' x := c 'in' body" := (match c with Some x => body | None => None end)
  (at level 200, x pattern, c at level 100, body at level 200).

Fixpoint step (ph : phase) (t : tm) : option tm :=
  match t with
  | tapp kB f a =>
      match f with tlam _ _ b => Some (inst1 b a) | _ => let? f' := step ph f in Some (tapp kB f' a) end
  | tinst k f a =>
      match f with tLam _ _ _ b => Some (inst1 b a) | _ => let? f' := step ph f in Some (tinst k f' a) end
  | tJ kA kB A B d a b e =>
      match e with trefl _ _ => Some (inst1 d a) | _ => let? e' := step ph e in Some (tJ kA kB A B d a b e') end
  | tH P k a e =>
      match e with trefl _ _ => Some (trefl k (tfint a)) | _ => let? e' := step ph e in Some (tH P k a e') end
  | tunbox P a =>
      match a with
      | tbox Q a0 => if pred_eq_dec P Q then Some a0 else None
      | _ => let? a' := step ph a in Some (tunbox P a')
      end
  | tletbox P B a b =>
      match a with
      | tcbox Q a0 => if pred_eq_dec P Q then Some (inst1 b a0) else None
      | _ => let? a' := step ph a in Some (tletbox P B a' b)
      end
  | tfst kA kB p =>
      match p with tpair _ _ a _ => Some a | _ => let? p' := step ph p in Some (tfst kA kB p') end
  | tsnd kA kB p =>
      match p with tpair _ _ _ b => Some b | _ => let? p' := step ph p in Some (tsnd kA kB p') end
  | tcase k kC A B C l r s =>
      match s with
      | tinl _ a => Some (inst1 l a)
      | tinr _ b => Some (inst1 r b)
      | _ => let? s' := step ph s in Some (tcase k kC A B C l r s')
      end
  | tflet kC k A C M N =>
      match fletirr ph k A with
      | Some d => Some (inst1 N d)
      | None =>
          match M with
          | tfint a => Some (inst1 N a)
          | _ => let? M' := step ph M in Some (tflet kC k A C M' N)
          end
      end
  | tsel M =>
      match M with tsint a => Some a | _ => let? M' := step ph M in Some (tsel M') end
  | tcoe _ _ _ _ _ _ _ w => if holds ph Pc then Some w else None
  | tunpack kA k kC A B C c s =>
      if exirr ph k then Some (unpackirr kA k A B c)
      else match s with
           | tpack _ _ a t => Some (inst2 c a t)
           | _ => let? s' := step ph s in Some (tunpack kA k kC A B C c s')
           end
  | _ => None
  end.

Lemma step_complete ph t u : red ph t u -> step ph t = Some u.
Proof.
  induction 1; cbn; try reflexivity;
    try (match goal with H : holds _ _ = _ |- _ => rewrite H end);
    try (match goal with H : fletirr _ _ _ = _ |- _ => rewrite H end);
    try (match goal with H : exirr _ _ = _ |- _ => rewrite H end);
    try (destruct (pred_eq_dec _ _) as [_|C]; [reflexivity | congruence]);
    try reflexivity.
  all: match goal with IH : step _ ?s = Some _ |- _ => destruct s; cbn in IH |- *; try discriminate; rewrite ?IH; try reflexivity end.
  all: try (destruct (pred_eq_dec _ _); discriminate).
  all: try (rewrite IH; reflexivity).
Qed.

Lemma whnf_step ph t : whnf ph t -> step ph t = None.
Proof.
  induction t; intros H; try reflexivity.
  - destruct H as [Hw Hn]. cbn. rewrite (IHt1 Hw). destruct t1; cbn in Hn; try contradiction; reflexivity.
  - destruct H as [Hw Hn]. cbn. rewrite (IHt6 Hw). destruct t6; cbn in Hn; try contradiction; reflexivity.
  - destruct H as [Hw Hn]. cbn. rewrite (IHt2 Hw). destruct t2; cbn in Hn; try contradiction; reflexivity.
  - destruct H as [Hw Hn]. cbn. rewrite (IHt Hw). destruct t; cbn in Hn; try contradiction; try reflexivity.
    destruct (pred_eq_dec _ _); [contradiction | reflexivity].
  - destruct H as [Hw Hn]. cbn. rewrite (IHt2 Hw). destruct t2; cbn in Hn; try contradiction; try reflexivity.
    destruct (pred_eq_dec _ _); [contradiction | reflexivity].
  - destruct H as [Hw Hn]. cbn. rewrite (IHt1 Hw). destruct t1; cbn in Hn; try contradiction; reflexivity.
  - destruct H as [Hw Hn]. cbn. rewrite (IHt Hw). destruct t; cbn in Hn; try contradiction; reflexivity.
  - destruct H as [Hw Hn]. cbn. rewrite (IHt Hw). destruct t; cbn in Hn; try contradiction; reflexivity.
  - destruct H as [Hw Hn]. cbn. rewrite (IHt6 Hw). destruct t6; cbn in Hn; try contradiction; reflexivity.
  - destruct H as (Hh & Hw & Hn). cbn. rewrite Hh, (IHt3 Hw). destruct t3; cbn in Hn; try contradiction; reflexivity.
  - destruct H as [Hw Hn]. cbn. rewrite (IHt Hw). destruct t; cbn in Hn; try contradiction; reflexivity.
  - cbn in H |- *. rewrite H. reflexivity.
  - destruct H as (Hh & Hw & Hn). cbn. rewrite Hh, (IHt5 Hw). destruct t5; cbn in Hn; try contradiction; reflexivity.
Qed.

(** Weak-head normalisation with fuel. *)
Fixpoint wh (n : nat) (t : tm) : option tm :=
  match n with
  | 0 => None
  | S n => match step phe t with None => Some t | Some u => wh n u end
  end.

Lemma wh_complete t W : reds phe t W -> whnf phe W -> exists N, forall n, N <= n -> wh n t = Some W.
Proof.
  induction 1 as [t|t u v R _ IH]; intros HW.
  - exists 1. intros [|n] Hn; [lia|]. cbn. rewrite (whnf_step _ _ HW). reflexivity.
  - destruct (IH HW) as [N HN]. exists (S N). intros [|n] Hn; [lia|]. cbn. rewrite (step_complete _ _ _ R).
    apply HN. lia.
Qed.

Lemma wh_mono n t W : wh n t = Some W -> wh (S n) t = Some W.
Proof.
  revert t. induction n as [|n IH]; intros t H; [discriminate|].
  cbn in H |- *. destruct (step phe t); [apply IH; exact H | exact H].
Qed.

(** ** The normaliser *)

Definition relb (k : kind) : bool := match k with kT _ => true | _ => false end.

Lemma relb_true k : rel k -> relb k = true.
Proof. destruct k; cbn; tauto. Qed.

Lemma relb_false k : ~ rel k -> relb k = false.
Proof. destruct k; cbn; tauto. Qed.

Fixpoint nf (n : nat) (G : ctx) (t A : tm) (k : kind) {struct n} : option tm :=
  match n with
  | 0 => None
  | S n =>
  if relb k then
    let? W := wh n A in
    match W with
    | tsort k' => let? w := wh n t in nfc n G w k'
    | tpi kA kB F B =>
        let? vb := nf n (evar F kA :: G) (tapp kB (wk t) (tvar 0)) B kB in Some (tlam kB tstar vb)
    | tfall kA kB F B =>
        let? vb := nf n (evar F kA :: G) (tinst kB (wk t) (tvar 0)) B kB in Some (tLam kA kB tstar vb)
    | tsig kA kB F B =>
        let? v1 := nf n G (tfst kA kB t) F kA in
        let? v2 := nf n G (tsnd kA kB t) (inst1 B (tfst kA kB t)) kB in Some (tpair kA kB v1 v2)
    | tunitT => Some tstarT
    | topen P k0 A0 => let? vu := nf n G (tunbox P t) A0 k0 in Some (tbox P vu)
    | tsum k0 A1 A2 =>
        let? w := wh n t in
        match w with
        | tinl _ a => let? va := nf n G a A1 k0 in Some (tinl k0 va)
        | tinr _ b => let? vb := nf n G b A2 k0 in Some (tinr k0 vb)
        | _ => let? r := nfne n G w in Some (fst (fst r))
        end
    | tid kA A0 a b =>
        let? w := wh n t in
        match w with
        | trefl _ _ => Some (trefl kA tstar)
        | _ => let? r := nfne n G w in Some (fst (fst r))
        end
    | tflat k0 A0 =>
        let? w := wh n t in
        match w with
        | tfint a => let? va := nf n (elock Mflat :: G) a A0 k0 in Some (tfint va)
        | _ => let? r := nfne n G w in Some (fst (fst r))
        end
    | tsharp k0 A0 => let? vs := nf n G (tsel t) A0 k0 in Some (tsint vs)
    | texists kA kB F B =>
        let? w := wh n t in
        match w with
        | tpack _ _ a u => let? vu := nf n G u (inst1 B a) kB in Some (tpack kA kB tstar vu)
        | _ => let? r := nfne n G w in Some (fst (fst r))
        end
    | _ => let? w := wh n t in let? r := nfne n G w in Some (fst (fst r))
    end
  else Some tstar
  end
with nfc (n : nat) (G : ctx) (w : tm) (k' : kind) {struct n} : option tm :=
  match n with
  | 0 => None
  | S n =>
  match w with
  | tsort k0 => Some (tsort k0)
  | tpi kA kB F B =>
      let? vF := nf n G F (tsort kA) (usort kA) in
      let? vB := nf n (evar F kA :: G) B (tsort kB) (usort kB) in Some (tpi kA kB vF vB)
  | tfall kA kB F B =>
      let? vF := nf n G F (tsort kA) (usort kA) in
      let? vB := nf n (evar F kA :: G) B (tsort kB) (usort kB) in Some (tfall kA kB vF vB)
  | tsig kA kB F B =>
      let? vF := nf n G F (tsort kA) (usort kA) in
      let? vB := nf n (evar F kA :: G) B (tsort kB) (usort kB) in Some (tsig kA kB vF vB)
  | texists kA kB F B =>
      let? vF := nf n G F (tsort kA) (usort kA) in
      let? vB := nf n (evar F kA :: G) B (tsort kB) (usort kB) in Some (texists kA kB vF vB)
  | tsum k0 A1 A2 =>
      let? v1 := nf n G A1 (tsort k0) (usort k0) in
      let? v2 := nf n G A2 (tsort k0) (usort k0) in Some (tsum k0 v1 v2)
  | tid kA A0 a b =>
      let? vA := nf n G A0 (tsort kA) (usort kA) in
      let? va := nf n G a A0 kA in
      let? vb := nf n G b A0 kA in Some (tid kA vA va vb)
  | topen P k0 A0 => let? vA := nf n G A0 (tsort k0) (usort k0) in Some (topen P k0 vA)
  | tclosed P k0 A0 => let? vA := nf n G A0 (tsort k0) (usort k0) in Some (tclosed P k0 vA)
  | tflat k0 A0 => let? vA := nf n (elock Mflat :: G) A0 (tsort k0) (usort k0) in Some (tflat k0 vA)
  | tsharp k0 A0 => let? vA := nf n G A0 (tsort k0) (usort k0) in Some (tsharp k0 vA)
  | tunit => Some tunit
  | tempty => Some tempty
  | tunitT => Some tunitT
  | _ => let? r := nfne n G w in Some (fst (fst r))
  end
  end
with nfne (n : nat) (G : ctx) (m : tm) {struct n} : option (tm * tm * kind) :=
  match n with
  | 0 => None
  | S n =>
  match m with
  | tvar x => let? p := nth_ty G x in Some (tvar x, fst p, snd p)
  | tapp kB f a =>
      let? r := nfne n G f in
      let? W := wh n (snd (fst r)) in
      match W with
      | tpi kA _ F B => let? va := nf n G a F kA in Some (tapp kB (fst (fst r)) va, inst1 B a, kB)
      | _ => None
      end
  | tinst kB f a =>
      let? r := nfne n G f in
      let? W := wh n (snd (fst r)) in
      match W with
      | tfall _ _ F B => Some (tinst kB (fst (fst r)) tstar, inst1 B a, kB)
      | _ => None
      end
  | tfst kA kB p =>
      let? r := nfne n G p in
      let? W := wh n (snd (fst r)) in
      match W with
      | tsig _ _ F B => Some (tfst kA kB (fst (fst r)), F, kA)
      | _ => None
      end
  | tsnd kA kB p =>
      let? r := nfne n G p in
      let? W := wh n (snd (fst r)) in
      match W with
      | tsig _ _ F B => Some (tsnd kA kB (fst (fst r)), inst1 B (tfst kA kB p), kB)
      | _ => None
      end
  | tcase k kC A B C l r s =>
      let? rs := nfne n G s in
      let? vC := nf n (evar (tsum k A B) k :: G) C (tsort kC) (usort kC) in
      let? vl := nf n (evar A k :: G) l (subst (sinlI k) C) kC in
      let? vr := nf n (evar B k :: G) r (subst (sinrI k) C) kC in
      Some (tcase k kC tstar tstar vC vl vr (fst (fst rs)), inst1 C s, kC)
  | tJ kA kB A B d a b e =>
      let? re := nfne n G e in
      let? vB := nf n (Jctx G A kA) B (tsort kB) (usort kB) in
      let? vd := nf n (evar A kA :: G) d (reflinst kA B) kB in
      let? va := nf n G a A kA in
      let? vb := nf n G b A kA in
      Some (tJ kA kB tstar vB vd va vb (fst (fst re)), inst3 B a b e, kB)
  | tH P k a e =>
      let? re := nfne n G e in
      let? W := wh n (snd (fst re)) in
      match W with
      | tid _ X x y =>
          match k with
          | kP => Some (tH P kP tstar (fst (fst re)), tid kP X (tfint a) y, kT 0)
          | _ =>
              let? W' := wh n X in
              match W' with
              | tflat _ X1 =>
                  let? W'' := wh n X1 in
                  match W'' with
                  | topen _ _ A1 =>
                      let? va := nf n (elock Mflat :: G) a A1 k in
                      Some (tH P k va (fst (fst re)), tid k (tflat k A1) (tfint a) (Hend P k X1 A1 y), kT (lvl k))
                  | _ => None
                  end
              | _ => None
              end
          end
      | _ => None
      end
  | tunbox P a =>
      let? r := nfne n G a in
      let? W := wh n (snd (fst r)) in
      match W with
      | topen _ k0 A0 => Some (tunbox P (fst (fst r)), A0, k0)
      | _ => None
      end
  | tsel M =>
      let? r := nfne n G M in
      let? W := wh n (snd (fst r)) in
      match W with
      | tsharp k0 A0 => Some (tsel (fst (fst r)), A0, k0)
      | _ => None
      end
  | tflet kC k A C M N =>
      let? rM := nfne n G M in
      let? vC := nf n (evar (tflat k A) k :: G) C (tsort kC) (usort kC) in
      let? vN := nf n (ecrisp A k :: G) N (flatinst C) kC in
      Some (tflet kC k tstar vC (fst (fst rM)) vN, inst1 C M, kC)
  | texfalso k B a => let? vB := nf n G B (tsort k) (usort k) in Some (texfalso k vB tstar, B, k)
  | tunpack kA k kC A B C c s =>
      let? rs := nfne n G s in
      let? vC := nf n (evar (texists kA k A B) (kpi kA k) :: G) C (tsort kC) (usort kC) in
      let? vc := nf n (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC in
      Some (tunpack kA k kC tstar tstar vC vc (fst (fst rs)), inst1 C s, kC)
  | _ => None
  end
  end.

(** ** Monotonicity in the fuel *)

Lemma wh_mono_le n m t W : n <= m -> wh n t = Some W -> wh m t = Some W.
Proof. intros Hle Hw. induction Hle as [|m Hle IH]; [exact Hw | apply wh_mono, IH]. Qed.

Theorem nf_mono n :
  (forall m, n <= m -> forall G t A k v, nf n G t A k = Some v -> nf m G t A k = Some v) /\
  (forall m, n <= m -> forall G w k' v, nfc n G w k' = Some v -> nfc m G w k' = Some v) /\
  (forall m, n <= m -> forall G x r, nfne n G x = Some r -> nfne m G x = Some r).
Proof.
  induction n as [|n IH]; [repeat split; intros; discriminate|]. destruct IH as (IH1 & IH2 & IH3).
  split; [|split]; intros [|m] Hm; try lia; apply le_S_n in Hm;
    [intros G0 t0 A0 k0 v0 H | intros G0 w0 k0 v0 H | intros G0 m0 r0 H]; revert H;
    [cbn [nf] | cbn [nfc] | cbn [nfne]]; intros H.
  all: repeat (cbn beta match zeta in H |- *; first
         [ assumption
         | discriminate H
         | match type of H with
           | context [wh ?N ?X] =>
               let E := fresh "E" in destruct (wh N X) eqn:E; [rewrite (wh_mono_le _ _ _ _ Hm E) | ]
           | context [nf ?N ?G ?t ?A ?k] =>
               let E := fresh "E" in destruct (nf N G t A k) eqn:E; [rewrite (IH1 _ Hm _ _ _ _ _ E) | ]
           | context [nfc ?N ?G ?w ?k] =>
               let E := fresh "E" in destruct (nfc N G w k) eqn:E; [rewrite (IH2 _ Hm _ _ _ _ E) | ]
           | context [nfne ?N ?G ?x] =>
               let E := fresh "E" in destruct (nfne N G x) eqn:E; [rewrite (IH3 _ Hm _ _ _ E) | ]
           | context [match ?x with _ => _ end] => destruct x
           end ]).
Qed.

Lemma nf_mono_le n m : n <= m ->
  (forall G t A k v, nf n G t A k = Some v -> nf m G t A k = Some v).
Proof. intros H. exact (proj1 (nf_mono n) m H). Qed.

(** ** Completeness: every normal form is computed *)

Ltac ev_close :=
  let rec go acc :=
    match goal with
    | H : exists N, forall n, N <= n -> _ |- _ =>
        let N := fresh "N" in let HN := fresh "HN" in destruct H as [N HN]; go (N + acc)
    | _ => exists (S acc)
    end in go 0.

Ltac ev_run :=
  repeat (cbn beta iota zeta; first
    [ reflexivity
    | match goal with HN : forall n, _ <= n -> _ = Some _ |- _ => rewrite HN by lia end ]).

Ltac ev_start := ev_close; let n := fresh "n" in let Hn := fresh "Hn" in
  intros n Hn; destruct n as [|n]; [lia|]; cbn [nf nfc nfne].

Lemma whR G A W k : redTy G A W k -> whnf phe W -> exists N, forall n, N <= n -> wh n A = Some W.
Proof. intros R HW. exact (wh_complete _ _ (proj1 R) HW). Qed.

Lemma whT G t w A k : redTm G t w A k -> whnf phe w -> exists N, forall n, N <= n -> wh n t = Some w.
Proof. intros R HW. exact (wh_complete _ _ (proj1 R) HW). Qed.

Ltac whall :=
  repeat match goal with
  | R : redTm _ _ ?w _ _, Hc : nfcE _ ?w _ _ |- _ => pose proof (whT _ _ _ _ _ R (nfcE_whnf _ _ _ _ Hc)); clear R
  | R : redTy _ _ _ _ |- _ => pose proof (whR _ _ _ _ R I); clear R
  | R : redTm _ _ _ _ _ |- _ => pose proof (whT _ _ _ _ _ R I); clear R
  end.

Theorem nf_complete :
  (forall G t A k v, nfE G t A k v -> exists N, forall n, N <= n -> nf n G t A k = Some v) /\
  (forall G w k' v, nfcE G w k' v -> exists N, forall n, N <= n -> nfc n G w k' = Some v) /\
  (forall G m v T kn, nfneE G m v T kn -> exists N, forall n, N <= n -> nfne n G m = Some (v, T, kn)).
Proof.
  apply nfE_ind3; intros.
  all: first
    [ solve [exists 1; intros [|fu] Hfu; [lia|]; cbn; rewrite relb_false by assumption; reflexivity]
    | solve [match goal with
      HD : neData ?X, R0 : redTy _ _ ?X _, R1 : redTm _ ?t ?m _ _, Nm : neutral phe ?m |- _ =>
        assert (HX : whnf phe X) by (destruct HD as [? NX | | | | ]; [exact (proj1 NX) | exact I | exact I | exact I | exact I]);
        pose proof (whR _ _ _ _ R0 HX); pose proof (whT _ _ _ _ _ R1 (proj1 Nm));
        ev_start; rewrite relb_true by assumption;
        match goal with HN : forall n, _ <= n -> wh n _ = Some X |- _ => rewrite HN by lia end; cbn beta match zeta;
        destruct HD as [X' NX | k1 A1 A2 | kA A0 a b | k1 A1 | kA k1 F B];
        [ destruct X'; try (exfalso; exact (proj2 NX I)); ev_run
        | match goal with HN : forall n, _ <= n -> wh n t = Some m |- _ => rewrite HN by lia end; cbn beta match zeta;
          destruct m; try (exfalso; exact (proj2 Nm I)); ev_run
        | match goal with HN : forall n, _ <= n -> wh n t = Some m |- _ => rewrite HN by lia end; cbn beta match zeta;
          destruct m; try (exfalso; exact (proj2 Nm I)); ev_run
        | match goal with HN : forall n, _ <= n -> wh n t = Some m |- _ => rewrite HN by lia end; cbn beta match zeta;
          destruct m; try (exfalso; exact (proj2 Nm I)); ev_run
        | match goal with HN : forall n, _ <= n -> wh n t = Some m |- _ => rewrite HN by lia end; cbn beta match zeta;
          destruct m; try (exfalso; exact (proj2 Nm I)); ev_run ]
    end]
    | solve [whall; ev_start; rewrite relb_true by assumption; ev_run]
    | solve [ev_start; ev_run]
    | solve [match goal with Nw : neutral phe ?w |- _ => ev_start; destruct w; try (exfalso; exact (proj2 Nw I)); ev_run end]
    | solve [exists 1; intros [|fu] Hfu; [lia|]; cbn; erewrite lookup_nth by eassumption; reflexivity]
    | solve [whall; ev_start; ev_run]
    | solve [whall; ev_start; ev_run; match goal with Hk : notP ?k |- _ => destruct k; [ev_run | ev_run | contradiction] end] ].
Qed.

(** ** Finding normal forms *)

Definition nf_find G t A k (H : exists v, nfE G t A k v) : {v | nfE G t A k v}.
Proof.
  assert (Hex : exists n, nf n G t A k <> None).
  { destruct H as [v Hv]. destruct (proj1 nf_complete _ _ _ _ _ Hv) as [N HN]. exists N. rewrite (HN N (le_n _)). discriminate. }
  assert (Hdec : forall n, {nf n G t A k <> None} + {~ nf n G t A k <> None})
    by (intros n; destruct (nf n G t A k); [left; discriminate | right; tauto]).
  destruct (constructive_indefinite_ground_description_nat _ Hdec Hex) as [n Hn].
  destruct (nf n G t A k) as [v'|] eqn:E; [|contradiction].
  exists v'. destruct H as [v Hv]. destruct (proj1 nf_complete _ _ _ _ _ Hv) as [N HN].
  pose proof (HN (max n N) (Nat.le_max_r _ _)) as E1.
  pose proof (nf_mono_le _ _ (Nat.le_max_l n N) _ _ _ _ _ E) as E2.
  rewrite E1 in E2. injection E2 as ->. exact Hv.
Defined.

(** ** Decidability of conversion at [¶ₑ] *)

Theorem tmeq_dec_e G t u A k : haspred G Pe -> typ G t A k -> typ G u A k ->
  {tmeq G t u A k} + {~ tmeq G t u A k}.
Proof.
  intros Hp Ht Hu.
  destruct (nf_find G t A k (normalise_e _ _ _ _ Hp Ht)) as [v Hv].
  destruct (nf_find G u A k (normalise_e _ _ _ _ Hp Hu)) as [w Hw].
  destruct (tm_eq_dec v w) as [<-|Hne].
  - left. exact (nfE_sound _ _ _ _ _ _ Hp Hv Hw).
  - right. intros E. apply Hne. destruct (complete_e _ _ _ _ _ Hp E) as (v' & H1 & H2).
    rewrite (proj1 nf_det _ _ _ _ _ Hv _ H1). symmetry. exact (proj1 nf_det _ _ _ _ _ Hw _ H2).
Defined.

Theorem tyeq_dec_e G A B k : haspred G Pe -> isty G A k -> isty G B k -> {tyeq G A B k} + {~ tyeq G A B k}.
Proof.
  intros Hp HA HB.
  destruct (tmeq_dec_e G A B (tsort k) (usort k) Hp (isty_code_e _ _ _ Hp HA) (isty_code_e _ _ _ Hp HB)) as [E|NE].
  - left. exact (tyeq_decode _ _ _ _ E).
  - right. intros E. apply NE. exact (tyeq_code_e _ _ _ _ Hp E).
Defined.
