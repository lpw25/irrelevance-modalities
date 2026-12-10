(** * Computing normal forms at [¶]-worlds.

    A normaliser with fuel mirrors the normal-form judgements of [CNf]:
    [cnf] for [nfC], [cnfc] for codes ([nfcC]), [cnfne] for neutrals
    ([nfneC], which also infer their type and sort) and [cnT] for shapes
    of types ([nfT]). Types are put in weak-head normal form by shape
    reduction, terms by phase-c reduction. The normaliser is monotone in
    the fuel and complete: every derivable normal form is computed, given
    enough fuel. Hence a normal form whose existence is known can be found
    by search over the fuel. *)

From Coq Require Import List Arith Lia ConstructiveEpsilon.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe NLReProps NValid CTy CNf CNfDet.

(** ** Decidable equality of terms *)

Definition kind_eq_dec (k k' : kind) : {k = k'} + {k <> k'}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition tm_eq_dec (t u : tm) : {t = u} + {t <> u}.
Proof. decide equality; first [apply Nat.eq_dec | apply kind_eq_dec]. Defined.

(** ** One step of weak-head reduction, computed *)

Notation "'let?' x := c 'in' body" := (match c with Some x => body | None => None end)
  (at level 200, x pattern, c at level 100, body at level 200).

Fixpoint step (ph : phase) (t : tm) : option tm :=
  match t with
  | tapp kB f a =>
      match f with
      | tlam _ _ b => Some (inst1 b a)
      | _ => let? f' := step (sub ph) f in Some (tapp kB f' a)
      end
  | tinst k f a =>
      if holds ph then Some f else
      match f with
      | tLam _ _ _ b => Some (inst1 b a)
      | _ => let? f' := step (sub ph) f in Some (tinst k f' a)
      end
  | tJ kA kB A B d a b e =>
      match e with
      | trefl _ _ => Some (inst1 d a)
      | _ => let? e' := step (sub ph) e in Some (tJ kA kB A B d a b e')
      end
  | tH k kC A C d a b e =>
      match e with
      | trefl _ _ => Some d
      | _ => let? e' := step (sub ph) e in Some (tH k kC A C d a b e')
      end
  | tunbox a =>
      if holds ph then Some a else
      match a with
      | tbox a0 => Some a0
      | _ => let? a' := step (sub ph) a in Some (tunbox a')
      end
  | tletbox kA kC A B a b =>
      if holds ph then Some (inst1 b (errt kA A)) else
      match a with
      | tcbox a0 => Some (inst1 b a0)
      | _ => let? a' := step (sub ph) a in Some (tletbox kA kC A B a' b)
      end
  | tfst kA kB p =>
      match p with
      | tpair _ _ a _ => Some a
      | _ => let? p' := step (sub ph) p in Some (tfst kA kB p')
      end
  | tsnd kA kB p =>
      match p with
      | tpair _ _ _ b => Some b
      | _ => let? p' := step (sub ph) p in Some (tsnd kA kB p')
      end
  | tcase k kC A B C l r s =>
      match s with
      | tinl _ a => Some (inst1 l a)
      | tinr _ b => Some (inst1 r b)
      | _ => let? s' := step (sub ph) s in Some (tcase k kC A B C l r s')
      end
  | tflet kC k A C M N =>
      if holds ph then Some (inst1 N M) else
      match M with
      | tfint a => Some (inst1 N a)
      | _ => let? M' := step (sub ph) M in Some (tflet kC k A C M' N)
      end
  | tsel M =>
      if holds ph then Some M else
      match M with
      | tsint a => Some a
      | _ => let? M' := step (sub ph) M in Some (tsel M')
      end
  | tcoe _ _ _ _ _ _ _ w => if holds ph then Some w else None
  | tunpack kA k kC A B C c s =>
      if holds ph then Some (inst2 c (errt kA A) s) else
      match s with
      | tpack _ _ a t0 => Some (inst2 c a t0)
      | _ => let? s' := step (sub ph) s in Some (tunpack kA k kC A B C c s')
      end
  | tpapp kI k F a =>
      match F with
      | tplam _ _ _ T => Some (inst1 T a)
      | _ => let? F' := step (sub ph) F in Some (tpapp kI k F' a)
      end
  | tbox a | tfint a | tsint a => if holds ph then Some a else None
  | tLam kA _ A b => if holds ph then Some (inst1 b (errt kA A)) else None
  | tpack _ _ _ t0 => if holds ph then Some t0 else None
  | topen _ A | tflat _ A | tsharp _ A => if strips ph then Some A else None
  | tfall kA _ A B | texists kA _ A B => if strips ph then Some (inst1 B (errt kA A)) else None
  | _ => None
  end.

Lemma step_complete ph t u : red ph t u -> step ph t = Some u.
Proof.
  induction 1; cbn;
    repeat match goal with
    | H : holds ?p = _ |- context [holds ?p] => rewrite H
    | H : strips ?p = _ |- context [strips ?p] => rewrite H
    end; cbn; try reflexivity;
    match goal with
    | R : red _ ?x _, IH : step _ ?x = Some _ |- _ =>
        rewrite IH; destruct x; try reflexivity; exfalso; inversion R; subst;
        repeat match goal with H : holds (sub _) = _ |- _ => rewrite holds_sub in H end; congruence
    end.
Qed.

Lemma whnf_step ph t : whnf ph t -> step ph t = None.
Proof.
  revert ph; induction t; intros ph H; cbn in H |- *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat match goal with
    | H : holds ?p = _ |- context [holds ?p] => rewrite H
    | H : strips ?p = _ |- context [strips ?p] => rewrite H
    end; try reflexivity;
    match goal with
    | IH : forall ph, whnf ph ?x -> step ph ?x = None, Hx : whnf _ ?x |- _ =>
        rewrite (IH _ Hx); destruct x; cbn in *; first [reflexivity | contradiction]
    end.
Qed.

(** ** Weak-head normalisation *)

Fixpoint whp (ph : phase) (n : nat) (t : tm) : option tm :=
  match n with
  | 0 => None
  | S n => match step ph t with None => Some t | Some u => whp ph n u end
  end.

Lemma whp_complete ph t W : reds ph t W -> whnf ph W -> exists N, forall n, N <= n -> whp ph n t = Some W.
Proof.
  induction 1 as [t|t u v R _ IH]; intros HW.
  - exists 1. intros [|n] Hn; [lia|]. cbn. rewrite (whnf_step _ _ HW). reflexivity.
  - destruct (IH HW) as [N HN]. exists (S N). intros [|n] Hn; [lia|]. cbn. rewrite (step_complete _ _ _ R).
    apply HN. lia.
Qed.

Lemma whp_mono ph n t W : whp ph n t = Some W -> whp ph (S n) t = Some W.
Proof.
  revert t. induction n as [|n IH]; intros t H; [discriminate|].
  cbn in H |- *. destruct (step ph t); [apply IH; exact H | exact H].
Qed.

Lemma whp_mono_le ph n m t W : n <= m -> whp ph n t = Some W -> whp ph m t = Some W.
Proof. intros Hle Hw. induction Hle as [|m Hle IH]; [exact Hw | apply whp_mono, IH]. Qed.

(** ** The normaliser *)

Definition notPb (k : kind) : bool := match k with kP => false | _ => true end.

Lemma notPb_true k : notP k -> notPb k = true.
Proof. destruct k; cbn; tauto. Qed.

Fixpoint cnf (n : nat) (G : ctx) (t A : tm) (k : kind) {struct n} : option tm :=
  match n with
  | 0 => None
  | S n =>
  if notPb k then
    let? W := whp phs n A in
    match W with
    | tsort k' => let? w := whp phc n t in cnfc n G w k'
    | tpi kA kB F B =>
        let? vb := cnf n (evar F kA :: G) (tapp kB (wk t) (tvar 0)) B kB in Some (tlam kB tstar vb)
    | tsig kA kB F B =>
        let? v1 := cnf n G (tfst kA kB t) F kA in
        let? v2 := cnf n G (tsnd kA kB t) (inst1 B (tfst kA kB t)) kB in Some (tpair kA kB v1 v2)
    | tunitT => Some tstarT
    | tsum k0 A1 A2 =>
        let? w := whp phc n t in
        match w with
        | tinl _ a => let? va := cnf n G a A1 k0 in Some (tinl k0 va)
        | tinr _ b => let? vb := cnf n G b A2 k0 in Some (tinr k0 vb)
        | _ => let? (v, _, _) := cnfne n G w in Some v
        end
    | tid kA A0 a b =>
        let? w := whp phc n t in
        match w with
        | trefl _ x => let? vx := cnf n G x A0 kA in Some (trefl kA vx)
        | _ => let? (v, _, _) := cnfne n G w in Some v
        end
    | tparam kI k0 I0 =>
        let? w := whp phc n t in
        match w with
        | tplam _ _ _ T => let? vT := cnf n (evar I0 kI :: G) T (tsort k0) (usort k0) in Some (tplam kI k0 tstar vT)
        | _ => let? (v, _, _) := cnfne n G w in Some v
        end
    | _ => let? w := whp phc n t in let? (v, _, _) := cnfne n G w in Some v
    end
  else Some tstar
  end
with cnfc (n : nat) (G : ctx) (w : tm) (k' : kind) {struct n} : option tm :=
  match n with
  | 0 => None
  | S n =>
  match w with
  | tsort k0 => Some (tsort k0)
  | tpi kA kB F B =>
      let? vF := cnf n G F (tsort kA) (usort kA) in
      let? vB := cnf n (evar F kA :: G) B (tsort kB) (usort kB) in Some (tpi kA kB vF vB)
  | tfall kA kB F B =>
      let? vF := cnf n G F (tsort kA) (usort kA) in
      let? vB := cnf n (evar F kA :: G) B (tsort kB) (usort kB) in Some (tfall kA kB vF vB)
  | texists kA kB F B =>
      let? vF := cnf n G F (tsort kA) (usort kA) in
      let? vB := cnf n (evar F kA :: G) B (tsort kB) (usort kB) in Some (texists kA kB vF vB)
  | tsig kA kB F B =>
      let? vF := cnf n G F (tsort kA) (usort kA) in
      let? vB := cnf n (evar F kA :: G) B (tsort kB) (usort kB) in Some (tsig kA kB vF vB)
  | tsum k0 A1 A2 =>
      let? v1 := cnf n G A1 (tsort k0) (usort k0) in
      let? v2 := cnf n G A2 (tsort k0) (usort k0) in Some (tsum k0 v1 v2)
  | tid kA A0 a b =>
      let? vA := cnf n G A0 (tsort kA) (usort kA) in
      let? va := cnf n G a A0 kA in
      let? vb := cnf n G b A0 kA in Some (tid kA vA va vb)
  | topen k0 A0 => let? vA := cnT n (erestr :: G) A0 k0 in Some (topen k0 vA)
  | tclosed k0 A0 => let? vA := cnf n G A0 (tsort k0) (usort k0) in Some (tclosed k0 vA)
  | tflat k0 A0 => let? vA := cnf n (elock Mflat :: G) A0 (tsort k0) (usort k0) in Some (tflat k0 vA)
  | tsharp k0 A0 => let? vA := cnf n G A0 (tsort k0) (usort k0) in Some (tsharp k0 vA)
  | tparam kI k0 I0 => let? vI := cnf n G I0 (tsort kI) (usort kI) in Some (tparam kI k0 vI)
  | tunit => Some tunit
  | tempty => Some tempty
  | tunitT => Some tunitT
  | _ => let? (v, _, _) := cnfne n G w in Some v
  end
  end
with cnfne (n : nat) (G : ctx) (m : tm) {struct n} : option (tm * tm * kind) :=
  match n with
  | 0 => None
  | S n =>
  match m with
  | tvar x => let? (T, k) := nth_ty G x in Some (tvar x, T, k)
  | tapp kB f a =>
      let? (vf, T, _) := cnfne n G f in
      let? W := whp phs n T in
      match W with
      | tpi kA _ F B => let? va := cnf n G a F kA in Some (tapp kB vf va, inst1 B a, kB)
      | _ => None
      end
  | tfst kA kB p =>
      let? (vp, T, _) := cnfne n G p in
      let? W := whp phs n T in
      match W with
      | tsig _ _ F _ => Some (tfst kA kB vp, F, kA)
      | _ => None
      end
  | tsnd kA kB p =>
      let? (vp, T, _) := cnfne n G p in
      let? W := whp phs n T in
      match W with
      | tsig _ _ _ B => Some (tsnd kA kB vp, inst1 B (tfst kA kB p), kB)
      | _ => None
      end
  | tcase k kC A B C l r s =>
      let? (vs, _, _) := cnfne n G s in
      let? vC := cnT n (evar (tsum k A B) k :: G) C kC in
      let? vl := cnf n (evar A k :: G) l (subst (sinlI k) C) kC in
      let? vr := cnf n (evar B k :: G) r (subst (sinrI k) C) kC in
      Some (tcase k kC tstar tstar vC vl vr vs, inst1 C s, kC)
  | tJ kA kB A B d a b e =>
      let? (ve, _, _) := cnfne n G e in
      let? vB := cnT n (Jctx G A kA) B kB in
      let? vd := cnf n (evar A kA :: G) d (reflinst kA B) kB in
      let? va := cnf n G a A kA in
      let? vb := cnf n G b A kA in
      Some (tJ kA kB tstar vB vd va vb ve, inst3 B a b e, kB)
  | tH k kC A C d a b e =>
      let? (ve, _, _) := cnfne n G e in
      let? vC := cnT n (Hctx G A k a) C kC in
      let? vd := cnf n G d (inst2 C a (trefl k (tfint (tbox a)))) kC in
      let? va := cnf n (elock Mflat :: G) a A k in
      let? vb := cnf n (elock Mflat :: G) b A k in
      Some (tH k kC tstar vC vd va vb ve, inst2 C b e, kC)
  | tpapp kI k F a =>
      let? (vF, T, _) := cnfne n G F in
      let? W := whp phs n T in
      match W with
      | tparam _ _ I0 => let? va := cnf n G a I0 kI in Some (tpapp kI k vF va, tsort k, usort k)
      | _ => None
      end
  | texfalso k B _ => let? vB := cnT n G B k in Some (texfalso k vB tstar, B, k)
  | _ => None
  end
  end
with cnT (n : nat) (G : ctx) (A : tm) (k : kind) {struct n} : option tm :=
  match n with
  | 0 => None
  | S n =>
  if notPb k then
    let? W := whp phs n A in
    match W with
    | tsort k0 => Some (tsort k0)
    | tpi kA kB F B =>
        let? vF := cnT n G F kA in let? vB := cnT n (evar F kA :: G) B kB in Some (tpi kA kB vF vB)
    | tsig kA kB F B =>
        let? vF := cnT n G F kA in let? vB := cnT n (evar F kA :: G) B kB in Some (tsig kA kB vF vB)
    | tsum k0 A1 A2 =>
        let? v1 := cnT n G A1 k0 in let? v2 := cnT n G A2 k0 in Some (tsum k0 v1 v2)
    | tid kA A0 a b =>
        let? vA := cnT n G A0 kA in let? va := cnf n G a A0 kA in let? vb := cnf n G b A0 kA in
        Some (tid kA vA va vb)
    | tunitT => Some tunitT
    | tparam kI k0 I0 => let? vI := cnT n G I0 kI in Some (tparam kI k0 vI)
    | tpapp kI k0 F _ => let? (vF, _, _) := cnfne n G F in Some (tpapp kI k0 vF tstar)
    | _ => let? (v, _, _) := cnfne n G W in Some v
    end
  else Some tstar
  end.

(** ** Monotonicity in the fuel *)

Theorem cnf_mono n :
  (forall m, n <= m -> forall G t A k v, cnf n G t A k = Some v -> cnf m G t A k = Some v) /\
  (forall m, n <= m -> forall G w k' v, cnfc n G w k' = Some v -> cnfc m G w k' = Some v) /\
  (forall m, n <= m -> forall G x r, cnfne n G x = Some r -> cnfne m G x = Some r) /\
  (forall m, n <= m -> forall G A k v, cnT n G A k = Some v -> cnT m G A k = Some v).
Proof.
  induction n as [|n IH]; [repeat split; intros; discriminate|]. destruct IH as (IH1 & IH2 & IH3 & IH4).
  split; [|split; [|split]]; intros [|m] Hm; try lia; apply le_S_n in Hm;
    [intros G0 t0 A0 k0 v0 H | intros G0 w0 k0 v0 H | intros G0 m0 r0 H | intros G0 A0 k0 v0 H]; revert H;
    [cbn [cnf] | cbn [cnfc] | cbn [cnfne] | cbn [cnT]]; intros H.
  all: repeat (cbn beta match zeta in H |- *; first
         [ assumption
         | discriminate H
         | match type of H with
           | context [whp ?ph ?N ?X] =>
               let E := fresh "E" in destruct (whp ph N X) eqn:E; [rewrite (whp_mono_le _ _ _ _ _ Hm E) | ]
           | context [cnf ?N ?G ?t ?A ?k] =>
               let E := fresh "E" in destruct (cnf N G t A k) eqn:E; [rewrite (IH1 _ Hm _ _ _ _ _ E) | ]
           | context [cnfc ?N ?G ?w ?k] =>
               let E := fresh "E" in destruct (cnfc N G w k) eqn:E; [rewrite (IH2 _ Hm _ _ _ _ E) | ]
           | context [cnfne ?N ?G ?x] =>
               let E := fresh "E" in destruct (cnfne N G x) as [[[? ?] ?]|] eqn:E; [rewrite (IH3 _ Hm _ _ _ E) | ]
           | context [cnT ?N ?G ?A ?k] =>
               let E := fresh "E" in destruct (cnT N G A k) eqn:E; [rewrite (IH4 _ Hm _ _ _ _ E) | ]
           | context [match ?x with _ => _ end] => destruct x
           end ]).
Qed.

Lemma cnf_mono_le n m : n <= m -> forall G t A k v, cnf n G t A k = Some v -> cnf m G t A k = Some v.
Proof. intros H. exact (proj1 (cnf_mono n) m H). Qed.

Lemma cnT_mono_le n m : n <= m -> forall G A k v, cnT n G A k = Some v -> cnT m G A k = Some v.
Proof. intros H. exact (proj2 (proj2 (proj2 (cnf_mono n))) m H). Qed.

(** ** Completeness: every normal form is computed *)

Ltac cev_close :=
  let rec go acc :=
    match goal with
    | H : exists N, forall n, N <= n -> _ |- _ =>
        let N := fresh "N" in let HN := fresh "HN" in destruct H as [N HN]; go (N + acc)
    | _ => exists (S acc)
    end in go 0.

Ltac cev_run :=
  repeat (cbn beta iota zeta; first
    [ reflexivity
    | match goal with HN : forall n, _ <= n -> _ = Some _ |- _ => rewrite HN by lia end ]).

Ltac cev_start := cev_close; let n := fresh "n" in let Hn := fresh "Hn" in
  intros n Hn; destruct n as [|n]; [lia|]; cbn [cnf cnfc cnfne cnT].

Lemma whRc G A W k : redTy G A W k -> whnf phs W -> exists N, forall n, N <= n -> whp phs n A = Some W.
Proof. intros R HW. exact (whp_complete _ _ _ (proj1 R) HW). Qed.

Lemma whTc G t w A k : redTmC G t w A k -> whnf phc w -> exists N, forall n, N <= n -> whp phc n t = Some w.
Proof. intros R HW. exact (whp_complete _ _ _ (proj1 R) HW). Qed.

Lemma whnf_papp kI k F a : neutral phs F -> whnf phs (tpapp kI k F a).
Proof.
  intros N. split; [exact (whnf_phs_phc _ (proj1 N))|].
  destruct F; try exact Logic.I. exfalso. apply (proj2 N). exact Logic.I.
Qed.

Ltac cwhall :=
  repeat match goal with
  | R : redTmC _ _ ?w _ _, Hc : nfcC _ ?w _ _ |- _ => pose proof (whTc _ _ _ _ _ R (nfcC_whnf _ _ _ _ Hc)); clear R
  | R : redTmC _ _ ?w _ _, Nw : neutral phc ?w |- _ => pose proof (whTc _ _ _ _ _ R (proj1 Nw)); clear R
  | R : redTy _ _ ?X _, HD : neDataC ?X |- _ => pose proof (whRc _ _ _ _ R (neDataC_whnf _ HD)); clear R
  | R : redTy _ _ (tpapp _ _ ?F _) _, NF : neutral phs ?F |- _ => pose proof (whRc _ _ _ _ R (whnf_papp _ _ _ _ NF)); clear R
  | R : redTy _ _ ?X _, NX : neutral phs ?X |- _ => pose proof (whRc _ _ _ _ R (proj1 NX)); clear R
  | R : redTy _ _ _ _ |- _ => pose proof (whRc _ _ _ _ R Logic.I); clear R
  | R : redTmC _ _ _ _ _ |- _ => pose proof (whTc _ _ _ _ _ R Logic.I); clear R
  end.

Ltac kill_canonical :=
  match goal with
  | N : neutral _ ?x |- _ => exfalso; apply (proj2 N); exact Logic.I
  | H : notpapp (tpapp _ _ _ _) |- _ => destruct H
  end.

Theorem cnf_complete :
  (forall G t A k v, nfC G t A k v -> exists N, forall n, N <= n -> cnf n G t A k = Some v) /\
  (forall G w k' v, nfcC G w k' v -> exists N, forall n, N <= n -> cnfc n G w k' = Some v) /\
  (forall G m v T kn, nfneC G m v T kn -> exists N, forall n, N <= n -> cnfne n G m = Some (v, T, kn)) /\
  (forall G A k v, nfT G A k v -> exists N, forall n, N <= n -> cnT n G A k = Some v).
Proof.
  apply nfC_ind4; intros.
  all: first
    [ solve [exists 1; intros [|fu] Hfu; [lia|]; reflexivity]
    (* neutral elements of data types *)
    | solve [match goal with
      HD : neDataC ?X, Nm : neutral phc ?m |- _ =>
        cwhall; cev_start; rewrite notPb_true by assumption;
        match goal with HN : forall n, _ <= n -> whp phs n _ = Some X |- _ => rewrite HN by lia end; cbn beta match zeta;
        destruct HD as [X' NX | k1 A1 A2 | kA A0 a b | kI k0 I0];
        [ destruct X'; try kill_canonical; cev_run
        | match goal with HN : forall n, _ <= n -> whp phc n _ = Some m |- _ => rewrite HN by lia end; cbn beta match zeta;
          destruct m; try kill_canonical; cev_run
        | match goal with HN : forall n, _ <= n -> whp phc n _ = Some m |- _ => rewrite HN by lia end; cbn beta match zeta;
          destruct m; try kill_canonical; cev_run
        | match goal with HN : forall n, _ <= n -> whp phc n _ = Some m |- _ => rewrite HN by lia end; cbn beta match zeta;
          destruct m; try kill_canonical; cev_run ]
    end]
    (* neutral shapes *)
    | solve [match goal with
      NN : neutral phs ?N, Hq : notpapp ?N |- _ =>
        cwhall; cev_start; rewrite notPb_true by assumption;
        match goal with HN : forall n, _ <= n -> whp phs n _ = Some N |- _ => rewrite HN by lia end; cbn beta match zeta;
        destruct N; try kill_canonical; cev_run
    end]
    | solve [cwhall; cev_start; rewrite notPb_true by assumption; cev_run]
    | solve [cev_start; cev_run]
    | solve [match goal with Nw : neutral phc ?w |- _ => cwhall; cev_start; destruct w; try kill_canonical; cev_run end]
    | solve [exists 1; intros [|fu] Hfu; [lia|]; cbn; erewrite lookup_nth by eassumption; reflexivity]
    | solve [cwhall; cev_start; cev_run] ].
Qed.

(** ** Finding normal forms *)

Definition nfC_find G t A k (H : exists v, nfC G t A k v) : {v | nfC G t A k v}.
Proof.
  assert (Hex : exists n, cnf n G t A k <> None).
  { destruct H as [v Hv]. destruct (proj1 cnf_complete _ _ _ _ _ Hv) as [N HN]. exists N. rewrite (HN N (le_n _)). discriminate. }
  assert (Hdec : forall n, {cnf n G t A k <> None} + {~ cnf n G t A k <> None})
    by (intros n; destruct (cnf n G t A k); [left; discriminate | right; tauto]).
  destruct (constructive_indefinite_ground_description_nat _ Hdec Hex) as [n Hn].
  destruct (cnf n G t A k) as [v'|] eqn:E; [|contradiction].
  exists v'. destruct H as [v Hv]. destruct (proj1 cnf_complete _ _ _ _ _ Hv) as [N HN].
  pose proof (HN (max n N) (Nat.le_max_r _ _)) as E1.
  pose proof (cnf_mono_le _ _ (Nat.le_max_l n N) _ _ _ _ _ E) as E2.
  rewrite E1 in E2. injection E2 as ->. exact Hv.
Defined.

Definition nfT_find G A k (H : exists v, nfT G A k v) : {v | nfT G A k v}.
Proof.
  assert (Hex : exists n, cnT n G A k <> None).
  { destruct H as [v Hv]. destruct (proj2 (proj2 (proj2 cnf_complete)) _ _ _ _ Hv) as [N HN].
    exists N. rewrite (HN N (le_n _)). discriminate. }
  assert (Hdec : forall n, {cnT n G A k <> None} + {~ cnT n G A k <> None})
    by (intros n; destruct (cnT n G A k); [left; discriminate | right; tauto]).
  destruct (constructive_indefinite_ground_description_nat _ Hdec Hex) as [n Hn].
  destruct (cnT n G A k) as [v'|] eqn:E; [|contradiction].
  exists v'. destruct H as [v Hv]. destruct (proj2 (proj2 (proj2 cnf_complete)) _ _ _ _ Hv) as [N HN].
  pose proof (HN (max n N) (Nat.le_max_r _ _)) as E1.
  pose proof (cnT_mono_le _ _ (Nat.le_max_l n N) _ _ _ _ E) as E2.
  rewrite E1 in E2. injection E2 as ->. exact Hv.
Defined.
