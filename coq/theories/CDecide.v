(** * Computing phase-c normal forms.

    A normaliser with fuel mirrors the normal-form judgement [nfC] (with
    [nfcC] for codes and [nfneC] for neutrals, which also infer their
    type). It is monotone in the fuel and complete: every normal form
    that is derivable is computed, given enough fuel. Hence a normal form
    whose existence is known can be found by search over the fuel. Phase-e
    normal forms of annotations are computed by the layer-e normaliser
    [nf] of [MDecide].

    Two details. The sort of a term is used only to separate [ℙ] from the
    other sorts, so the result does not depend on the level of the sort;
    this lets [letbox_e], whose motive level is not recorded in the
    syntax, be normalised at level 0. The [{A | e ↪ b}] case uses the
    boundary [b] of the type itself. *)

From Coq Require Import List Arith Lia ConstructiveEpsilon.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NDecl NLRe NNfE NValid MDecide CTy CNf CNfDet.

(** ** Weak-head normalisation at phase c *)

Fixpoint whc (n : nat) (t : tm) : option tm :=
  match n with
  | 0 => None
  | S n => match step phc t with None => Some t | Some u => whc n u end
  end.

Lemma whc_complete t W : reds phc t W -> whnf phc W -> exists N, forall n, N <= n -> whc n t = Some W.
Proof.
  induction 1 as [t|t u v R _ IH]; intros HW.
  - exists 1. intros [|n] Hn; [lia|]. cbn. rewrite (whnf_step _ _ HW). reflexivity.
  - destruct (IH HW) as [N HN]. exists (S N). intros [|n] Hn; [lia|]. cbn. rewrite (step_complete _ _ _ R).
    apply HN. lia.
Qed.

Lemma whc_mono n t W : whc n t = Some W -> whc (S n) t = Some W.
Proof.
  revert t. induction n as [|n IH]; intros t H; [discriminate|].
  cbn in H |- *. destruct (step phc t); [apply IH; exact H | exact H].
Qed.

Lemma whc_mono_le n m t W : n <= m -> whc n t = Some W -> whc m t = Some W.
Proof. intros Hle Hw. induction Hle as [|m Hle IH]; [exact Hw | apply whc_mono, IH]. Qed.

(** ** The normaliser *)

Definition notPb (k : kind) : bool := match k with kP => false | _ => true end.

Lemma notPb_true k : notP k -> notPb k = true.
Proof. destruct k; cbn; tauto. Qed.

Fixpoint cnf (n : nat) (G : ctx) (t A : tm) (k : kind) {struct n} : option tm :=
  match n with
  | 0 => None
  | S n =>
  if notPb k then
    let? W := wh n A in
    match W with
    | tsort k' => let? w := whc n t in cnfc n G w k'
    | tpi kA kB F B =>
        let? vb := cnf n (evar F kA :: G) (tapp kB (wk t) (tvar 0)) B kB in Some (tlam kB tstar vb)
    | tfall kA kB F B =>
        let? vb := cnf n (evar F kA :: G) (tinst kB (wk t) (tvar 0)) B kB in Some (tLam kA kB tstar vb)
    | tsig kA kB F B =>
        let? v1 := cnf n G (tfst kA kB t) F kA in
        let? v2 := cnf n G (tsnd kA kB t) (inst1 B (tfst kA kB t)) kB in Some (tpair kA kB v1 v2)
    | tunitT => Some tstarT
    | topen Pc k0 A0 => let? vu := cnf n G (tunbox Pc t) A0 k0 in Some (tbox Pc vu)
    | topen Pe k0 A0 => let? vu := nf n (erestr Pe :: G) (tunbox Pe t) A0 k0 in Some (tbox Pe vu)
    | tsum k0 A1 A2 =>
        let? w := whc n t in
        match w with
        | tinl _ a => let? va := cnf n G a A1 k0 in Some (tinl k0 va)
        | tinr _ b => let? vb := cnf n G b A2 k0 in Some (tinr k0 vb)
        | _ => let? r := cnfne n G w in Some (fst r)
        end
    | tid kA A0 a b =>
        let? w := whc n t in
        match w with
        | trefl _ x => let? vx := cnf n G x A0 kA in Some (trefl kA vx)
        | _ => let? r := cnfne n G w in Some (fst r)
        end
    | tclosed Pe k0 A0 =>
        let? w := whc n t in
        match w with
        | tcbox _ a => let? va := cnf n G a A0 k0 in Some (tcbox Pe va)
        | _ => let? r := cnfne n G w in Some (fst r)
        end
    | tflat k0 A0 =>
        let? w := whc n t in
        match w with
        | tfint a => let? va := cnf n (elock Mflat :: G) a A0 k0 in Some (tfint va)
        | _ => let? r := cnfne n G w in Some (fst r)
        end
    | tsharp k0 A0 => let? vs := cnf n G (tsel t) A0 k0 in Some (tsint vs)
    | texists kA kB F B =>
        let? w := whc n t in
        match w with
        | tpack _ _ a u => let? vu := cnf n G u (inst1 B a) kB in Some (tpack kA kB tstar vu)
        | _ => let? r := cnfne n G w in Some (fst r)
        end
    | _ => let? w := whc n t in let? r := cnfne n G w in Some (fst r)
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
  | topen Pc k0 A0 => let? vA := cnf n (erestr Pc :: G) A0 (tsort k0) (usort k0) in Some (topen Pc k0 vA)
  | topen Pe k0 A0 => let? vA := nf n (erestr Pe :: G) A0 (tsort k0) (usort k0) in Some (topen Pe k0 vA)
  | tclosed P k0 A0 => let? vA := cnf n G A0 (tsort k0) (usort k0) in Some (tclosed P k0 vA)
  | tflat k0 A0 => let? vA := cnf n (elock Mflat :: G) A0 (tsort k0) (usort k0) in Some (tflat k0 vA)
  | tsharp k0 A0 => let? vA := cnf n G A0 (tsort k0) (usort k0) in Some (tsharp k0 vA)
  | tunit => Some tunit
  | tempty => Some tempty
  | tunitT => Some tunitT
  | _ => let? r := cnfne n G w in Some (fst r)
  end
  end
with cnfne (n : nat) (G : ctx) (m : tm) {struct n} : option (tm * tm) :=
  match n with
  | 0 => None
  | S n =>
  match m with
  | tvar x => let? p := nth_ty G x in Some (tvar x, fst p)
  | tapp kB f a =>
      let? r := cnfne n G f in
      let? W := wh n (snd r) in
      match W with
      | tpi kA _ F B => let? va := cnf n G a F kA in Some (tapp kB (fst r) va, inst1 B a)
      | _ => None
      end
  | tinst kB f a =>
      let? r := cnfne n G f in
      let? W := wh n (snd r) in
      match W with
      | tfall _ _ F B => Some (tinst kB (fst r) tstar, inst1 B a)
      | _ => None
      end
  | tfst kA kB p =>
      let? r := cnfne n G p in
      let? W := wh n (snd r) in
      match W with
      | tsig _ _ F B => Some (tfst kA kB (fst r), F)
      | _ => None
      end
  | tsnd kA kB p =>
      let? r := cnfne n G p in
      let? W := wh n (snd r) in
      match W with
      | tsig _ _ F B => Some (tsnd kA kB (fst r), inst1 B (tfst kA kB p))
      | _ => None
      end
  | tcase k kC A B C l r s =>
      let? rs := cnfne n G s in
      let? vC := nf n (erestr Pe :: evar (tsum k A B) k :: G) C (tsort kC) (usort kC) in
      let? vl := cnf n (evar A k :: G) l (subst (sinlI k) C) kC in
      let? vr := cnf n (evar B k :: G) r (subst (sinrI k) C) kC in
      Some (tcase k kC tstar tstar vC vl vr (fst rs), inst1 C s)
  | tJ kA kB A B d a b e =>
      let? re := cnfne n G e in
      let? vB := nf n (erestr Pe :: Jctx G A kA) B (tsort kB) (usort kB) in
      let? vd := cnf n (evar A kA :: G) d (reflinst kA B) kB in
      let? va := cnf n G a A kA in
      let? vb := cnf n G b A kA in
      Some (tJ kA kB tstar vB vd va vb (fst re), inst3 B a b e)
  | tH P k a e =>
      let? re := cnfne n G e in
      let? W := wh n (snd re) in
      match W with
      | tid _ X x y =>
          match k with
          | kP => Some (tH P kP tstar (fst re), tid kP X (tfint a) y)
          | _ =>
              let? W' := wh n X in
              match W' with
              | tflat _ X1 =>
                  let? W'' := wh n X1 in
                  match W'' with
                  | topen _ _ A1 =>
                      let? va := cnf n (elock Mflat :: G) a A1 k in
                      Some (tH P k va (fst re), tid k (tflat k A1) (tfint a) (Hend P k X1 A1 y))
                  | _ => None
                  end
              | _ => None
              end
          end
      | _ => None
      end
  | tunbox P a =>
      let? r := cnfne n G a in
      let? W := wh n (snd r) in
      match W with
      | topen _ k0 A0 => Some (tunbox P (fst r), A0)
      | _ => None
      end
  | tsel a =>
      let? r := cnfne n G a in
      let? W := wh n (snd r) in
      match W with
      | tsharp k0 A0 => Some (tsel (fst r), A0)
      | _ => None
      end
  | tflet kC k A C M N =>
      let? rM := cnfne n G M in
      let? vC := nf n (erestr Pe :: evar (tflat k A) k :: G) C (tsort kC) (usort kC) in
      let? vN := cnf n (ecrisp A k :: G) N (flatinst C) kC in
      Some (tflet kC k tstar vC (fst rM) vN, inst1 C M)
  | tunpack kA k kC A B C c e =>
      let? re := cnfne n G e in
      let? vC := nf n (erestr Pe :: evar (texists kA k A B) (kpi kA k) :: G) C (tsort kC) (usort kC) in
      let? vc := cnf n (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC in
      Some (tunpack kA k kC tstar tstar vC vc (fst re), inst1 C e)
  | texfalso k B a =>
      let? vB := nf n (erestr Pe :: G) B (tsort k) (usort k) in Some (texfalso k vB tstar, B)
  | tletbox P B a b =>
      let? r := cnfne n G a in
      let? W := wh n (snd r) in
      match W with
      | tclosed _ k0 A0 =>
          let? vB := nf n (erestr Pe :: evar (tclosed Pe k0 A0) (kG (lvl k0)) :: G) B (tsort (kG 0)) (usort (kG 0)) in
          let? vb := cnf n (evar A0 k0 :: G) b (boxinst Pe B) (kG 0) in
          Some (tletbox P vB (fst r) vb, inst1 B a)
      | _ => None
      end
  | _ => None
  end
  end.

(** ** Independence of the level of the sort *)

Lemma cnf_level n G t A k k' : notP k -> notP k' -> cnf n G t A k = cnf n G t A k'.
Proof.
  intros Hk Hk'. destruct n; [reflexivity|]. cbn [cnf]. rewrite !notPb_true by assumption. reflexivity.
Qed.

Lemma nfc_level n G w k k' : nfc n G w k = nfc n G w k'.
Proof. destruct n; reflexivity. Qed.

Lemma nf_ghost_level n G B i j :
  nf n G B (tsort (kG i)) (usort (kG i)) = nf n G B (tsort (kG j)) (usort (kG j)).
Proof.
  destruct n as [|[|n]]; reflexivity.
Qed.

(** ** Monotonicity in the fuel *)

Theorem cnf_mono n :
  (forall m, n <= m -> forall G t A k v, cnf n G t A k = Some v -> cnf m G t A k = Some v) /\
  (forall m, n <= m -> forall G w k' v, cnfc n G w k' = Some v -> cnfc m G w k' = Some v) /\
  (forall m, n <= m -> forall G x r, cnfne n G x = Some r -> cnfne m G x = Some r).
Proof.
  induction n as [|n IH]; [repeat split; intros; discriminate|]. destruct IH as (IH1 & IH2 & IH3).
  split; [|split]; intros [|m] Hm; try lia; apply le_S_n in Hm;
    [intros G0 t0 A0 k0 v0 H | intros G0 w0 k0 v0 H | intros G0 m0 r0 H]; revert H;
    [cbn [cnf] | cbn [cnfc] | cbn [cnfne]]; intros H.
  all: repeat (cbn beta match zeta in H |- *; first
         [ assumption
         | discriminate H
         | match type of H with
           | context [wh ?N ?X] =>
               let E := fresh "E" in destruct (wh N X) eqn:E; [rewrite (wh_mono_le _ _ _ _ Hm E) | ]
           | context [whc ?N ?X] =>
               let E := fresh "E" in destruct (whc N X) eqn:E; [rewrite (whc_mono_le _ _ _ _ Hm E) | ]
           | context [nf ?N ?G ?t ?A ?k] =>
               let E := fresh "E" in destruct (nf N G t A k) eqn:E; [rewrite (nf_mono_le _ _ Hm _ _ _ _ _ E) | ]
           | context [cnf ?N ?G ?t ?A ?k] =>
               let E := fresh "E" in destruct (cnf N G t A k) eqn:E; [rewrite (IH1 _ Hm _ _ _ _ _ E) | ]
           | context [cnfc ?N ?G ?w ?k] =>
               let E := fresh "E" in destruct (cnfc N G w k) eqn:E; [rewrite (IH2 _ Hm _ _ _ _ E) | ]
           | context [cnfne ?N ?G ?x] =>
               let E := fresh "E" in destruct (cnfne N G x) eqn:E; [rewrite (IH3 _ Hm _ _ _ E) | ]
           | context [match ?x with _ => _ end] => destruct x
           end ]).
Qed.

Lemma cnf_mono_le n m : n <= m ->
  (forall G t A k v, cnf n G t A k = Some v -> cnf m G t A k = Some v).
Proof. intros H. exact (proj1 (cnf_mono n) m H). Qed.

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
  intros n Hn; destruct n as [|n]; [lia|]; cbn [cnf cnfc cnfne].

Lemma whRc G A W k : redTy G A W k -> whnf phe W -> exists N, forall n, N <= n -> wh n A = Some W.
Proof. intros R HW. exact (wh_complete _ _ (proj1 R) HW). Qed.

Lemma whTc G t w A k : redTmC G t w A k -> whnf phc w -> exists N, forall n, N <= n -> whc n t = Some w.
Proof. intros R HW. exact (whc_complete _ _ (proj1 R) HW). Qed.

Ltac cwhall :=
  repeat match goal with
  | R : redTmC _ _ ?w _ _, Hc : nfcC _ ?w _ _ |- _ => pose proof (whTc _ _ _ _ _ R (nfcC_whnf _ _ _ _ Hc)); clear R
  | R : redTmC _ _ ?w _ _, Nw : neutral phc ?w |- _ => pose proof (whTc _ _ _ _ _ R (proj1 Nw)); clear R
  | R : redTy _ _ ?X _, HD : neDataC ?X |- _ => pose proof (whRc _ _ _ _ R (neDataC_whnf _ HD)); clear R
  | R : redTy _ _ _ _ |- _ => pose proof (whRc _ _ _ _ R I); clear R
  | R : redTmC _ _ _ _ _ |- _ => pose proof (whTc _ _ _ _ _ R I); clear R
  | H : nfE _ _ _ _ _ |- _ => pose proof (proj1 nf_complete _ _ _ _ _ H); clear H
  end.

Theorem cnf_complete :
  (forall G t A k v, nfC G t A k v -> exists N, forall n, N <= n -> cnf n G t A k = Some v) /\
  (forall G w k' v, nfcC G w k' v -> exists N, forall n, N <= n -> cnfc n G w k' = Some v) /\
  (forall G m v T kn, nfneC G m v T kn -> exists N, forall n, N <= n -> cnfne n G m = Some (v, T)).
Proof.
  apply nfC_ind3; intros.
  (* the boundary of an extension type is equal to itself *)
  all: try match goal with
    | IH : forall b', tmeq _ ?b b' _ _ -> _, Hb : typ _ ?b _ _ |- _ => pose proof (IH b (eq_refl' _ _ _ _ Hb)); clear IH
    end.
  all: first
    [ solve [exists 1; intros [|fu] Hfu; [lia|]; reflexivity]
    | solve [match goal with
      HD : neDataC ?X, R0 : redTy _ _ ?X _, R1 : redTmC _ ?t ?m _ _, Nm : neutral phc ?m |- _ =>
        pose proof (whRc _ _ _ _ R0 (neDataC_whnf _ HD)); pose proof (whTc _ _ _ _ _ R1 (proj1 Nm));
        cev_start; rewrite notPb_true by assumption;
        match goal with HN : forall n, _ <= n -> wh n _ = Some X |- _ => rewrite HN by lia end; cbn beta match zeta;
        destruct HD as [X' NX | k1 A1 A2 | kA A0 a b | k0 A0 | k0 A0 | kA k0 F B];
        [ destruct X'; try (exfalso; exact (proj2 NX I)); cev_run
        | match goal with HN : forall n, _ <= n -> whc n t = Some m |- _ => rewrite HN by lia end; cbn beta match zeta;
          destruct m; try (exfalso; exact (proj2 Nm I)); cev_run
        | match goal with HN : forall n, _ <= n -> whc n t = Some m |- _ => rewrite HN by lia end; cbn beta match zeta;
          destruct m; try (exfalso; exact (proj2 Nm I)); cev_run
        | match goal with HN : forall n, _ <= n -> whc n t = Some m |- _ => rewrite HN by lia end; cbn beta match zeta;
          destruct m; try (exfalso; exact (proj2 Nm I)); cev_run
        | match goal with HN : forall n, _ <= n -> whc n t = Some m |- _ => rewrite HN by lia end; cbn beta match zeta;
          destruct m; try (exfalso; exact (proj2 Nm I)); cev_run
        | match goal with HN : forall n, _ <= n -> whc n t = Some m |- _ => rewrite HN by lia end; cbn beta match zeta;
          destruct m; try (exfalso; exact (proj2 Nm I)); cev_run ]
    end]
    | solve [cwhall; cev_start; rewrite notPb_true by assumption; cev_run]
    | solve [cev_start; cev_run]
    | solve [match goal with Nw : neutral phc ?w |- _ => cwhall; cev_start; destruct w; try (exfalso; exact (proj2 Nw I)); cev_run end]
    | solve [exists 1; intros [|fu] Hfu; [lia|]; cbn; erewrite lookup_nth by eassumption; reflexivity]
    | solve [cwhall; cev_start; cev_run]
    | solve [cwhall; cev_start; cev_run; match goal with Hk : notP ?k |- _ => destruct k; [cev_run | cev_run | contradiction] end]
    | (* letbox: the motive is normalised at level 0 *)
      solve [match goal with
      | HB : nfE _ ?B (tsort (kG ?i)) _ ?vB, IHb : exists N, forall n, N <= n -> cnf n _ _ _ (kG ?i) = Some ?vb |- _ =>
          let N1 := fresh "N1" in let HN1 := fresh "HN1" in let N2 := fresh "N2" in let HN2 := fresh "HN2" in
          destruct (proj1 nf_complete _ _ _ _ _ HB) as [N1 HN1]; clear HB; destruct IHb as [N2 HN2];
          assert (exists N, forall m, N <= m -> nf m _ B (tsort (kG 0)) (usort (kG 0)) = Some vB)
            by (exists N1; intros m Hm; rewrite (nf_ghost_level m _ B 0 i); apply HN1, Hm);
          assert (exists N, forall m, N <= m -> cnf m _ _ _ (kG 0) = Some vb)
            by (exists N2; intros m Hm; rewrite (cnf_level m _ _ _ (kG 0) (kG i) I I); apply HN2, Hm);
          clear HN1 HN2; cwhall; cev_start; cev_run
      end] ].
Qed.

(** ** Finding normal forms *)

Definition nfC_find G t A k (H : exists v, nfC G t A k v) (Hp : haspred G Pc) : {v | nfC G t A k v}.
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
