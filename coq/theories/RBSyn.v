(** * Readback experiment: raw syntax of a SepTT fragment

    A small de Bruijn syntax for the readback of SepTT normal forms into
    Rocq values ([notes/rocq-readback.md]). It is separate from
    [Syntax.v] so that the experiment can add formers one at a time.
    The first stage is the MLTT core: two universes of codes, [Π], the
    identity type with based [J], and a type of booleans for tests.

    Types and terms share one syntax. [tU l] is the universe of codes of
    level [l]. Types of context entries may be large: they are read at
    the top level, above both universes. *)

From Coq Require Import Arith Lia.

Inductive lvl : Type := L0 | L1.

Inductive tm : Type :=
| var (n : nat)
| tU (l : lvl)
| pi (A B : tm)                     (* B binds 1 *)
| lam (A b : tm)                    (* b binds 1 *)
| app (f a : tm)
| tid (A a b : tm)
| rfl (a : tm)
| tJ (A a C d b e : tm)             (* C binds 2 (y, p), d binds 0 *)
| tbool
| ttrue | tfalse
| tif (C c t f : tm)                (* C binds 1 (z) *)
(* the modal fragment *)
| tflat (A : tm)                    (* ♭A, for a crisp type A *)
| tfint (a : tm)                    (* a♭, for a crisp term a *)
| tsharp (A : tm)                   (* ♯A *)
| tsin (a : tm)                     (* a♯, a checked behind the ♯-lock *)
| tsel (M : tm)                     (* M_♮, for a crisp M : ♯A *)
| tflet (A C M N : tm)              (* let u♭ := M in N; C binds 1 (x : ♭A),
                                       N binds 1 (crisp u : A) *)
| top (A : tm)                      (* ○A *)
| tbox (a : tm)                     (* box a, with a under ¶ *)
| tH (A C d a b e : tm)             (* structural path induction; C binds 2
                                       (crisp y : A, p), d binds 0 *)
| tparam (X : tm)                   (* Param(I), families of level-0 codes *)
| tplam (X T : tm)                  (* T binds 1 *)
| tpapp (F a : tm)
(* propositions and unions *)
| tsprop                            (* the universe of strict propositions *)
| tempty                            (* ⊥, a code in SProp *)
| texfalso (A p : tm)               (* exfalso_A(p) *)
| texists (X T : tm)                (* ∃(i : X). T; T binds 1 *)
| tpack (a t : tm)                  (* pack(a, t) *)
| tunpack (s C c : tm)              (* unpack s as (i, x) in c; C binds 1 (z),
                                       c binds 2 (i, x) *)
| tcoe (P e v : tm)                 (* coe^{k. P}_e v; P binds 1 *)
| tforall (X T : tm)                (* ∀(i : X). T; T binds 1 *)
| tgen (X t : tm)                   (* Λ(i : X). t; t binds 1 *)
| tinst (g a : tm).                 (* g@a *)

(** ** Renaming *)

Definition upr (r : nat -> nat) : nat -> nat :=
  fun n => match n with 0 => 0 | S n => S (r n) end.

Fixpoint ren (r : nat -> nat) (t : tm) : tm :=
  match t with
  | var n => var (r n)
  | tU l => tU l
  | pi A B => pi (ren r A) (ren (upr r) B)
  | lam A b => lam (ren r A) (ren (upr r) b)
  | app f a => app (ren r f) (ren r a)
  | tid A a b => tid (ren r A) (ren r a) (ren r b)
  | rfl a => rfl (ren r a)
  | tJ A a C d b e =>
      tJ (ren r A) (ren r a) (ren (upr (upr r)) C) (ren r d) (ren r b) (ren r e)
  | tbool => tbool | ttrue => ttrue | tfalse => tfalse
  | tif C c t f => tif (ren (upr r) C) (ren r c) (ren r t) (ren r f)
  | tflat A => tflat (ren r A)
  | tfint a => tfint (ren r a)
  | tempty => tempty
  | texfalso A p => texfalso (ren r A) (ren r p)
  | tsharp A => tsharp (ren r A)
  | tsin a => tsin (ren r a)
  | tsel M => tsel (ren r M)
  | tflet A C M N => tflet (ren r A) (ren (upr r) C) (ren r M) (ren (upr r) N)
  | top A => top (ren r A)
  | tbox a => tbox (ren r a)
  | tH A C d a b e =>
      tH (ren r A) (ren (upr (upr r)) C) (ren r d) (ren r a) (ren r b) (ren r e)
  | tparam X => tparam (ren r X)
  | tplam X T => tplam (ren r X) (ren (upr r) T)
  | tpapp F a => tpapp (ren r F) (ren r a)
  | tsprop => tsprop
  | texists X T => texists (ren r X) (ren (upr r) T)
  | tpack a t => tpack (ren r a) (ren r t)
  | tunpack s0 C c => tunpack (ren r s0) (ren (upr r) C) (ren (upr (upr r)) c)
  | tcoe P e v => tcoe (ren (upr r) P) (ren r e) (ren r v)
  | tforall X T => tforall (ren r X) (ren (upr r) T)
  | tgen X t => tgen (ren r X) (ren (upr r) t)
  | tinst g a => tinst (ren r g) (ren r a)
  end.

Definition wk (t : tm) : tm := ren S t.

(** ** Substitution *)

Definition ups (s : nat -> tm) : nat -> tm :=
  fun n => match n with 0 => var 0 | S n => wk (s n) end.

Fixpoint subst (s : nat -> tm) (t : tm) : tm :=
  match t with
  | var n => s n
  | tU l => tU l
  | pi A B => pi (subst s A) (subst (ups s) B)
  | lam A b => lam (subst s A) (subst (ups s) b)
  | app f a => app (subst s f) (subst s a)
  | tid A a b => tid (subst s A) (subst s a) (subst s b)
  | rfl a => rfl (subst s a)
  | tJ A a C d b e =>
      tJ (subst s A) (subst s a) (subst (ups (ups s)) C) (subst s d) (subst s b) (subst s e)
  | tbool => tbool | ttrue => ttrue | tfalse => tfalse
  | tif C c t f => tif (subst (ups s) C) (subst s c) (subst s t) (subst s f)
  | tflat A => tflat (subst s A)
  | tempty => tempty
  | texfalso A p => texfalso (subst s A) (subst s p)
  | tsharp A => tsharp (subst s A)
  | tsin a => tsin (subst s a)
  | tsel M => tsel (subst s M)
  | tfint a => tfint (subst s a)
  | tflet A C M N => tflet (subst s A) (subst (ups s) C) (subst s M) (subst (ups s) N)
  | top A => top (subst s A)
  | tbox a => tbox (subst s a)
  | tH A C d a b e =>
      tH (subst s A) (subst (ups (ups s)) C) (subst s d) (subst s a) (subst s b) (subst s e)
  | tparam X => tparam (subst s X)
  | tplam X T => tplam (subst s X) (subst (ups s) T)
  | tpapp F a => tpapp (subst s F) (subst s a)
  | tsprop => tsprop
  | texists X T => texists (subst s X) (subst (ups s) T)
  | tpack a t => tpack (subst s a) (subst s t)
  | tunpack s0 C c => tunpack (subst s s0) (subst (ups s) C) (subst (ups (ups s)) c)
  | tcoe P e v => tcoe (subst (ups s) P) (subst s e) (subst s v)
  | tforall X T => tforall (subst s X) (subst (ups s) T)
  | tgen X t => tgen (subst s X) (subst (ups s) t)
  | tinst g a => tinst (subst s g) (subst s a)
  end.

Definition scons (a : tm) (s : nat -> tm) : nat -> tm :=
  fun n => match n with 0 => a | S n => s n end.

(** [t[a/0]]. *)
Definition inst1 (t a : tm) : tm := subst (scons a var) t.

(** [t[b/1, e/0]]: a [J] motive at its endpoint and path. *)
Definition inst2 (t b e : tm) : tm := subst (scons e (scons b var)) t.

(** ** Lemmas *)

Lemma upr_ext r r' : (forall n, r n = r' n) -> forall n, upr r n = upr r' n.
Proof. intros H [|n]; cbn; [reflexivity | rewrite H; reflexivity]. Qed.

Lemma ren_ext t : forall r r', (forall n, r n = r' n) -> ren r t = ren r' t.
Proof.
  induction t; intros r r' H; cbn [ren]; f_equal; auto;
    repeat (first [apply IHt1 | apply IHt2 | apply IHt3 | apply IHt4 | apply IHt5 | apply IHt6 | apply IHt];
            repeat (apply upr_ext); auto).
Qed.

Lemma ren_ren t : forall r r', ren r (ren r' t) = ren (fun n => r (r' n)) t.
Proof.
  induction t; intros r r'; cbn [ren]; f_equal; auto;
    match goal with IH : forall _ _, ren _ (ren _ ?t) = _ |- ren _ (ren _ ?t) = _ =>
      rewrite IH; apply ren_ext; intros [|[|n]]; reflexivity end.
Qed.

Lemma ups_ext s s' : (forall n, s n = s' n) -> forall n, ups s n = ups s' n.
Proof. intros H [|n]; cbn; [reflexivity | rewrite H; reflexivity]. Qed.

Lemma subst_ext t : forall s s', (forall n, s n = s' n) -> subst s t = subst s' t.
Proof.
  induction t; intros s s' H; cbn [subst]; f_equal; auto;
    repeat (first [apply IHt1 | apply IHt2 | apply IHt3 | apply IHt4 | apply IHt5 | apply IHt6 | apply IHt];
            repeat (apply ups_ext); auto).
Qed.

Lemma subst_ren t : forall s r, subst s (ren r t) = subst (fun n => s (r n)) t.
Proof.
  induction t; intros s r; cbn [ren subst]; f_equal; auto;
    match goal with IH : forall _ _, subst _ (ren _ ?t) = _ |- subst _ (ren _ ?t) = _ =>
      rewrite IH; apply subst_ext; intros [|[|n]]; reflexivity end.
Qed.

Lemma ren_subst t : forall r s, ren r (subst s t) = subst (fun n => ren r (s n)) t.
Proof.
  induction t; intros r s; cbn [ren subst]; f_equal; auto;
    match goal with IH : forall _ _, ren _ (subst _ ?t) = _ |- ren _ (subst _ ?t) = _ =>
      rewrite IH; apply subst_ext; intros [|[|n]]; cbn; try reflexivity;
      unfold wk; rewrite !ren_ren; apply ren_ext; intros; reflexivity end.
Qed.

Lemma subst_subst t : forall s s', subst s (subst s' t) = subst (fun n => subst s (s' n)) t.
Proof.
  induction t; intros s s'; cbn [subst]; f_equal; auto;
    match goal with IH : forall _ _, subst _ (subst _ ?t) = _ |- subst _ (subst _ ?t) = _ =>
      rewrite IH; apply subst_ext; intros [|[|n]]; cbn; try reflexivity;
      unfold wk; rewrite ?ren_subst, ?subst_ren; first
        [ apply subst_ext; intros; reflexivity
        | rewrite ren_subst, subst_ren; apply subst_ext; intros; unfold wk;
          rewrite ren_ren; reflexivity ] end.
Qed.

Lemma subst_var t : subst var t = t.
Proof.
  induction t; cbn; f_equal; auto;
    match goal with IH : subst var ?t = ?t |- subst _ ?t = ?t =>
      rewrite <- IH at 2; apply subst_ext; intros [|[|n]]; reflexivity end.
Qed.

Lemma ren_as_subst r t : ren r t = subst (fun n => var (r n)) t.
Proof.
  revert r; induction t; intros r; cbn; f_equal; auto;
    match goal with IH : forall _, ren _ ?t = _ |- ren _ ?t = _ =>
      rewrite IH; apply subst_ext; intros [|[|n]]; reflexivity end.
Qed.
