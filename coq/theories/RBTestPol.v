(** * Factorizations produced by the polarity reading

    [RBTestEx.unpack_q] gave [unpack]'s factorization by hand. Here it
    comes from [RBPol]'s closure lemmas, and is plugged into
    [RMTm_unpack]:

    - [unpack_q_pol]: [unpack z as (i, x) in x (q i)], with
      [q : Π i. P i]. The body is read in union mode: [x] is the union
      element, [q i] a uniform proof, and the application packs.
    - [unpack_h_pol]: [unpack z as (i, x) in h@i (λ(p : P i). x p)],
      with [h : ∀i. ((P i → Bool) → Bool)]. Here the body is read in
      intersection mode, and the [λ] in union mode, binding [p] in
      intersection mode. It uses function extensionality, a section
      hypothesis.

    No axioms. *)

From IGTT Require Import RBSyn RBRel RBMod RBTest RBPol.

Section Factor.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

Variable I : tm.
Variable SI : Type@{u0}.
Variable PS : ParamSI SI.
Variable PO : ParamObs PS.
Hypothesis RI : forall C, RMTy I SI PS PO C I (fun _ => SI).

Notation RMTm := (RMTm I SI PS PO).
Notation RMTy := (RMTy I SI PS PO).

(** ** [unpack z as (i, x) in x (q i)] *)

(** Context [P : I → Prop, q : Π i. P i, z : ∃i. (P i → Bool)]. *)
Definition F0 : MCtx := mext C0 (fun _ => SI -> SProp).
Definition F1 : MCtx := mext F0 (fun e => forall i, Bx (projT2 e i)).
Definition P1 (e : ME F1) : SI -> SProp := projT2 (projT1 e).
Definition q1 (e : ME F1) : forall i, Bx (P1 e i) := projT2 e.
Definition F2 : MCtx := mext F1 (fun e => Bx (forall i, P1 e i) -> bool).

Definition PP (e : ME F2) (i : SI) : SProp := P1 (projT1 e) i.
Definition XI (e : ME F2) : Type@{ut} := SI.
Definition Tq : PolTy (ME F2) XI :=
  arrP _ _ (propP _ _ PP) (constP _ _ (fun _ => bool)).

Definition F3 : MCtx := mext F2 (fun _ => SI).
Definition STq (e : ME F3) : Type@{ut} := pA _ _ Tq (projT1 e) (projT2 e).
Definition F4 : MCtx := mext F3 STq.

(** The body's polarity reading, by the closure lemmas. *)
Definition wq (e : ME F2) (u : Pex _ _ Tq e) : bool :=
  u (bx (fun i => unbx (q1 (projT1 e) i))).

Lemma body_q_pol :
  RdE (ME F2) XI (pA _ _ Tq) (Pex _ _ Tq) (RenvU _ _ Tq) (constP _ _ (fun _ => bool))
      (fun e i x => x (q1 (projT1 e) i)) wq.
Proof.
  refine (rd_appE _ _ _ _ _ (propP _ _ PP) (constP _ _ (fun _ => bool))
            (fun e i x => x) (fun e i x => q1 (projT1 e) i)
            (fun e u => u) (fun e _ => bx (fun i => unbx (q1 (projT1 e) i))) _ _).
  - intros e i g r R. exact R.
  - apply rd_propA.
Qed.

Lemma unpack_q_pol :
  { v : forall e : ME F2, bool &
    RMTm F2 (tunpack (var 0) tbool (app (var 0) (app (var 3) (var 1)))) (fun _ => bool) v }.
Proof.
  eexists.
  refine (RMTm_unpack _ _ _ _ F2 (var 0) tbool (app (var 0) (app (var 3) (var 1)))
            (fun _ => SI) STq (Pex _ _ Tq) (fun _ => bool)
            (fun e i x => pk _ _ Tq e i x) (fun e => projT2 e)
            (fun e' => projT2 e' (q1 (projT1 (projT1 (projT1 e'))) (projT2 (projT1 e'))))
            wq
            (fun e i x => unpack_factE _ _ Tq (fun _ => bool) _ wq body_q_pol e i x)
            (RMTy_bool _ _ _ _ _) _ _).
  - apply RMTm_var. reflexivity.
  - refine (RMTm_app _ _ _ _ F4 (var 0) (app (var 3) (var 1))
              (fun e => Bx (PP (projT1 (projT1 e)) (projT2 (projT1 e)))) (fun _ => bool)
              (fun e => projT2 e)
              (fun e => q1 (projT1 (projT1 (projT1 e))) (projT2 (projT1 e))) _ _).
    + apply RMTm_var. reflexivity.
    + refine (RMTm_app _ _ _ _ F4 (var 3) (var 1) (fun _ => SI)
                (fun e => Bx (P1 (projT1 (projT1 (projT1 (projT1 e)))) (projT2 e)))
                (fun e => q1 (projT1 (projT1 (projT1 e)))) (fun e => projT2 (projT1 e)) _ _);
        apply RMTm_var; reflexivity.
Defined.

(** ** [unpack z as (i, x) in h@i (λ(p : P i). x p)] *)

(** Context [P : I → Prop, h : ∀i. ((P i → Bool) → Bool),
    z : ∃i. (P i → Bool)]. [h] is read at the polarity intersection
    [(∀i. P i → Bool) → Bool] (with the inner [∀] in [SProp]). *)
Definition H1 : MCtx :=
  mext F0 (fun e => (Bx (forall i, projT2 e i) -> bool) -> bool).
Definition P1h (e : ME H1) : SI -> SProp := projT2 (projT1 e).
Definition h1 (e : ME H1) : (Bx (forall i, P1h e i) -> bool) -> bool := projT2 e.
Definition H2 : MCtx := mext H1 (fun e => Bx (forall i, P1h e i) -> bool).

Definition PPh (e : ME H2) (i : SI) : SProp := P1h (projT1 e) i.
Definition XIh (e : ME H2) : Type@{ut} := SI.
Definition Bh : PolTy (ME H2) XIh := propP _ _ PPh.
Definition Th : PolTy (ME H2) XIh := arrP _ _ Bh (constP _ _ (fun _ => bool)).
Definition Hh : PolTy (ME H2) XIh := arrP _ _ Th (constP _ _ (fun _ => bool)).

Definition H3 : MCtx := mext H2 (fun _ => SI).
Definition STh (e : ME H3) : Type@{ut} := pA _ _ Th (projT1 e) (projT2 e).
Definition H4 : MCtx := mext H3 STh.

Definition hh (e : ME H2) : Pall _ _ Hh e := h1 (projT1 e).

(** The body's ordinary value on fibres, and its polarity reading. *)
Definition vh (e : ME H2) (i : SI) (x : pA _ _ Th e i) : bool :=
  ins _ _ Hh e i (hh e) (fun p => x p).
Definition wh (e : ME H2) (u : Pex _ _ Th e) : bool := hh e (fun b => u b).

Lemma body_h_pol :
  RdA (ME H2) XIh (pA _ _ Th) (Pex _ _ Th) (RenvU _ _ Th) (constP _ _ (fun _ => bool)) vh wh.
Proof.
  (* [h@i] uniformly; [λp. x p] in union mode; then application *)
  refine (rd_appA _ _ _ _ _ Th (constP _ _ (fun _ => bool))
            (fun e i _ => ins _ _ Hh e i (hh e)) (fun e i x => fun p => x p)
            (fun e _ => hh e) (fun e u => fun b => u b) _ _).
  - apply rd_instA.
  - refine (rd_lamE fext _ _ _ _ _ Bh (constP _ _ (fun _ => bool))
              (fun e i r => projT1 r (projT2 r)) (fun e g => fst g (snd g)) _).
    refine (rd_appE _ _ _ _ _ Bh (constP _ _ (fun _ => bool))
              (fun e i r => projT1 r) (fun e i r => projT2 r)
              (fun e g => fst g) (fun e g => snd g) _ _).
    + refine (rd_wkE_A _ _ _ _ _ Bh Th (fun e i x => x) (fun e u => u) _).
      intros e i g r R. exact R.
    + apply rd_varA.
Qed.

Lemma unpack_h_fact :
  forall e i x, vh e i x = wh e (pk _ _ Th e i x).
Proof. exact (unpack_factA _ _ Th (fun _ => bool) vh wh body_h_pol). Qed.

Definition h4 (e : ME H4) : ME H2 := projT1 (projT1 e).
Definition i4 (e : ME H4) : SI := projT2 (projT1 e).

Definition Hbody : tm :=
  app (tinst (var 3) (var 1)) (lam (app (var 4) (var 1)) (app (var 1) (var 0))).

Definition H4p : MCtx := mext H4 (fun e => Bx (PPh (h4 e) (i4 e))).

Lemma rd_Hbody :
  RMTm H4 Hbody (fun _ => bool) (fun e => vh (h4 e) (i4 e) (projT2 e)).
Proof.
  refine (RMTm_app _ _ _ _ H4 (tinst (var 3) (var 1)) _
            (fun e => Bx (PPh (h4 e) (i4 e)) -> bool) (fun _ => bool)
            (fun e => ins _ _ Hh (h4 e) (i4 e) (hh (h4 e)))
            (fun e => fun p => projT2 e p) _ _).
  - refine (RMTm_inst _ _ _ _ H4 (var 3) (var 1) (fun _ => SI)
              (fun e' => pA _ _ Hh (h4 (projT1 e')) (projT2 e'))
              (fun e => Pall _ _ Hh (h4 e))
              (fun e i w => ins _ _ Hh (h4 e) i w)
              (fun e => hh (h4 e)) i4 _ _);
      apply RMTm_var; reflexivity.
  - refine (RMTm_lam _ _ _ _ H4 _ _ (fun e => Bx (PPh (h4 e) (i4 e))) (fun _ => bool)
              (fun e' => projT2 (projT1 e') (projT2 e')) _ _).
    + refine (RMTy_elP _ _ _ _ H4 _ _ _).
      refine (RMTm_app _ _ _ _ H4 (var 4) (var 1) (fun _ => SI) (fun _ => SProp)
                (fun e => PPh (h4 e)) i4 _ _);
        apply RMTm_var; reflexivity.
    + refine (RMTm_app _ _ _ _ H4p (var 1) (var 0)
                (fun e => Bx (PPh (h4 (projT1 e)) (i4 (projT1 e)))) (fun _ => bool)
                (fun e => projT2 (projT1 e)) (fun e => projT2 e) _ _);
        apply RMTm_var; reflexivity.
Defined.

(** The full derivation: the factorization premise is [unpack_h_fact]. *)
Lemma unpack_h_pol :
  { v : forall e : ME H2, bool & RMTm H2 (tunpack (var 0) tbool Hbody) (fun _ => bool) v }.
Proof.
  eexists.
  refine (RMTm_unpack _ _ _ _ H2 (var 0) tbool Hbody
            (fun _ => SI) STh (Pex _ _ Th) (fun _ => bool)
            (fun e i x => pk _ _ Th e i x) (fun e => projT2 e)
            (fun e => vh (h4 e) (i4 e) (projT2 e)) wh
            unpack_h_fact (RMTy_bool _ _ _ _ _) _ rd_Hbody).
  apply RMTm_var. reflexivity.
Defined.

End Factor.
