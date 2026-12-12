(** * SGCore: structural transport is blind to proposition leaves

    The core of [notes/semantic-conservativity.md] §4.4 (Lemma T),
    for non-dependent type skeletons.

    In the model [𝓜] of that note, [J] is interpreted by a transport
    that is computed former by former. Propositions are strict
    subsingletons. Then two [≍]-twins, i.e. types with one skeleton and
    different proposition leaves, have transports whose relevant parts
    agree. Hence [≍] holds judgementally in [𝓜].

    This file checks the structural part of that claim.
    - A deep language [sk] of skeletons: base types (stand-ins for
      nerves of [N]-types, shared by twins), proposition leaves (which
      twins may fill differently), [Σ], [Π] and an observational path
      type [kPath].
    - Interpretation over a base [C] of "points of the context", with
      an environment [PEnv] of proposition leaves.
    - Transport along a base line. Lines are abstracted to pairs of
      base points: Lemma T only uses the structural recursion, not
      fibrancy laws (fillers, uniformity), which this file does not
      model.
    - [R]: the twin relation (equality at base types, total at
      propositions, structural elsewhere). It is a relation of the
      meta-theory: no path data, so nothing has to cohere.

    Results:
    - [tr_twin]: transport preserves [R] (Lemma T);
    - [R_diag_eq]: on the diagonal, at [Π]-free skeletons, [R] is
      equality (Lemma D, first-order part);
    - [ex_sigma_spine], [ex_id_sigma], [ex_prop_domain]: the hard
      examples E1, E2, E9 of the note, where the relevant parts agree
      *by [eq_refl]*, i.e. judgementally.

    The path type here is proof-irrelevant at base types ([seq] is an
    [SProp]); in [𝓜] it is the nerve's path type. That does not affect
    the structural argument.

    No axioms. *)

Record Box (P : SProp) : Type := box { unbox : P }.
Arguments box {P}. Arguments unbox {P}.

Inductive seq {A : Type} (x : A) : A -> SProp := srefl : seq x x.

Definition seq_ap {A B : Type} (f : A -> B) {x y : A} (e : seq x y)
  : seq (f x) (f y) :=
  match e in seq _ y' return seq (f x) (f y') with srefl _ => srefl _ end.

Lemma box_eq (P : SProp) (u v : Box P) : u = v.
Proof. destruct u, v. reflexivity. Qed.

(** Skeletons. [kProp n] is the [n]-th proposition leaf; twins share
    the skeleton and may interpret the leaves differently. *)
Inductive sk : Type :=
| kBase (n : nat)
| kProp (n : nat)
| kSig (A B : sk)
| kPi (A B : sk)
| kPath (A : sk).

Section Core.

(** Points of the base (the context of the [J] motive). *)
Variable C : Type.
(** Base families: stand-ins for nerve types [ν(El X)]. Shared by
    twins, with their own transport (in [𝓜]: [N]'s [J]). *)
Variable bas : nat -> C -> Type.
Variable btr : forall n c0 c1, bas n c0 -> bas n c1.

(** An environment of proposition leaves, with their transport (in
    [𝓜]: the unique composition of a strict subsingleton). *)
Record PEnv := {
  pr : nat -> C -> SProp;
  ptr : forall n c0 c1, pr n c0 -> pr n c1
}.

(** A type with its observational identity. *)
Record TO := { T : Type; O : T -> T -> Type }.

Fixpoint I (A : sk) (r : PEnv) (c : C) : TO :=
  match A with
  | kBase n => {| T := bas n c; O := fun x y => Box (seq x y) |}
  | kProp n => {| T := Box (pr r n c); O := fun _ _ => unit |}
  | kSig A B =>
      {| T := (T (I A r c) * T (I B r c))%type;
         O := fun x y =>
           (O (I A r c) (fst x) (fst y) * O (I B r c) (snd x) (snd y))%type |}
  | kPi A B =>
      {| T := T (I A r c) -> T (I B r c);
         O := fun f g => forall a, O (I B r c) (f a) (g a) |}
  | kPath A =>
      {| T := { xy : T (I A r c) * T (I A r c) & O (I A r c) (fst xy) (snd xy) };
         O := fun u v =>
           (O (I A r c) (fst (projT1 u)) (fst (projT1 v))
            * O (I A r c) (snd (projT1 u)) (snd (projT1 v)))%type |}
  end.

(** A transport structure: on points and on observational paths. *)
Record TS (X Y : TO) := {
  trf : T X -> T Y;
  tro : forall x y, O X x y -> O Y (trf x) (trf y)
}.
Arguments trf {X Y}. Arguments tro {X Y}.

(** Structural transport, former by former. [Π] uses the reverse
    transport of its domain. *)
Fixpoint tr (A : sk) (r : PEnv) (c0 c1 : C) {struct A}
  : TS (I A r c0) (I A r c1) :=
  match A return TS (I A r c0) (I A r c1) with
  | kBase n =>
      @Build_TS (I (kBase n) r c0) (I (kBase n) r c1)
        (btr n c0 c1)
        (fun x y o => box (seq_ap (btr n c0 c1) (unbox o)))
  | kProp n =>
      @Build_TS (I (kProp n) r c0) (I (kProp n) r c1)
        (fun p => box (ptr r n c0 c1 (unbox p)))
        (fun _ _ _ => tt)
  | kSig A B =>
      let ta := tr A r c0 c1 in
      let tb := tr B r c0 c1 in
      @Build_TS (I (kSig A B) r c0) (I (kSig A B) r c1)
        (fun x => (trf ta (fst x), trf tb (snd x)))
        (fun x y o => (tro ta _ _ (fst o), tro tb _ _ (snd o)))
  | kPi A B =>
      let ta' := tr A r c1 c0 in
      let tb := tr B r c0 c1 in
      @Build_TS (I (kPi A B) r c0) (I (kPi A B) r c1)
        (fun f a => trf tb (f (trf ta' a)))
        (fun f g o a => tro tb _ _ (o (trf ta' a)))
  | kPath A =>
      let ta := tr A r c0 c1 in
      @Build_TS (I (kPath A) r c0) (I (kPath A) r c1)
        (fun u =>
           existT (fun xy => O (I A r c1) (fst xy) (snd xy))
             (trf ta (fst (projT1 u)), trf ta (snd (projT1 u)))
             (tro ta _ _ (projT2 u)))
        (fun u v o => (tro ta _ _ (fst o), tro ta _ _ (snd o)))
  end.

(** The twin relation between interpretations at two leaf
    environments. *)
Fixpoint R (A : sk) (r1 r2 : PEnv) (c : C) {struct A}
  : T (I A r1 c) -> T (I A r2 c) -> Prop :=
  match A return T (I A r1 c) -> T (I A r2 c) -> Prop with
  | kBase n => fun x y => x = y
  | kProp n => fun _ _ => True
  | kSig A B => fun x y => R A r1 r2 c (fst x) (fst y) /\ R B r1 r2 c (snd x) (snd y)
  | kPi A B => fun f g => forall a1 a2, R A r1 r2 c a1 a2 -> R B r1 r2 c (f a1) (g a2)
  | kPath A => fun u v =>
      R A r1 r2 c (fst (projT1 u)) (fst (projT1 v))
      /\ R A r1 r2 c (snd (projT1 u)) (snd (projT1 v))
  end.

(** ** Lemma T: transport preserves twins *)
Theorem tr_twin (A : sk) : forall r1 r2 c0 c1 x1 x2,
  R A r1 r2 c0 x1 x2 ->
  R A r1 r2 c1 (trf (tr A r1 c0 c1) x1) (trf (tr A r2 c0 c1) x2).
Proof.
  induction A as [n|n|A IHA B IHB|A IHA B IHB|A IHA]; intros r1 r2 c0 c1 x1 x2 H;
    simpl in *.
  - subst. reflexivity.
  - exact Logic.I.
  - destruct H as [H1 H2]. split; [apply IHA | apply IHB]; assumption.
  - intros a1 a2 Ha. apply IHB. apply H. apply IHA. exact Ha.
  - destruct H as [H1 H2]. split; apply IHA; assumption.
Qed.

(** ** Lemma D, first-order part: the diagonal of [R] is equality *)
Fixpoint pifree (A : sk) : Prop :=
  match A with
  | kBase _ | kProp _ => True
  | kSig A B => pifree A /\ pifree B
  | kPi _ _ => False
  | kPath A => pifree A
  end.

Lemma O_unique (A : sk) : pifree A -> forall r c x y (o o' : O (I A r c) x y), o = o'.
Proof.
  induction A as [n|n|A IHA B IHB|A IHA B IHB|A IHA]; simpl; intros HA r c x y o o'.
  - apply box_eq.
  - destruct o, o'. reflexivity.
  - destruct HA as [HA HB]. destruct o as [o1 o2], o' as [o1' o2'].
    f_equal; [apply IHA | apply IHB]; assumption.
  - destruct HA.
  - destruct o as [o1 o2], o' as [o1' o2'].
    f_equal; apply IHA; assumption.
Qed.

Theorem R_diag_eq (A : sk) : pifree A -> forall r c x y, R A r r c x y -> x = y.
Proof.
  induction A as [n|n|A IHA B IHB|A IHA B IHB|A IHA]; simpl; intros HA r c x y H.
  - exact H.
  - apply box_eq.
  - destruct HA as [HA HB], H as [H1 H2], x as [x1 x2], y as [y1 y2]. simpl in *.
    f_equal; [apply (IHA HA r c) | apply (IHB HB r c)]; assumption.
  - destruct HA.
  - destruct H as [H1 H2], x as [[x1 x2] o], y as [[y1 y2] o']. simpl in *.
    apply (IHA HA r c) in H1. apply (IHA HA r c) in H2. subst.
    f_equal. apply (O_unique A HA).
Qed.

(** ** The hard examples, judgementally *)

(** [Bool] stands for the base family [0]; [P y q] for the leaf [0]. *)
Definition SigBP : sk := kSig (kBase 0) (kProp 0).

(** E1. [fst J_{Σ Bool P}(d₁, e) ≡ fst J_{Σ Bool Q}(d₂, e)] when the
    first components of [d₁], [d₂] agree: both are the transport of
    that component in [Bool]. *)
Example ex_sigma_spine (r1 r2 : PEnv) (c0 c1 : C) (b : bas 0 c0)
  (p : Box (pr r1 0 c0)) (q : Box (pr r2 0 c0)) :
  fst (trf (tr SigBP r1 c0 c1) (b, p)) = fst (trf (tr SigBP r2 c0 c1) (b, q))
  := eq_refl.

(** E2. Props inside an [Id] type argument: the motive is
    [Id_{Σ Bool P}(u, v)]. The transported path has the same endpoints'
    relevant parts and the same observational component, whatever the
    leaf. *)
Definition PathSigBP : sk := kPath SigBP.

Definition mkpath (r : PEnv) (c : C) (b b' : bas 0 c) (o : Box (seq b b'))
  (p p' : Box (pr r 0 c)) : T (I PathSigBP r c) :=
  existT (fun xy => O (I SigBP r c) (fst xy) (snd xy)) ((b, p), (b', p')) (o, tt).

Example ex_id_sigma (r1 r2 : PEnv) (c0 c1 : C) (b b' : bas 0 c0)
  (o : Box (seq b b')) (p p' : Box (pr r1 0 c0)) (q q' : Box (pr r2 0 c0)) :
  let u1 := trf (tr PathSigBP r1 c0 c1) (mkpath r1 c0 b b' o p p') in
  let u2 := trf (tr PathSigBP r2 c0 c1) (mkpath r2 c0 b b' o q q') in
  (fst (fst (projT1 u1)), fst (snd (projT1 u1)), fst (projT2 u1))
  = (fst (fst (projT1 u2)), fst (snd (projT1 u2)), fst (projT2 u2))
  := eq_refl.

(** E9. Branches [λ(x:P). c] and [λ(x:Q). c]: after transport and
    application to proofs, both are the transport of [c]. *)
Definition PiPB : sk := kPi (kProp 0) (kBase 0).

Example ex_prop_domain (r1 r2 : PEnv) (c0 c1 : C) (b : bas 0 c0)
  (p : Box (pr r1 0 c1)) (q : Box (pr r2 0 c1)) :
  trf (tr PiPB r1 c0 c1) (fun _ => b) p = trf (tr PiPB r2 c0 c1) (fun _ => b) q
  := eq_refl.

(** The same conclusions, for arbitrary twin inputs, follow from
    [tr_twin] and [R_diag_eq]; e.g. at [Σ Bool P]: *)
Corollary sigma_spine_twins (r1 r2 : PEnv) (c0 c1 : C)
  (x1 : T (I SigBP r1 c0)) (x2 : T (I SigBP r2 c0)) :
  R SigBP r1 r2 c0 x1 x2 ->
  fst (trf (tr SigBP r1 c0 c1) x1) = fst (trf (tr SigBP r2 c0 c1) x2).
Proof. intros H. exact (proj1 (tr_twin SigBP r1 r2 c0 c1 x1 x2 H)). Qed.

End Core.
