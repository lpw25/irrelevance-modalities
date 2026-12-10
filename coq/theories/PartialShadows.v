(** * Partial shadows: the standard embedding becomes total

    A shallow check of the ingredient in [notes/two-step.md] E10(d).
    Shadows live in a partial erasure, where partiality is guarded by a
    strict proposition (SProp is the dominance). The standard embedding
    [lift] is then total, and [unlift (lift x)] converges to [x]. This
    holds at the double-negation-shift type over a universe, where
    error-point shadows need a decision on the propositions
    ([readback.md] §22.3). Function extensionality is the only axiom. *)

From Coq Require Import FunctionalExtensionality.
Set Universe Polymorphism.

Inductive sUnit : SProp := stt.
Record sdep (A : SProp) (B : A -> SProp) : SProp := sdepi { s1 : A; s2 : B s1 }.
Arguments sdepi {A B}. Arguments s1 {A B}. Arguments s2 {A B}.

Inductive Box (P : SProp) : Type := box : P -> Box P.
Arguments box {P}.

(** Partial elements with SProp definedness. [now] makes the left unit
    of [bind] judgemental. *)
Inductive L (X : Type) : Type :=
| now : X -> L X
| later : forall D : SProp, (D -> X) -> L X.
Arguments now {X}. Arguments later {X}.

Definition def {X} (m : L X) : SProp :=
  match m with now _ => sUnit | later D _ => D end.
Definition val {X} (m : L X) : def m -> X :=
  match m return def m -> X with now x => fun _ => x | later D f => f end.

(** [m] converges to [x]. *)
Record Conv {X} (m : L X) (x : X) : Type := mkConv { cd : def m; cv : val m cd = x }.
Arguments mkConv {X m x}. Arguments cd {X m x}. Arguments cv {X m x}.

Lemma conv_unique {X} (m : L X) x y : Conv m x -> Conv m y -> x = y.
Proof. intros [d1 e1] [d2 e2]. destruct e1, e2. reflexivity. Qed.

(** A packed type: standard type [S], partial erasure [P] (an algebra
    for partiality), and the two maps. *)
Record Pack := {
  S : Type;
  P : Type;
  alg : forall D : SProp, (D -> P) -> P;
  lift : S -> P;
  unlift : P -> L S;
  lift_ok : forall x, Conv (unlift (lift x)) x;
  alg_ok : forall D (g : D -> P) (d : D) x,
      Conv (unlift (g d)) x -> Conv (unlift (alg D g)) x
}.

Definition bindP (A : Pack) {X} (m : L X) (k : X -> P A) : P A :=
  match m with now x => k x | later D f => alg A D (fun d => k (f d)) end.

Lemma bindP_ok (A : Pack) {X} (m : L X) x (k : X -> P A) y :
  Conv m x -> Conv (unlift A (k x)) y -> Conv (unlift A (bindP A m k)) y.
Proof.
  intros [d e] H. destruct m as [x'|D f]; simpl in *.
  - destruct e. exact H.
  - destruct e. exact (alg_ok A D (fun d => k (f d)) d y H).
Qed.

(** Bool. *)
Definition BoolP : Pack.
Proof.
  refine {| S := bool; P := L bool;
            alg := fun D g => later (sdep D (fun d => def (g d)))
                                    (fun p => val (g (s1 p)) (s2 p));
            lift := now; unlift := fun m => m |}.
  - intros x. exists stt. reflexivity.
  - intros D g d x [c e]. exists (sdepi d c). exact e.
Defined.

(** A proposition: its erasure is the unit type, and unlifting asks for
    a proof. *)
Definition PropP (Q : SProp) : Pack.
Proof.
  refine {| S := Box Q; P := unit; alg := fun _ _ => tt;
            lift := fun _ => tt; unlift := fun _ => later Q box |}.
  - intros [q]. exists q. reflexivity.
  - intros D g d x H. exact H.
Defined.

(** Functions. [lift] takes a *partial* argument: it applies the
    standard function only where the argument's unlifting is defined. *)
Definition ArrP (A B : Pack) : Pack.
Proof.
  refine {| S := S A -> S B; P := P A -> P B;
            alg := fun D g a => alg B D (fun d => g d a);
            lift := fun f a => bindP B (unlift A a) (fun x => lift B (f x));
            unlift := fun h => later (forall x : S A, def (unlift B (h (lift A x))))
                                     (fun H x => val _ (H x)) |}.
  - intros f.
    pose (c := fun x => bindP_ok B (unlift A (lift A x)) x
                         (fun x => lift B (f x)) (f x) (lift_ok A x) (lift_ok B (f x))).
    exists (fun x => cd (c x)). simpl.
    apply functional_extensionality. intros x. exact (cv (c x)).
  - intros D g d h [c e]. simpl in *.
    unshelve eexists.
    + intros x. exact (cd (alg_ok B D (fun d => g d (lift A x)) d (h x)
                             (@mkConv _ (unlift B (g d (lift A x))) (h x) (c x) (f_equal (fun k => k x) e)))).
    + simpl. apply functional_extensionality. intros x.
      exact (cv (alg_ok B D (fun d => g d (lift A x)) d (h x)
                   (@mkConv _ (unlift B (g d (lift A x))) (h x) (c x) (f_equal (fun k => k x) e)))).
Defined.

(** The universe. A shadow code is a pack; its standard component is
    the pack's [S]. Unlifting a code is total, and [lift] pairs a
    standard type with a generic structure, so no typecase is needed. *)
Definition GenP (Y : Type) : Pack.
Proof.
  refine {| S := Y; P := L Y;
            alg := fun D g => later (sdep D (fun d => def (g d)))
                                    (fun p => val (g (s1 p)) (s2 p));
            lift := now; unlift := fun m => m |}.
  - intros x. exists stt. reflexivity.
  - intros D g d x [c e]. exists (sdepi d c). exact e.
Defined.

(** The double-negation-shift argument type [Π(Y:U). El(Q Y) → Bool],
    and its standard embedding. The erasure takes *shadow codes* [c]; the
    family's standard part depends only on [S c]. *)
Section DNS.
  Variable Q : Type -> SProp.

  Definition Bc (c : Pack) : Pack := ArrP (PropP (Q (S c))) BoolP.

  Definition GP : Pack.
  Proof.
    refine {| S := forall Y : Type, S (Bc (GenP Y));
              P := forall c : Pack, P (Bc c);
              alg := fun D g c => alg (Bc c) D (fun d => g d c);
              lift := fun g c => lift (Bc c) (g (S c));
              unlift := fun h => later (forall Y, def (unlift (Bc (GenP Y)) (h (GenP Y))))
                                       (fun H Y => val _ (H Y)) |}.
    - intros g. exists (fun Y => cd (lift_ok (Bc (GenP Y)) (g Y))).
      simpl. apply functional_extensionality_dep. intros Y.
      exact (cv (lift_ok (Bc (GenP Y)) (g Y))).
    - intros D g d h [c e]. simpl in *.
      exists (fun Y => cd (alg_ok (Bc (GenP Y)) D (fun d => g d (GenP Y)) d (h Y)
                             (@mkConv _ (unlift (Bc (GenP Y)) (g d (GenP Y))) (h Y) (c Y) (f_equal (fun k => k Y) e)))).
      simpl. apply functional_extensionality_dep. intros Y.
      exact (cv (alg_ok (Bc (GenP Y)) D (fun d => g d (GenP Y)) d (h Y)
                   (@mkConv _ (unlift (Bc (GenP Y)) (g d (GenP Y))) (h Y) (c Y) (f_equal (fun k => k Y) e)))).
  Defined.

  (** The double-negation-shift type [X := (Π(Y:U). El(Q Y) → Bool) → Bool]. *)
  Definition XP : Pack := ArrP GP BoolP.

  (** A crisp term that queries its argument at a real proof:
      [z := λg. g ℕ q]. Its erasure applies the shadow argument to the
      shadow code of [ℕ] and the fake proof [tt]. *)
  Variable q : Q nat.
  Definition z_std : S XP := fun g => g nat (box q).
  Definition z_sh : P XP := fun gh => gh (GenP nat) tt.

  (** The shadow unlifts to the standard value. No extension of [g] to a
      total function is needed: [lift g] is defined exactly where [Q]
      holds, and [z] only looks there. *)
  Lemma z_conv : Conv (unlift XP z_sh) z_std.
  Proof.
    unshelve eexists.
    - intros g. simpl. exact (sdepi q stt).
    - reflexivity.
  Qed.

  (** Uniform injectivity is then immediate: two standard values whose
      shadows agree, each with a convergence witness, are equal. *)
  Lemma inj_X (s : P XP) (x y : S XP) :
    Conv (unlift XP s) x -> Conv (unlift XP s) y -> x = y.
  Proof. apply conv_unique. Qed.

  (** And the standard embedding round-trips at [X]. *)
  Lemma lift_ok_X (f : S XP) : Conv (unlift XP (lift XP f)) f.
  Proof. apply lift_ok. Qed.
End DNS.

(** ** The phantom case ([notes/two-step.md] E11, E15)

    [X := Π(p : Id(El ⊥ → Bool, λq.true, λq.absurd q)). Bool], with
    [z := λp. J(p; true)] and [b := λp. J(p; false)]. With a
    *structural* erasure of the identity type, the raw path type is empty
    and the shadows of [z] and [b] coincide although [z ≠ b]. With an
    *observational* erasure, whose paths carry definedness as data, the
    standard path has a raw counterpart, the shadows differ, and the
    shadow of [z] unlifts to [z]. *)
Section Phantom.
  Inductive sEmpty : SProp := .

  (** The erasure of [El ⊥ → Bool] is one partial boolean: the argument
      is irrelevant, and the function is defined where [⊥] holds. *)
  Definition PA := L bool.
  Definition u_sh : PA := now true.                       (* λq. true     *)
  Definition v_sh : PA := later sEmpty (fun e => match e with end). (* λq. absurd q *)

  (** Observational raw identity: equal wherever both are defined. *)
  Definition RawId (m m' : PA) : Type :=
    forall (d : def m) (d' : def m'), val m d = val m' d'.

  (** Standard side. *)
  Definition SA := Box sEmpty -> bool.
  Definition u_std : SA := fun _ => true.
  Definition v_std : SA := fun q => match q with box e => match e with end end.
  Definition p0 : u_std = v_std :=
    functional_extensionality u_std v_std (fun q => match q with box e => match e with end end).

  (** Every standard path between the endpoints lifts. *)
  Definition lift_path (p : u_std = v_std) : RawId u_sh v_sh.
  Proof. intros d d'. destruct d'. Defined.

  Definition X_std := u_std = v_std -> bool.
  Definition zp_std : X_std := fun p => eq_rect _ (fun _ => bool) true _ p.
  Definition bp_std : X_std := fun p => eq_rect _ (fun _ => bool) false _ p.

  (** Shadows: [J] under [¶] is a cast along the (constant) motive, so it
      returns the base whatever the raw path. *)
  Definition PX := RawId u_sh v_sh -> L bool.
  Definition zp_sh : PX := fun _ => now true.
  Definition bp_sh : PX := fun _ => now false.

  Lemma zp_ne_bp : zp_std <> bp_std.
  Proof.
    intros e. pose proof (f_equal (fun f => f p0) e) as h. unfold zp_std, bp_std in h.
    rewrite !rew_const in h. discriminate.
  Qed.

  (** The shadows are distinct, so no shadow path can identify them. *)
  Lemma zp_sh_ne_bp_sh : zp_sh <> bp_sh.
  Proof.
    intros e. pose proof (f_equal (fun f => f (lift_path p0)) e) as h.
    discriminate.
  Qed.

  (** Unlifting the shadow at a lifted standard path recovers [z]. *)
  Lemma zp_unlift (p : u_std = v_std) :
    Conv (zp_sh (lift_path p)) (zp_std p).
  Proof. exists stt. simpl. unfold zp_std. now rewrite rew_const. Qed.

  (** With a structural raw identity, by contrast, the raw path type is
      empty and the shadows of [z] and [b] are equal. *)
  Lemma structural_collapse (zs bs : u_sh = v_sh -> L bool) : zs = bs.
  Proof.
    apply functional_extensionality. intros e. discriminate e.
  Qed.
End Phantom.

(** ** Second phantom example: [λq.true] against [λq.false] at [El ⊥ → Bool]

    Both shadows are *defined* ([now true], [now false]), so comparing
    them where defined (section [Phantom]) does not help: the raw path
    type would be empty again. Paths at function types must themselves be
    partial, with their definedness as data: a raw path is defined
    where the argument is valid, and validity is not part of the
    carrier's type. *)
Section Phantom2.
  Definition f_sh : L bool := now true.
  Definition g_sh : L bool := now false.

  Definition Kleene (m m' : L bool) : Type :=
    forall (d : def m) (d' : def m'), val m d = val m' d'.

  Lemma kleene_empty : Kleene f_sh g_sh -> False.
  Proof. intros k. discriminate (k stt stt). Qed.

  (** Partial pointwise paths, with the definedness as data. *)
  Definition PCo (m m' : L bool) : Type := L (Kleene m m').

  Definition f_std : Box sEmpty -> bool := fun _ => true.
  Definition g_std : Box sEmpty -> bool := fun _ => false.
  Definition q0 : f_std = g_std :=
    functional_extensionality f_std g_std (fun q => match q with box e => match e with end end).

  (** The standard path lifts, to the path defined where [⊥] holds. *)
  Definition lift_q (q : f_std = g_std) : PCo f_sh g_sh :=
    later sEmpty (fun e => match e with end).

  Definition z2_std : (f_std = g_std) -> bool := fun p => eq_rect _ (fun _ => bool) true _ p.
  Definition b2_std : (f_std = g_std) -> bool := fun p => eq_rect _ (fun _ => bool) false _ p.
  Definition z2_sh : PCo f_sh g_sh -> L bool := fun _ => now true.
  Definition b2_sh : PCo f_sh g_sh -> L bool := fun _ => now false.

  Lemma z2_sh_ne_b2_sh : z2_sh <> b2_sh.
  Proof. intros e. discriminate (f_equal (fun k => k (lift_q q0)) e). Qed.

  Lemma z2_unlift (p : f_std = g_std) : Conv (z2_sh (lift_q p)) (z2_std p).
  Proof. exists stt. simpl. unfold z2_std. now rewrite rew_const. Qed.
End Phantom2.
