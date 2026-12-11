(** * Partial glue: lifts exist with propositions

    [RBUnion.total_glue_props_inconsistent]: glue with a *total* standard map
    and a lift is inconsistent once a proposition occurs in negative
    position. [notes/two-step.md] E40's glue is partial: the standard
    map [unl] is guarded by validity, and shape types are algebras for
    the partiality monad [L X := X + Σ(D : SProp). D → X] ([LAlg]). This
    file checks, without axioms, that the lift then exists:

    - [propG]: a proposition has one shape point, valid when the
      proposition holds.
    - [arrG]: non-dependent functions, with the standard map read
      through the domain's lift.
    - [arrLift]: the lift of a function. It is defined pointwise by
      [later]: on a shape point [p] of the domain, it waits for [p]'s
      validity, then lifts [x (unl p v)]. No proof of the domain is
      needed, so it exists at [P → X].
    - [arrLAlg]: function glue is again an algebra, so this iterates.
      Its law is an equation of functions; it takes function
      extensionality (which the target [N] has) as a hypothesis.
    - [boolG]: partial booleans, the basic algebra.
    - [lift_PtoBool], [lift_PtoEmpty]: the lifts at [P → Bool] and
      [P → Empty], for any [P : SProp] (the second is the family
      [total_glue_props_inconsistent] rules out for total glue). Their laws
      are equations of functions, so they also take function
      extensionality as a hypothesis. *)

From IGTT Require Import RBMod.

(** Strict Σ of propositions. *)
Record sSig (A : SProp) (B : A -> SProp) : SProp := sex { sfst : A; ssnd : B sfst }.
Arguments sex {A B} _ _. Arguments sfst {A B} _. Arguments ssnd {A B} _.

(** Glue with a guarded standard map. *)
Record GC := {
  cS : Type;
  cP : Type;
  cV : cP -> SProp;
  unl : forall p, cV p -> cS
}.
Arguments unl {g} p _.

(** A lift: standard values have valid shape points, read back to
    themselves. *)
Record Lift (G : GC) := {
  lift : cS G -> cP G;
  Vlift : forall x, cV G (lift x);
  unl_lift : forall x, unl (lift x) (Vlift x) = x
}.
Arguments lift {G}. Arguments Vlift {G}. Arguments unl_lift {G}.

(** An algebra for partiality: a shape point defined when [D] holds. *)
Record LAlg (G : GC) := {
  lat : forall D : SProp, (D -> cP G) -> cP G;
  Vlat_in : forall D k (d : D), cV G (k d) -> cV G (lat D k);
  unl_lat : forall D k (d : D) (v : cV G (k d)) (v' : cV G (lat D k)),
      unl (lat D k) v' = unl (k d) v
}.
Arguments lat {G}. Arguments Vlat_in {G}. Arguments unl_lat {G}.

(** ** Propositions *)

Definition propG (Q : SProp) : GC :=
  {| cS := Bx Q; cP := unit; cV := fun _ => Q; unl := fun _ q => bx q |}.

Definition propLift (Q : SProp) : Lift (propG Q).
Proof.
  refine (Build_Lift (propG Q) (fun _ => tt) (fun x => unbx x) _).
  intros [q]. reflexivity.
Defined.

(** ** Partial booleans *)

Inductive Lb := now (b : bool) | later (D : SProp) (k : D -> bool).

Definition Vb (w : Lb) : SProp := match w with now _ => sUnit | later D _ => D end.

Definition boolG : GC :=
  {| cS := bool; cP := Lb; cV := Vb;
     unl := fun w => match w return Vb w -> bool with now b => fun _ => b | later D k => k end |}.

Definition boolLift : Lift boolG := Build_Lift boolG now (fun _ => stt) (fun _ => eq_refl).

Definition boolLAlg : LAlg boolG.
Proof.
  refine (Build_LAlg boolG (fun D (k : D -> Lb) => later (sSig D (fun d => Vb (k d)))
                                    (fun s => unl (g := boolG) (k (sfst s)) (ssnd s))) _ _).
  - intros D k d v. exact (sex d v).
  - intros D k d v v'. reflexivity.
Defined.

(** ** Functions *)

Section Arr.
Variables (A B : GC) (LA : Lift A).

Definition arrG : GC :=
  {| cS := cS A -> cS B;
     cP := cP A -> cP B;
     cV := fun f => forall p, cV A p -> cV B (f p);
     unl := fun f vf x => unl (f (lift LA x)) (vf _ (Vlift LA x)) |}.

Variables (LB : Lift B) (AB : LAlg B).

(** The lift of [x : A → B]: on a shape point [p], wait for its validity
    [v], then lift [x (unl p v)]. *)
Definition arrLift_fun (x : cS A -> cS B) : cP A -> cP B :=
  fun p => lat AB (cV A p) (fun v => lift LB (x (unl p v))).

Definition arrLift_valid (x : cS A -> cS B) : cV arrG (arrLift_fun x) :=
  fun p v => Vlat_in AB (cV A p) (fun v => lift LB (x (unl p v))) v (Vlift LB _).

(** The lift reads back to the function, pointwise. *)
Lemma arrLift_unl (x : cS A -> cS B) (y : cS A) :
  unl (g := arrG) (arrLift_fun x) (arrLift_valid x) y = x y.
Proof.
  cbn [arrG unl]. unfold arrLift_fun.
  rewrite (unl_lat AB _ _ (Vlift LA y) (Vlift LB _)).
  rewrite unl_lift. rewrite (unl_lift LA). reflexivity.
Qed.

(** Function glue is again an algebra, pointwise. Its law is an
    equation of functions, so it uses function extensionality, which
    the target [N] has. *)
Hypothesis fext : forall (X Y : Type) (f g : X -> Y), (forall x, f x = g x) -> f = g.

Definition arrLAlg : LAlg arrG.
Proof.
  refine (Build_LAlg arrG (fun D (k : D -> cP A -> cP B) p => lat AB D (fun d => k d p)) _ _).
  - intros D k d vk p vp. exact (Vlat_in AB D (fun d => k d p) d (vk p vp)).
  - intros D k d v v'. apply fext. intros y. cbn [arrG unl].
    exact (unl_lat AB D (fun d0 => k d0 (lift LA y)) d _ _).
Defined.
End Arr.

(** ** The lift at [P → Bool]

    Its law is an equation of functions, so it uses function
    extensionality, a hypothesis here; pointwise it is [arrLift_unl]. *)

Section Instances.
Hypothesis fext : forall (X Y : Type) (f g : X -> Y), (forall x, f x = g x) -> f = g.

Definition PtoBool (P : SProp) : GC := arrG (propG P) boolG (propLift P).

Definition lift_PtoBool (P : SProp) : Lift (PtoBool P).
Proof.
  refine (Build_Lift (PtoBool P) (arrLift_fun (propG P) boolG boolLift boolLAlg)
            (arrLift_valid (propG P) boolG (propLift P) boolLift boolLAlg) _).
  intros x. apply fext. intros y.
  exact (arrLift_unl (propG P) boolG (propLift P) boolLift boolLAlg x y).
Defined.

(** At [P → Empty], which [total_glue_props_inconsistent] rules out for total
    glue, the partial glue has a lift too: the shape is [unit → L Empty],
    and the lift waits for [P]. *)
Inductive Le := lnow (e : Empty_set) | llater (D : SProp) (k : D -> Empty_set).
Definition Ve (w : Le) : SProp := match w with lnow _ => sUnit | llater D _ => D end.
Definition emptyG : GC :=
  {| cS := Empty_set; cP := Le; cV := Ve;
     unl := fun w => match w return Ve w -> Empty_set with lnow e => fun _ => e | llater D k => k end |}.
Definition emptyLift : Lift emptyG := Build_Lift emptyG lnow (fun _ => stt) (fun _ => eq_refl).
Definition emptyLAlg : LAlg emptyG.
Proof.
  refine (Build_LAlg emptyG (fun D (k : D -> Le) => llater (sSig D (fun d => Ve (k d)))
                                     (fun s => unl (g := emptyG) (k (sfst s)) (ssnd s))) _ _).
  - intros D k d v. exact (sex d v).
  - intros D k d v v'. reflexivity.
Defined.

Definition lift_PtoEmpty (P : SProp) : Lift (arrG (propG P) emptyG (propLift P)).
Proof.
  refine (Build_Lift (arrG (propG P) emptyG (propLift P))
            (arrLift_fun (propG P) emptyG emptyLift emptyLAlg)
            (arrLift_valid (propG P) emptyG (propLift P) emptyLift emptyLAlg) _).
  intros x. apply fext. intros y.
  exact (arrLift_unl (propG P) emptyG (propLift P) emptyLift emptyLAlg x y).
Defined.
End Instances.
