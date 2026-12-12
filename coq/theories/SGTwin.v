(** * SGTwin: the twin relation as a compositional logical relation

    The dependent form of Lemma T of [notes/semantic-conservativity.md]
    §4.4, over twin *contexts*.

    A semantic type over a context [G] is a family with a transport
    along base lines. As in [SGCore], lines are abstracted to pairs of
    base points: only the structural recursion is checked, not fibrancy
    laws.

    A twin context is two contexts with a relation. A twin type is two
    types with a relation that transport preserves along related lines.
    The relation lives in the meta-theory ([Prop]). Each former's
    closure lemma is about that former alone, so they compose freely,
    and no coherence between them is ever needed.

    Formers:
    - [tw_prop]: proposition types, with the total relation (they may
      differ between the twins);
    - [tw_base]: base types (stand-ins for nerves of [N]-types),
      shared through an *observation* of the twin context, with
      equality as relation;
    - [tw_sig], [tw_pi]: dependent [Σ] and [Π].

    The context relation is what handles domain annotations of [J]
    that differ in propositions (the coordinator's example,
    [notes/cone-coherence.md] §6). The base lines of the two [J]s live
    in *different* contexts [Σ k:X. El P₁] and [Σ k:X. El P₂]. They are
    only twin-related, not equal. Lemma T needs nothing more. See
    [ex_J_domain] at the end: the two [J]s agree by [eq_refl].

    No axioms. *)

Record Box (P : SProp) : Type := box { unbox : P }.
Arguments box {P}. Arguments unbox {P}.

(** ** Semantic types with transport *)
Record Ty (G : Type) := {
  car : G -> Type;
  tr : forall g0 g1, car g0 -> car g1
}.
Arguments car {G}. Arguments tr {G}.

Definition ext {G} (A : Ty G) : Type := { g : G & car A g }.

Definition Sig {G} (A : Ty G) (B : Ty (ext A)) : Ty G :=
  {| car := fun g => { a : car A g & car B (existT _ g a) };
     tr := fun g0 g1 x =>
       existT (fun a => car B (existT _ g1 a))
         (tr A g0 g1 (projT1 x))
         (tr B (existT _ g0 (projT1 x)) (existT _ g1 (tr A g0 g1 (projT1 x))) (projT2 x)) |}.

Definition Pi {G} (A : Ty G) (B : Ty (ext A)) : Ty G :=
  {| car := fun g => forall a : car A g, car B (existT _ g a);
     tr := fun g0 g1 f a1 =>
       tr B (existT _ g0 (tr A g1 g0 a1)) (existT _ g1 a1) (f (tr A g1 g0 a1)) |}.

Definition PropTy {G} (P : G -> SProp) (ptr : forall g0 g1, P g0 -> P g1) : Ty G :=
  {| car := fun g => Box (P g);
     tr := fun g0 g1 p => box (ptr g0 g1 (unbox p)) |}.

(** Reindexing a type along a map of contexts. *)
Definition reix {G D} (o : G -> D) (X : Ty D) : Ty G :=
  {| car := fun g => car X (o g);
     tr := fun g0 g1 x => tr X (o g0) (o g1) x |}.

(** ** Twin contexts and twin types *)
Record TwCtx := {
  G1 : Type;
  G2 : Type;
  RG : G1 -> G2 -> Prop
}.

Record TwTy (Γ : TwCtx) := {
  A1 : Ty (G1 Γ);
  A2 : Ty (G2 Γ);
  RA : forall g1 g2, car A1 g1 -> car A2 g2 -> Prop;
  resp : forall g01 g02 g11 g12,
    RG Γ g01 g02 -> RG Γ g11 g12 ->
    forall x1 x2, RA g01 g02 x1 x2 ->
    RA g11 g12 (tr A1 g01 g11 x1) (tr A2 g02 g12 x2)
}.
Arguments A1 {Γ}. Arguments A2 {Γ}. Arguments RA {Γ}. Arguments resp {Γ}.

Definition twext (Γ : TwCtx) (A : TwTy Γ) : TwCtx :=
  {| G1 := ext (A1 A);
     G2 := ext (A2 A);
     RG := fun p q => RG Γ (projT1 p) (projT1 q)
                      /\ RA A (projT1 p) (projT1 q) (projT2 p) (projT2 q) |}.

(** ** Propositions: total relation, any two families *)
Definition tw_prop (Γ : TwCtx)
  (P1 : G1 Γ -> SProp) (t1 : forall g0 g1, P1 g0 -> P1 g1)
  (P2 : G2 Γ -> SProp) (t2 : forall g0 g1, P2 g0 -> P2 g1) : TwTy Γ.
Proof.
  refine {| A1 := PropTy P1 t1; A2 := PropTy P2 t2;
            RA := fun _ _ _ _ => True |}.
  intros; exact Logic.I.
Defined.

(** ** Base types through an observation *)

(** An observation of a twin context in a plain context [D]: what the
    two sides have in common, and agree on when related. *)
Record Obs (Γ : TwCtx) (D : Type) := {
  o1 : G1 Γ -> D;
  o2 : G2 Γ -> D;
  oR : forall g1 g2, RG Γ g1 g2 -> o1 g1 = o2 g2
}.
Arguments o1 {Γ D}. Arguments o2 {Γ D}. Arguments oR {Γ D}.

Definition stepX {D} (X : Ty D) (p : { d : D & car X d }) (d1 : D)
  : { d : D & car X d } :=
  existT _ d1 (tr X (projT1 p) d1 (projT2 p)).

Definition tw_base (Γ : TwCtx) (D : Type) (o : Obs Γ D) (X : Ty D) : TwTy Γ.
Proof.
  refine {| A1 := reix (o1 o) X; A2 := reix (o2 o) X;
            RA := fun g1 g2 x1 x2 =>
              existT (car X) (o1 o g1) x1 = existT (car X) (o2 o g2) x2 |}.
  intros g01 g02 g11 g12 H0 H1 x1 x2 Hx. simpl in *.
  change (stepX X (existT _ (o1 o g01) x1) (o1 o g11)
          = stepX X (existT _ (o2 o g02) x2) (o2 o g12)).
  rewrite Hx, (oR o _ _ H1). reflexivity.
Defined.

(** Observations through context extension. *)
Definition obs_wk (Γ : TwCtx) (A : TwTy Γ) (D : Type) (o : Obs Γ D)
  : Obs (twext Γ A) D.
Proof.
  refine (@Build_Obs (twext Γ A) D
            (fun p : ext (A1 A) => o1 o (projT1 p))
            (fun p : ext (A2 A) => o2 o (projT1 p)) _).
  intros p q [H _]. exact (oR o _ _ H).
Defined.

(** Extending by a base type is observed by the total space. *)
Definition obs_base (Γ : TwCtx) (D : Type) (o : Obs Γ D) (X : Ty D)
  : Obs (twext Γ (tw_base Γ D o X)) { d : D & car X d }.
Proof.
  refine (@Build_Obs (twext Γ (tw_base Γ D o X)) { d : D & car X d }
            (fun p : ext (reix (o1 o) X) => existT (car X) (o1 o (projT1 p)) (projT2 p))
            (fun p : ext (reix (o2 o) X) => existT (car X) (o2 o (projT1 p)) (projT2 p)) _).
  intros p q [_ H]. exact H.
Defined.

(** ** Dependent [Σ] *)
Definition tw_sig (Γ : TwCtx) (A : TwTy Γ) (B : TwTy (twext Γ A)) : TwTy Γ.
Proof.
  refine {| A1 := Sig (A1 A) (A1 B); A2 := Sig (A2 A) (A2 B);
            RA := fun g1 g2 x1 x2 =>
              RA A g1 g2 (projT1 x1) (projT1 x2)
              /\ RA B (existT _ g1 (projT1 x1)) (existT _ g2 (projT1 x2))
                      (projT2 x1) (projT2 x2) |}.
  intros g01 g02 g11 g12 H0 H1 x1 x2 [Ha Hb]. simpl.
  assert (Ha' := resp A g01 g02 g11 g12 H0 H1 _ _ Ha).
  split.
  - exact Ha'.
  - apply (resp B (existT _ g01 (projT1 x1)) (existT _ g02 (projT1 x2))
                  (existT _ g11 _) (existT _ g12 _)).
    + split; assumption.
    + split; assumption.
    + exact Hb.
Defined.

(** ** Dependent [Π] *)
Definition tw_pi (Γ : TwCtx) (A : TwTy Γ) (B : TwTy (twext Γ A)) : TwTy Γ.
Proof.
  refine {| A1 := Pi (A1 A) (A1 B); A2 := Pi (A2 A) (A2 B);
            RA := fun g1 g2 f1 f2 =>
              forall a1 a2, RA A g1 g2 a1 a2 ->
              RA B (existT _ g1 a1) (existT _ g2 a2) (f1 a1) (f2 a2) |}.
  intros g01 g02 g11 g12 H0 H1 f1 f2 Hf a1 a2 Ha. simpl.
  assert (Ha' := resp A g11 g12 g01 g02 H1 H0 _ _ Ha).
  apply (resp B (existT _ g01 _) (existT _ g02 _) (existT _ g11 a1) (existT _ g12 a2)).
  - split; assumption.
  - split; assumption.
  - apply Hf. exact Ha'.
Defined.

(** ** Lemma T, dependent form

    It is the field [resp] of the twin type built by the formers: a
    transport of related inputs along related lines is related. *)
Theorem twin_transport (Γ : TwCtx) (A : TwTy Γ) g01 g02 g11 g12
  (H0 : RG Γ g01 g02) (H1 : RG Γ g11 g12) x1 x2 :
  RA A g01 g02 x1 x2 -> RA A g11 g12 (tr (A1 A) g01 g11 x1) (tr (A2 A) g02 g12 x2).
Proof. apply resp; assumption. Qed.

(** At a base type over an observation, related elements over
    observation-equal points are equal. *)
Lemma base_related_eq (Γ : TwCtx) (D : Type) (o : Obs Γ D) (X : Ty D) g1 g2 x1 x2 :
  RA (tw_base Γ D o X) g1 g2 x1 x2 ->
  existT (car X) (o1 o g1) x1 = existT (car X) (o2 o g2) x2.
Proof. exact (fun H => H). Qed.

(** ** The coordinator's example: [J] with domain annotations that
    differ in a proposition ([notes/cone-coherence.md] §6)

    [m_i = J_{A_i, B}(λx. refl_{fst x}, (x₀,p_i), (w,q_i), e_i)] with
    [A_i = Σ k:X. El P_i] and [B(y, _) = Id_X(fst a, fst y)].
    - The base lines of the two [J]s run in different contexts
      [Γ.A₁] and [Γ.A₂].
    - The motive [B] observes only [fst y]. So it is a base type over
      the observation [obs_base] of [X], weakened past the proposition
      component.
    - The principal arguments [e_i] enter only as base lines. They
      are related because their endpoints are (their own [J]s, over
      twin motives [C_i], are related by the same lemma).

    The twin context below is the extension of the empty twin context
    by [Σ k:X. El P_i]. *)

Section JDomain.

Variable X : Type.
Variable trX : X -> X -> X -> X.         (* stand-in: transport in the constant family *)
Variables P1 P2 : X -> SProp.
Variables t1 : forall x0 x1, P1 x0 -> P1 x1.
Variables t2 : forall x0 x1, P2 x0 -> P2 x1.

Definition Γ0 : TwCtx := {| G1 := unit; G2 := unit; RG := fun _ _ => True |}.
Definition XTy : Ty unit := {| car := fun _ => X; tr := fun _ _ x => x |}.
Definition oΓ0 : Obs Γ0 unit :=
  {| o1 := fun _ => tt; o2 := fun _ => tt; oR := fun _ _ _ => eq_refl |}.

Definition TX : TwTy Γ0 := tw_base Γ0 unit oΓ0 XTy.
Definition ΓX : TwCtx := twext Γ0 TX.

(** [El P_i] over [k : X]. *)
Definition TP : TwTy ΓX :=
  tw_prop ΓX (fun p => P1 (projT2 p)) (fun p q => t1 (projT2 p) (projT2 q))
             (fun p => P2 (projT2 p)) (fun p q => t2 (projT2 p) (projT2 q)).

(** The domain annotations [A_i = Σ k:X. El P_i], as one twin type. *)
Definition TA : TwTy Γ0 := tw_sig Γ0 TX TP.
Definition ΓA : TwCtx := twext Γ0 TA.

(** The observation of [ΓA] by the [X]-component. *)
Definition oA : Obs ΓA X.
Proof.
  refine (@Build_Obs ΓA X
            (fun p : ext (A1 TA) => projT1 (projT2 p))
            (fun p : ext (A2 TA) => projT1 (projT2 p)) _).
  intros p q [_ [H _]]. simpl in H.
  exact (f_equal (@projT2 unit (fun _ => X)) H).
Defined.

(** The motive [B], a base family over [X] reindexed by the
    observation. [Bfam x] stands for [Id_X(x₀, x)]. *)
Variable Bfam : Ty X.
Definition TB : TwTy ΓA := tw_base ΓA X oA Bfam.

(** The two [J]s, as transports along their base lines from
    [(x₀, p_i)] to [(w, q_i)]. *)
Definition m1 (x0 w : X) (p : P1 x0) (q : P1 w) (d : car Bfam x0) :=
  tr (A1 TB) (existT _ tt (existT _ x0 (box p))) (existT _ tt (existT _ w (box q))) d.
Definition m2 (x0 w : X) (p : P2 x0) (q : P2 w) (d : car Bfam x0) :=
  tr (A2 TB) (existT _ tt (existT _ x0 (box p))) (existT _ tt (existT _ w (box q))) d.

(** They are judgementally equal, although the endpoint types and the
    base lines live at prop-different types. *)
Example ex_J_domain (x0 w : X) (p1 : P1 x0) (q1 : P1 w) (p2 : P2 x0) (q2 : P2 w)
  (d : car Bfam x0) :
  m1 x0 w p1 q1 d = m2 x0 w p2 q2 d := eq_refl.

(** And for arbitrary related inputs, by Lemma T. The base relation
    is equality in the total space [Σ x:X. Bfam x], which is what
    [tw_base] relates. *)
Corollary J_domain_twins (x0 w : X) (p1 : P1 x0) (q1 : P1 w) (p2 : P2 x0) (q2 : P2 w)
  (d1 d2 : car Bfam x0) :
  existT (car Bfam) x0 d1 = existT (car Bfam) x0 d2 ->
  existT (car Bfam) w (m1 x0 w p1 q1 d1) = existT (car Bfam) w (m2 x0 w p2 q2 d2).
Proof.
  intros Hd.
  assert (Hrel : forall y (b1 : P1 y) (b2 : P2 y),
             RG ΓA (existT _ tt (existT _ y (box b1))) (existT _ tt (existT _ y (box b2)))).
  { intros y b1 b2. simpl. split; [exact Logic.I | split; [reflexivity | exact Logic.I]]. }
  exact (twin_transport ΓA TB _ _ _ _ (Hrel x0 p1 p2) (Hrel w q1 q2) d1 d2 Hd).
Qed.

End JDomain.
