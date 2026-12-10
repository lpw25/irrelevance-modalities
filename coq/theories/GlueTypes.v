(** * Glue types: the standard links of the crisp readback

    A shallow check of [notes/crisp-readback.md] §1, §3 and §5.

    A glue type has:
    - a standard reading [S];
    - a type of glue points [G], with [SProp] validity [dp];
    - [unl], the standard value of a valid point;
    - [lft], the canonical valid point over a standard value;
    - an [L]-algebra structure [alg];
    - value parts [V] of raw paths, with [SProp] validity [vv], and
      their own algebra structures;
    - [Phi], from a valid value part to equal standard values;
    - [Psi], from equal standard values to a valid value part.

    A raw path is either a partial identity or a value part ([R]); the
    value part of an identity is derived from it ([Vof]).

    The record is closed under data types, propositions and
    non-dependent function types ([Arr]). At function types the glue is
    a function on glue points together with an action on raw paths.
    Validity is "preserves valid points and valid paths".
    - [Psi] at [Arr] is where junk-different, standard-equal arguments
      get a raw path: it goes through [Phi] at the codomain.
    - [app_FL] is the application case of the fundamental lemma:
      [unl (ap F a) = unl F (unl a)] for valid [F] and [a]. It uses
      [F]'s raw action on [Psi]. This is the respect that E30 and E39
      needed, now taken from [F]'s own glue.

    Function extensionality is the only axiom. *)

From Coq Require Import FunctionalExtensionality.
From IGTT Require Import PartialShadows.
Set Universe Polymorphism.

Inductive sFalse : SProp := .
Record sand (A B : SProp) : SProp := sandi { sfst : A; ssnd : B }.
Arguments sandi {A B}. Arguments sfst {A B}. Arguments ssnd {A B}.

Record GTy := {
  S : Type;
  G : Type;
  dp : G -> SProp;
  unl : forall w, dp w -> S;
  alg : forall D : SProp, (D -> G) -> G;
  dp_alg : forall D k (d : D), dp (k d) -> dp (alg D k);
  unl_alg : forall D k (d : D) (e : dp (k d)),
      unl (alg D k) (dp_alg D k d e) = unl (k d) e;
  V : G -> G -> Type;
  vv : forall w w', V w w' -> SProp;
  algV : forall w w' (D : SProp), (D -> V w w') -> V w w';
  vv_algV : forall w w' D k (d : D), vv w w' (k d) -> vv w w' (algV w w' D k);
  algVV : forall (D D' : SProp) (k : D -> G) (k' : D' -> G),
      (forall d d', V (k d) (k' d')) -> V (alg D k) (alg D' k');
  vv_algVV : forall D D' k k' f (d : D) (d' : D'),
      vv _ _ (f d d') -> vv _ _ (algVV D D' k k' f);
  idV : forall w, V w w;
  vv_idV : forall w, vv w w (idV w);
  lft : S -> G;
  lft_d : forall x, dp (lft x);
  unl_lft : forall x d, unl (lft x) d = x;
  Phi : forall w w' (p : V w w') dw dw', vv w w' p -> unl w dw = unl w' dw';
  Psi : forall w w' dw dw', unl w dw = unl w' dw' -> V w w';
  Psi_v : forall w w' dw dw' e, vv w w' (Psi w w' dw dw' e)
}.
Arguments S : clear implicits. Arguments G : clear implicits.
Arguments dp {_}. Arguments unl {_}. Arguments alg {_}. Arguments V {_}.
Arguments vv {_ _ _}. Arguments algV {_ _ _}. Arguments algVV {_}.
Arguments idV {_}. Arguments vv_idV {_}.
Arguments lft {_}. Arguments lft_d {_}. Arguments unl_lft {_}.
Arguments Phi {_ _ _}. Arguments Psi {_ _ _}. Arguments Psi_v {_ _ _}.

(** Raw paths: either a partial identity or a value part. The value
    part of an identity is derived from it ([Vof]), so the two never
    disagree. *)
Definition R (A : GTy) (w w' : G A) : Type := (L (w = w') + V w w')%type.
Definition rR {A : GTy} (w : G A) : R A w w := inl (now eq_refl).

Definition vvR {A : GTy} {w w'} (r : R A w w') : SProp :=
  match r with inl l => def l | inr v => vv v end.

Definition Vof {A : GTy} {w w'} (r : R A w w') : V w w' :=
  match r with
  | inl l => algV (def l) (fun h => eq_rect w (fun x => V w x) (idV w) w' (val l h))
  | inr v => v
  end.

Lemma vv_Vof {A : GTy} {w w'} (r : R A w w') : vvR r -> vv (Vof r).
Proof.
  destruct r as [l | v]; simpl.
  - intros h. apply (vv_algV _ _ _ _ _ h). destruct (val l h). apply vv_idV.
  - exact (fun h => h).
Qed.

Definition PhiR {A : GTy} {w w'} (r : R A w w') dw dw' (h : vvR r) :
    unl w dw = unl w' dw' :=
  Phi (Vof r) dw dw' (vv_Vof r h).

(** ** Data types *)

Section Data.
  Variable X : Type.
  Definition dalg (D : SProp) (k : D -> L X) : L X :=
    later (sdep D (fun d => def (k d))) (fun p => val (k (s1 p)) (s2 p)).
  Definition dV (w w' : L X) : Type := L (forall d d', val w d = val w' d').
  Definition dalgVV (D D' : SProp) (k : D -> L X) (k' : D' -> L X)
      (f : forall d d', dV (k d) (k' d')) : dV (dalg D k) (dalg D' k') :=
    @later (forall d d', val (dalg D k) d = val (dalg D' k') d')
      (sdep D (fun d => sdep D' (fun d' => def (f d d'))))
      (fun q p p' => val (f (s1 q) (s1 (s2 q))) (s2 (s2 q)) (s2 p) (s2 p')).
End Data.

Definition Data (X : Type) : GTy :=
  {| S := X; G := L X; dp := def; unl := val;
     alg := dalg X;
     dp_alg := fun D k d e => sdepi d e;
     unl_alg := fun D k d e => eq_refl;
     V := dV X;
     vv := fun w w' p => def p;
     algV := fun w w' D k => later (sdep D (fun d => def (k d)))
                                   (fun p => val (k (s1 p)) (s2 p));
     vv_algV := fun w w' D k d e => sdepi d e;
     algVV := dalgVV X;
     vv_algVV := fun D D' k k' f d d' e => sdepi d (sdepi d' e);
     idV := fun w => now (fun d d' => eq_refl);
     vv_idV := fun w => stt;
     lft := now;
     lft_d := fun x => stt;
     unl_lft := fun x d => eq_refl;
     Phi := fun w w' p dw dw' v => val p v dw dw';
     Psi := fun w w' dw dw' e => now (fun d d' => e);
     Psi_v := fun w w' dw dw' e => stt
  |}.

(** ** Propositions: glue [unit], validity the proposition itself. *)

Definition Prp (Q : SProp) : GTy :=
  {| S := Box Q; G := unit; dp := fun _ => Q; unl := fun _ q => box q;
     alg := fun _ _ => tt;
     dp_alg := fun D k d e => e;
     unl_alg := fun D k d e => eq_refl;
     V := fun _ _ => unit; vv := fun _ _ _ => sUnit;
     algV := fun _ _ _ _ => tt;
     vv_algV := fun _ _ _ _ _ _ => stt;
     algVV := fun _ _ _ _ _ => tt;
     vv_algVV := fun _ _ _ _ _ _ _ _ => stt;
     idV := fun _ => tt;
     vv_idV := fun _ => stt;
     lft := fun _ => tt;
     lft_d := fun x => match x with box q => q end;
     unl_lft := fun x d => match x with box q => eq_refl end;
     Phi := fun _ _ _ _ _ _ => eq_refl;
     Psi := fun _ _ _ _ _ => tt;
     Psi_v := fun _ _ _ _ _ => stt
  |}.

(** ** Non-dependent function types *)

Section Arr.
  Variables A B : GTy.

  (** Function glue: a map on glue points and a raw path action. *)
  Record GArr := {
    ap : G A -> G B;
    apR : forall w w', R A w w' -> R B (ap w) (ap w')
  }.

  (** Validity: preserves valid points and valid paths. Path validity
      at an ordinary type looks at the value part only. *)
  Record dArr (g : GArr) : SProp := {
    dpt : forall w, dp w -> dp (ap g w);
    dpath : forall w w' (r : R A w w'), dp w -> dp w' ->
            vvR r -> vvR (apR g w w' r)
  }.

  Definition unlArr (g : GArr) (d : dArr g) : S A -> S B :=
    fun y => unl (ap g (lft y)) (dpt g d (lft y) (lft_d y)).

  Definition VArr (g g' : GArr) : Type := forall w, R B (ap g w) (ap g' w).
  Definition vvArr g g' (p : VArr g g') : SProp :=
    forall w, dp w -> vvR (p w).

  Definition algArr (D : SProp) (k : D -> GArr) : GArr :=
    {| ap := fun w => alg D (fun d => ap (k d) w);
       apR := fun w w' r =>
         inr (algVV D D (fun d => ap (k d) w) (fun d => ap (k d) w')
                (fun d d' => Vof (apR (k d) w w' r))) |}.

  (** [lift]: at a valid argument, the lift of the standard image; on
      raw paths, [Psi] at the codomain, guarded by validity. *)
  Definition lftArr (h : S A -> S B) : GArr :=
    {| ap := fun w => alg (dp w) (fun d => lft (h (unl w d)));
       apR := fun w w' r =>
         inr (algVV (dp w) (dp w') (fun d => lft (h (unl w d)))
                (fun d' => lft (h (unl w' d'))) (fun d d' =>
            algV (vvR r) (fun t =>
              Psi (lft_d _) (lft_d _)
                (eq_trans (unl_lft _ _)
                  (eq_trans (f_equal h (PhiR r d d' t))
                            (eq_sym (unl_lft _ _))))))) |}.

  (** [Psi] at [Arr]: for each valid [w], compare [ap g w] and [ap g' w]
      through the lift of [unl w], using [Phi] at [B] on [g]'s and
      [g']'s raw actions along [Psi] at [A]. *)
  Definition psi_pt (g g' : GArr) (dg : dArr g) (dg' : dArr g')
      (e : unlArr g dg = unlArr g' dg') (w : G A) (dw : dp w) :
      unl (ap g w) (dpt g dg w dw) = unl (ap g' w) (dpt g' dg' w dw).
  Proof.
    pose (y := unl w dw).
    assert (pA : unl w dw = unl (lft y) (lft_d y)) by (exact (eq_sym (unl_lft _ _))).
    pose (rA := inr (Psi dw (lft_d y) pA) : R A w (lft y)).
    pose (rA' := inr (Psi (lft_d y) dw (eq_sym pA)) : R A (lft y) w).
    refine (eq_trans (PhiR (apR g w (lft y) rA) _ _
                       (dpath g dg w (lft y) rA dw (lft_d y) (Psi_v _ _ _))) _).
    refine (eq_trans (f_equal (fun f => f y) e) _).
    exact (PhiR (apR g' (lft y) w rA') _ _
             (dpath g' dg' (lft y) w rA' (lft_d y) dw (Psi_v _ _ _))).
  Defined.

  Definition dArr_alg (D : SProp) (k : D -> GArr) (d : D) (e : dArr (k d)) :
      dArr (algArr D k).
  Proof.
    constructor.
    - intros w dw. exact (dp_alg _ D _ d (dpt _ e w dw)).
    - intros w w' r dw dw' v.
      exact (vv_algVV _ D D _ _ _ d d (vv_Vof _ (dpath _ e w w' r dw dw' v))).
  Qed.

  Lemma unlArr_alg D k d e :
    unlArr (algArr D k) (dArr_alg D k d e) = unlArr (k d) e.
  Proof.
    unfold unlArr. apply functional_extensionality. intros y.
    exact (unl_alg B D (fun d => ap (k d) (lft y)) d _).
  Qed.

  Definition algVArr (g g' : GArr) (D : SProp) (k : D -> VArr g g') : VArr g g' :=
    fun w => inr (algV D (fun d => Vof (k d w))).

  Lemma vv_algVArr g g' D k (d : D) :
    vvArr g g' (k d) -> vvArr g g' (algVArr g g' D k).
  Proof. intros v w dw. exact (vv_algV _ _ _ D _ d (vv_Vof _ (v w dw))). Qed.

  Definition algVVArr (D D' : SProp) (k : D -> GArr) (k' : D' -> GArr)
      (f : forall d d', VArr (k d) (k' d')) : VArr (algArr D k) (algArr D' k') :=
    fun w => inr (algVV D D' (fun d => ap (k d) w) (fun d' => ap (k' d') w)
                (fun d d' => Vof (f d d' w))).

  Lemma vv_algVVArr D D' k k' f (d : D) (d' : D') :
    vvArr _ _ (f d d') -> vvArr _ _ (algVVArr D D' k k' f).
  Proof. intros v w dw. exact (vv_algVV _ D D' _ _ _ d d' (vv_Vof _ (v w dw))). Qed.

  Lemma lftArr_d (h : S A -> S B) : dArr (lftArr h).
  Proof.
    constructor.
    - intros w dw. exact (dp_alg _ _ (fun d => lft (h (unl w d))) dw (lft_d _)).
    - intros w w' r dw dw' v. simpl.
      exact (vv_algVV _ _ _ _ _ _ dw dw'
               (vv_algV _ _ _ _ _ v (Psi_v _ _ _))).
  Qed.

  Lemma unlArr_lft (h : S A -> S B) (d : dArr (lftArr h)) : unlArr (lftArr h) d = h.
  Proof.
    unfold unlArr. apply functional_extensionality. intros y. simpl.
    refine (eq_trans (unl_alg _ _ (fun d => lft (h (unl (lft y) d))) (lft_d y) (lft_d _)) _).
    refine (eq_trans (unl_lft _ _) _).
    exact (f_equal h (unl_lft _ _)).
  Qed.

  Lemma PhiArr (g g' : GArr) (p : VArr g g') (dg : dArr g) (dg' : dArr g') :
    vvArr g g' p -> unlArr g dg = unlArr g' dg'.
  Proof.
    intros v. apply functional_extensionality. intros y.
    exact (PhiR (p (lft y)) _ _ (v (lft y) (lft_d y))).
  Qed.

  Definition PsiArr (g g' : GArr) (dg : dArr g) (dg' : dArr g')
      (e : unlArr g dg = unlArr g' dg') : VArr g g' :=
    fun w => inr (algV (dp w) (fun dw => Psi _ _ (psi_pt g g' dg dg' e w dw))).

  Lemma PsiArr_v g g' dg dg' e : vvArr g g' (PsiArr g g' dg dg' e).
  Proof. intros w dw. exact (vv_algV _ _ _ _ _ dw (Psi_v _ _ _)). Qed.

  Definition Arr : GTy :=
    {| S := S A -> S B; G := GArr; dp := dArr; unl := unlArr;
       alg := algArr; dp_alg := dArr_alg; unl_alg := unlArr_alg;
       V := VArr; vv := vvArr;
       algV := algVArr; vv_algV := vv_algVArr;
       algVV := algVVArr; vv_algVV := vv_algVVArr;
       idV := fun g w => rR (ap g w); vv_idV := fun g w dw => stt;
       lft := lftArr; lft_d := lftArr_d; unl_lft := unlArr_lft;
       Phi := PhiArr; Psi := PsiArr; Psi_v := PsiArr_v |}.

  (** The application case of the fundamental lemma. For a valid
      function glue [F] and a valid argument [a], the standard value of
      [ap F a] is [unl F] at [unl a]. Junk in [a] is crossed by [F]'s
      own raw action on [Psi]. *)
  Lemma app_FL (F : GArr) (dF : dArr F) (a : G A) (da : dp a) :
    unl (ap F a) (dpt F dF a da) = unlArr F dF (unl a da).
  Proof.
    pose (y := unl a da).
    pose (rA := inr (Psi da (lft_d y) (eq_sym (unl_lft y (lft_d y)))) : R A a (lft y)).
    exact (PhiR (apR F a (lft y) rA) _ _
             (dpath F dF a (lft y) rA da (lft_d y) (Psi_v _ _ _))).
  Qed.
End Arr.

(** ** E39's junk example in the generic setting

    [B := 𝟎 → Bool]: the glues of [λx. true] and [λx. false] differ, both
    are valid, their standard values agree, and [Psi] gives a valid raw
    path between them. A valid [F : B → U]-like function must act on it
    by a valid path ([app_FL] uses exactly this). *)
Section Junk.
  Definition B0 : GTy := Arr (Prp sFalse) (Data bool).

  Definition cst (b : bool) : G B0 :=
    Build_GArr (Prp sFalse) (Data bool) (fun _ => now b)
      (fun w _ _ => @rR (Data bool) (now b)).

  Lemma cst_valid b : dp (cst b).
  Proof. constructor; intros; exact stt. Qed.

  Lemma cst_ne : cst true = cst false -> False.
  Proof.
    intros e. pose proof (f_equal (fun g => ap (Prp sFalse) (Data bool) g tt) e) as e'.
    simpl in e'. discriminate e'.
  Qed.

  Lemma cst_std : unl (cst true) (cst_valid true) = unl (cst false) (cst_valid false).
  Proof.
    apply functional_extensionality. intros [q]. destruct q.
  Qed.

  Definition cst_path : V (cst true) (cst false) :=
    Psi (cst_valid true) (cst_valid false) cst_std.
  Lemma cst_path_valid : vv cst_path.
  Proof. apply Psi_v. Qed.
End Junk.
