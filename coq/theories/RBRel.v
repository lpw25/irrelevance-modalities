(** * Readback experiment: the readback as a relation

    [RTm C t T v] says that the raw term [t] may be read back as the
    Rocq value [v] of the Rocq type family [T], over the semantic context
    [C]; [RTy C A T] says that the raw type [A] may be read as [T].
    Rocq without axioms stands in for the base theory N: [eq] is its
    identity type and no UIP is assumed.

    The readback is a *relation*, not a function: a term may have
    several readings, and each occurrence of a subterm may be read
    differently. This is what per-occurrence instantiation of
    hypotheses needs ([notes/two-step.md], correction to E45): an
    exotic code passed to a hypothesis is read as whatever Rocq type
    the occurrence needs.

    This file covers the MLTT core. The typing rules of the fragment
    are *admissible* for the relation:
    - renaming ([RTm_ren]) and substitution ([RTm_subst]);
    - application at a substituted type ([RTm_app_inst]);
    - [J] at an instantiated motive ([RTm_J_inst]).

    Exotic formers are added in later files, each as an admissibility
    lemma for its rule. A rule that cannot be shown admissible is a
    problem for the readback. *)

From Coq Require Import Arith Lia.
From IGTT Require Import RBSyn.

Universe u0 u1 ut.
Constraint u0 < u1.
Constraint u1 < ut.

(** ** Universes of codes *)

Definition Ulv (l : lvl) : Type@{ut} :=
  match l with L0 => Type@{u0} | L1 => Type@{u1} end.

Definition El (l : lvl) : Ulv l -> Type@{ut} :=
  match l with L0 => fun X => X | L1 => fun X => X end.

Definition mkPi (l : lvl) : forall X : Ulv l, (El l X -> Ulv l) -> Ulv l :=
  match l with
  | L0 => fun X Y => forall x : X, Y x
  | L1 => fun X Y => forall x : X, Y x
  end.

Definition mkId (l : lvl) : forall X : Ulv l, El l X -> El l X -> Ulv l :=
  match l with
  | L0 => fun X a b => a = b
  | L1 => fun X a b => a = b
  end.

Definition mkBool (l : lvl) : Ulv l :=
  match l with L0 => bool | L1 => bool end.

Lemma El_mkBool l : El l (mkBool l) = bool.
Proof. destruct l; reflexivity. Defined.

Definition mkUnit (l : lvl) : Ulv l :=
  match l with L0 => unit | L1 => unit end.

Lemma El_mkPi l X Y : El l (mkPi l X Y) = forall x : El l X, El l (Y x).
Proof. destruct l; reflexivity. Defined.

Lemma El_mkId l X a b : El l (mkId l X a b) = (a = b).
Proof. destruct l; reflexivity. Defined.

(** [U0 : U1]: the code of the smaller universe. *)
Definition U0code : Ulv L1 := Type@{u0}.

Definition cast {A B : Type@{ut}} (H : A = B) (a : A) : B :=
  match H in _ = X return X with eq_refl => a end.

(** ** Semantic contexts

    The environments of a context, and the reading of each variable: its
    type family and its value, as functions of the environment. *)

Record SCtx := {
  SE : Type@{ut};
  SV : nat -> option {T : SE -> Type@{ut} & forall e, T e}
}.

(** A variable's reading: its type family and its value. *)
Definition sv {E : Type@{ut}} (T : E -> Type@{ut}) (p : forall e, T e) :
    {T : E -> Type@{ut} & forall e, T e} :=
  existT (fun T : E -> Type@{ut} => forall e, T e) T p.

Definition ext (C : SCtx) (A : SE C -> Type@{ut}) : SCtx :=
  {| SE := sigT A;
     SV := fun n =>
       match n with
       | 0 => Some (sv (fun e => A (projT1 e)) (fun e => projT2 e))
       | S n =>
           match SV C n with
           | Some (existT _ T p) => Some (sv (fun e => T (projT1 e)) (fun e => p (projT1 e)))
           | None => None
           end
       end |}.

Definition ext2 (C : SCtx) (A : SE C -> Type@{ut}) (B : SE (ext C A) -> Type@{ut}) : SCtx :=
  ext (ext C A) B.

(** ** The relation *)

Inductive RTy : forall C : SCtx, tm -> (SE C -> Type@{ut}) -> Type :=
| RTy_el C l A X :
    RTm C A (fun _ => Ulv l) X -> RTy C A (fun e => El l (X e))
| RTy_U C l : RTy C (tU l) (fun _ => Ulv l)
| RTy_pi C A B SA SB :
    RTy C A SA -> RTy (ext C SA) B SB ->
    RTy C (pi A B) (fun e => forall x : SA e, SB (existT _ e x))
| RTy_id C A a b SA va vb :
    RTy C A SA -> RTm C a SA va -> RTm C b SA vb ->
    RTy C (tid A a b) (fun e => va e = vb e)
| RTy_bool C : RTy C tbool (fun _ => bool)
| RTy_conv C A T T' :
    RTy C A T -> (forall e, T e = T' e) -> RTy C A T'

with RTm : forall C : SCtx, tm -> forall T : SE C -> Type@{ut}, (forall e, T e) -> Type :=
| RTm_var C n T p :
    SV C n = Some (sv T p) -> RTm C (var n) T p
| RTm_U0 C : RTm C (tU L0) (fun _ => Ulv L1) (fun _ => U0code)
| RTm_pi C l A B X Y :
    RTm C A (fun _ => Ulv l) X ->
    RTm (ext C (fun e => El l (X e))) B (fun _ => Ulv l) Y ->
    RTm C (pi A B) (fun _ => Ulv l) (fun e => mkPi l (X e) (fun x => Y (existT _ e x)))
| RTm_id C l A a b X va vb :
    RTm C A (fun _ => Ulv l) X ->
    RTm C a (fun e => El l (X e)) va -> RTm C b (fun e => El l (X e)) vb ->
    RTm C (tid A a b) (fun _ => Ulv l) (fun e => mkId l (X e) (va e) (vb e))
| RTm_bool C : RTm C tbool (fun _ => Ulv L0) (fun _ => (bool : Type@{u0}))
| RTm_lam C A b SA SB vb :
    RTy C A SA -> RTm (ext C SA) b SB vb ->
    RTm C (lam A b) (fun e => forall x : SA e, SB (existT _ e x))
        (fun e x => vb (existT _ e x))
| RTm_app C f a SA SB vf va :
    RTm C f (fun e => forall x : SA e, SB (existT _ e x)) vf ->
    RTm C a SA va ->
    RTm C (app f a) (fun e => SB (existT _ e (va e))) (fun e => vf e (va e))
| RTm_rfl C a SA va :
    RTm C a SA va -> RTm C (rfl a) (fun e => va e = va e) (fun e => eq_refl)
| RTm_J C A a Cm d b p SA va SC vd vb vp :
    RTy C A SA -> RTm C a SA va ->
    RTy (ext (ext C SA) (fun e' => va (projT1 e') = projT2 e')) Cm SC ->
    RTm C d (fun e => SC (existT _ (existT _ e (va e)) eq_refl)) vd ->
    RTm C b SA vb ->
    RTm C p (fun e => va e = vb e) vp ->
    RTm C (tJ A a Cm d b p)
        (fun e => SC (existT _ (existT _ e (vb e)) (vp e)))
        (fun e => match vp e as q in _ = y
                        return SC (existT _ (existT _ e y) q) with
                  | eq_refl => vd e end)
| RTm_true C : RTm C ttrue (fun _ => bool) (fun _ => true)
| RTm_false C : RTm C tfalse (fun _ => bool) (fun _ => false)
| RTm_if C Cm c t f SC vc vt vf :
    RTy (ext C (fun _ => bool)) Cm SC ->
    RTm C c (fun _ => bool) vc ->
    RTm C t (fun e => SC (existT _ e true)) vt ->
    RTm C f (fun e => SC (existT _ e false)) vf ->
    RTm C (tif Cm c t f) (fun e => SC (existT _ e (vc e)))
        (fun e => match vc e as z return SC (existT _ e z) with
                  | true => vt e | false => vf e end)
| RTm_conv C t T T' v (H : forall e, T e = T' e) :
    RTm C t T v -> RTm C t T' (fun e => cast (H e) (v e)).

Scheme RTy_mut := Induction for RTy Sort Type
with RTm_mut := Induction for RTm Sort Type.

(** ** Renaming *)

(** A renaming [r] from [C] to [D], over a map of environments [ρ] that
    goes the other way. *)
Definition RenM (C D : SCtx) (r : nat -> nat) (ρ : SE D -> SE C) : Type :=
  forall n T p, SV C n = Some (sv T p) ->
    SV D (r n) = Some (sv (fun d => T (ρ d)) (fun d => p (ρ d))).

Definition liftρ {C D : SCtx} (A : SE C -> Type@{ut}) (ρ : SE D -> SE C) :
    SE (ext D (fun d => A (ρ d))) -> SE (ext C A) :=
  fun d => existT _ (ρ (projT1 d)) (projT2 d).

Lemma sv_map {E E' : Type@{ut}} (ρ : E' -> E) (T T' : E -> Type@{ut})
    (p : forall e, T e) (p' : forall e, T' e) :
  Some (sv T p) = Some (sv T' p') ->
  Some (sv (fun d => T (ρ d)) (fun d => p (ρ d))) =
  Some (sv (fun d => T' (ρ d)) (fun d => p' (ρ d))).
Proof.
  intros H.
  apply (f_equal (fun o => match o with Some x => x | None => sv T p end)) in H.
  apply (f_equal (fun s : {T : E -> Type@{ut} & forall e, T e} =>
           Some (sv (fun d => projT1 s (ρ d)) (fun d => projT2 s (ρ d))))) in H.
  exact H.
Qed.

Lemma RenM_up C D r ρ (A : SE C -> Type@{ut}) :
  RenM C D r ρ -> RenM (ext C A) (ext D (fun d => A (ρ d))) (upr r) (liftρ A ρ).
Proof.
  intros H [|n] T p E; cbn in *.
  - exact (sv_map (liftρ A ρ) _ _ _ _ E).
  - destruct (SV C n) as [[T0 p0]|] eqn:En; [|discriminate].
    rewrite (H n T0 p0 En).
    exact (sv_map (liftρ A ρ) _ _ _ _ E).
Qed.

Lemma RenM_wk C A : RenM C (ext C A) S (@projT1 _ A).
Proof.
  intros n T p E; cbn. rewrite E. reflexivity.
Qed.

Combined Scheme RT_mut from RTy_mut, RTm_mut.

Ltac renup :=
  match goal with
  | |- RenM (ext ?C ?A) _ (upr ?r) (liftρ _ ?ρ) =>
      refine (RenM_up C _ r ρ A _); renup
  | |- RenM _ _ _ _ => assumption
  end.

Ltac ihs :=
  match goal with
  | IH : forall D r ρ, RenM ?C D r ρ -> RTy D (ren r ?A) _ |- RTy _ (ren ?r' ?A) _ =>
      refine (IH _ _ _ _); renup
  | IH : forall D r ρ, RenM ?C D r ρ -> RTm D (ren r ?A) _ _ |- RTm _ (ren ?r' ?A) _ _ =>
      refine (IH _ _ _ _); renup
  end.

Theorem RTm_ren :
  (forall C A T, RTy C A T ->
     forall D r ρ, RenM C D r ρ -> RTy D (ren r A) (fun d => T (ρ d))) *
  (forall C t T v, RTm C t T v ->
     forall D r ρ, RenM C D r ρ -> RTm D (ren r t) (fun d => T (ρ d)) (fun d => v (ρ d))).
Proof.
  apply RT_mut;
    (repeat match goal with
            | |- forall (D : SCtx) (r : nat -> nat) (ρ : SE D -> SE _), RenM _ D r ρ -> _ => fail 1
            | |- forall _, _ => intro
            end);
    intros D0 rr ρ0 Hr; cbn.
  - (* el *) refine (RTy_el _ l _ _ _); ihs.
  - exact (RTy_U D0 l).
  - refine (RTy_pi D0 _ _ (fun d => SA (ρ0 d)) (fun d => SB (liftρ SA ρ0 d)) _ _); ihs.
  - refine (RTy_id D0 _ _ _ _ _ _ _ _ _); ihs.
  - exact (RTy_bool D0).
  - refine (RTy_conv _ _ _ _ _ (fun d => e (ρ0 d))); ihs.
  - exact (RTm_var D0 (rr n) _ _ (Hr n T p e)).
  - exact (RTm_U0 D0).
  - refine (RTm_pi D0 l _ _ (fun d => X (ρ0 d)) (fun d => Y (liftρ _ ρ0 d)) _ _); ihs.
  - refine (RTm_id D0 l _ _ _ _ _ _ _ _ _); ihs.
  - exact (RTm_bool D0).
  - refine (RTm_lam D0 _ _ (fun d => SA (ρ0 d)) (fun d => SB (liftρ SA ρ0 d))
              (fun d => vb (liftρ SA ρ0 d)) _ _); ihs.
  - refine (RTm_app D0 _ _ (fun d => SA (ρ0 d)) (fun d => SB (liftρ SA ρ0 d))
              (fun d => vf (ρ0 d)) (fun d => va (ρ0 d)) _ _); ihs.
  - refine (RTm_rfl D0 _ _ _ _); ihs.
  - refine (RTm_J D0 _ _ _ _ _ _ (fun d => SA (ρ0 d)) (fun d => va (ρ0 d))
              (fun d => SC (liftρ (C := ext C SA)
                              (fun e' : SE (ext C SA) => va (projT1 e') = projT2 e')
                              (liftρ SA ρ0) d)) (fun d => vd (ρ0 d)) (fun d => vb (ρ0 d))
              (fun d => vp (ρ0 d)) _ _ _ _ _ _); ihs.
  - exact (RTm_true D0).
  - exact (RTm_false D0).
  - refine (RTm_if D0 _ _ _ _ (fun d => SC (liftρ (fun _ => bool) ρ0 d))
              (fun d => vc (ρ0 d)) (fun d => vt (ρ0 d)) (fun d => vf (ρ0 d)) _ _ _ _); ihs.
  - refine (RTm_conv D0 _ _ _ _ (fun d => H (ρ0 d)) _); ihs.
Qed.

Definition RTy_ren := fst RTm_ren.
Definition RTm_ren' := snd RTm_ren.

(** Weakening by one variable. *)
Lemma RTm_wk C A t T v :
  RTm C t T v -> RTm (ext C A) (wk t) (fun e => T (projT1 e)) (fun e => v (projT1 e)).
Proof. intros H. exact (RTm_ren' _ _ _ _ H _ _ _ (RenM_wk C A)). Qed.

Lemma RTy_wk C A B T :
  RTy C B T -> RTy (ext C A) (wk B) (fun e => T (projT1 e)).
Proof. intros H. exact (RTy_ren _ _ _ H _ _ _ (RenM_wk C A)). Qed.

(** ** Substitution *)

(** A substitution [σ] from [C] to [D], over a map of environments [ρ]:
    each variable of [C] is sent to a term that reads back, in [D], as
    that variable's reading along [ρ]. *)
Definition SubM (C D : SCtx) (σ : nat -> tm) (ρ : SE D -> SE C) : Type :=
  forall n T p, SV C n = Some (sv T p) ->
    RTm D (σ n) (fun d => T (ρ d)) (fun d => p (ρ d)).

Lemma RTm_sv_rew {C D : SCtx} (ρ : SE D -> SE C) t T p T' p' :
  Some (sv T p) = Some (sv T' p') ->
  RTm D t (fun d => T (ρ d)) (fun d => p (ρ d)) ->
  RTm D t (fun d => T' (ρ d)) (fun d => p' (ρ d)).
Proof.
  intros H X.
  apply (f_equal (fun o => match o with Some x => x | None => sv T p end)) in H.
  exact (eq_rect (sv T p)
           (fun s : {T : SE C -> Type@{ut} & forall e, T e} =>
              RTm D t (fun d => projT1 s (ρ d)) (fun d => projT2 s (ρ d))) X _ H).
Qed.

Lemma SubM_up C D σ ρ (A : SE C -> Type@{ut}) :
  SubM C D σ ρ -> SubM (ext C A) (ext D (fun d => A (ρ d))) (ups σ) (liftρ A ρ).
Proof.
  intros H [|n] T p E; cbn in *.
  - refine (RTm_sv_rew (C := ext C A) (liftρ A ρ) _ _ _ _ _ E _).
    exact (RTm_var (ext D (fun d => A (ρ d))) 0 _ _ eq_refl).
  - destruct (SV C n) as [[T0 p0]|] eqn:En; [|discriminate].
    refine (RTm_sv_rew (C := ext C A) (liftρ A ρ) _ _ _ _ _ E _).
    exact (RTm_wk D (fun d => A (ρ d)) _ _ _ (H n T0 p0 En)).
Qed.

Ltac subup :=
  match goal with
  | |- SubM (ext ?C ?A) _ (ups ?σ) (liftρ _ ?ρ) =>
      refine (SubM_up C _ σ ρ A _); subup
  | |- SubM _ _ _ _ => assumption
  end.

Ltac ihs_sub :=
  match goal with
  | IH : forall D σ ρ, SubM ?C D σ ρ -> RTy D (subst σ ?A) _ |- RTy _ (subst ?s' ?A) _ =>
      refine (IH _ _ _ _); subup
  | IH : forall D σ ρ, SubM ?C D σ ρ -> RTm D (subst σ ?A) _ _ |- RTm _ (subst ?s' ?A) _ _ =>
      refine (IH _ _ _ _); subup
  end.

Theorem RTm_subst :
  (forall C A T, RTy C A T ->
     forall D σ ρ, SubM C D σ ρ -> RTy D (subst σ A) (fun d => T (ρ d))) *
  (forall C t T v, RTm C t T v ->
     forall D σ ρ, SubM C D σ ρ -> RTm D (subst σ t) (fun d => T (ρ d)) (fun d => v (ρ d))).
Proof.
  apply RT_mut;
    (repeat match goal with
            | |- forall (D : SCtx) (σ : nat -> tm) (ρ : SE D -> SE _), SubM _ D σ ρ -> _ => fail 1
            | |- forall _, _ => intro
            end);
    intros D0 ss ρ0 Hs; cbn.
  - refine (RTy_el _ l _ _ _); ihs_sub.
  - exact (RTy_U D0 l).
  - refine (RTy_pi D0 _ _ (fun d => SA (ρ0 d)) (fun d => SB (liftρ SA ρ0 d)) _ _); ihs_sub.
  - refine (RTy_id D0 _ _ _ _ _ _ _ _ _); ihs_sub.
  - exact (RTy_bool D0).
  - refine (RTy_conv _ _ _ _ _ (fun d => e (ρ0 d))); ihs_sub.
  - exact (Hs n T p e).
  - exact (RTm_U0 D0).
  - refine (RTm_pi D0 l _ _ (fun d => X (ρ0 d)) (fun d => Y (liftρ _ ρ0 d)) _ _); ihs_sub.
  - refine (RTm_id D0 l _ _ _ _ _ _ _ _ _); ihs_sub.
  - exact (RTm_bool D0).
  - refine (RTm_lam D0 _ _ (fun d => SA (ρ0 d)) (fun d => SB (liftρ SA ρ0 d))
              (fun d => vb (liftρ SA ρ0 d)) _ _); ihs_sub.
  - refine (RTm_app D0 _ _ (fun d => SA (ρ0 d)) (fun d => SB (liftρ SA ρ0 d))
              (fun d => vf (ρ0 d)) (fun d => va (ρ0 d)) _ _); ihs_sub.
  - refine (RTm_rfl D0 _ _ _ _); ihs_sub.
  - refine (RTm_J D0 _ _ _ _ _ _ (fun d => SA (ρ0 d)) (fun d => va (ρ0 d))
              (fun d => SC (liftρ (C := ext C SA)
                              (fun e' : SE (ext C SA) => va (projT1 e') = projT2 e')
                              (liftρ SA ρ0) d))
              (fun d => vd (ρ0 d)) (fun d => vb (ρ0 d))
              (fun d => vp (ρ0 d)) _ _ _ _ _ _); ihs_sub.
  - exact (RTm_true D0).
  - exact (RTm_false D0).
  - refine (RTm_if D0 _ _ _ _ (fun d => SC (liftρ (fun _ => bool) ρ0 d))
              (fun d => vc (ρ0 d)) (fun d => vt (ρ0 d)) (fun d => vf (ρ0 d)) _ _ _ _); ihs_sub.
  - refine (RTm_conv D0 _ _ _ _ (fun d => H (ρ0 d)) _); ihs_sub.
Qed.

Definition RTy_subst := fst RTm_subst.
Definition RTm_subst' := snd RTm_subst.

(** The identity substitution, extended by one term. *)
Lemma SubM_inst1 C (A : SE C -> Type@{ut}) a va :
  RTm C a A va ->
  SubM (ext C A) C (scons a var) (fun e => existT _ e (va e)).
Proof.
  intros Ha [|n] T p E; cbn in *.
  - refine (RTm_sv_rew (C := ext C A) (fun e => existT _ e (va e)) _ _ _ _ _ E _).
    exact Ha.
  - destruct (SV C n) as [[T0 p0]|] eqn:En; [|discriminate].
    refine (RTm_sv_rew (C := ext C A) (fun e => existT _ e (va e)) _ _ _ _ _ E _).
    exact (RTm_var C n _ _ En).
Qed.

(** Application at a substituted type: the type of [f a] is [B[a/0]],
    read at the value of [a]. *)
Lemma RTy_inst1 C a B SA SB va :
  RTy (ext C SA) B SB -> RTm C a SA va ->
  RTy C (inst1 B a) (fun e => SB (existT _ e (va e))).
Proof.
  intros HB Ha. exact (RTy_subst _ _ _ HB _ _ _ (SubM_inst1 C SA a va Ha)).
Qed.
