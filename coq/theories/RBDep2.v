(** * Dependent readback with guarded shapes: closed constants in context

    [notes/two-step.md] E69. As [RBDep], with one change: shapes form an
    inductive type with three constructors:
    - [sLift f]: an ordinary value, guarded by the environment's validity;
    - [sStr p]: a structured shape;
    - [sGd D k]: a guarded shape, defined when [D] holds. Its validity
      *carries* the [d : D], and its bridge evaluates [k] at that [d],
      judgementally. The guard is never abstracted in a type.

    This lets a lifted value move to a smaller context ([cvC]): a value
    guarded by [EV ρ] becomes [sGd (EV ρ) …] in the closed context. So a
    *closed* opaque constant applies to arguments in any context
    ([appC], with result type [substC]). [El] is defined over guarded
    universe shapes, with element validity carrying the guard.

    [example_E63]: a closed opaque type family [u : A → U], a closed
    opaque higher-order [w : (Π(x : A). El(u x)) → Bool], and any body
    [t : El(u x)] in context [x : A]. Then [w (λ x. t)] reads back, with
    coherence.

    Function extensionality is a section hypothesis. No axioms. *)

From IGTT Require Import RBRel RBMod RBRawU RBPar.
Import EqNotations.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Primitive Projections.

Section Dep2.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.
(** Function extensionality over strict propositions, as [N] has it. *)
Hypothesis sfext : forall (X : SProp) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

Record SCtx := {
  Env : Type;
  EV : Env -> SProp;
  OE : Type;
  std : forall r, EV r -> OE
}.
Arguments EV {s} _. Arguments std {s} _ _.

Record STy (G : SCtx) := {
  P0 : Env G -> Type;
  V0 : forall r, P0 r -> SProp;
  To : OE G -> Type;
  ost0 : forall r (vr : EV r) (p : P0 r), V0 r p -> To (std r vr)
}.
Arguments P0 {G} _ _. Arguments V0 {G} _ {r} _. Arguments To {G} _ _.
Arguments ost0 {G} _ {r} vr p _.

Inductive Sh {G} (A : STy G) (r : Env G) : Type :=
| sLift (f : forall vr : EV r, To A (std r vr))
| sStr (p : P0 A r)
| sGd (D : SProp) (k : D -> Sh A r).
Arguments sLift {G A r} f. Arguments sStr {G A r} p. Arguments sGd {G A r} D k.

Fixpoint SV {G} {A : STy G} {r} (s : Sh A r) : SProp :=
  match s with
  | sLift _ => sUnit
  | sStr p => V0 A p
  | sGd D k => sAnd D (fun d => SV (k d))
  end.

Fixpoint ost {G} {A : STy G} {r} (vr : EV r) (s : Sh A r) : SV s -> To A (std r vr) :=
  match s return SV s -> _ with
  | sLift f => fun _ => f vr
  | sStr p => ost0 A vr p
  | sGd D k => fun v => ost vr (k (sfst v)) (ssnd v)
  end.

Definition ol {G} {A : STy G} {r} (vr : EV r) (x : To A (std r vr)) : Sh A r :=
  sLift (fun _ => x).

Record STm {G} (A : STy G) := {
  sh : forall r, Sh A r;
  shV : forall r (vr : EV r), SV (sh r);
  ord : forall o, To A o;
  coh : forall r (vr : EV r), ost vr (sh r) (shV r vr) = ord (std r vr)
}.
Arguments sh {G A} _ _. Arguments shV {G A} _ _ _. Arguments ord {G A} _ _.
Arguments coh {G A} _ _ _.

Definition ext (G : SCtx) (A : STy G) : SCtx :=
  {| Env := {r : Env G & Sh A r};
     EV := fun e => sAnd (EV (projT1 e)) (fun vr => SV (projT2 e));
     OE := {o : OE G & To A o};
     std := fun e v => existT _ (std (projT1 e) (sfst v)) (ost (sfst v) (projT2 e) (ssnd v)) |}.

Definition pairE {G} (A : STy G) (r : Env G) (s : Sh A r) : Env (ext G A) := existT _ r s.

(** ** Π *)

Definition PiP0 {G} (A : STy G) (B : STy (ext G A)) (r : Env G) : Type :=
  {h : forall s : Sh A r, Sh B (pairE A r s) &
   forall (vr : EV r) (s : Sh A r) (vs : SV s),
     Lq (forall (v1 : SV (h s)) (v2 : SV (h (ol vr (ost vr s vs)))),
           ost (r := pairE A r s) (sand vr vs) (h s) v1
           = ost (r := pairE A r (ol vr (ost vr s vs))) (sand vr stt)
                 (h (ol vr (ost vr s vs))) v2)}.

Definition Pi {G} (A : STy G) (B : STy (ext G A)) : STy G :=
  {| P0 := PiP0 A B;
     V0 := fun r h => sAnd (forall (vr : EV r) s, SV s -> SV (projT1 h s))
                           (fun _ => forall vr s vs, lqD (projT2 h vr s vs));
     To := fun o => forall x : To A o, To B (existT _ o x);
     ost0 := fun r vr h v x =>
       ost (r := pairE A r (ol vr x)) (sand vr stt) (projT1 h (ol vr x))
           (sfst v vr (ol vr x) stt) |}.

Fixpoint appS {G} {A : STy G} {B : STy (ext G A)} {r} (F : Sh (Pi A B) r) (s : Sh A r) :
    Sh B (pairE A r s) :=
  match F with
  | sLift g => sLift (fun v : EV (s := ext G A) (pairE A r s) => g (sfst v) (ost (sfst v) s (ssnd v)))
  | sStr h => projT1 h s
  | sGd D k => sGd D (fun d => appS (k d) s)
  end.

Fixpoint appS_V {G} {A : STy G} {B : STy (ext G A)} {r} (vr : EV r)
    (F : Sh (Pi A B) r) (s : Sh A r) (vs : SV s) {struct F} : SV F -> SV (appS F s) :=
  match F return SV F -> SV (appS F s) with
  | sLift g => fun _ => stt
  | sStr h => fun vF => sfst vF vr s vs
  | sGd D k => fun vF => sand (sfst vF) (appS_V vr (k (sfst vF)) s vs (ssnd vF))
  end.

(** The bridge of an application, for a function shape with a known
    bridge. *)
Lemma appS_ost {G} {A : STy G} {B : STy (ext G A)} {r} (vr : EV r) (F : Sh (Pi A B) r)
    (vF : SV F) (s : Sh A r) (vs : SV s) (g : To (Pi A B) (std r vr)) :
  ost vr F vF = g ->
  forall v, ost (r := pairE A r s) (sand vr vs) (appS F s) v = g (ost vr s vs).
Proof.
  induction F as [g' | h | D k IH]; intros Hf v; cbn in *.
  - rewrite <- Hf. reflexivity.
  - refine (eq_trans (lqval (projT2 h vr s vs) (ssnd vF vr s vs) v
                     (sfst vF vr (ol vr (ost vr s vs)) stt)) _).
    exact (f_equal (fun k => k (ost vr s vs)) Hf).
  - exact (IH (sfst vF) (ssnd vF) Hf (ssnd v)).
Qed.

Definition lamResp {G} (A : STy G) (B : STy (ext G A)) (t : STm B) (r : Env G) :
  forall (vr : EV r) (s : Sh A r) (vs : SV s),
    Lq (forall (v1 : SV (sh t (pairE A r s)))
               (v2 : SV (sh t (pairE A r (ol vr (ost vr s vs))))),
          ost (r := pairE A r s) (sand vr vs) (sh t (pairE A r s)) v1
          = ost (r := pairE A r (ol vr (ost vr s vs))) (sand vr stt)
                (sh t (pairE A r (ol vr (ost vr s vs)))) v2).
Proof.
  intros vr s vs. refine (lq sUnit _). intros _ v1 v2.
  exact (eq_trans (coh t (pairE A r s) (sand vr vs))
                  (eq_sym (coh t (pairE A r (ol vr (ost vr s vs))) (sand vr stt)))).
Defined.

Definition lamSh {G} (A : STy G) (B : STy (ext G A)) (t : STm B) (r : Env G) : Sh (Pi A B) r :=
  @sStr G (Pi A B) r (existT _ (fun s => sh t (pairE A r s)) (lamResp A B t r) : PiP0 A B r).

Lemma lamSh_V {G} (A : STy G) (B : STy (ext G A)) (t : STm B) r (vr : EV r) :
  SV (lamSh A B t r).
Proof.
  cbn. apply sand.
  - intros vr' s vs. exact (shV t (pairE A r s) (sand vr' vs)).
  - intros vr' s vs. exact stt.
Qed.

Definition lam {G} (A : STy G) (B : STy (ext G A)) (t : STm B) : STm (Pi A B).
Proof.
  refine {| sh := lamSh A B t; shV := lamSh_V A B t; ord := fun o x => ord t (existT _ o x) |}.
  intros r vr. apply fext. intros x. exact (coh t (pairE A r (ol vr x)) (sand vr stt)).
Defined.

(** ** Substitution of the last variable, for [app] in one context *)

Lemma apD_rew {X : Type} (P : X -> Type) (g : forall x, P x) {x y : X} (e : x = y) :
  rew [P] e in g x = g y.
Proof. destruct e. reflexivity. Qed.

Definition substTy {G} (A : STy G) (B : STy (ext G A)) (a : STm A) : STy G :=
  {| P0 := fun r => P0 B (pairE A r (sh a r));
     V0 := fun r p => V0 B p;
     To := fun o => To B (existT _ o (ord a o));
     ost0 := fun r vr p v =>
       rew [fun x => To B (existT _ (std r vr) x)] coh a r vr in
         ost0 B (r := pairE A r (sh a r)) (sand vr (shV a r vr)) p v |}.

Fixpoint convSub {G} {A : STy G} {B : STy (ext G A)} (a : STm A) r
    (s : Sh B (pairE A r (sh a r))) : Sh (substTy A B a) r :=
  match s with
  | sLift f => @sLift G (substTy A B a) r (fun vr => rew [fun x => To B (existT _ (std r vr) x)] coh a r vr in
                                  f (sand vr (shV a r vr)))
  | sStr p => @sStr G (substTy A B a) r p
  | sGd D k => sGd D (fun d => convSub a r (k d))
  end.

Fixpoint convSub_V {G} {A : STy G} {B : STy (ext G A)} (a : STm A) r
    (s : Sh B (pairE A r (sh a r))) : SV s -> SV (convSub a r s) :=
  match s return SV s -> SV (convSub a r s) with
  | sLift _ => fun v => v
  | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (convSub_V a r (k (sfst v)) (ssnd v))
  end.

Lemma convSub_ost {G} {A : STy G} {B : STy (ext G A)} (a : STm A) r (vr : EV r)
    (s : Sh B (pairE A r (sh a r))) (vs : SV s) :
  ost vr (convSub a r s) (convSub_V a r s vs)
  = rew [fun x => To B (existT _ (std r vr) x)] coh a r vr in
      ost (r := pairE A r (sh a r)) (sand vr (shV a r vr)) s vs.
Proof. induction s as [f | p | D k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.

Definition app {G} (A : STy G) (B : STy (ext G A)) (f : STm (Pi A B)) (a : STm A) :
    STm (substTy A B a).
Proof.
  refine {| sh := fun r => convSub a r (appS (sh f r) (sh a r));
            shV := fun r vr => convSub_V a r _
                     (appS_V vr (sh f r) (sh a r) (shV a r vr) (shV f r vr));
            ord := fun o => ord f o (ord a o) |}.
  intros r vr. rewrite convSub_ost.
  rewrite (appS_ost vr (sh f r) (shV f r vr) (sh a r) (shV a r vr) _ (coh f r vr)).
  apply (apD_rew (fun x => To B (existT _ (std r vr) x)) (ord f (std r vr))).
Defined.

(** ** Closed types in any context, and closed constants applied in context *)

Record Unit1 : Type := mkU1 { u1f : sUnit }.
Definition u1 : Unit1 := mkU1 stt.
Definition G0 : SCtx := {| Env := Unit1; EV := fun _ => sUnit; OE := Unit1; std := fun _ _ => u1 |}.

Definition wkC {G} (A : STy G0) : STy G :=
  {| P0 := fun _ => P0 A u1; V0 := fun _ p => V0 A p; To := fun _ => To A u1;
     ost0 := fun r vr p v => ost0 A (G := G0) (r := u1) stt p v |}.

(** A shape of a closed type in context [r] becomes a closed shape: a lift
    guarded by [EV r] becomes a guarded shape. *)
Fixpoint cvC {G} {A : STy G0} {r : Env G} (s : Sh (wkC A) r) : Sh A u1 :=
  match s with
  | sLift f => sGd (EV r) (fun v => @sLift G0 A u1 (fun _ => f v))
  | sStr p => @sStr G0 A u1 p
  | sGd D k => sGd D (fun d => cvC (k d))
  end.

Fixpoint cvC_V {G} {A : STy G0} {r : Env G} (vr : EV r) (s : Sh (wkC A) r) :
    SV s -> SV (cvC s) :=
  match s return SV s -> SV (cvC s) with
  | sLift _ => fun _ => sand vr stt
  | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (cvC_V vr (k (sfst v)) (ssnd v))
  end.

Lemma cvC_ost {G} {A : STy G0} {r : Env G} (vr : EV r) (s : Sh (wkC A) r) (vs : SV s) :
  ost (G := G0) (r := u1) stt (cvC s) (cvC_V vr s vs) = ost vr s vs.
Proof. induction s as [f | p | D k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.

(** The result type of a closed [Π] applied to an argument in context. *)
Definition substC {G} (A : STy G0) (B : STy (ext G0 A)) (a : STm (G := G) (wkC A)) : STy G :=
  {| P0 := fun r => P0 B (pairE A u1 (cvC (sh a r)));
     V0 := fun r p => V0 B p;
     To := fun o => To B (existT _ u1 (ord a o));
     ost0 := fun r vr p v =>
       rew [fun x => To B (existT _ u1 x)] eq_trans (cvC_ost vr (sh a r) (shV a r vr)) (coh a r vr) in
         ost0 B (r := pairE A u1 (cvC (sh a r))) (sand stt (cvC_V vr (sh a r) (shV a r vr))) p v |}.

Fixpoint convC {G} {A : STy G0} {B : STy (ext G0 A)} (a : STm (G := G) (wkC A)) r
    (s : Sh B (pairE A u1 (cvC (sh a r)))) : Sh (substC A B a) r :=
  match s with
  | sLift f => @sLift G (substC A B a) r (fun vr => rew [fun x => To B (existT _ u1 x)]
                                   eq_trans (cvC_ost vr (sh a r) (shV a r vr)) (coh a r vr) in
                                   f (sand stt (cvC_V vr (sh a r) (shV a r vr))))
  | sStr p => @sStr G (substC A B a) r p
  | sGd D k => sGd D (fun d => convC a r (k d))
  end.

Fixpoint convC_V {G} {A : STy G0} {B : STy (ext G0 A)} (a : STm (G := G) (wkC A)) r
    (s : Sh B (pairE A u1 (cvC (sh a r)))) : SV s -> SV (convC a r s) :=
  match s return SV s -> SV (convC a r s) with
  | sLift _ => fun v => v
  | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (convC_V a r (k (sfst v)) (ssnd v))
  end.

Lemma convC_ost {G} {A : STy G0} {B : STy (ext G0 A)} (a : STm (G := G) (wkC A)) r (vr : EV r)
    (s : Sh B (pairE A u1 (cvC (sh a r)))) (vs : SV s) :
  ost vr (convC a r s) (convC_V a r s vs)
  = rew [fun x => To B (existT _ u1 x)]
        eq_trans (cvC_ost vr (sh a r) (shV a r vr)) (coh a r vr) in
      ost (r := pairE A u1 (cvC (sh a r))) (sand stt (cvC_V vr (sh a r) (shV a r vr))) s vs.
Proof. induction s as [f | p | D k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.

(** A closed opaque constant: any valid closed shape. *)
Record CConst (A : STy G0) := { csh : Sh A u1; cshV : SV csh }.
Arguments csh {A} _. Arguments cshV {A} _.
Definition cord {A : STy G0} (c : CConst A) : To A u1 := ost (G := G0) (r := u1) stt (csh c) (cshV c).

(** A closed constant of [Π] applied to an argument in context. *)
Definition appC {G} (A : STy G0) (B : STy (ext G0 A)) (u : CConst (Pi A B))
    (a : STm (G := G) (wkC A)) : STm (substC A B a).
Proof.
  refine {| sh := fun r => convC a r (appS (csh u) (cvC (sh a r)));
            shV := fun r vr => convC_V a r _
                     (appS_V (G := G0) (r := u1) stt (csh u) (cvC (sh a r)) (cvC_V vr (sh a r) (shV a r vr)) (cshV u));
            ord := fun o => cord u (ord a o) |}.
  intros r vr. rewrite convC_ost.
  rewrite (appS_ost (G := G0) (r := u1) stt (csh u) (cshV u) (cvC (sh a r)) (cvC_V vr (sh a r) (shV a r vr))
             (cord u) eq_refl).
  apply (apD_rew (fun x => To B (existT _ u1 x)) (cord u)).
Defined.

(** A closed constant as a term of the closed context, by cases on the
    environment (so that [mkU1 x] and [u1] agree). *)
Definition cstT {A : STy G0} (c : CConst A) : STm A.
Proof.
  unshelve refine {| sh := fun r => match r as r' return Sh A r' with mkU1 _ => csh c end;
                     ord := fun o => match o as o' return To A o' with mkU1 _ => cord c end |}.
  - intros [x] vr. exact (cshV c).
  - intros [x] vr. reflexivity.
Defined.

(** Weakening a closed type's shape by one variable. *)
Fixpoint wkSh {G} {A : STy G0} {B : STy G} (e : Env (ext G B)) (s : Sh (wkC (G := G) A) (projT1 e)) :
    Sh (wkC (G := ext G B) A) e :=
  match s with
  | sLift f => @sLift (ext G B) (wkC A) e (fun v => f (sfst v))
  | sStr p => @sStr (ext G B) (wkC A) e p
  | sGd D k => sGd D (fun d => wkSh e (k d))
  end.

Fixpoint wkSh_V {G} {A : STy G0} {B : STy G} (e : Env (ext G B)) (s : Sh (wkC (G := G) A) (projT1 e)) :
    SV s -> SV (wkSh (B := B) e s) :=
  match s return SV s -> SV (wkSh e s) with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (wkSh_V e (k (sfst v)) (ssnd v)) end.

Lemma wkSh_ost {G} {A : STy G0} {B : STy G} (e : Env (ext G B)) (v : EV e)
    (s : Sh (wkC (G := G) A) (projT1 e)) (vs : SV s) :
  ost v (wkSh (B := B) e s) (wkSh_V e s vs) = ost (sfst v) s vs.
Proof. induction s as [f | p | D k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.

(** The variable, in a context extended by a closed type. *)
Definition varW {G} (A : STy G0) : STm (G := ext G (wkC A)) (wkC A) :=
  {| sh := fun e => wkSh (B := wkC A) e (projT2 e);
     shV := fun e v => wkSh_V e _ (ssnd v);
     ord := fun o => projT2 o;
     coh := fun e v => wkSh_ost e v _ _ |}.

(** ** The universe and El, over guarded universe shapes *)

Record Code0 := {
  cP0 : Type;
  cV0 : cP0 -> SProp;
  cTo : Type;
  cost0 : forall p, cV0 p -> cTo
}.

Definition U (G : SCtx) : STy G :=
  {| P0 := fun _ => Code0; V0 := fun _ _ => sUnit; To := fun _ => Type;
     ost0 := fun _ _ C _ => cTo C |}.

(** Structured elements of a universe shape: none for a lifted type,
    the code's structured shapes, and, under a guard, a function of the
    guard whose validity carries it. *)
Fixpoint ElPs {G} {r : Env G} (s : Sh (U G) r) : Type :=
  match s with
  | sLift _ => Empty_set
  | sStr C => cP0 C
  | sGd D k => forall d : D, ElPs (k d)
  end.

Fixpoint ElVs {G} {r : Env G} (s : Sh (U G) r) : ElPs s -> SProp :=
  match s return ElPs s -> SProp with
  | sLift _ => fun e => match e with end
  | sStr C => cV0 C
  | sGd D k => fun e => sAnd D (fun d => ElVs (k d) (e d))
  end.

Fixpoint ElOst {G} {r : Env G} (vr : EV r) (s : Sh (U G) r) :
    forall vs : SV s, forall p : ElPs s, ElVs s p -> ost vr s vs :=
  match s return forall vs : SV s, forall p : ElPs s, ElVs s p -> ost vr s vs with
  | sLift _ => fun _ e => match e with end
  | sStr C => fun _ p v => cost0 C p v
  | sGd D k => fun vs p v => ElOst vr (k (sfst v)) (ssnd vs) (p (sfst v)) (ssnd v)
  end.

Definition El {G} (X : STm (U G)) : STy G :=
  {| P0 := fun r => ElPs (sh X r);
     V0 := fun r p => ElVs (sh X r) p;
     To := fun o => ord X o;
     ost0 := fun r vr p v => rew [fun T => T] coh X r vr in ElOst vr (sh X r) (shV X r vr) p v |}.

Lemma rew_const {X : Type} (T : Type) {x y : X} (e : x = y) (t : T) : rew [fun _ => T] e in t = t.
Proof. destruct e. reflexivity. Qed.

(** A term of the universe after a closed application is a term of the
    universe. *)
Fixpoint toUsh {G} {A : STy G0} (a : STm (G := G) (wkC A)) r
    (s : Sh (substC A (U (ext G0 A)) a) r) : Sh (U G) r :=
  match s with
  | sLift f => @sLift G (U G) r f
  | sStr C => @sStr G (U G) r C
  | sGd D k => sGd D (fun d => toUsh a r (k d))
  end.

Fixpoint toUsh_V {G} {A : STy G0} (a : STm (G := G) (wkC A)) r
    (s : Sh (substC A (U (ext G0 A)) a) r) : SV s -> SV (toUsh a r s) :=
  match s return SV s -> SV (toUsh a r s) with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (toUsh_V a r (k (sfst v)) (ssnd v)) end.

Lemma toUsh_ost {G} {A : STy G0} (a : STm (G := G) (wkC A)) r (vr : EV r)
    (s : Sh (substC A (U (ext G0 A)) a) r) (vs : SV s) :
  ost vr (toUsh a r s) (toUsh_V a r s vs) = ost vr s vs.
Proof.
  induction s as [f | C | D k IH]; cbn.
  - reflexivity.
  - symmetry. apply rew_const.
  - apply IH.
Qed.

Definition toU {G} {A : STy G0} (a : STm (G := G) (wkC A)) (X : STm (substC A (U (ext G0 A)) a)) :
    STm (U G) :=
  {| sh := fun r => toUsh a r (sh X r);
     shV := fun r vr => toUsh_V a r _ (shV X r vr);
     ord := fun o => ord X o;
     coh := fun r vr => eq_trans (toUsh_ost a r vr _ _) (coh X r vr) |}.

(** ** Identity types and transport

    Structured shapes of [Id(A, a, b)] are shape equalities
    [sh a r = sh b r]. Lifted ones are ordinary paths. Transport along a
    structured shape transports the motive's *shape*, so it computes on
    [refl]. Along a lifted path it is the lift of the ordinary transport.
    No coercion of shapes along non-trivial paths is needed (E64's
    premise [coeR] is gone). *)

Lemma ostEq {G} {A : STy G} {r} (vr : EV r) (s1 s2 : Sh A r) (e : s1 = s2) (v1 : SV s1) (v2 : SV s2) :
  ost vr s1 v1 = ost vr s2 v2.
Proof. destruct e. reflexivity. Defined.

Definition IdT {G} (A : STy G) (a b : STm A) : STy G :=
  {| P0 := fun r => sh a r = sh b r;
     V0 := fun _ _ => sUnit;
     To := fun o => ord a o = ord b o;
     ost0 := fun r vr e _ =>
       eq_trans (eq_sym (coh a r vr))
                (eq_trans (ostEq vr _ _ e (shV a r vr) (shV b r vr)) (coh b r vr)) |}.

Lemma trans_sym_l {X : Type} {x y : X} (e : x = y) : eq_trans (eq_sym e) e = eq_refl.
Proof. destruct e. reflexivity. Qed.

Definition reflT {G} (A : STy G) (a : STm A) : STm (IdT A a a).
Proof.
  unshelve refine {| sh := fun r => @sStr G (IdT A a a) r eq_refl;
                     ord := fun o => eq_refl |}.
  - intros r vr. exact stt.
  - intros r vr. cbn. rewrite eq_trans_refl_l. apply trans_sym_l.
Defined.

(** Transport, with a motive [C] over [x : A]. *)
Section Transport.
Variables (G : SCtx) (A : STy G) (C : STy (ext G A)) (a b : STm A).

Definition trS (r : Env G) (d : Sh C (pairE A r (sh a r))) :
    forall (vd : forall vr : EV r, SV d), Sh (IdT A a b) r -> Sh C (pairE A r (sh b r)).
Proof.
  intros vd p. induction p as [f | e | D k IH].
  - (* a lifted path: the lift of the ordinary transport *)
    refine (@sLift (ext G A) C (pairE A r (sh b r)) (fun v => _)).
    pose (vr := sfst v).
    refine (rew [fun x => To C (existT _ (std r vr) x)] eq_sym (coh b r vr) in _).
    refine (rew [fun x => To C (existT _ (std r vr) x)] f vr in _).
    refine (rew [fun x => To C (existT _ (std r vr) x)] coh a r vr in _).
    exact (ost (r := pairE A r (sh a r)) (sand vr (shV a r vr)) d (vd vr)).
  - (* a shape equality: transport the shape *)
    exact (rew [fun s => Sh C (pairE A r s)] e in d).
  - exact (sGd D IH).
Defined.

Fixpoint unconv (r : Env G) (s : Sh (substTy A C a) r) : Sh C (pairE A r (sh a r)) :=
  match s with
  | sLift f => @sLift (ext G A) C (pairE A r (sh a r))
                 (fun v => rew <- [fun x => To C (existT _ (std r (sfst v)) x)] coh a r (sfst v) in f (sfst v))
  | sStr p => @sStr (ext G A) C (pairE A r (sh a r)) p
  | sGd D k => sGd D (fun d => unconv r (k d))
  end.

Fixpoint unconv_V (r : Env G) (s : Sh (substTy A C a) r) : SV s -> SV (unconv r s) :=
  match s return SV s -> SV (unconv r s) with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (unconv_V r (k (sfst v)) (ssnd v)) end.

Lemma unconv_ost r (vr : EV r) (s : Sh (substTy A C a) r) (vs : SV s) :
  rew [fun x => To C (existT _ (std r vr) x)] coh a r vr in
    ost (r := pairE A r (sh a r)) (sand vr (shV a r vr)) (unconv r s) (unconv_V r s vs)
  = ost vr s vs.
Proof.
  induction s as [f | p | D k IH]; cbn.
  - apply (rew_opp_r (fun x => To C (existT _ (std r vr) x))).
  - reflexivity.
  - apply IH.
Qed.

Lemma rew_V (r : Env G) (s1 s2 : Sh A r) (e : s1 = s2) (d : Sh C (pairE A r s1)) :
  SV d -> SV (rew [fun s => Sh C (pairE A r s)] e in d).
Proof. destruct e. exact (fun v => v). Defined.

Lemma ost_rew (r : Env G) (vr : EV r) (s1 s2 : Sh A r) (e : s1 = s2) (vs1 : SV s1) (vs2 : SV s2)
    (d : Sh C (pairE A r s1)) (vd : SV d) :
  ost (r := pairE A r s2) (sand vr vs2) (rew [fun s => Sh C (pairE A r s)] e in d) (rew_V r s1 s2 e d vd)
  = rew [fun x => To C (existT _ (std r vr) x)] ostEq vr s1 s2 e vs1 vs2 in
      ost (r := pairE A r s1) (sand vr vs1) d vd.
Proof. destruct e. reflexivity. Qed.

Lemma trS_V r d (vd : forall vr : EV r, SV d) (vr : EV r) (p : Sh (IdT A a b) r) :
  SV p -> SV (trS r d vd p).
Proof.
  induction p as [f | e | D k IH]; cbn; intros vp.
  - exact stt.
  - exact (rew_V r _ _ e d (vd vr)).
  - exact (sand (sfst vp) (IH (sfst vp) (ssnd vp))).
Qed.

Lemma rew_trans {X : Type} (P : X -> Type) {x y z : X} (e1 : x = y) (e2 : y = z) (u : P x) :
  rew [P] eq_trans e1 e2 in u = rew [P] e2 in rew [P] e1 in u.
Proof. destruct e2. reflexivity. Qed.

Lemma rew_sym_trans {X : Type} (P : X -> Type) {x y z : X} (e1 : y = x) (e2 : y = z) (u : P x) :
  rew [P] eq_trans (eq_sym e1) e2 in u = rew [P] e2 in rew <- [P] e1 in u.
Proof. destruct e2, e1. reflexivity. Qed.

Lemma rew_square {T : Type} (P : T -> Type) {x1 x2 y1 y2 : T}
    (ca : x1 = y1) (cb : x2 = y2) (o : x1 = x2) (X : P x1) :
  rew [P] cb in rew [P] o in X = rew [P] eq_trans (eq_sym ca) (eq_trans o cb) in rew [P] ca in X.
Proof. destruct cb, o, ca. reflexivity. Qed.

Lemma trS_ost r d (vd : forall vr : EV r, SV d) (vr : EV r) (p : Sh (IdT A a b) r) (vp : SV p)
    (q : ord a (std r vr) = ord b (std r vr)) :
  ost vr p vp = q ->
  rew [fun x => To C (existT _ (std r vr) x)] coh b r vr in
    ost (r := pairE A r (sh b r)) (sand vr (shV b r vr)) (trS r d vd p) (trS_V r d vd vr p vp)
  = rew [fun x => To C (existT _ (std r vr) x)] q in
      rew [fun x => To C (existT _ (std r vr) x)] coh a r vr in
        ost (r := pairE A r (sh a r)) (sand vr (shV a r vr)) d (vd vr).
Proof.
  induction p as [f | e | D k IH]; cbn; intros Hq.
  - rewrite <- Hq. apply (rew_opp_r (fun x => To C (existT _ (std r vr) x))).
  - refine (eq_trans (f_equal (fun z => rew [fun x => To C (existT _ (std r vr) x)] coh b r vr in z)
                       (ost_rew r vr _ _ e (shV a r vr) (shV b r vr) d (vd vr))) _).
    rewrite <- Hq. apply (rew_square (fun x => To C (existT _ (std r vr) x))).
  - exact (IH (sfst vp) (ssnd vp) Hq).
Qed.

Definition tr (d : STm (substTy A C a)) (p : STm (IdT A a b)) : STm (substTy A C b).
Proof.
  pose (dd := fun r => unconv r (sh d r)).
  pose (vdd := fun r (vr : EV r) => unconv_V r (sh d r) (shV d r vr)).
  refine {| sh := fun r => convSub b r (trS r (dd r) (vdd r) (sh p r));
            shV := fun r vr => convSub_V b r _ (trS_V r (dd r) (vdd r) vr (sh p r) (shV p r vr));
            ord := fun o => rew [fun x => To C (existT _ o x)] ord p o in ord d o |}.
  intros r vr. rewrite convSub_ost.
  rewrite (trS_ost r (dd r) (vdd r) vr (sh p r) (shV p r vr) _ (coh p r vr)).
  f_equal. unfold dd, vdd. rewrite unconv_ost. apply (coh d r vr).
Defined.

End Transport.

(** Transport on [refl] keeps [d]'s shape, judgementally (up to the
    conversions of substitution). *)
Lemma tr_refl_sh {G} (A : STy G) (C : STy (ext G A)) (a : STm A) (d : STm (substTy A C a)) r :
  sh (tr G A C a a d (reflT A a)) r = convSub a r (unconv G A C a r (sh d r)).
Proof. reflexivity. Qed.


(** ** [♭]: crisp contexts with packs as ordinary environments (E70) *)

Record PkE (D : SCtx) := mkE { er : Env D; ev : EV er }.
Arguments mkE {D} er ev. Arguments er {D} _. Arguments ev {D} _.

(** The crisp version of a context: its ordinary environment is its
    packs. *)
Definition Cr (D : SCtx) : SCtx :=
  {| Env := Env D; EV := fun r => EV r; OE := PkE D; std := fun r v => mkE r v |}.

Record PkS {G} (B : STy G) (r : Env G) := mkS { ss : Sh B r; sv : SV ss }.
Arguments mkS {G B r} ss sv. Arguments ss {G B r} _. Arguments sv {G B r} _.

Definition Flat {D} (B : STy (Cr D)) : STy (Cr D) :=
  {| P0 := fun r => Sh B r;
     V0 := fun r s => SV s;
     To := fun o => PkS B (er o);
     ost0 := fun r vr s v => mkS s v |}.

Definition fint {D} (B : STy (Cr D)) (a : STm B) : STm (Flat B).
Proof.
  refine {| sh := fun r => @sStr (Cr D) (Flat B) r (sh a r);
            shV := fun r vr => shV a r vr;
            ord := fun o => mkS (sh a (er o)) (shV a (er o) (ev o)) |}.
  intros r vr. reflexivity.
Defined.

(** The counit [♭B → B], for crisp terms. A structured shape of [♭B]
    is [B]'s shape; a lifted one is a pack, whose shape is taken under
    the environment's validity. β on [fint] holds on shapes
    judgementally. [♯] in crisp positions has the same structure: its
    crisp elements are read by packs, and [sel] is this map (notes,
    E79). *)
Fixpoint foutS {D} (B : STy (Cr D)) (r : Env (Cr D)) (m : Sh (Flat B) r) : Sh B r :=
  match m with
  | sLift f => sGd (EV r) (fun vr => ss (f vr))
  | sStr s => s
  | sGd D' k => sGd D' (fun d => foutS B r (k d))
  end.

Fixpoint foutS_V {D} (B : STy (Cr D)) (r : Env (Cr D)) (vr : EV r) (m : Sh (Flat B) r) :
    SV m -> SV (foutS B r m) :=
  match m return SV m -> SV (foutS B r m) with
  | sLift f => fun _ => sand vr (sv (f vr))
  | sStr s => fun v => v
  | sGd D' k => fun v => sand (sfst v) (foutS_V B r vr (k (sfst v)) (ssnd v))
  end.

Lemma foutS_ost {D} (B : STy (Cr D)) (r : Env (Cr D)) (vr : EV r) (m : Sh (Flat B) r) (vm : SV m) :
  ost vr (foutS B r m) (foutS_V B r vr m vm)
  = ost (G := Cr D) (ev (mkE r vr)) (ss (ost vr m vm)) (sv (ost vr m vm)).
Proof. induction m as [f | s0 | D' k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.

Definition fout {D} (B : STy (Cr D)) (m : STm (Flat B)) : STm B.
Proof.
  refine {| sh := fun r => foutS B r (sh m r);
            shV := fun r vr => foutS_V B r vr (sh m r) (shV m r vr);
            ord := fun o => ost (G := Cr D) (ev o) (ss (ord m o)) (sv (ord m o)) |}.
  intros r vr. rewrite foutS_ost.
  exact (f_equal (fun pk : PkS B r => ost (G := Cr D) vr (ss pk) (sv pk)) (coh m r vr)).
Defined.

Lemma fout_beta {D} (B : STy (Cr D)) (a : STm B) r : sh (fout B (fint B a)) r = sh a r.
Proof. reflexivity. Qed.

(** Extending a crisp context by a crisp variable. *)
Definition extC {D} (B : STy (Cr D)) : SCtx := Cr (ext (Cr D) B).

(** A type of the crisp context, weakened by the crisp variable. *)
Definition wkCr {D} (B C : STy (Cr D)) : STy (extC B) :=
  Build_STy (extC B)
    (fun e : Env (ext (Cr D) B) => P0 C (projT1 e))
    (fun e p => V0 C p)
    (fun o : PkE (ext (Cr D) B) => To C (@mkE D (projT1 (er o)) (sfst (ev o))))
    (fun e v p vp => ost0 C (r := projT1 e) (sfst v) p vp).

(** Back from the weakened type at [(r, s)] to the type at [r]: a lift
    guarded by the extended validity becomes guarded by [s]'s validity. *)
Fixpoint unwk {D} {B C : STy (Cr D)} (r : Env (Cr D)) (s : Sh B r)
    (t : Sh (wkCr B C) (existT _ r s)) : Sh C r :=
  match t with
  | sLift g => sGd (SV s) (fun vs => @sLift (Cr D) C r (fun vr => g (sand vr vs)))
  | sStr p => @sStr (Cr D) C r p
  | sGd D' k => sGd D' (fun d => unwk r s (k d))
  end.

Fixpoint unwk_V {D} {B C : STy (Cr D)} (r : Env (Cr D)) (s : Sh B r) (vs : SV s)
    (t : Sh (wkCr B C) (existT _ r s)) : SV t -> SV (unwk r s t) :=
  match t return SV t -> SV (unwk r s t) with
  | sLift _ => fun _ => sand vs stt
  | sStr _ => fun v => v
  | sGd D' k => fun v => sand (sfst v) (unwk_V r s vs (k (sfst v)) (ssnd v))
  end.

Lemma unwk_ost {D} {B C : STy (Cr D)} (r : Env (Cr D)) (vr : EV r) (s : Sh B r) (vs : SV s)
    (t : Sh (wkCr B C) (existT _ r s)) (vt : SV t) :
  ost (G := Cr D) vr (unwk r s t) (unwk_V r s vs t vt)
  = ost (G := extC B) (r := existT _ r s) (sand vr vs) t vt.
Proof. induction t as [g | p | D' k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.

(** [flet u := M in N], with a motive not depending on the scrutinee. *)
Section Flet.
Variables (D : SCtx) (B C : STy (Cr D)) (M : STm (Flat B)) (N : STm (wkCr B C)).

Fixpoint fletS (r : Env (Cr D)) (m : Sh (Flat B) r) : Sh C r :=
  match m with
  | sStr s => unwk r s (sh N (existT _ r s))
  | sLift f => sGd (EV r) (fun v => unwk r (ss (f v)) (sh N (existT _ r (ss (f v)))))
  | sGd D' k => sGd D' (fun d => fletS r (k d))
  end.

Fixpoint fletS_V (r : Env (Cr D)) (vr : EV r) (m : Sh (Flat B) r) : SV m -> SV (fletS r m) :=
  match m return SV m -> SV (fletS r m) with
  | sStr s => fun vs => unwk_V r s vs _ (shV N (existT _ r s) (sand vr vs : EV (s := extC B) (existT _ r s)))
  | sLift f => fun _ => sand vr (unwk_V r _ (sv (f vr)) _
                         (shV N (existT _ r (ss (f vr)))
                            (sand vr (sv (f vr)) : EV (s := extC B) (existT _ r (ss (f vr))))))
  | sGd D' k => fun v => sand (sfst v) (fletS_V r vr (k (sfst v)) (ssnd v))
  end.

Lemma fletS_ost (r : Env (Cr D)) (vr : EV r) (m : Sh (Flat B) r) (vm : SV m) (pk : PkS B r) :
  ost (G := Cr D) vr m vm = pk ->
  ost (G := Cr D) vr (fletS r m) (fletS_V r vr m vm)
  = ord N (@mkE (ext (Cr D) B) (existT _ r (ss pk)) (sand vr (sv pk))).
Proof.
  induction m as [f | s | D' k IH]; cbn; intros H.
  - rewrite unwk_ost. rewrite (coh N). cbn. rewrite <- H. reflexivity.
  - rewrite unwk_ost. rewrite (coh N). cbn. rewrite <- H. reflexivity.
  - exact (IH (sfst vm) (ssnd vm) H).
Qed.

Definition flet : STm C.
Proof.
  refine {| sh := fun r => fletS r (sh M r);
            shV := fun r vr => fletS_V r vr (sh M r) (shV M r vr);
            ord := fun o => ord N (@mkE (ext (Cr D) B) (existT _ (er o) (ss (ord M o)))
                                         (sand (ev o) (sv (ord M o)))) |}.
  intros r vr. exact (fletS_ost r vr (sh M r) (shV M r vr) _ (coh M r vr)).
Defined.
End Flet.

(** [♭]-β on a structured shape, judgementally: [flet u := a♭ in N] has
    the shape of [N] at [a]'s shape. *)
Lemma flet_beta {D} (B C : STy (Cr D)) (a : STm B) (N : STm (wkCr B C)) r :
  sh (flet D B C (fint B a) N) r = unwk r (sh a r) (sh N (existT _ r (sh a r))).
Proof. reflexivity. Qed.

(** ** [○] and [H] (E64, E70)

    [○A] over a crisp context: its shapes are [A]'s shapes, all valid,
    and its ordinary reading is the shape itself. So an ordinary path in
    [○A] is a shape equality, and [H] transports the motive's *shapes*
    along it, whether the path's shape is structured or lifted.
    Substituting a crisp term for a crisp variable is strict, since the
    crisp context's ordinary environment holds shapes. *)

Definition Open {D} (A : STy (Cr D)) : STy (Cr D) :=
  {| P0 := fun r => Sh A r; V0 := fun _ _ => sUnit; To := fun o => Sh A (er o);
     ost0 := fun r vr s _ => s |}.

Definition box {D} (A : STy (Cr D)) (a : STm A) : STm (Open A) :=
  {| sh := fun r => @sStr (Cr D) (Open A) r (sh a r); shV := fun _ _ => stt;
     ord := fun o => sh a (er o); coh := fun _ _ => eq_refl |}.

(** Substituting a crisp term for the crisp variable. *)
Definition substCr {D} (A : STy (Cr D)) (C : STy (extC A)) (a : STm A) : STy (Cr D) :=
  {| P0 := fun r => P0 C (existT _ r (sh a r));
     V0 := fun r p => V0 C p;
     To := fun o => To C (@mkE (ext (Cr D) A) (existT _ (er o) (sh a (er o)))
                              (sand (ev o) (shV a (er o) (ev o))));
     ost0 := fun r vr p v => ost0 C (r := existT _ r (sh a r)) (sand vr (shV a r vr)) p v |}.

Section Crsub.
Variables (D : SCtx) (A : STy (Cr D)) (C : STy (extC A)) (a : STm A).

Fixpoint toCr (r : Env (Cr D)) (t : Sh C (existT _ r (sh a r))) : Sh (substCr A C a) r :=
  match t with
  | sLift f => @sLift (Cr D) (substCr A C a) r (fun vr => f (sand vr (shV a r vr)))
  | sStr p => @sStr (Cr D) (substCr A C a) r p
  | sGd D' k => sGd D' (fun d => toCr r (k d))
  end.

Fixpoint fromCr (r : Env (Cr D)) (t : Sh (substCr A C a) r) : Sh C (existT _ r (sh a r)) :=
  match t with
  | sLift g => @sLift (extC A) C (existT _ r (sh a r)) (fun v => g (sfst v))
  | sStr p => @sStr (extC A) C (existT _ r (sh a r)) p
  | sGd D' k => sGd D' (fun d => fromCr r (k d))
  end.

Fixpoint toCr_V r t : SV t -> SV (toCr r t) :=
  match t return SV t -> SV (toCr r t) with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D' k => fun v => sand (sfst v) (toCr_V r (k (sfst v)) (ssnd v)) end.

Fixpoint fromCr_V r t : SV t -> SV (fromCr r t) :=
  match t return SV t -> SV (fromCr r t) with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D' k => fun v => sand (sfst v) (fromCr_V r (k (sfst v)) (ssnd v)) end.

Lemma toCr_ost r (vr : EV r) t (vt : SV t) :
  ost (G := Cr D) vr (toCr r t) (toCr_V r t vt)
  = ost (G := extC A) (r := existT _ r (sh a r)) (sand vr (shV a r vr)) t vt.
Proof. induction t as [f | p | D' k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.

Lemma fromCr_ost r (vr : EV r) t (vt : SV t) :
  ost (G := extC A) (r := existT _ r (sh a r)) (sand vr (shV a r vr)) (fromCr r t) (fromCr_V r t vt)
  = ost (G := Cr D) vr t vt.
Proof. induction t as [f | p | D' k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.
End Crsub.

(** [H] with a motive over the crisp variable (not over the path). *)
Section H.
Variables (D : SCtx) (A : STy (Cr D)) (C : STy (extC A)) (a b : STm A).

Definition unSt {r} (x : Sh (Open A) r) (dflt : Sh A r) : Sh A r :=
  match x with sStr s => s | _ => dflt end.

Definition HS (r : Env (Cr D)) (d : Sh C (existT _ r (sh a r))) :
    Sh (IdT (Open A) (box A a) (box A b)) r -> Sh C (existT _ r (sh b r)).
Proof.
  intros p. induction p as [f | e | D' k IH].
  - (* a lifted path: an ordinary shape equality *)
    exact (@sGd (extC A) C (existT _ r (sh b r)) (EV r)
             (fun v => rew [fun s => Sh C (existT _ r s)] f v in d)).
  - (* a structured path: equality of [○]-shapes *)
    exact (rew [fun s => Sh C (existT _ r s)] f_equal (fun x => unSt x (sh a r)) e in d).
  - exact (sGd D' IH).
Defined.

(** The ordinary [H]: transport along a shape equality. *)
Definition Hord (r : Env (Cr D)) (vr : EV r) {s1 s2 : Sh A r} (q : s1 = s2) (v1 : SV s1) (v2 : SV s2)
    (x : To C (@mkE (ext (Cr D) A) (existT _ r s1) (sand vr v1))) :
    To C (@mkE (ext (Cr D) A) (existT _ r s2) (sand vr v2)) :=
  match q in _ = s return forall v : SV s, To C (@mkE (ext (Cr D) A) (existT _ r s) (sand vr v)) with
  | eq_refl => fun _ => x end v2.

Lemma rewV_H (r : Env (Cr D)) {s1 s2 : Sh A r} (q : s1 = s2) (d : Sh C (existT _ r s1)) :
  SV d -> SV (rew [fun s => Sh C (existT _ r s)] q in d).
Proof. destruct q. exact (fun v => v). Defined.

Lemma ost_rewH (r : Env (Cr D)) (vr : EV r) {s1 s2 : Sh A r} (q : s1 = s2) (v1 : SV s1) (v2 : SV s2)
    (d : Sh C (existT _ r s1)) (vd : SV d) :
  ost (G := extC A) (r := existT _ r s2) (sand vr v2) (rew [fun s => Sh C (existT _ r s)] q in d)
      (rewV_H r q d vd)
  = Hord r vr q v1 v2 (ost (G := extC A) (r := existT _ r s1) (sand vr v1) d vd).
Proof. destruct q. reflexivity. Qed.

Lemma ostEq_str (r : Env (Cr D)) (vr : EV r) (x y : Sh A r)
    (e : @sStr (Cr D) (Open A) r x = @sStr (Cr D) (Open A) r y) :
  ostEq (G := Cr D) vr _ _ e stt stt = f_equal (fun w => unSt w x) e.
Proof.
  refine (match e as e' in _ = z
            return (match z as z0 return (@sStr (Cr D) (Open A) r x = z0) -> Prop with
                    | sStr y' => fun e0 => ostEq (G := Cr D) vr _ _ e0 stt stt = f_equal (fun w => unSt w x) e0
                    | _ => fun _ => True end) e' with eq_refl => eq_refl end).
Qed.

Lemma HS_V (r : Env (Cr D)) (vr : EV r) (d : Sh C (existT _ r (sh a r))) (vd : SV d)
    (p : Sh (IdT (Open A) (box A a) (box A b)) r) : SV p -> SV (HS r d p).
Proof.
  induction p as [f | e | D' k IH]; cbn; intros vp.
  - exact (sand vr (rewV_H r (f vr) d vd)).
  - exact (rewV_H r _ d vd).
  - exact (sand (sfst vp) (IH (sfst vp) (ssnd vp))).
Qed.

Lemma HS_ost (r : Env (Cr D)) (vr : EV r) (d : Sh C (existT _ r (sh a r))) (vd : SV d)
    (p : Sh (IdT (Open A) (box A a) (box A b)) r) (vp : SV p)
    (q : sh a r = sh b r) :
  ost (G := Cr D) vr p vp = q ->
  ost (G := extC A) (r := existT _ r (sh b r)) (sand vr (shV b r vr)) (HS r d p) (HS_V r vr d vd p vp)
  = Hord r vr q (shV a r vr) (shV b r vr)
      (ost (G := extC A) (r := existT _ r (sh a r)) (sand vr (shV a r vr)) d vd).
Proof.
  induction p as [f | e | D' k IH]; cbn; intros Hq.
  - rewrite <- Hq. exact (ost_rewH r vr (f vr) (shV a r vr) (shV b r vr) d vd).
  - rewrite <- Hq. rewrite eq_trans_refl_l. cbn.
    rewrite (ostEq_str r vr (sh a r) (sh b r) e).
    exact (ost_rewH r vr _ (shV a r vr) (shV b r vr) d vd).
  - exact (IH (sfst vp) (ssnd vp) Hq).
Qed.

(** [H] as a term. *)
Definition Hterm (d : STm (substCr A C a)) (e : STm (IdT (Open A) (box A a) (box A b))) :
    STm (substCr A C b).
Proof.
  refine {| sh := fun r => toCr D A C b r (HS r (fromCr D A C a r (sh d r)) (sh e r));
            shV := fun r vr => toCr_V D A C b r _
                     (HS_V r vr _ (fromCr_V D A C a r _ (shV d r vr)) (sh e r) (shV e r vr));
            ord := fun o => Hord (er o) (ev o) (ord e o) (shV a (er o) (ev o)) (shV b (er o) (ev o))
                                 (ord d o) |}.
  intros r vr. rewrite toCr_ost.
  rewrite (HS_ost r vr _ _ (sh e r) (shV e r vr) _ (coh e r vr)).
  rewrite fromCr_ost.
  exact (f_equal (Hord r vr (ord e (std r vr)) (shV a r vr) (shV b r vr)) (coh d r vr)).
Defined.

End H.

(** [H]-β on [refl]: the shape is [d]'s, judgementally. *)
Lemma HS_refl {D} (A : STy (Cr D)) (C : STy (extC A)) (a : STm A) r d :
  HS D A C a a r d (sh (reflT (Open A) (box A a)) r) = d.
Proof. reflexivity. Qed.

(** ** General weakening, the variable, and [J] with a motive over the path

    [J]'s motive [C] lives over [x : A, p : Id(a, x)]. The ordinary
    points of that context over a fixed [o] form the based path space
    [Sp o], which is contractible without UIP. So every path between
    ordinary points is canonical ([spath]), and the substituted motive
    [CS b q] uses it. [J] on a structured path is path induction on the
    shape equality, so it returns [d]'s shape on [refl]. On a lifted
    path it is the lift of the ordinary [J]. *)

Definition wkTy {G} (A B : STy G) : STy (ext G A) :=
  {| P0 := fun e : Env (ext G A) => P0 B (projT1 e); V0 := fun e p => V0 B p;
     To := fun o : OE (ext G A) => To B (projT1 o);
     ost0 := fun (e : Env (ext G A)) (v : EV e) p vp => ost0 B (sfst v) p vp |}.

Fixpoint wkS {G} {A B : STy G} (e : Env (ext G A)) (s : Sh B (projT1 e)) : Sh (wkTy A B) e :=
  match s with
  | sLift f => @sLift (ext G A) (wkTy A B) e (fun v => f (sfst v))
  | sStr p => @sStr (ext G A) (wkTy A B) e p
  | sGd D k => sGd D (fun d => wkS e (k d))
  end.

Fixpoint wkS_V {G} {A B : STy G} (e : Env (ext G A)) (s : Sh B (projT1 e)) :
    SV s -> SV (wkS (A := A) e s) :=
  match s return SV s -> SV (wkS e s) with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (wkS_V e (k (sfst v)) (ssnd v)) end.

Fixpoint wkS_ost {G} {A B : STy G} (e : Env (ext G A)) (v : EV e) (s : Sh B (projT1 e)) :
  forall vs : SV s, ost v (wkS e s) (wkS_V e s vs) = ost (sfst v) s vs :=
  match s return forall vs, ost v (wkS e s) (wkS_V e s vs) = ost (sfst v) s vs with
  | sLift _ => fun _ => eq_refl | sStr _ => fun _ => eq_refl
  | sGd D k => fun vs => wkS_ost e v (k (sfst vs)) (ssnd vs) end.

Definition wkTm {G} (A : STy G) {B : STy G} (b : STm B) : STm (wkTy A B) :=
  {| sh := fun e : Env (ext G A) => wkS e (sh b (projT1 e));
     shV := fun (e : Env (ext G A)) v => wkS_V e _ (shV b _ (sfst v));
     ord := fun o : OE (ext G A) => ord b (projT1 o);
     coh := fun (e : Env (ext G A)) v => eq_trans (wkS_ost e v _ _) (coh b _ (sfst v)) |}.

Definition var {G} (A : STy G) : STm (wkTy A A) :=
  {| sh := fun e : Env (ext G A) => wkS e (projT2 e);
     shV := fun (e : Env (ext G A)) v => wkS_V e _ (ssnd v);
     ord := fun o : OE (ext G A) => projT2 o;
     coh := fun (e : Env (ext G A)) v => wkS_ost e v _ _ |}.

Section J.
Variables (G : SCtx) (A : STy G) (a : STm A).

Definition IdA : STy (ext G A) := IdT (wkTy A A) (wkTm A a) (var A).
Definition GJ : SCtx := ext (ext G A) IdA.
Variable C : STy GJ.

(** The based path space, its centre and contraction. *)
Definition Sp (o : OE G) : Type := {x : To A o & ord a o = x}.
Definition io (o : OE G) (u : Sp o) : OE GJ :=
  existT (fun o' : OE (ext G A) => To IdA o') (existT _ o (projT1 u)) (projT2 u).
Definition cS (o : OE G) : Sp o := existT _ (ord a o) eq_refl.
Definition kap (o : OE G) (u : Sp o) : cS o = u :=
  match u as u' return cS o = u' with
  | existT _ x y => match y as y' in _ = x' return cS o = existT _ x' y' with eq_refl => eq_refl end
  end.
Definition spath (o : OE G) (u v : Sp o) : u = v := eq_trans (eq_sym (kap o u)) (kap o v).

Lemma Sp_prop (o : OE G) (u v : Sp o) (p q : u = v) : p = q.
Proof.
  assert (H : forall w (p : u = w), p = spath o u w).
  { intros w p'. destruct p'. symmetry. apply eq_trans_sym_inv_l. }
  rewrite (H v p), (H v q). reflexivity.
Qed.

Definition TC (o : OE G) (u : Sp o) : Type := To C (io o u).

Lemma rew_SS (o : OE G) {u v w : Sp o} (p : v = w) (q : u = v) (r : u = w) (d : TC o u) :
  rew [TC o] p in rew [TC o] q in d = rew [TC o] r in d.
Proof.
  rewrite <- (rew_trans (TC o) q p). rewrite (Sp_prop o u w (eq_trans q p) r). reflexivity.
Qed.

(** The ordinary [J]: transport from the centre. *)
Definition Jo (o : OE G) (u : Sp o) (d0 : TC o (cS o)) : TC o u := rew [TC o] kap o u in d0.

(** A path shape over [b] becomes a shape of the motive's path type at [b]. *)
Fixpoint pconv (b : STm A) r (p : Sh (IdT A a b) r) : Sh IdA (pairE A r (sh b r)) :=
  match p with
  | sLift f => @sLift (ext G A) IdA (pairE A r (sh b r))
                 (fun v => eq_trans (f (sfst v)) (eq_sym (coh b r (sfst v))))
  | sStr e => @sStr (ext G A) IdA (pairE A r (sh b r)) (f_equal (@wkS G A A (pairE A r (sh b r))) e)
  | sGd D k => sGd D (fun d => pconv b r (k d))
  end.

Fixpoint pconv_V (b : STm A) r (p : Sh (IdT A a b) r) : SV p -> SV (pconv b r p) :=
  match p return SV p -> SV (pconv b r p) with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (pconv_V b r (k (sfst v)) (ssnd v)) end.

Fixpoint pconv_Vi (b : STm A) r (p : Sh (IdT A a b) r) : SV (pconv b r p) -> SV p :=
  match p return SV (pconv b r p) -> SV p with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (pconv_Vi b r (k (sfst v)) (ssnd v)) end.

Definition envJ (b : STm A) r (p : Sh (IdT A a b) r) : Env GJ :=
  pairE IdA (pairE A r (sh b r)) (pconv b r p).
Definition vJ (b : STm A) r (vr : EV r) p (vp : SV p) : EV (envJ b r p) :=
  sand (sand vr (shV b r vr)) (pconv_V b r p vp).

(** The ordinary point of a shape point. *)
Definition uJ' r (vr : EV r) (y : Sh A r) (vy : SV y) (w : Sh IdA (pairE A r y)) (vw : SV w) :
    Sp (std r vr) :=
  existT _ (ost vr y vy) (ost (r := pairE A r y) (sand vr vy) w vw).
Definition uJ (b : STm A) r (vr : EV r) p (vp : SV p) : Sp (std r vr) :=
  uJ' r vr (sh b r) (shV b r vr) (pconv b r p) (pconv_V b r p vp).
Definition uT (b : STm A) (q : STm (IdT A a b)) (o : OE G) : Sp o := existT _ (ord b o) (ord q o).

(** The motive at [b] and [q]. *)
Definition CS (b : STm A) (q : STm (IdT A a b)) : STy G :=
  {| P0 := fun r => P0 C (envJ b r (sh q r));
     V0 := fun r p => V0 C p;
     To := fun o => TC o (uT b q o);
     ost0 := fun r vr p vp =>
       rew [TC (std r vr)] spath _ (uJ b r vr (sh q r) (shV q r vr)) (uT b q (std r vr)) in
         (ost0 C (r := envJ b r (sh q r)) (vJ b r vr (sh q r) (shV q r vr)) p vp
          : TC (std r vr) (uJ b r vr (sh q r) (shV q r vr))) |}.

Fixpoint convJ (b : STm A) (q : STm (IdT A a b)) r (s : Sh C (envJ b r (sh q r))) :
    Sh (CS b q) r :=
  match s with
  | sLift f => @sLift G (CS b q) r (fun vr =>
      rew [TC (std r vr)] spath _ (uJ b r vr (sh q r) (shV q r vr)) (uT b q (std r vr)) in
        (f (vJ b r vr (sh q r) (shV q r vr)) : TC (std r vr) (uJ b r vr (sh q r) (shV q r vr))))
  | sStr p => @sStr G (CS b q) r p
  | sGd D k => sGd D (fun d => convJ b q r (k d))
  end.

Fixpoint convJ_V b q r (s : Sh C (envJ b r (sh q r))) : SV s -> SV (convJ b q r s) :=
  match s return SV s -> SV (convJ b q r s) with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (convJ_V b q r (k (sfst v)) (ssnd v)) end.

Lemma convJ_ost b q r (vr : EV r) (s : Sh C (envJ b r (sh q r))) (vs : SV s) :
  ost vr (convJ b q r s) (convJ_V b q r s vs)
  = rew [TC (std r vr)] spath _ (uJ b r vr (sh q r) (shV q r vr)) (uT b q (std r vr)) in
      (ost (vJ b r vr (sh q r) (shV q r vr)) s vs : TC (std r vr) (uJ b r vr (sh q r) (shV q r vr))).
Proof. induction s as [f | p | D k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.

Fixpoint unconvJ (b : STm A) (q : STm (IdT A a b)) r (s : Sh (CS b q) r) :
    Sh C (envJ b r (sh q r)) :=
  match s with
  | sLift f => @sLift GJ C (envJ b r (sh q r)) (fun v =>
      rew [TC (std r (sfst (sfst v)))]
        spath _ (uT b q (std r (sfst (sfst v)))) (uJ b r (sfst (sfst v)) (sh q r) (shV q r (sfst (sfst v)))) in
        f (sfst (sfst v)))
  | sStr p => @sStr GJ C (envJ b r (sh q r)) p
  | sGd D k => sGd D (fun d => unconvJ b q r (k d))
  end.

Fixpoint unconvJ_V b q r (s : Sh (CS b q) r) : SV s -> SV (unconvJ b q r s) :=
  match s return SV s -> SV (unconvJ b q r s) with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (unconvJ_V b q r (k (sfst v)) (ssnd v)) end.

Lemma unconvJ_ost b q r (vr : EV r) (s : Sh (CS b q) r) (vs : SV s) :
  rew [TC (std r vr)] spath _ (uJ b r vr (sh q r) (shV q r vr)) (uT b q (std r vr)) in
    (ost (vJ b r vr (sh q r) (shV q r vr)) (unconvJ b q r s) (unconvJ_V b q r s vs)
     : TC (std r vr) (uJ b r vr (sh q r) (shV q r vr)))
  = ost vr s vs.
Proof.
  induction s as [f | p | D k IH]; cbn.
  - refine (eq_trans (rew_SS _ _ _ eq_refl _) eq_refl).
  - reflexivity.
  - apply IH.
Qed.

(** [J] on shapes. *)
Section JS.
Variables (r : Env G) (dd : Sh C (envJ a r (@sStr G (IdT A a a) r eq_refl)))
          (vdd : forall vr : EV r, SV dd) (b : STm A).

Definition D0 (vr : EV r) : TC (std r vr) (cS (std r vr)) :=
  rew [TC (std r vr)] spath _ (uJ a r vr (@sStr G (IdT A a a) r eq_refl) stt) (cS (std r vr)) in
    (ost (vJ a r vr (@sStr G (IdT A a a) r eq_refl) stt) dd (vdd vr)
     : TC (std r vr) (uJ a r vr (@sStr G (IdT A a a) r eq_refl) stt)).

Definition JSstr (y : Sh A r) (e : sh a r = y) :
    Sh C (pairE IdA (pairE A r y) (@sStr (ext G A) IdA (pairE A r y) (f_equal (@wkS G A A (pairE A r y)) e))) :=
  match e as e' in _ = y'
    return Sh C (pairE IdA (pairE A r y') (@sStr (ext G A) IdA (pairE A r y') (f_equal (@wkS G A A (pairE A r y')) e')))
  with eq_refl => dd end.

Definition JS (p : Sh (IdT A a b) r) : Sh C (envJ b r p) :=
  match p with
  | sLift f => @sLift GJ C (envJ b r (sLift f)) (fun v =>
      Jo (std r (sfst (sfst v))) (uJ b r (sfst (sfst v)) (sLift f) stt) (D0 (sfst (sfst v))))
  | sStr e => JSstr (sh b r) e
  | sGd D k => @sLift GJ C (envJ b r (sGd D k)) (fun v =>
      Jo (std r (sfst (sfst v))) (uJ b r (sfst (sfst v)) (sGd D k) (pconv_Vi b r (sGd D k) (ssnd v))) (D0 (sfst (sfst v))))
  end.

Lemma JSstr_V (vr : EV r) (y : Sh A r) (e : sh a r = y) : SV (JSstr y e).
Proof. destruct e. exact (vdd vr). Qed.

Definition JS_V (vr : EV r) (p : Sh (IdT A a b) r) : SV p -> SV (JS p) :=
  match p return SV p -> SV (JS p) with
  | sLift _ => fun _ => stt
  | sStr e => fun _ => JSstr_V vr (sh b r) e
  | sGd D k => fun _ => stt end.

Lemma JSstr_ost (vr : EV r) (y : Sh A r) (e : sh a r = y) (vy : SV y) (w : Sp (std r vr)) vm :
  let ws := @sStr (ext G A) IdA (pairE A r y) (f_equal (@wkS G A A (pairE A r y)) e) in
  rew [TC (std r vr)] spath _ (uJ' r vr y vy ws stt) w in
    (ost (r := pairE IdA (pairE A r y) ws) (sand (sand vr vy) stt) (JSstr y e) vm
     : TC (std r vr) (uJ' r vr y vy ws stt))
  = Jo (std r vr) w (D0 vr).
Proof. destruct e. cbv zeta. symmetry. apply rew_SS. Qed.

Lemma JS_ost (vr : EV r) (p : Sh (IdT A a b) r) (vp : SV p) (w : Sp (std r vr)) :
  rew [TC (std r vr)] spath _ (uJ b r vr p vp) w in
    (ost (vJ b r vr p vp) (JS p) (JS_V vr p vp) : TC (std r vr) (uJ b r vr p vp))
  = Jo (std r vr) w (D0 vr).
Proof.
  destruct p as [f | e | D k]; cbn.
  - apply rew_SS.
  - exact (JSstr_ost vr (sh b r) e (shV b r vr) w _).
  - apply rew_SS.
Qed.
End JS.

Definition Jterm (d : STm (CS a (reflT A a))) (b : STm A) (q : STm (IdT A a b)) : STm (CS b q).
Proof.
  pose (dd := fun r => unconvJ a (reflT A a) r (sh d r)).
  pose (vdd := fun r (vr : EV r) => unconvJ_V a (reflT A a) r (sh d r) (shV d r vr)).
  refine {| sh := fun r => convJ b q r (JS r (dd r) (vdd r) b (sh q r));
            shV := fun r vr => convJ_V b q r _ (JS_V r (dd r) (vdd r) b vr (sh q r) (shV q r vr));
            ord := fun o => Jo o (uT b q o) (ord d o) |}.
  intros r vr. rewrite convJ_ost. rewrite JS_ost. f_equal.
  unfold D0, dd, vdd.
  exact (eq_trans (unconvJ_ost a (reflT A a) r vr (sh d r) (shV d r vr)) (coh d r vr)).
Defined.

End J.

(** [J]-β on [refl]: the shape is [d]'s, up to the conversions of the
    substituted motive, and the ordinary reading is [d]'s,
    judgementally. *)
Lemma J_beta_sh {G} (A : STy G) (a : STm A) (C : STy (GJ G A a)) (d : STm (CS G A a C a (reflT A a))) r :
  sh (Jterm G A a C d a (reflT A a)) r
  = convJ G A a C a (reflT A a) r (unconvJ G A a C a (reflT A a) r (sh d r)).
Proof. reflexivity. Qed.

Lemma J_beta_ord {G} (A : STy G) (a : STm A) (C : STy (GJ G A a)) (d : STm (CS G A a C a (reflT A a))) o :
  ord (Jterm G A a C d a (reflT A a)) o = ord d o.
Proof. reflexivity. Qed.

(** ** The conversion rule

    Two semantic types with equal ordinary readings (up to a path)
    convert terms by re-lifting the bridge, guarded by the
    environment's validity. Validity and coherence are preserved;
    structure is not. This is how a term read at a semantic substitution
    is converted to the reading of the substituted normal type in
    ordinary positions. In crisp positions substitution is strict
    ([substCr]), so no conversion is needed there. *)
Definition relift {G} (A B : STy G) (E : forall o, To A o = To B o) (t : STm A) : STm B.
Proof.
  refine {| sh := fun r => sGd (EV r) (fun vr =>
              @sLift G B r (fun _ => rew [fun T : Type => T] E _ in ost vr (sh t r) (shV t r vr)));
            shV := fun r vr => sand vr stt;
            ord := fun o => rew [fun T : Type => T] E o in ord t o |}.
  intros r vr. cbn. exact (f_equal (fun x => rew [fun T : Type => T] E _ in x) (coh t r vr)).
Defined.

(** ** Propositions in contexts (E73)

    A proof has no ordinary component in [Type]: ordinary environments
    of [G, q : Q] are [sSig (OE G) Q], a primitive record with an [SProp]
    field, so families over it cannot tell proofs apart, and its η is
    judgemental. A proof has no shape either: the shape environment is
    [G]'s, and the proposition joins validity. A [Π] over a proposition
    has the body's shapes as its shapes, with no respect data, and
    application to a proof leaves the shape unchanged. *)
Record sSig (A : Type) (Q : A -> SProp) : Type := ssig { s1 : A; s2 : Q s1 }.
Arguments ssig {A Q} _ _. Arguments s1 {A Q} _. Arguments s2 {A Q} _.

Definition extP (G : SCtx) (Q : OE G -> SProp) : SCtx :=
  {| Env := Env G;
     EV := fun r => sAnd (EV r) (fun vr => Q (std r vr));
     OE := sSig (OE G) Q;
     std := fun r v => ssig (std r (sfst v)) (ssnd v) |}.

Definition PiP {G} (Q : OE G -> SProp) (B : STy (extP G Q)) : STy G :=
  {| P0 := fun r : Env G => Sh B r;
     V0 := fun (r : Env G) h => forall (vr : EV (s := G) r) (q : Q (std (s := G) r vr)), SV h;
     To := fun o : OE G => forall q : Q o, To B (ssig o q);
     ost0 := fun (r : Env G) (vr : EV (s := G) r) h vh q =>
       ost (G := extP G Q) (r := r) (sand vr q) h (vh vr q) |}.

Definition lamP {G} (Q : OE G -> SProp) (B : STy (extP G Q)) (t : STm B) : STm (PiP Q B).
Proof.
  refine {| sh := fun r => @sStr G (PiP Q B) r (sh t r);
            shV := fun r vr => (fun vr' q => shV t r (sand vr' q)) : V0 (PiP Q B) (sh t r);
            ord := fun o q => ord t (ssig o q) |}.
  intros r vr. apply sfext. intros q. exact (coh t r (sand vr q)).
Defined.

(** A proof in context, and the body at it. *)
Definition substP {G} (Q : OE G -> SProp) (B : STy (extP G Q)) (pf : forall o, Q o) : STy G :=
  {| P0 := fun r : Env G => P0 B r; V0 := fun (r : Env G) p => V0 B p;
     To := fun o : OE G => To B (ssig o (pf o));
     ost0 := fun (r : Env G) (vr : EV (s := G) r) p v => ost0 B (r := r) (sand vr (pf _)) p v |}.

Fixpoint convP {G} {Q : OE G -> SProp} {B : STy (extP G Q)} (pf : forall o, Q o) r
    (s : Sh B r) : Sh (substP Q B pf) r :=
  match s with
  | sLift f => @sLift G (substP Q B pf) r (fun vr => f (sand vr (pf _)))
  | sStr p => @sStr G (substP Q B pf) r p
  | sGd D k => sGd D (fun d => convP pf r (k d))
  end.

Fixpoint convP_V {G} {Q : OE G -> SProp} {B : STy (extP G Q)} (pf : forall o, Q o) r
    (s : Sh B r) : SV s -> SV (convP pf r s) :=
  match s return SV s -> SV (convP pf r s) with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (convP_V pf r (k (sfst v)) (ssnd v)) end.

Lemma convP_ost {G} {Q : OE G -> SProp} {B : STy (extP G Q)} (pf : forall o, Q o) (r : Env G)
    (vr : EV (s := G) r) (s : Sh B r) (vs : SV s) :
  ost (G := G) vr (convP pf r s) (convP_V pf r s vs)
  = ost (G := extP G Q) (r := r) (sand vr (pf _)) s vs.
Proof. induction s as [f | p | D k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.

Fixpoint appPS {G} {Q : OE G -> SProp} {B : STy (extP G Q)} (pf : forall o, Q o) r
    (F : Sh (PiP Q B) r) : Sh (substP Q B pf) r :=
  match F with
  | sLift g => @sLift G (substP Q B pf) r (fun vr => g vr (pf _))
  | sStr h => convP pf r h
  | sGd D k => sGd D (fun d => appPS pf r (k d))
  end.

Fixpoint appPS_V {G} {Q : OE G -> SProp} {B : STy (extP G Q)} (pf : forall o, Q o) (r : Env G)
    (vr : EV (s := G) r)
    (F : Sh (PiP Q B) r) : SV F -> SV (appPS pf r F) :=
  match F return SV F -> SV (appPS pf r F) with
  | sLift _ => fun _ => stt
  | sStr h => fun v => convP_V pf r h (v vr (pf _))
  | sGd D k => fun v => sand (sfst v) (appPS_V pf r vr (k (sfst v)) (ssnd v)) end.

Lemma appPS_ost {G} {Q : OE G -> SProp} {B : STy (extP G Q)} (pf : forall o, Q o) (r : Env G)
    (vr : EV (s := G) r) (F : Sh (PiP Q B) r) (vF : SV F) :
  ost (G := G) vr (appPS pf r F) (appPS_V pf r vr F vF) = ost (G := G) vr F vF (pf _).
Proof.
  induction F as [g | h | D k IH]; cbn.
  - reflexivity.
  - apply convP_ost.
  - apply IH.
Qed.

Definition appP {G} (Q : OE G -> SProp) (B : STy (extP G Q)) (f : STm (PiP Q B))
    (pf : forall o, Q o) : STm (substP Q B pf).
Proof.
  refine {| sh := fun r => appPS pf r (sh f r);
            shV := fun r vr => appPS_V pf r vr (sh f r) (shV f r vr);
            ord := fun o => ord f o (pf o) |}.
  intros r vr. rewrite appPS_ost. exact (f_equal (fun g => g (pf _)) (coh f r vr)).
Defined.

(** β: the shape of [(λ q. t) p] is [t]'s, up to the conversion, and
    its ordinary reading is [t]'s at the proof, judgementally. *)
Lemma appP_beta_sh {G} (Q : OE G -> SProp) (B : STy (extP G Q)) (t : STm B) pf r :
  sh (appP Q B (lamP Q B t) pf) r = convP pf r (sh t r).
Proof. reflexivity. Qed.

Lemma appP_beta_ord {G} (Q : OE G -> SProp) (B : STy (extP G Q)) (t : STm B) pf o :
  ord (appP Q B (lamP Q B t) pf) o = ord t (ssig o (pf o)).
Proof. reflexivity. Qed.

(** ** Unions over carriers (E71, E72)

    A family shape-constant in an index [k : X] is read as one carrier
    [P r] with a structure at each index: validity, bridge into the
    fibre [TA o k], lift, and guarded points, with the two laws. The
    family at an index term [a] is a semantic type ([Tat]), and its
    shapes enter the carrier by [toCar]. A union is read by
    observation: its shapes are the carrier, and its bridge evaluates
    the observations' shape-mode readings on them, which needs no
    index. [pack] is coherent, and ordinary [unpack] into an observation
    has β on ordinary readings. *)
Inductive sEx {A : Type} (Pr : A -> SProp) : SProp := sexi (a : A) (p : Pr a).
Arguments sexi {A Pr} a p.

Section Union.
Variable G : SCtx.
Variable X : Type.
Record ICar := {
  cP : Env G -> Type;
  cTA : OE G -> X -> Type;
  cV : forall r (vr : EV r) (k : X), cP r -> SProp;
  cstd : forall r (vr : EV r) k p, cV r vr k p -> cTA (std r vr) k;
  clift : forall r (vr : EV r) k, cTA (std r vr) k -> cP r;
  cVlift : forall r vr k x, cV r vr k (clift r vr k x);
  clat : forall r (D : SProp), (D -> cP r) -> cP r;
  cVlat : forall r vr k D (f : D -> cP r) (d : D), cV r vr k (f d) -> cV r vr k (clat r D f);
  c_unl : forall r vr k x, cstd r vr k (clift r vr k x) (cVlift r vr k x) = x;
  c_lat : forall r vr k D f d v, cstd r vr k (clat r D f) (cVlat r vr k D f d v) = cstd r vr k (f d) v
}.
Variable T : ICar.

(** The family at an index term, read ordinarily. *)
Definition Tat (a : OE G -> X) : STy G :=
  {| P0 := cP T; V0 := fun r p => forall vr : EV r, cV T r vr (a (std r vr)) p;
     To := fun o => cTA T o (a o);
     ost0 := fun r vr p v => cstd T r vr _ p (v vr) |}.

Fixpoint toCar (a : OE G -> X) r (s : Sh (Tat a) r) : cP T r :=
  match s with
  | sLift f => clat T r (EV r) (fun vr => clift T r vr _ (f vr))
  | sStr p => p
  | sGd D k => clat T r D (fun d => toCar a r (k d))
  end.

Fixpoint toCar_V (a : OE G -> X) r (vr : EV r) (s : Sh (Tat a) r) :
    SV s -> cV T r vr (a (std r vr)) (toCar a r s) :=
  match s return SV s -> cV T r vr (a (std r vr)) (toCar a r s) with
  | sLift f => fun _ => cVlat T r vr _ (EV r) _ vr (cVlift T r vr _ (f vr))
  | sStr p => fun v => v vr
  | sGd D k => fun v => cVlat T r vr _ D _ (sfst v) (toCar_V a r vr (k (sfst v)) (ssnd v))
  end.

Lemma toCar_ost (a : OE G -> X) r (vr : EV r) (s : Sh (Tat a) r) (vs : SV s) :
  cstd T r vr _ (toCar a r s) (toCar_V a r vr s vs) = ost vr s vs.
Proof.
  induction s as [f | p | D k IH]; cbn.
  - rewrite (c_lat T). apply (c_unl T).
  - reflexivity.
  - rewrite (c_lat T). apply IH.
Qed.

(** Observations: index-free result types, ordinary readings, and
    shape-mode readings on the carrier, valid and coherent at every
    index. *)
Variable W : Type.
Variable C : W -> STy G.
Variable obs : forall w o k, cTA T o k -> To (C w) o.
Variable obsS : forall w r, cP T r -> Sh (C w) r.
Hypothesis obsS_V : forall w r vr k p, cV T r vr k p -> SV (obsS w r p).
Hypothesis obsS_coh : forall w r vr k p (v : cV T r vr k p),
    ost vr (obsS w r p) (obsS_V w r vr k p v) = obs w (std r vr) k (cstd T r vr k p v).

Definition VU r (vr : EV r) (p : cP T r) : SProp := sEx (fun k => cV T r vr k p).
Definition VU_obs w r vr p (v : VU r vr p) : SV (obsS w r p) :=
  match v with sexi k vk => obsS_V w r vr k p vk end.

Definition Ex : STy G :=
  {| P0 := cP T; V0 := fun r p => forall vr : EV r, VU r vr p;
     To := fun o => forall w, To (C w) o;
     ost0 := fun r vr p v w => ost vr (obsS w r p) (VU_obs w r vr p (v vr)) |}.

Definition pack (a : OE G -> X) (t : STm (Tat a)) : STm Ex.
Proof.
  refine {| sh := fun r => @sStr G Ex r (toCar a r (sh t r));
            shV := fun r vr => (fun vr' => sexi (Pr := fun k => cV T r vr' k (toCar a r (sh t r)))
                                 (a (std r vr')) (toCar_V a r vr' (sh t r) (shV t r vr')))
                               : V0 Ex (toCar a r (sh t r));
            ord := fun o w => obs w o (a o) (ord t o) |}.
  intros r vr. apply fext. intros w. cbn.
  refine (eq_trans (obsS_coh w r vr (a (std r vr)) _ (toCar_V a r vr (sh t r) (shV t r vr))) _).
  f_equal. rewrite toCar_ost. apply (coh t r vr).
Defined.

(** Ordinary [unpack] into the observation [w]. *)
Fixpoint unpackS w r (u : Sh Ex r) : Sh (C w) r :=
  match u with
  | sLift f => @sLift G (C w) r (fun vr => f vr w)
  | sStr p => obsS w r p
  | sGd D k => sGd D (fun d => unpackS w r (k d))
  end.

Fixpoint unpackS_V w r (vr : EV r) (u : Sh Ex r) : SV u -> SV (unpackS w r u) :=
  match u return SV u -> SV (unpackS w r u) with
  | sLift _ => fun _ => stt
  | sStr p => fun v => VU_obs w r vr p (v vr)
  | sGd D k => fun v => sand (sfst v) (unpackS_V w r vr (k (sfst v)) (ssnd v))
  end.

Lemma unpackS_ost w r (vr : EV r) (u : Sh Ex r) (vu : SV u) :
  ost vr (unpackS w r u) (unpackS_V w r vr u vu) = ost vr u vu w.
Proof. induction u as [f | p | D k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.

Definition unpack w (u : STm Ex) : STm (C w).
Proof.
  refine {| sh := fun r => unpackS w r (sh u r);
            shV := fun r vr => unpackS_V w r vr (sh u r) (shV u r vr);
            ord := fun o => ord u o w |}.
  intros r vr. rewrite unpackS_ost. exact (f_equal (fun g => g w) (coh u r vr)).
Defined.

(** β on ordinary readings, judgementally; on shapes, the observation's
    shape-mode reading of the carrier shape. *)
Lemma unpack_beta_ord w a t o : ord (unpack w (pack a t)) o = obs w o (a o) (ord t o).
Proof. reflexivity. Qed.

Lemma unpack_beta_sh w a t r : sh (unpack w (pack a t)) r = obsS w r (toCar a r (sh t r)).
Proof. reflexivity. Qed.

(** Intersections: a shape valid at every index. Instantiation keeps a
    structured shape, so the instances at two indices have the same
    carrier image ([∀]-Irr on shapes, judgementally); the ordinary
    reading here is the product over indices. *)
Definition All : STy G :=
  {| P0 := cP T; V0 := fun r p => forall (vr : EV r) k, cV T r vr k p;
     To := fun o => forall k, cTA T o k;
     ost0 := fun r vr p v k => cstd T r vr k p (v vr k) |}.

Fixpoint instS (a : OE G -> X) r (g : Sh All r) : Sh (Tat a) r :=
  match g with
  | sLift f => @sLift G (Tat a) r (fun vr => f vr (a (std r vr)))
  | sStr p => @sStr G (Tat a) r p
  | sGd D k => sGd D (fun d => instS a r (k d))
  end.

Fixpoint instS_V (a : OE G -> X) r (g : Sh All r) : SV g -> SV (instS a r g) :=
  match g return SV g -> SV (instS a r g) with
  | sLift _ => fun _ => stt
  | sStr p => fun v => (fun vr => v vr (a (std r vr))) : V0 (Tat a) p
  | sGd D k => fun v => sand (sfst v) (instS_V a r (k (sfst v)) (ssnd v))
  end.

Lemma instS_ost (a : OE G -> X) r (vr : EV r) (g : Sh All r) (vg : SV g) :
  ost vr (instS a r g) (instS_V a r g vg) = ost vr g vg (a (std r vr)).
Proof. induction g as [f | p | D k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.

Definition inst (g : STm All) (a : OE G -> X) : STm (Tat a).
Proof.
  refine {| sh := fun r => instS a r (sh g r);
            shV := fun r vr => instS_V a r (sh g r) (shV g r vr);
            ord := fun o => ord g o (a o) |}.
  intros r vr. rewrite instS_ost. exact (f_equal (fun h => h (a (std r vr))) (coh g r vr)).
Defined.

(** [∀]-Irr on shapes: on a structured intersection shape, the
    instances at any two indices have the same carrier image. *)
Lemma inst_irr (g : STm All) a b r p :
  sh g r = sStr p -> toCar a r (sh (inst g a) r) = toCar b r (sh (inst g b) r).
Proof. cbn. intros ->. reflexivity. Qed.


(** Coercion along an index path. The family's ordinary reading has a
    squashed transport with an identity law; the readback reads [coe]
    through the squash, so [coe_e v] and [coe_{e'} v] are convertible.
    A structured shape is kept, with validity moved along the path, and
    a lift is transported. Coherence needs only the identity law, by
    path induction on the ordinary path. *)
Variable trP : forall o k k', Sq (k = k') -> cTA T o k -> cTA T o k'.
Hypothesis trP_id : forall o k (q : Sq (k = k)) x, trP o k k q x = x.

Definition sq_trV r (vr : EV r) {k k'} (q : Sq (k = k')) p : cV T r vr k p -> cV T r vr k' p :=
  match q return cV T r vr k p -> cV T r vr k' p with
  | sq e => match e in _ = y return cV T r vr k p -> cV T r vr y p with
            eq_refl => fun v => v end end.

(** The shape map sees the path only through its squash. *)
Fixpoint coeS (a b : OE G -> X) (es : forall o, Sq (a o = b o)) r (s : Sh (Tat a) r) :
    Sh (Tat b) r :=
  match s with
  | sLift f => @sLift G (Tat b) r (fun vr => trP _ _ _ (es (std r vr)) (f vr))
  | sStr p => @sStr G (Tat b) r p
  | sGd D k => sGd D (fun d => coeS a b es r (k d))
  end.

Fixpoint coeS_V (a b : OE G -> X) (es : forall o, Sq (a o = b o)) r (s : Sh (Tat a) r) :
    SV s -> SV (coeS a b es r s) :=
  match s return SV s -> SV (coeS a b es r s) with
  | sLift _ => fun v => v
  | sStr p => fun v => (fun vr => sq_trV r vr (es (std r vr)) p (v vr)) : V0 (Tat b) p
  | sGd D k => fun v => sand (sfst v) (coeS_V a b es r (k (sfst v)) (ssnd v))
  end.

Lemma cstd_tr r (vr : EV r) k k' (q : k = k') p (v : cV T r vr k p) :
  cstd T r vr k' p (sq_trV r vr (sq q) p v) = trP (std r vr) k k' (sq q) (cstd T r vr k p v).
Proof. destruct q. symmetry. apply trP_id. Qed.

Lemma coeS_ost (a b : OE G -> X) (e : forall o, a o = b o) r (vr : EV r)
    (s : Sh (Tat a) r) (vs : SV s) :
  ost vr (coeS a b (fun o => sq (e o)) r s) (coeS_V a b (fun o => sq (e o)) r s vs)
  = trP _ _ _ (sq (e (std r vr))) (ost vr s vs).
Proof.
  induction s as [f | p | D k IH]; cbn.
  - reflexivity.
  - apply cstd_tr.
  - apply IH.
Qed.

Definition coeT (a b : OE G -> X) (e : forall o, a o = b o) (v : STm (Tat a)) : STm (Tat b).
Proof.
  refine {| sh := fun r => coeS a b (fun o => sq (e o)) r (sh v r);
            shV := fun r vr => coeS_V a b (fun o => sq (e o)) r (sh v r) (shV v r vr);
            ord := fun o => trP o _ _ (sq (e o)) (ord v o) |}.
  intros r vr. rewrite coeS_ost. exact (f_equal (trP _ _ _ _) (coh v r vr)).
Defined.

(** [coe] does not depend on the path: its shapes and ordinary reading
    are the same, judgementally (only the coherence proof mentions the
    path). *)
Lemma coeT_irr_sh a b (e e' : forall o, a o = b o) v r : sh (coeT a b e v) r = sh (coeT a b e' v) r.
Proof. reflexivity. Qed.
Lemma coeT_irr_ord a b (e e' : forall o, a o = b o) v o : ord (coeT a b e v) o = ord (coeT a b e' v) o.
Proof. reflexivity. Qed.

(** Coe-Irr on shapes: a structured shape is kept. *)
Lemma coeT_sh a b e v r p :
  sh v r = @sStr G (Tat a) r p -> sh (coeT a b e v) r = @sStr G (Tat b) r p.
Proof. cbn. intros ->. reflexivity. Qed.

End Union.

(** ** [Param] in the semantic readback (E78)

    [Param(I)] read as a semantic type: structured shapes are [Param]
    shapes, the ordinary type is functorial relational continuations,
    and the bridge is evaluation. An opaque crisp [F] applied to an
    ordinary continuation [V] is [F]'s shape function at [V]'s lift; no
    observation reading and no lift into shape points is needed. At the
    evaluation of a crisp shape [s₀], [F]'s shape at [s₀] and at the lift
    of [fevR s₀] have the same ordinary value: respect. *)
Section ParamSem.
Variable SI : Type@{u0}.

Definition ParamT : STy G0 :=
  {| P0 := fun _ => RShape SI; V0 := fun _ _ => sUnit; To := fun _ => FContR SI;
     ost0 := fun _ _ s _ => fevR SI s |}.

(** An ordinary continuation, and a crisp shape, as terms. *)
Definition contTm (V : FContR SI) : STm ParamT :=
  {| sh := fun r => @sLift G0 ParamT r (fun _ => V); shV := fun _ _ => stt;
     ord := fun _ => V; coh := fun _ _ => eq_refl |}.
Definition shapeTm (s0 : RShape SI) : STm ParamT :=
  {| sh := fun r => @sStr G0 ParamT r s0; shV := fun _ _ => stt;
     ord := fun _ => fevR SI s0; coh := fun _ _ => eq_refl |}.

Variable B : STy (ext G0 ParamT).
Variable F : CConst (Pi ParamT B).

Definition F_at_cont (V : FContR SI) : STm (substTy ParamT B (contTm V)) :=
  app ParamT B (cstT F) (contTm V).

Lemma F_at_cont_ord V o : ord (F_at_cont V) o = match o with mkU1 _ => cord F V end.
Proof. destruct o. reflexivity. Qed.

(** Respect at a crisp shape: the same ordinary value at [s₀] and at the
    lift of its evaluation. *)
Lemma F_respect (s0 : RShape SI) v1 v2 :
  let sc : Sh ParamT u1 := @sStr G0 ParamT u1 s0 in
  let sl : Sh ParamT u1 := ol (A := ParamT) (r := u1) stt (fevR SI s0) in
  ost (G := ext G0 ParamT) (r := pairE ParamT u1 sc) (sand stt stt) (appS (csh F) sc) v1
  = ost (G := ext G0 ParamT) (r := pairE ParamT u1 sl) (sand stt stt) (appS (csh F) sl) v2.
Proof.
  intros sc sl.
  refine (eq_trans (appS_ost (G := G0) (r := u1) stt (csh F) (cshV F) sc stt (cord F) eq_refl v1) _).
  symmetry.
  exact (appS_ost (G := G0) (r := u1) stt (csh F) (cshV F) sl stt (cord F) eq_refl v2).
Qed.
End ParamSem.

(** ** [Bool] and a crisp [if]

    [Bool]'s shapes are lifts and guards only. [if] waits for the
    scrutinee: on a lift it is guarded by the environment's validity
    and chooses the branch's shape by the value; under a guard it
    passes the guard on. Coherence holds by cases on the value. *)
Definition BoolT (G : SCtx) : STy G :=
  {| P0 := fun _ => Empty_set; V0 := fun _ e => match e return SProp with end;
     To := fun _ => bool; ost0 := fun _ _ e => match e with end |}.

Fixpoint ifS {G} (C : STy G) r (b : Sh (BoolT G) r) (st sf : Sh C r) : Sh C r :=
  match b with
  | sLift f => sGd (EV r) (fun vr => if f vr then st else sf)
  | sStr e => match e with end
  | sGd D k => sGd D (fun d => ifS C r (k d) st sf)
  end.

Fixpoint ifS_V {G} (C : STy G) r (vr : EV r) (b : Sh (BoolT G) r) (st sf : Sh C r)
    (vt : SV st) (vf : SV sf) : SV b -> SV (ifS C r b st sf) :=
  match b return SV b -> SV (ifS C r b st sf) with
  | sLift f => fun _ => sand vr (match f vr as x return SV (if x then st else sf) with
                                 | true => vt | false => vf end)
  | sStr e => match e with end
  | sGd D k => fun v => sand (sfst v) (ifS_V C r vr (k (sfst v)) st sf vt vf (ssnd v))
  end.

Lemma ifS_ost {G} (C : STy G) r (vr : EV r) (b : Sh (BoolT G) r) (st sf : Sh C r)
    (vt : SV st) (vf : SV sf) (vb : SV b) :
  ost vr (ifS C r b st sf) (ifS_V C r vr b st sf vt vf vb)
  = if ost vr b vb then ost vr st vt else ost vr sf vf.
Proof.
  induction b as [f | e | D k IH]; cbn.
  - destruct (f vr); reflexivity.
  - destruct e.
  - apply IH.
Qed.

Definition ifT {G} (C : STy G) (b : STm (BoolT G)) (t f : STm C) : STm C.
Proof.
  refine {| sh := fun r => ifS C r (sh b r) (sh t r) (sh f r);
            shV := fun r vr => ifS_V C r vr (sh b r) (sh t r) (sh f r)
                                 (shV t r vr) (shV f r vr) (shV b r vr);
            ord := fun o => if ord b o then ord t o else ord f o |}.
  intros r vr. rewrite ifS_ost. rewrite (coh b r vr).
  destruct (ord b (std r vr)); [apply (coh t r vr) | apply (coh f r vr)].
Defined.

(** ** Dependent pairs

    A structured shape of [Σ(x : A). B] is a pair of shapes. [fst] and
    [snd] compute on structured pairs and on lifts. On a guarded pair,
    [snd] cannot pass under the guard, because the guard changes the
    environment of the second component; it returns the lift of the
    ordinary second projection, whose validity carries the guard's
    witness (as [J] does on a guarded path). *)
Definition SigT {G} (A : STy G) (B : STy (ext G A)) : STy G :=
  {| P0 := fun r => {s : Sh A r & Sh B (pairE A r s)};
     V0 := fun r p => sAnd (SV (projT1 p)) (fun _ => SV (projT2 p));
     To := fun o => {x : To A o & To B (existT _ o x)};
     ost0 := fun r vr p v =>
       existT _ (ost vr (projT1 p) (sfst v))
                (ost (r := pairE A r (projT1 p)) (sand vr (sfst v)) (projT2 p) (ssnd v)) |}.

Lemma sig_path {X : Type} {P : X -> Type} {x y : X} (e : x = y) {u : P x} {w : P y} :
  rew e in u = w -> existT P x u = existT P y w.
Proof. destruct e. intros H. destruct H. reflexivity. Defined.

Definition pairT {G} (A : STy G) (B : STy (ext G A)) (a : STm A) (b : STm (substTy A B a)) :
    STm (SigT A B).
Proof.
  refine {| sh := fun r => @sStr G (SigT A B) r
              (existT _ (sh a r) (unconv G A B a r (sh b r)));
            shV := fun r vr => (sand (B := fun _ => SV (unconv G A B a r (sh b r)))
                                  (shV a r vr) (unconv_V G A B a r (sh b r) (shV b r vr)))
                               : V0 (SigT A B) (existT _ (sh a r) (unconv G A B a r (sh b r)));
            ord := fun o => existT _ (ord a o) (ord b o) |}.
  intros r vr. cbn. apply (sig_path (coh a r vr)).
  refine (eq_trans _ (coh b r vr)). exact (unconv_ost G A B a r vr (sh b r) (shV b r vr)).
Defined.

Fixpoint fstS {G} {A : STy G} {B : STy (ext G A)} r (p : Sh (SigT A B) r) : Sh A r :=
  match p with
  | sLift f => @sLift G A r (fun vr => projT1 (f vr))
  | sStr q => projT1 q
  | sGd D k => sGd D (fun d => fstS r (k d))
  end.

Fixpoint fstS_V {G} {A : STy G} {B : STy (ext G A)} r (p : Sh (SigT A B) r) :
    SV p -> SV (fstS r p) :=
  match p return SV p -> SV (fstS r p) with
  | sLift _ => fun _ => stt
  | sStr q => fun v => sfst v
  | sGd D k => fun v => sand (sfst v) (fstS_V r (k (sfst v)) (ssnd v))
  end.

Fixpoint fstS_ost {G} {A : STy G} {B : STy (ext G A)} r (vr : EV r) (p : Sh (SigT A B) r) :
  forall vp : SV p, ost vr (fstS r p) (fstS_V r p vp) = projT1 (ost vr p vp) :=
  match p return forall vp : SV p, ost vr (fstS r p) (fstS_V r p vp) = projT1 (ost vr p vp) with
  | sLift _ => fun _ => eq_refl
  | sStr _ => fun _ => eq_refl
  | sGd D k => fun vp => fstS_ost r vr (k (sfst vp)) (ssnd vp)
  end.

Definition fstT {G} (A : STy G) (B : STy (ext G A)) (p : STm (SigT A B)) : STm A :=
  {| sh := fun r => fstS r (sh p r);
     shV := fun r vr => fstS_V r (sh p r) (shV p r vr);
     ord := fun o => projT1 (ord p o);
     coh := fun r vr => eq_trans (fstS_ost r vr (sh p r) (shV p r vr)) (f_equal (@projT1 _ _) (coh p r vr)) |}.

Definition sndS {G} {A : STy G} {B : STy (ext G A)} r (p : Sh (SigT A B) r) :
    Sh B (pairE A r (fstS r p)) :=
  match p as p0 return Sh B (pairE A r (fstS r p0)) with
  | sLift f => @sLift (ext G A) B (pairE A r (fstS r (sLift f)))
                 (fun v => projT2 (f (sfst v)))
  | sStr q => projT2 q
  | sGd D k => sGd (SV (sGd D k)) (fun vp => @sLift (ext G A) B (pairE A r (fstS r (sGd D k)))
                 (fun v => rew <- [fun x => To B (existT _ (std r (sfst v)) x)]
                             fstS_ost r (sfst v) (sGd D k) vp in
                           projT2 (ost (sfst v) (sGd D k) vp)))
  end.

Definition sndS_V {G} {A : STy G} {B : STy (ext G A)} r (p : Sh (SigT A B) r) :
    SV p -> SV (sndS r p) :=
  match p as p0 return SV p0 -> SV (sndS r p0) with
  | sLift _ => fun _ => stt
  | sStr q => fun v => ssnd v
  | sGd D k => fun vp => sand vp stt
  end.

Lemma sndS_ost {G} {A : STy G} {B : STy (ext G A)} r (vr : EV r) (p : Sh (SigT A B) r) (vp : SV p) :
  rew [fun x => To B (existT _ (std r vr) x)] fstS_ost r vr p vp in
    ost (r := pairE A r (fstS r p)) (sand vr (fstS_V r p vp)) (sndS r p) (sndS_V r p vp)
  = projT2 (ost vr p vp).
Proof.
  destruct p as [f | q | D k]; cbn.
  - reflexivity.
  - reflexivity.
  - apply (rew_opp_r (fun x => To B (existT _ (std r vr) x))).
Qed.

Lemma rew_projT2 {X : Type} {P : X -> Type} {u w : {x : X & P x}} (e : u = w) :
  rew [P] f_equal (@projT1 _ _) e in projT2 u = projT2 w.
Proof. destruct e. reflexivity. Qed.

Definition sndT {G} (A : STy G) (B : STy (ext G A)) (p : STm (SigT A B)) :
    STm (substTy A B (fstT A B p)).
Proof.
  refine {| sh := fun r => convSub (fstT A B p) r (sndS r (sh p r));
            shV := fun r vr => convSub_V (fstT A B p) r _ (sndS_V r (sh p r) (shV p r vr));
            ord := fun o => projT2 (ord p o) |}.
  intros r vr.
  pose (P := fun x => To B (existT _ (std r vr) x)).
  refine (eq_trans (convSub_ost (fstT A B p) r vr _ _) _).
  refine (eq_trans (rew_trans P (fstS_ost r vr (sh p r) (shV p r vr))
                      (f_equal (@projT1 _ _) (coh p r vr)) _) _).
  refine (eq_trans (f_equal (fun z => rew [P] f_equal (@projT1 _ _) (coh p r vr) in z)
                      (sndS_ost r vr (sh p r) (shV p r vr))) _).
  apply rew_projT2.
Defined.

(** β: on a structured pair, [fst] and [snd] return the components'
    shapes, judgementally. *)
Lemma fst_beta_sh {G} (A : STy G) (B : STy (ext G A)) a b r :
  sh (fstT A B (pairT A B a b)) r = sh a r.
Proof. reflexivity. Qed.

(** ** Sums, with a dependent eliminator

    A structured shape of [A + B] is a tagged shape. [case] on a
    structured shape runs the branch at the component's shape; on a
    lifted or guarded shape it is the lift of the ordinary [case],
    guarded by the scrutinee's validity. *)
Definition SumT {G} (A B : STy G) : STy G :=
  {| P0 := fun r => (Sh A r + Sh B r)%type;
     V0 := fun r p => match p with inl s => SV s | inr s => SV s end;
     To := fun o => (To A o + To B o)%type;
     ost0 := fun r vr p => match p as p0 return (match p0 with inl s => SV s | inr s => SV s end) -> _ with
                           | inl s => fun v => inl (ost vr s v)
                           | inr s => fun v => inr (ost vr s v) end |}.

Section Case.
Variables (G : SCtx) (A B : STy G) (C : STy (ext G (SumT A B))).

(** The motive at [inl x] and at [inr y]. *)
Definition Cinl : STy (ext G A) :=
  {| P0 := fun e : Env (ext G A) =>
             P0 C (pairE (SumT A B) (projT1 e) (@sStr G (SumT A B) _ (inl (projT2 e))));
     V0 := fun (e : Env (ext G A)) p => V0 C p;
     To := fun o : OE (ext G A) => To C (existT _ (projT1 o) (inl (projT2 o)));
     ost0 := fun (e : Env (ext G A)) (v : EV e) p vp =>
       ost0 C (r := pairE (SumT A B) (projT1 e) (@sStr G (SumT A B) _ (inl (projT2 e)))) v p vp |}.
Definition Cinr : STy (ext G B) :=
  {| P0 := fun e : Env (ext G B) =>
             P0 C (pairE (SumT A B) (projT1 e) (@sStr G (SumT A B) _ (inr (projT2 e))));
     V0 := fun (e : Env (ext G B)) p => V0 C p;
     To := fun o : OE (ext G B) => To C (existT _ (projT1 o) (inr (projT2 o)));
     ost0 := fun (e : Env (ext G B)) (v : EV e) p vp =>
       ost0 C (r := pairE (SumT A B) (projT1 e) (@sStr G (SumT A B) _ (inr (projT2 e)))) v p vp |}.

Fixpoint fromInl r (s : Sh A r) (t : Sh Cinl (pairE A r s)) :
    Sh C (pairE (SumT A B) r (@sStr G (SumT A B) r (inl s))) :=
  match t with
  | sLift f => @sLift (ext G (SumT A B)) C (pairE (SumT A B) r (@sStr G (SumT A B) r (inl s))) (fun v => f v)
  | sStr p => @sStr (ext G (SumT A B)) C _ p
  | sGd D k => sGd D (fun d => fromInl r s (k d))
  end.
Fixpoint fromInr r (s : Sh B r) (t : Sh Cinr (pairE B r s)) :
    Sh C (pairE (SumT A B) r (@sStr G (SumT A B) r (inr s))) :=
  match t with
  | sLift f => @sLift (ext G (SumT A B)) C (pairE (SumT A B) r (@sStr G (SumT A B) r (inr s))) (fun v => f v)
  | sStr p => @sStr (ext G (SumT A B)) C _ p
  | sGd D k => sGd D (fun d => fromInr r s (k d))
  end.

Fixpoint fromInl_V r s t : SV t -> SV (fromInl r s t) :=
  match t return SV t -> SV (fromInl r s t) with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (fromInl_V r s (k (sfst v)) (ssnd v)) end.
Fixpoint fromInr_V r s t : SV t -> SV (fromInr r s t) :=
  match t return SV t -> SV (fromInr r s t) with
  | sLift _ => fun v => v | sStr _ => fun v => v
  | sGd D k => fun v => sand (sfst v) (fromInr_V r s (k (sfst v)) (ssnd v)) end.

Lemma fromInl_ost r s (v : EV (pairE A r s)) t (vt : SV t) :
  ost (r := pairE (SumT A B) r (@sStr G (SumT A B) r (inl s))) v (fromInl r s t) (fromInl_V r s t vt) = ost v t vt.
Proof. induction t as [f | p | D k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.
Lemma fromInr_ost r s (v : EV (pairE B r s)) t (vt : SV t) :
  ost (r := pairE (SumT A B) r (@sStr G (SumT A B) r (inr s))) v (fromInr r s t) (fromInr_V r s t vt) = ost v t vt.
Proof. induction t as [f | p | D k IH]; cbn; [reflexivity | reflexivity | apply IH]. Qed.

Variables (cl : STm Cinl) (cr : STm Cinr).

(** The ordinary [case]. *)
Definition caseO (o : OE G) (x : To (SumT A B) o) : To C (existT _ o x) :=
  match x with inl a => ord cl (existT _ o a) | inr b => ord cr (existT _ o b) end.

Definition caseS r (p : Sh (SumT A B) r) : Sh C (pairE (SumT A B) r p) :=
  match p as p0 return Sh C (pairE (SumT A B) r p0) with
  | sStr (inl s) => fromInl r s (sh cl (pairE A r s))
  | sStr (inr s) => fromInr r s (sh cr (pairE B r s))
  | q => sGd (SV q) (fun vq => @sLift (ext G (SumT A B)) C (pairE (SumT A B) r q)
                (fun v => caseO (std r (sfst v)) (ost (sfst v) q vq)))
  end.

Definition caseS_V r (vr : EV r) (p : Sh (SumT A B) r) : SV p -> SV (caseS r p) :=
  match p as p0 return SV p0 -> SV (caseS r p0) with
  | sStr (inl s) => fun v => fromInl_V r s _ (shV cl (pairE A r s) (sand vr v))
  | sStr (inr s) => fun v => fromInr_V r s _ (shV cr (pairE B r s) (sand vr v))
  | sLift _ => fun v => sand v stt
  | sGd _ _ => fun v => sand v stt
  end.

Lemma caseS_ost r (vr : EV r) (p : Sh (SumT A B) r) (vp : SV p) :
  ost (r := pairE (SumT A B) r p) (sand vr vp) (caseS r p) (caseS_V r vr p vp)
  = caseO (std r vr) (ost vr p vp).
Proof.
  destruct p as [f | [s | s] | D k]; cbn.
  - reflexivity.
  - rewrite fromInl_ost. apply (coh cl (pairE A r s) (sand vr vp)).
  - rewrite fromInr_ost. apply (coh cr (pairE B r s) (sand vr vp)).
  - reflexivity.
Qed.
End Case.

Definition caseT {G} (A B : STy G) (C : STy (ext G (SumT A B)))
    (cl : STm (Cinl G A B C)) (cr : STm (Cinr G A B C)) (u : STm (SumT A B)) :
    STm (substTy (SumT A B) C u).
Proof.
  refine {| sh := fun r => convSub u r (caseS G A B C cl cr r (sh u r));
            shV := fun r vr => convSub_V u r _ (caseS_V G A B C cl cr r vr (sh u r) (shV u r vr));
            ord := fun o => caseO G A B C cl cr o (ord u o) |}.
  intros r vr. rewrite convSub_ost. rewrite caseS_ost.
  apply (apD_rew (fun x => To C (existT _ (std r vr) x)) (caseO G A B C cl cr (std r vr))).
Defined.

(** ** E63's case, with closed constants *)

Section E63.
Variable A : STy G0.
(** A closed opaque type family [u : A → U]. *)
Variable u : CConst (Pi A (U (ext G0 A))).

(** [u x], in context [x : A]. *)
Definition uX : STm (U (ext G0 (wkC A))) := toU (varW A) (appC A (U _) u (varW A)).
Definition D : STy G0 := Pi (wkC A) (El uX).

Definition Bool0 : STy (ext G0 D) :=
  {| P0 := fun _ => Empty_set; V0 := fun _ e => match e with end; To := fun _ => bool;
     ost0 := fun _ _ e => match e with end |}.

(** A closed opaque higher-order [w : (Π(x : A). El(u x)) → Bool]. *)
Variable w : CConst (Pi D Bool0).

(** For any body [t : El(u x)] in context [x : A], [w (λ x. t)] reads
    back, and its ordinary reading is [w]'s ordinary function at the
    ordinary [λ x. t]. *)
Definition example_E63 (t : STm (El uX)) : STm (substTy D Bool0 (lam (wkC A) (El uX) t)) :=
  app D Bool0 (cstT w) (lam (wkC A) (El uX) t).

Lemma example_E63_ord (t : STm (El uX)) :
  ord (example_E63 t) u1 = cord w (fun x => ord t (existT _ u1 x)).
Proof. reflexivity. Qed.
End E63.

End Dep2.
