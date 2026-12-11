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

From IGTT Require Import RBRel RBMod RBRawU.
Import EqNotations.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.
Set Primitive Projections.

Section Dep2.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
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
