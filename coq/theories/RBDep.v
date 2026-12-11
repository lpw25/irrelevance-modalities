(** * A dependent readback in the E66 style: Π, the universe, El, opaque constants

    [notes/two-step.md] E66–E68. A semantic type over a semantic context
    has:
    - structured shapes [P0] with validity [V0];
    - an ordinary type [To] over standard environments;
    - a bridge [ost0] from valid structured shapes to the ordinary type.

    Its shapes are [Sh A ρ := (∀ vρ, To (std ρ vρ)) + P0 ρ]: guarded
    ordinary values (the lifts) or structured shapes. So the bridge
    computes on lifts, and the lift of an ordinary value is
    [ol x := inl (λ _. x)] with [ost (ol x) = x] judgementally.

    A structured shape of [Π(x : A). B] is a shape function with
    *respect data*: at each valid point, an equation between the
    ordinary values of its results there and at the lift of the point's
    ordinary value. Lifted functions need none: their application
    computes ([appS]).

    A semantic term carries a shape in every environment, validity in
    valid ones, an ordinary reading, and *coherence*: the bridge of the
    shape is the ordinary reading.

    The combinators below are the typing rules: [lam], [app] (with type
    substitution [substTy]), the universe [U], [El], weakening, the
    variable, and opaque constants (arbitrary valid shapes). Each comes
    with its coherence, by construction. In particular:
    - an opaque type family [u : A → U] gives the family
      [x ↦ El(u x)];
    - an opaque higher-order constant whose domain is
      [Π(x : A). El(u x)] applies to a syntactic λ.

    That is E63's problem case, and it needs no 2-cell, no raw paths and
    no levels ([example_E63]).

    Function extensionality is a section hypothesis. No axioms. *)

From IGTT Require Import RBRel RBMod RBRawU.
Import EqNotations.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Section Dep.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

(** ** Contexts, types, terms *)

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

Definition Sh {G} (A : STy G) (r : Env G) : Type :=
  ((forall vr : EV r, To A (std r vr)) + P0 A r)%type.

Definition SV {G} (A : STy G) {r} (s : Sh A r) : SProp :=
  match s with inl _ => sUnit | inr p => V0 A p end.

Definition ost {G} (A : STy G) {r} (vr : EV r) (s : Sh A r) : SV A s -> To A (std r vr) :=
  match s return SV A s -> _ with
  | inl f => fun _ => f vr
  | inr p => ost0 A vr p end.

Definition ol {G} (A : STy G) {r} (vr : EV r) (x : To A (std r vr)) : Sh A r :=
  inl (fun _ => x).

Example ost_ol {G} (A : STy G) r (vr : EV r) x : ost A vr (ol A vr x) stt = x := eq_refl.

Record STm {G} (A : STy G) := {
  sh : forall r, Sh A r;
  shV : forall r (vr : EV r), SV A (sh r);
  ord : forall o, To A o;
  coh : forall r (vr : EV r), ost A vr (sh r) (shV r vr) = ord (std r vr)
}.
Arguments sh {G A} _ _. Arguments shV {G A} _ _ _. Arguments ord {G A} _ _.
Arguments coh {G A} _ _ _.

(** Context extension. *)
Definition ext (G : SCtx) (A : STy G) : SCtx :=
  {| Env := {r : Env G & Sh A r};
     EV := fun e => sAnd (EV (projT1 e)) (fun vr => SV A (projT2 e));
     OE := {o : OE G & To A o};
     std := fun e v => existT _ (std (projT1 e) (sfst v)) (ost A (sfst v) (projT2 e) (ssnd v)) |}.

Definition pairE {G} (A : STy G) (r : Env G) (s : Sh A r) : Env (ext G A) := existT _ r s.

(** ** Π *)

Definition PiP0 {G} (A : STy G) (B : STy (ext G A)) (r : Env G) : Type :=
  {h : forall s : Sh A r, Sh B (pairE A r s) &
   forall (vr : EV r) (s : Sh A r) (vs : SV A s),
     Lq (forall (v1 : SV B (h s)) (v2 : SV B (h (ol A vr (ost A vr s vs)))),
           ost B (r := pairE A r s) (sand vr vs) (h s) v1
           = ost B (r := pairE A r (ol A vr (ost A vr s vs))) (sand vr stt)
                 (h (ol A vr (ost A vr s vs))) v2)}.

Definition Pi {G} (A : STy G) (B : STy (ext G A)) : STy G :=
  {| P0 := PiP0 A B;
     V0 := fun r h => sAnd (forall (vr : EV r) s, SV A s -> SV B (projT1 h s))
                           (fun _ => forall vr s vs, lqD (projT2 h vr s vs));
     To := fun o => forall x : To A o, To B (existT _ o x);
     ost0 := fun r vr h v x =>
       ost B (r := pairE A r (ol A vr x)) (sand vr stt) (projT1 h (ol A vr x))
           (sfst v vr (ol A vr x) stt) |}.

(** Application of a shape of [Π] to a shape. A lifted function applies
    by computation. *)
Definition appS {G} (A : STy G) (B : STy (ext G A)) {r} (F : Sh (Pi A B) r) (s : Sh A r) :
    Sh B (pairE A r s) :=
  match F with
  | inl g => inl (fun v => g (sfst v) (ost A (sfst v) s (ssnd v)))
  | inr h => projT1 h s
  end.

Definition appS_V {G} (A : STy G) (B : STy (ext G A)) {r} (vr : EV r)
    (F : Sh (Pi A B) r) (vF : SV _ F) (s : Sh A r) (vs : SV A s) : SV B (appS A B F s) :=
  match F as F' return SV _ F' -> SV B (appS A B F' s) with
  | inl g => fun _ => stt
  | inr h => fun vF => sfst vF vr s vs end vF.

Definition lamResp {G} (A : STy G) (B : STy (ext G A)) (t : STm B) (r : Env G) :
  forall (vr : EV r) (s : Sh A r) (vs : SV A s),
    Lq (forall (v1 : SV B (sh t (pairE A r s)))
               (v2 : SV B (sh t (pairE A r (ol A vr (ost A vr s vs))))),
          ost B (r := pairE A r s) (sand vr vs) (sh t (pairE A r s)) v1
          = ost B (r := pairE A r (ol A vr (ost A vr s vs))) (sand vr stt)
                (sh t (pairE A r (ol A vr (ost A vr s vs)))) v2).
Proof.
  intros vr s vs. refine (lq sUnit _). intros _ v1 v2.
  exact (eq_trans (coh t (pairE A r s) (sand vr vs))
                  (eq_sym (coh t (pairE A r (ol A vr (ost A vr s vs))) (sand vr stt)))).
Defined.

Definition lamSh {G} (A : STy G) (B : STy (ext G A)) (t : STm B) (r : Env G) : Sh (Pi A B) r :=
  inr (existT _ (fun s => sh t (pairE A r s)) (lamResp A B t r)).

Lemma lamSh_V {G} (A : STy G) (B : STy (ext G A)) (t : STm B) r (vr : EV r) :
  SV (Pi A B) (lamSh A B t r).
Proof.
  cbn. apply sand.
  - intros vr' s vs. exact (shV t (pairE A r s) (sand vr' vs)).
  - intros vr' s vs. exact stt.
Qed.

Definition lam {G} (A : STy G) (B : STy (ext G A)) (t : STm B) : STm (Pi A B).
Proof.
  refine {| sh := lamSh A B t; shV := lamSh_V A B t; ord := fun o x => ord t (existT _ o x) |}.
  intros r vr. apply fext. intros x. exact (coh t (pairE A r (ol A vr x)) (sand vr stt)).
Defined.

(** ** Substitution of a type at a term *)

Definition substTy {G} (A : STy G) (B : STy (ext G A)) (a : STm A) : STy G :=
  {| P0 := fun r => P0 B (pairE A r (sh a r));
     V0 := fun r p => V0 B p;
     To := fun o => To B (existT _ o (ord a o));
     ost0 := fun r vr p v =>
       rew [fun x => To B (existT _ (std r vr) x)] coh a r vr in
         ost0 B (r := pairE A r (sh a r)) (sand vr (shV a r vr)) p v |}.

Definition convSub {G} (A : STy G) (B : STy (ext G A)) (a : STm A) r
    (s : Sh B (pairE A r (sh a r))) : Sh (substTy A B a) r :=
  match s with
  | inl f => inl (fun vr => rew [fun x => To B (existT _ (std r vr) x)] coh a r vr in
                              f (sand vr (shV a r vr)))
  | inr p => inr p
  end.

Lemma apD_rew {X : Type} (P : X -> Type) (g : forall x, P x) {x y : X} (e : x = y) :
  rew [P] e in g x = g y.
Proof. destruct e. reflexivity. Qed.

Definition convSub_V {G} (A : STy G) (B : STy (ext G A)) (a : STm A) r
    (s : Sh B (pairE A r (sh a r))) : SV B s -> SV (substTy A B a) (convSub A B a r s) :=
  match s return SV B s -> SV (substTy A B a) (convSub A B a r s) with
  | inl _ => fun v => v | inr _ => fun v => v end.

Lemma convSub_ost {G} (A : STy G) (B : STy (ext G A)) (a : STm A) r (vr : EV r)
    (s : Sh B (pairE A r (sh a r))) (vs : SV B s) :
  ost (substTy A B a) vr (convSub A B a r s) (convSub_V A B a r s vs)
  = rew [fun x => To B (existT _ (std r vr) x)] coh a r vr in
      ost B (r := pairE A r (sh a r)) (sand vr (shV a r vr)) s vs.
Proof. destruct s; reflexivity. Qed.

(** The bridge of an application, before substitution. *)
Lemma appS_ost {G} (A : STy G) (B : STy (ext G A)) (f : STm (Pi A B)) (a : STm A) r (vr : EV r)
    (v : SV B (appS A B (sh f r) (sh a r))) :
  ost B (r := pairE A r (sh a r)) (sand vr (shV a r vr)) (appS A B (sh f r) (sh a r)) v
  = ord f (std r vr) (ost A vr (sh a r) (shV a r vr)).
Proof.
  pose proof (coh f r vr) as Hf. revert v Hf. generalize (shV f r vr).
  destruct (sh f r) as [g | h]; intros vF v Hf; cbn in *.
  - rewrite <- Hf. reflexivity.
  - refine (eq_trans (lqval (projT2 h vr (sh a r) (shV a r vr)) (ssnd vF vr (sh a r) (shV a r vr)) v
                   (sfst vF vr (ol A vr (ost A vr (sh a r) (shV a r vr))) stt)) _).
    exact (f_equal (fun k => k (ost A vr (sh a r) (shV a r vr))) Hf).
Qed.

Definition app {G} (A : STy G) (B : STy (ext G A)) (f : STm (Pi A B)) (a : STm A) :
    STm (substTy A B a).
Proof.
  refine {| sh := fun r => convSub A B a r (appS A B (sh f r) (sh a r));
            shV := fun r vr => convSub_V A B a r _
                     (appS_V A B vr (sh f r) (shV f r vr) (sh a r) (shV a r vr));
            ord := fun o => ord f o (ord a o) |}.
  intros r vr. rewrite convSub_ost, appS_ost.
  apply (apD_rew (fun x => To B (existT _ (std r vr) x)) (ord f (std r vr))).
Defined.

(** ** The universe and El *)

Record Code0 := {
  cP0 : Type;
  cV0 : cP0 -> SProp;
  cTo : Type;
  cost0 : forall p, cV0 p -> cTo
}.

Definition U (G : SCtx) : STy G :=
  {| P0 := fun _ => Code0; V0 := fun _ _ => sUnit; To := fun _ => Type;
     ost0 := fun _ _ C _ => cTo C |}.

Definition ElP0 {G} (X : STm (U G)) (r : Env G) : Type :=
  match sh X r return Type with inl _ => Empty_set | inr C => cP0 C end.

Definition ElV0 {G} (X : STm (U G)) (r : Env G) : ElP0 X r -> SProp :=
  match sh X r as s return match s return Type with inl _ => Empty_set | inr C => cP0 C end -> SProp with
  | inl _ => fun e => match e with end
  | inr C => cV0 C end.

Definition Elost0 {G} (X : STm (U G)) (r : Env G) (vr : EV r) :
    forall p : ElP0 X r, ElV0 X r p -> ord X (std r vr) :=
  match sh X r as s
    return forall vs : SV (U G) s, ost (U G) vr s vs = ord X (std r vr) ->
           forall p : match s return Type with inl _ => Empty_set | inr C => cP0 C end,
           (match s as s' return match s' return Type with inl _ => Empty_set | inr C => cP0 C end -> SProp with
            | inl _ => fun e => match e with end | inr C => cV0 C end) p ->
           ord X (std r vr) with
  | inl _ => fun _ _ e => match e with end
  | inr C => fun _ H p v => rew [fun T => T] H in cost0 C p v
  end (shV X r vr) (coh X r vr).

Definition El {G} (X : STm (U G)) : STy G :=
  {| P0 := ElP0 X; V0 := ElV0 X; To := fun o => ord X o; ost0 := Elost0 X |}.

(** Terms of [U[a]] are terms of [U]: the substituted universe has the
    same shapes, and its bridge differs by a transport in a constant
    family. *)
Lemma rew_const {X : Type} (T : Type) {x y : X} (e : x = y) (t : T) : rew [fun _ => T] e in t = t.
Proof. destruct e. reflexivity. Qed.

Definition toUsh {G} (A : STy G) (a : STm A) (X : STm (substTy A (U (ext G A)) a)) (r : Env G) :
    Sh (U G) r :=
  match sh X r with inl f => inl f | inr C => inr C end.

Definition toUsh_V {G} (A : STy G) (a : STm A) (X : STm (substTy A (U (ext G A)) a)) r :
    SV (U G) (toUsh A a X r) :=
  match sh X r as s return SV (U G) (match s with inl f => inl f | inr C => inr C end) with
  | inl _ => stt | inr _ => stt end.

Lemma toU_coh {G} (A : STy G) (a : STm A) (X : STm (substTy A (U (ext G A)) a)) r (vr : EV r) :
  ost (U G) vr (toUsh A a X r) (toUsh_V A a X r) = ord X (std r vr).
Proof.
  pose proof (coh X r vr) as H. revert H. generalize (shV X r vr).
  unfold toUsh_V, toUsh. destruct (sh X r) as [f | C]; intros v H; cbn in *.
  - exact H.
  - rewrite <- H. symmetry. apply rew_const.
Qed.

Definition toU {G} (A : STy G) (a : STm A) (X : STm (substTy A (U (ext G A)) a)) : STm (U G) :=
  Build_STm G (U G) (toUsh A a X) (fun r _ => toUsh_V A a X r) (fun o => ord X o)
            (toU_coh A a X).

(** ** Weakening, variables, constants *)

Definition wkTy {G} (A B : STy G) : STy (ext G A) :=
  {| P0 := fun e : Env (ext G A) => P0 B (projT1 e);
     V0 := fun (e : Env (ext G A)) p => V0 B p;
     To := fun o : OE (ext G A) => To B (projT1 o);
     ost0 := fun (e : Env (ext G A)) (v : EV e) p vp => ost0 B (sfst v) p vp |}.

Definition wkSh {G} (A B : STy G) (e : Env (ext G A)) (s : Sh B (projT1 e)) : Sh (wkTy A B) e :=
  match s with inl f => inl (fun v => f (sfst v)) | inr p => inr p end.

Definition wkSh_V {G} (A B : STy G) (e : Env (ext G A)) (s : Sh B (projT1 e)) :
    SV B s -> SV (wkTy A B) (wkSh A B e s) :=
  match s return SV B s -> SV (wkTy A B) (wkSh A B e s) with
  | inl _ => fun v => v | inr _ => fun v => v end.

Lemma wkSh_ost {G} (A B : STy G) (e : Env (ext G A)) (v : EV e) (s : Sh B (projT1 e)) (vs : SV B s) :
  ost (wkTy A B) v (wkSh A B e s) (wkSh_V A B e s vs) = ost B (sfst v) s vs.
Proof. destruct s; reflexivity. Qed.

Definition wkTm {G} (A B : STy G) (b : STm B) : STm (wkTy A B) :=
  Build_STm (ext G A) (wkTy A B)
    (fun e => wkSh A B e (sh b (projT1 e)))
    (fun e v => wkSh_V A B e _ (shV b _ (sfst v)))
    (fun o => ord b (projT1 o))
    (fun e v => eq_trans (wkSh_ost A B e v _ _) (coh b _ (sfst v))).

Definition var {G} (A : STy G) : STm (wkTy A A) :=
  Build_STm (ext G A) (wkTy A A)
    (fun e => wkSh A A e (projT2 e))
    (fun e v => wkSh_V A A e _ (ssnd v))
    (fun o => projT2 o)
    (fun e v => wkSh_ost A A e v _ _).

(** An opaque crisp constant: any valid closed shape. Its ordinary
    reading is its bridge. *)
Definition G0 : SCtx := {| Env := unit; EV := fun _ => sUnit; OE := unit; std := fun _ _ => tt |}.

Definition cst (A : STy G0) (s : Sh A tt) (vs : SV A s) : STm A.
Proof.
  refine (Build_STm G0 A (fun r : unit => match r with tt => s end)
            (fun r : unit => match r with tt => fun _ => vs end)
            (fun o : unit => match o with tt => ost A (r := tt) stt s vs end) _).
  intros [] v. reflexivity.
Defined.

(** ** E63's case

    [u : A → U] and [w : (Π(x : A). El(u x)) → Bool] are opaque
    constants, and [c : Π(x : A). El(u x)] is another. The term
    [w (λ x. c x)] (a syntactic λ as the argument of the higher-order
    opaque [w]) reads back, with coherence. *)
Section E63.
Variable A : STy G0.
(** An opaque type family over [x : A]: any term of [U] in context
    [x : A], standing for an opaque crisp [u] applied to [x]. Its
    shapes may inspect the structure of [x]'s shape. *)
Variable uX : STm (U (ext G0 A)).
Definition D : STy G0 := Pi A (El uX).

Definition Bool0 : STy (ext G0 D) :=
  {| P0 := fun _ => Empty_set; V0 := fun _ e => match e with end; To := fun _ => bool;
     ost0 := fun _ _ e => match e with end |}.
Variables (sw : Sh (Pi D Bool0) tt) (vw : SV _ sw).
Definition w := cst _ sw vw.

(** For any body [t : El(u x)] in context [x : A], [w (λ x. t)] reads
    back with coherence: its bridge is [w]'s ordinary function at the
    ordinary [λ x. t]. *)
Definition example_E63 (t : STm (El uX)) : STm (substTy D Bool0 (lam A (El uX) t)) :=
  app D Bool0 w (lam A (El uX) t).

Lemma example_E63_coh (t : STm (El uX)) :
  ord (example_E63 t) tt = ord w tt (fun x => ord t (existT _ tt x)).
Proof. reflexivity. Qed.
End E63.

End Dep.
