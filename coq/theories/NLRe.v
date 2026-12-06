(** * The logical relation at the top phase [¶ₑ].

    Contexts prove [¶ₑ] (hence [¶]); Kripke worlds are well-typed
    renamings, which preserve this. At [¶ₑ] every [outS] and every
    [H (refl x)] reduces, ghosts and propositions are irrelevant, and type
    equality is code equality, so types have canonical forms
    (no-confusion). Prop types carry no structure: under [¶] they are all
    equal. Elements of ghost and prop types are trivially reducible.

    A reducible type comes with a [Pack]: its type equality, and its term
    and term-equality predicates. The relation is indexed by the pack
    (the standard encoding of induction–recursion). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed.

Definition rel (k : kind) : Prop := match k with kT _ => True | _ => False end.

(** [kle k k']: a type of kind [k] is also of kind [k'] (cumulativity). *)
Definition kle (k k' : kind) : Prop :=
  match k, k' with
  | kT i, kT j | kG i, kG j => i <= j
  | kP, kP => True
  | _, _ => False
  end.

Definition notP (k : kind) : Prop := match k with kP => False | _ => True end.

Definition rank (k : kind) : nat := match k with kP => 0 | kT i | kG i => S i end.

(** Typed reduction at [¶ₑ]. *)
Definition redTy (G : ctx) (A B : tm) (k : kind) : Prop :=
  reds phe A B /\ isty G A k /\ isty G B k /\ tyeq G A B k.

Definition redTm (G : ctx) (t u A : tm) (k : kind) : Prop :=
  reds phe t u /\ typ G t A k /\ typ G u A k /\ tmeq G t u A k.

(** Reduction of a term to a weak-head normal form. *)
Definition wnf (G : ctx) (t A : tm) (k : kind) : Prop :=
  exists w, redTm G t w A k /\ whnf phe w.

(** An untyped weak-head normal form. *)
Definition hasnf (t : tm) : Prop := exists w, reds phe t w /\ whnf phe w.

Record Pack : Type := mkPack {
  pEq : tm -> Prop;            (* [A ≡ B] *)
  pTm : tm -> Prop;            (* [t : A] *)
  pTmEq : tm -> tm -> Prop     (* [t ≡ u : A] *)
}.

(** Equivalent packs. *)
Definition PackEq (P P' : Pack) : Prop :=
  (forall B, pEq P B <-> pEq P' B) /\ (forall t, pTm P t <-> pTm P' t) /\
  (forall t u, pTmEq P t u <-> pTmEq P' t u).

Section Packs.
  Variable G : ctx.
  Variable A : tm.
  Variable k : kind.

  (** ** Binders: Kripke families of packs. *)
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.

  Definition binderEq (B : tm) (mk : tm -> tm -> tm) : Prop :=
    tyeq G A B k /\ exists F' G', redTy G B (mk F' G') k /\
      (forall D r w, pEq (PF D r w) (ren r F')) /\
      (forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) G') a)).

  (** [elim f a] is the elimination: application or instantiation.
      [Cod] is the codomain (under one binder) and [kC] its sort.

      A judgement records the sort of its type, and an element recorded
      at a sort above the type's own (reached by lifting) cannot be
      eliminated, since the elimination rules ask for the type's own sort
      (for [∀], a sort determined by a domain level that the syntax does
      not record). So eliminations are required to be reducible only
      where every element of the type, at this sort, can be eliminated
      ([elimOk]). The condition does not depend on the element, so the
      relation stays transitive. *)
  Variable elim : tm -> tm -> tm.
  Variables (Cod : tm) (kC : kind).

  Definition codT (r : nat -> nat) (a : tm) : tm := inst1 (ren (upr r) Cod) a.

  Definition elimOk (D : ctx) (r : nat -> nat) (a : tm) : Prop :=
    (forall f, typ D f (ren r A) k -> typ D (elim f a) (codT r a) kC) /\
    (forall f g, tmeq D f g (ren r A) k -> tmeq D (elim f a) (elim g a) (codT r a) kC).

  Definition elimOk2 (D : ctx) (r : nat -> nat) (a b : tm) : Prop :=
    forall f, typ D f (ren r A) k ->
      typ D (elim f b) (codT r a) kC /\ tmeq D (elim f a) (elim f b) (codT r a) kC.

  (** Functions: application at every reducible argument; [irr] says
      whether arguments are irrelevant ([∀]). *)
  Definition funTm (irr : Prop) (f : tm) : Prop :=
    typ G f A k /\ (rel k ->
      wnf G f A k /\
      (forall D r w a (h : pTm (PF D r w) a), elimOk D r a -> pTm (PG D r w a h) (elim (ren r f) a)) /\
      (forall D r w a b (h : pTm (PF D r w) a), pTm (PF D r w) b ->
         (irr \/ pTmEq (PF D r w) a b) -> elimOk D r a -> elimOk2 D r a b ->
         pTmEq (PG D r w a h) (elim (ren r f) a) (elim (ren r f) b))).

  Definition funTmEq (irr : Prop) (f g : tm) : Prop :=
    funTm irr f /\ funTm irr g /\ tmeq G f g A k /\ (rel k ->
      forall D r w a (h : pTm (PF D r w) a), elimOk D r a ->
        pTmEq (PG D r w a h) (elim (ren r f) a) (elim (ren r g) a)).

  (** Pairs: projections at every world where they are well typed. [Dom]
      is the first component's type, of sort [kA]; [kC] is the second's. *)
  Variables (kA : kind) (Dom : tm).

  Definition projOk (D : ctx) (r : nat -> nat) (w : wren D r G) : Prop :=
    (forall p, typ D p (ren r A) k -> typ D (tfst kA kC p) (ren r Dom) kA) /\
    (forall p q, tmeq D p q (ren r A) k -> tmeq D (tfst kA kC p) (tfst kA kC q) (ren r Dom) kA) /\
    (forall p, typ D p (ren r A) k -> pTm (PF D r w) (tfst kA kC p) ->
       typ D (tsnd kA kC p) (codT r (tfst kA kC p)) kC) /\
    (forall p q, tmeq D p q (ren r A) k -> pTm (PF D r w) (tfst kA kC p) ->
       tmeq D (tsnd kA kC p) (tsnd kA kC q) (codT r (tfst kA kC p)) kC).

  Definition sigTm (p : tm) : Prop :=
    typ G p A k /\ (rel k ->
      wnf G p A k /\
      forall D r w, projOk D r w ->
        exists h : pTm (PF D r w) (tfst kA kC (ren r p)), pTm (PG D r w _ h) (tsnd kA kC (ren r p))).

  Definition sigTmEq (p q : tm) : Prop :=
    sigTm p /\ sigTm q /\ tmeq G p q A k /\ (rel k ->
      forall D r w, projOk D r w ->
        pTmEq (PF D r w) (tfst kA kC (ren r p)) (tfst kA kC (ren r q)) /\
        forall h : pTm (PF D r w) (tfst kA kC (ren r p)),
          pTmEq (PG D r w _ h) (tsnd kA kC (ren r p)) (tsnd kA kC (ren r q))).
End Packs.

Section Packs2.
  Variable G : ctx.
  Variable A : tm.
  Variable k : kind.

  Definition irrTm (t : tm) : Prop := typ G t A k.
  Definition irrTmEq (t u : tm) : Prop := typ G t A k /\ typ G u A k /\ tmeq G t u A k.

  Definition propPack : Pack := mkPack (fun B => isty G B kP /\ tyeq G A B kP) irrTm irrTmEq.

  (** Neutral types. *)
  Definition nePack (N : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists N', redTy G B N' k /\ neutral phe N' /\ tyeq G N N' k)
      (fun t => typ G t A k /\ (rel k -> exists n, redTm G t n A k /\ neutral phe n))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (rel k ->
         exists n m, redTm G t n A k /\ redTm G u m A k /\ neutral phe n /\ neutral phe m)).

  (** Universes: elements have a normal form, and are reducible types of a
      lower level (at a recorded sort above [usort k'], after lowering
      the judgement). *)
  Variable rec : ctx -> tm -> kind -> Pack -> Prop.

  Definition uPack (k' : kind) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ redTy G B (tsort k') k)
      (fun X => typ G X A k /\ (rel k -> hasnf X /\
         exists P, inhabited (rec G X k' P)))
      (fun X Y => typ G X A k /\ typ G Y A k /\ tmeq G X Y A k /\ (rel k -> hasnf X /\ hasnf Y /\
         exists P, inhabited (rec G X k' P) /\ (exists P', inhabited (rec G Y k' P')) /\ pEq P Y)).

  (** The relevant unit: everything is equal (η). *)
  Definition unitPack : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ redTy G B tunitT k)
      (fun t => typ G t A k /\ (rel k -> wnf G t A k))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (rel k -> wnf G t A k /\ wnf G u A k)).

  (** Components at the current world. *)
  Variable PA : Pack.
  Variable kA : kind.

  Definition idPack (A0 a b : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0' a' b', redTy G B (tid kA A0' a' b') k /\
         pEq PA A0' /\ pTmEq PA a a' /\ pTmEq PA b b')
      (fun p => typ G p A k /\ (rel k -> exists w, redTm G p w A k /\
         ((exists x, w = trefl kA x /\ pTm PA x /\ pTmEq PA a x /\ pTmEq PA b x) \/
          (neutral phe w))))
      (fun p q => typ G p A k /\ typ G q A k /\ tmeq G p q A k /\ (rel k ->
         exists wp wq, redTm G p wp A k /\ redTm G q wq A k /\
         ((exists x y, wp = trefl kA x /\ wq = trefl kA y /\ pTmEq PA x y /\
              pTmEq PA a x /\ pTmEq PA b x /\ pTmEq PA a y /\ pTmEq PA b y) \/
          (neutral phe wp /\ neutral phe wq)))).

  (** [○_P A₀]: η, through [unbox] (at the type's own sort [kA], after
      lowering the judgement). *)
  Definition openPack (P : pred) (A0 : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0', redTy G B (topen P kA A0') k /\ pEq PA A0')
      (fun t => typ G t A k /\ (rel k -> wnf G t A k /\ pTm PA (tunbox P t)))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (rel k ->
         wnf G t A k /\ wnf G u A k /\ pTmEq PA (tunbox P t) (tunbox P u))).

  (** [●_P A₀]: its sort is ghost or prop, so elements are irrelevant. *)
  Definition closedPack (P : pred) (A0 : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0', redTy G B (tclosed P kA A0') k /\ pEq PA A0')
      irrTm irrTmEq.

  (** [♭A₀]: positive, compared through weak-head normal forms [a♭] (with
      [a] reducible at the world under a [♭]-lock) or neutrals. *)
  Definition flatPack (A0 : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0', redTy G B (tflat kA A0') k /\ pEq PA A0')
      (fun t => typ G t A k /\ (rel k -> exists w, redTm G t w A k /\
         ((exists a, w = tfint a /\ pTm PA a) \/ neutral phe w)))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (rel k ->
         exists wt wu, redTm G t wt A k /\ redTm G u wu A k /\
         ((exists a a', wt = tfint a /\ wu = tfint a' /\ pTmEq PA a a') \/
          (neutral phe wt /\ neutral phe wu)))).

  (** [♯A₀]: negative, η through [♮] (every term is crisp at [¶ₑ]). *)
  Definition sharpPack (A0 : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0', redTy G B (tsharp kA A0') k /\ pEq PA A0')
      (fun t => typ G t A k /\ (rel k -> wnf G t A k /\ pTm PA (tsel t)))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (rel k ->
         wnf G t A k /\ wnf G u A k /\ pTmEq PA (tsel t) (tsel u))).

  (** Sums. *)
  Variable PB : Pack.

  Definition sumPack (A1 A2 : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A1' A2', redTy G B (tsum kA A1' A2') k /\
         pEq PA A1' /\ pEq PB A2')
      (fun t => typ G t A k /\ (rel k -> exists w, redTm G t w A k /\
         ((exists a, w = tinl kA a /\ pTm PA a) \/
          (exists b, w = tinr kA b /\ pTm PB b) \/ neutral phe w)))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (rel k ->
         exists wt wu, redTm G t wt A k /\ redTm G u wu A k /\
         ((exists a a', wt = tinl kA a /\ wu = tinl kA a' /\ pTmEq PA a a') \/
          (exists b b', wt = tinr kA b /\ wu = tinr kA b' /\ pTmEq PB b b') \/
          (neutral phe wt /\ neutral phe wu)))).
End Packs2.

(** [∃]: the type is a binder like [∀] (a constant family over a
    reducible domain); its elements are positive: weak-head normal forms
    [pack a t], with [a] reducible in the domain and [t] in the family at
    [a] at every world, or neutrals. The witnesses of equal packs need not
    be equal. *)
Section PacksEx.
  Variable G : ctx.
  Variable A : tm.
  Variable k : kind.
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variables (kA kB : kind).

  Definition exWit (a t : tm) : Prop :=
    forall D r (w : wren D r G), exists h : pTm (PF D r w) (ren r a), pTm (PG D r w _ h) (ren r t).

  Definition exWitEq (a t b u : tm) : Prop :=
    forall D r (w : wren D r G), exists (h : pTm (PF D r w) (ren r a)) (h' : pTm (PF D r w) (ren r b)),
      pTm (PG D r w _ h) (ren r t) /\ pTm (PG D r w _ h') (ren r u) /\
      pTmEq (PG D r w _ h) (ren r t) (ren r u).

  Definition exTm (p : tm) : Prop :=
    typ G p A k /\ (rel k -> exists v, redTm G p v A k /\
      ((exists a t, v = tpack kA kB a t /\ exWit a t) \/ neutral phe v)).

  Definition exTmEq (p q : tm) : Prop :=
    typ G p A k /\ typ G q A k /\ tmeq G p q A k /\ (rel k ->
      exists vp vq, redTm G p vp A k /\ redTm G q vq A k /\
      ((exists a t b u, vp = tpack kA kB a t /\ vq = tpack kA kB b u /\ exWitEq a t b u) \/
       (neutral phe vp /\ neutral phe vq))).
End PacksEx.

(** [∀]: the domain is reducible at every world, like that of [Π], but
    the family of codomains is constant on it (any two reducible
    arguments, equal or not, give equal codomains), and the derivation
    records the syntactic constancy premise (in [Γ, x, y, ¶]). *)

(** ** The relation at a level

    [rec] is the relation at the level below, for universes. *)
Inductive LR (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop) : ctx -> tm -> kind -> Pack -> Prop :=
| LRprop G A (w : wf G) (h : haspred G Pe) (i : isty G A kP) :
    LR l rec G A kP (propPack G A kP)
| LRU G A k k' (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsort k') k)
    (k0 : kle (usort k') k) (l0 : rank k' < l) :
    LR l rec G A k (uPack G A k rec k')
| LRne G A k N (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A N k) (n0 : neutral phe N) :
    LR l rec G A k (nePack G A k N)
| LRunit G A k (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A tunitT k) (k0 : kle (kT 0) k) :
    LR l rec G A k (unitPack G A k)
| LRpi G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tpi kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LR l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (tpi kA kB))
              (funTm G A k PF PG (tapp kB) Gc kB False)
              (funTmEq G A k PF PG (tapp kB) Gc kB False))
| LRfall G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tfall kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i1 : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b))
    (l2 : forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w))
    (c : tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk Gc) (ren (upr S) Gc) kB) :
    LR l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (tfall kA kB))
              (funTm G A k PF PG (tinst kB) Gc kB True)
              (funTmEq G A k PF PG (tinst kB) Gc kB True))
| LRexists G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (texists kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i1 : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b))
    (l2 : forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w))
    (c : tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk Gc) (ren (upr S) Gc) kB) :
    LR l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (texists kA kB))
              (exTm G A k PF PG kA kB)
              (exTmEq G A k PF PG kA kB))
| LRsig G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsig kA kB F Gc) k)
    (k0 : kle (ksig kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LR l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (tsig kA kB))
              (sigTm G A k PF PG Gc kB kA F)
              (sigTmEq G A k PF PG Gc kB kA F))
| LRsum G A k k0 A1 A2 P1 P2 (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsum k0 A1 A2) k)
    (k1 : kle k0 k) (X1 : LR l rec G A1 k0 P1) (X2 : LR l rec G A2 k0 P2) :
    LR l rec G A k (sumPack G A k P1 k0 P2 A1 A2)
| LRid G A k kA A0 a b PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tid kA A0 a b) k)
    (k0 : kle (kT (lvl kA)) k) (X : LR l rec G A0 kA PA) (p : pTm PA a) (p0 : pTm PA b) :
    LR l rec G A k (idPack G A k PA kA A0 a b)
| LRopen G A k P k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (topen P k0 A0) k)
    (k1 : kle k0 k) (X : LR l rec G A0 k0 PA) :
    LR l rec G A k (openPack G A k PA k0 P A0)
| LRclosed G A k P k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tclosed P k0 A0) k)
    (k1 : kle (kpred P (lvl k0)) k) (X : LR l rec G A0 k0 PA) :
    LR l rec G A k (closedPack G A k PA k0 P A0)
| LRflat G A k k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tflat k0 A0) k)
    (k1 : kle k0 k) (X : LR l rec (elock Mflat :: G) A0 k0 PA) :
    LR l rec G A k (flatPack G A k PA k0 A0)
| LRsharp G A k k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsharp k0 A0) k)
    (k1 : kle k0 k) (X : LR l rec G A0 k0 PA) :
    LR l rec G A k (sharpPack G A k PA k0 A0)
(** Closure under equivalence of packs, so that families of packs can be
    chosen canonically. *)
| LRconv G A k P Q (X : LR l rec G A k P) (E : PackEq P Q) :
    LR l rec G A k Q.

(** The rules without [LRconv] at the root (premises are [LR]): every
    derivation is equivalent to one of these, which is what inversion
    needs. *)
Inductive LR0 (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop) : ctx -> tm -> kind -> Pack -> Prop :=
| LR0prop G A (w : wf G) (h : haspred G Pe) (i : isty G A kP) :
    LR0 l rec G A kP (propPack G A kP)
| LR0U G A k k' (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsort k') k)
    (k0 : kle (usort k') k) (l0 : rank k' < l) :
    LR0 l rec G A k (uPack G A k rec k')
| LR0ne G A k N (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A N k) (n0 : neutral phe N) :
    LR0 l rec G A k (nePack G A k N)
| LR0unit G A k (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A tunitT k) (k0 : kle (kT 0) k) :
    LR0 l rec G A k (unitPack G A k)
| LR0pi G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tpi kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LR0 l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (tpi kA kB))
              (funTm G A k PF PG (tapp kB) Gc kB False)
              (funTmEq G A k PF PG (tapp kB) Gc kB False))
| LR0fall G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tfall kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i1 : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b))
    (l2 : forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w))
    (c : tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk Gc) (ren (upr S) Gc) kB) :
    LR0 l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (tfall kA kB))
              (funTm G A k PF PG (tinst kB) Gc kB True)
              (funTmEq G A k PF PG (tinst kB) Gc kB True))
| LR0exists G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (texists kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i1 : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b))
    (l2 : forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w))
    (c : tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk Gc) (ren (upr S) Gc) kB) :
    LR0 l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (texists kA kB))
              (exTm G A k PF PG kA kB)
              (exTmEq G A k PF PG kA kB))
| LR0sig G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsig kA kB F Gc) k)
    (k0 : kle (ksig kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LR l rec D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LR0 l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (tsig kA kB))
              (sigTm G A k PF PG Gc kB kA F)
              (sigTmEq G A k PF PG Gc kB kA F))
| LR0sum G A k k0 A1 A2 P1 P2 (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsum k0 A1 A2) k)
    (k1 : kle k0 k) (X1 : LR l rec G A1 k0 P1) (X2 : LR l rec G A2 k0 P2) :
    LR0 l rec G A k (sumPack G A k P1 k0 P2 A1 A2)
| LR0id G A k kA A0 a b PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tid kA A0 a b) k)
    (k0 : kle (kT (lvl kA)) k) (X : LR l rec G A0 kA PA) (p : pTm PA a) (p0 : pTm PA b) :
    LR0 l rec G A k (idPack G A k PA kA A0 a b)
| LR0open G A k P k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (topen P k0 A0) k)
    (k1 : kle k0 k) (X : LR l rec G A0 k0 PA) :
    LR0 l rec G A k (openPack G A k PA k0 P A0)
| LR0closed G A k P k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tclosed P k0 A0) k)
    (k1 : kle (kpred P (lvl k0)) k) (X : LR l rec G A0 k0 PA) :
    LR0 l rec G A k (closedPack G A k PA k0 P A0)
| LR0flat G A k k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tflat k0 A0) k)
    (k1 : kle k0 k) (X : LR l rec (elock Mflat :: G) A0 k0 PA) :
    LR0 l rec G A k (flatPack G A k PA k0 A0)
| LR0sharp G A k k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsharp k0 A0) k)
    (k1 : kle k0 k) (X : LR l rec G A0 k0 PA) :
    LR0 l rec G A k (sharpPack G A k PA k0 A0).

Fixpoint LRl (l : nat) : ctx -> tm -> kind -> Pack -> Prop :=
  match l with
  | 0 => LR 0 (fun _ _ _ _ => False)
  | S l' => LR (S l') (LRl l')
  end.
