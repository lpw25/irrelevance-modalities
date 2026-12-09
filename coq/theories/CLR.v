(** * Layer C: the logical relation.

    Worlds are contexts that prove [¶]; families of packs are indexed by
    weakenings ([wren]), as in layer S, so that packs can be built from
    layer-S derivations (packability, [CLRPack]). Types are analysed by
    shape reduction ([redTy]), terms by phase-c reduction ([redTmC]).
    Packs record judgements at the world; equal elements carry the typings
    of both sides.

    The relation adds normal forms to layer S. Neutral terms come with
    normal forms of neutrals; the elements of a universe are codes with a
    normal form as codes and a shape as types (equal codes with common
    ones); the elements of [Param(I)] are families whose applications are
    such codes, with one shape at all arguments (Param-Irr). The type
    structure of a code comes from packability, not from the universe
    pack, so universes need no levels. Normal-form data is asked at every
    weakening of the world, so that weakening of packs needs no renaming
    of normal forms. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NLRe CNf.

(** A neutral with a normal form, inferring a type equal to [A] at some
    level of the class of [k]. *)
Definition neNfC0 (G : ctx) (n A : tm) (k : kind) : Prop :=
  exists v T kn, nfneC G n v T kn /\ samecls kn k /\ tyeqk G T A kn.

(** Two neutrals with a common normal form. *)
Definition neNfC20 (G : ctx) (n m A : tm) (k : kind) : Prop :=
  exists v T kn T' kn', nfneC G n v T kn /\ samecls kn k /\ tyeqk G T A kn /\
    nfneC G m v T' kn' /\ samecls kn' k /\ tyeqk G T' A kn'.

(** At every weakening. *)
Definition neNfC (G : ctx) (n A : tm) (k : kind) : Prop :=
  forall D r, wren D r G -> neNfC0 D (ren r n) (ren r A) k.

Definition neNfC2 (G : ctx) (n m A : tm) (k : kind) : Prop :=
  forall D r, wren D r G -> neNfC20 D (ren r n) (ren r m) (ren r A) k.

(** Normal forms at every weakening (a common one, for two terms). *)
Definition nfK (G : ctx) (t A : tm) (k : kind) : Prop :=
  forall D r, wren D r G -> exists v, nfC D (ren r t) (ren r A) k v.

Definition nfK2 (G : ctx) (t u A : tm) (k : kind) : Prop :=
  forall D r, wren D r G -> exists v, nfC D (ren r t) (ren r A) k v /\ nfC D (ren r u) (ren r A) k v.

(** Shapes at every weakening (a common one, for two types). *)
Definition nfTK (G : ctx) (A : tm) (k : kind) : Prop :=
  forall D r, wren D r G -> exists v, nfT D (ren r A) k v.

Definition nfTK2 (G : ctx) (A B : tm) (k : kind) : Prop :=
  forall D r, wren D r G -> exists v, nfT D (ren r A) k v /\ nfT D (ren r B) k v.

(** ** Binders, over weakenings *)
Section PacksC.
  Variable G : ctx.
  Variable A : tm.
  Variable k : kind.
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.

  Definition binderEqC (B : tm) (mk : tm -> tm -> tm) : Prop :=
    tyeq G A B k /\ exists F' G', redTy G B (mk F' G') k /\
      (forall D r w, pEq (PF D r w) (ren r F')) /\
      (forall D r w a h, pEq (PG D r w a h) (inst1 (ren (upr r) G') a)).

  Variable elim : tm -> tm -> tm.
  Variables (Cod : tm) (kC : kind).

  Definition funTmC (f : tm) : Prop :=
    typ G f A k /\
    (forall D r w a (h : pTm (PF D r w) a), elimOk A k elim Cod kC D r a ->
       pTm (PG D r w a h) (elim (ren r f) a)) /\
    (forall D r w a b (h : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> elimOk A k elim Cod kC D r a -> elimOk2 A k elim Cod kC D r a b ->
       pTmEq (PG D r w a h) (elim (ren r f) a) (elim (ren r f) b)).

  Definition funTmEqC (f g : tm) : Prop :=
    funTmC f /\ funTmC g /\ tmeq G f g A k /\
    (forall D r w a (h : pTm (PF D r w) a), elimOk A k elim Cod kC D r a ->
       pTmEq (PG D r w a h) (elim (ren r f) a) (elim (ren r g) a)).

  Variables (kA : kind) (Dom : tm).

  Definition projOkC (D : ctx) (r : nat -> nat) (w : wren D r G) : Prop :=
    (forall p, typ D p (ren r A) k -> typ D (tfst kA kC p) (ren r Dom) kA) /\
    (forall p q, tmeq D p q (ren r A) k -> tmeq D (tfst kA kC p) (tfst kA kC q) (ren r Dom) kA) /\
    (forall p, typ D p (ren r A) k -> pTm (PF D r w) (tfst kA kC p) ->
       typ D (tsnd kA kC p) (codT Cod r (tfst kA kC p)) kC) /\
    (forall p q, tmeq D p q (ren r A) k -> pTm (PF D r w) (tfst kA kC p) ->
       tmeq D (tsnd kA kC p) (tsnd kA kC q) (codT Cod r (tfst kA kC p)) kC).

  Definition sigTmC (p : tm) : Prop :=
    typ G p A k /\
    forall D r w, projOkC D r w ->
      exists h : pTm (PF D r w) (tfst kA kC (ren r p)), pTm (PG D r w _ h) (tsnd kA kC (ren r p)).

  Definition sigTmEqC (p q : tm) : Prop :=
    sigTmC p /\ sigTmC q /\ tmeq G p q A k /\
    forall D r w, projOkC D r w ->
      pTmEq (PF D r w) (tfst kA kC (ren r p)) (tfst kA kC (ren r q)) /\
      forall h : pTm (PF D r w) (tfst kA kC (ren r p)),
        pTmEq (PG D r w _ h) (tsnd kA kC (ren r p)) (tsnd kA kC (ren r q)).
End PacksC.

(** ** Other packs *)
Section Packs2C.
  Variable G : ctx.
  Variable A : tm.
  Variable k : kind.

  (** Universes: elements are typed codes with normal forms as codes and
      shapes as types (common ones, for equal codes). *)
  Definition uPackC (k' : kind) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ redTy G B (tsort k') k)
      (fun X => typ G X A k /\ nfK G X A k /\ nfTK G X k')
      (fun X Y => typ G X A k /\ typ G Y A k /\ tmeq G X Y A k /\ nfK2 G X Y A k /\ nfTK2 G X Y k').

  (** Neutral types. *)
  Definition nePackC (N : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists N', redTy G B N' k /\ neutral phs N' /\ tyeq G N N' k)
      (fun t => typ G t A k /\ exists n, redTmC G t n A k /\ neutral phc n /\ neNfC G n A k)
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\
         exists n m, redTmC G t n A k /\ redTmC G u m A k /\ neutral phc n /\ neutral phc m /\ neNfC2 G n m A k).

  (** The relevant unit (η). *)
  Definition unitPackC : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ redTy G B tunitT k)
      (fun t => typ G t A k)
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k).

  Variable PA : Pack.
  Variable kA : kind.

  (** [Id]: canonical elements [refl x]. *)
  Definition idPackC (A0 a b : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0' a' b', redTy G B (tid kA A0' a' b') k /\
         pEq PA A0' /\ tmeq G a a' A0 kA /\ tmeq G b b' A0 kA)
      (fun p => typ G p A k /\ exists w, redTmC G p w A k /\
         ((exists x, w = trefl kA x /\ pTm PA x) \/ (neutral phc w /\ neNfC G w A k)))
      (fun p q => typ G p A k /\ typ G q A k /\ tmeq G p q A k /\
         exists wp wq, redTmC G p wp A k /\ redTmC G q wq A k /\
         ((exists x y, wp = trefl kA x /\ wq = trefl kA y /\ pTmEq PA x y) \/
          (neutral phc wp /\ neutral phc wq /\ neNfC2 G wp wq A k))).

  (** Sums. *)
  Variable PB : Pack.

  Definition sumPackC (A1 A2 : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A1' A2', redTy G B (tsum kA A1' A2') k /\
         pEq PA A1' /\ pEq PB A2')
      (fun t => typ G t A k /\ exists w, redTmC G t w A k /\
         ((exists a, w = tinl kA a /\ pTm PA a) \/
          (exists b, w = tinr kA b /\ pTm PB b) \/ (neutral phc w /\ neNfC G w A k)))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\
         exists wt wu, redTmC G t wt A k /\ redTmC G u wu A k /\
         ((exists a a', wt = tinl kA a /\ wu = tinl kA a' /\ pTmEq PA a a') \/
          (exists b b', wt = tinr kA b /\ wu = tinr kA b' /\ pTmEq PB b b') \/
          (neutral phc wt /\ neutral phc wu /\ neNfC2 G wt wu A k))).
End Packs2C.

(** ** Parameterised types

    An element of [Param(I)] is a family: a [λᵖ(i:X).T] over a domain
    equal to [I], whose body is constant (as its typing requires), or a
    neutral. Its applications to elements of [I] are codes of the
    universe [tsort k'], equal at equal arguments, and with one shape at
    any two arguments (Param-Irr). *)
Section PacksParamC.
  Variables (G : ctx) (A : tm) (k : kind) (I : tm).
  Variable PI : forall D r, wren D r G -> Pack.
  Variables (kI k' : kind).

  Definition famWhnf (w : tm) : Prop :=
    exists X T, w = tplam kI k' X T /\ tyeq G X I kI /\
      tyeq (erestr :: elock Msharp :: evar (wk X) kI :: evar X kI :: G) (wk T) (ren (upr S) T) k'.

  Definition famTmC (F : tm) : Prop :=
    typ G F A k /\
    (exists w, redTmC G F w A k /\ (famWhnf w \/ (neutral phc w /\ neNfC G w A k))) /\
    (forall D r (w : wren D r G) a, pTm (PI D r w) a ->
       pTm (uPackC D (tsort k') (usort k') k') (tpapp kI k' (ren r F) a)) /\
    (forall D r (w : wren D r G) a b, pTmEq (PI D r w) a b ->
       pTmEq (uPackC D (tsort k') (usort k') k') (tpapp kI k' (ren r F) a) (tpapp kI k' (ren r F) b)) /\
    (forall D r (w : wren D r G) a b, pTm (PI D r w) a -> pTm (PI D r w) b ->
       nfTK2 D (tpapp kI k' (ren r F) a) (tpapp kI k' (ren r F) b) k').

  Definition famTmEqC (F F' : tm) : Prop :=
    famTmC F /\ famTmC F' /\ tmeq G F F' A k /\
    (exists w w', redTmC G F w A k /\ redTmC G F' w' A k /\
       ((famWhnf w /\ famWhnf w') \/ (neutral phc w /\ neutral phc w' /\ neNfC2 G w w' A k))) /\
    (forall D r (w : wren D r G) a, pTm (PI D r w) a ->
       pTmEq (uPackC D (tsort k') (usort k') k') (tpapp kI k' (ren r F) a) (tpapp kI k' (ren r F') a)).

  Definition paramPackC : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists I', redTy G B (tparam kI k' I') k /\
         forall D r (w : wren D r G), pEq (PI D r w) (ren r I'))
      famTmC famTmEqC.
End PacksParamC.

(** ** The relation *)
Inductive LRC : ctx -> tm -> kind -> Pack -> Prop :=
| LRCprop G A (w : wf G) (h : haspred G) (i : isty G A kP) :
    LRC G A kP (propPack G A kP)
| LRCU G A k k' (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A (tsort k') k)
    (k0 : kle (usort k') k) :
    LRC G A k (uPackC G A k k')
| LRCne G A k N (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A N k) (n0 : neutral phs N) :
    LRC G A k (nePackC G A k N)
| LRCunit G A k (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A tunitT k) (k0 : kle (kT 0) k) :
    LRC G A k (unitPackC G A k)
| LRCpi G A k kA kB F Gc PF PG (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A (tpi kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LRC G A k
      (mkPack (fun B => binderEqC G A k PF PG B (tpi kA kB))
              (funTmC G A k PF PG (tapp kB) Gc kB)
              (funTmEqC G A k PF PG (tapp kB) Gc kB))
| LRCsig G A k kA kB F Gc PF PG (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A (tsig kA kB F Gc) k)
    (k0 : kle (ksig kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LRC G A k
      (mkPack (fun B => binderEqC G A k PF PG B (tsig kA kB))
              (sigTmC G A k PF PG Gc kB kA F)
              (sigTmEqC G A k PF PG Gc kB kA F))
| LRCsum G A k k0 A1 A2 P1 P2 (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A (tsum k0 A1 A2) k)
    (k1 : kle k0 k) (X1 : LRC G A1 k0 P1) (X2 : LRC G A2 k0 P2) :
    LRC G A k (sumPackC G A k P1 k0 P2 A1 A2)
| LRCid G A k kA A0 a b PA (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A (tid kA A0 a b) k)
    (k0 : kle (kT (lvl kA)) k) (X : LRC G A0 kA PA) (p : typ G a A0 kA) (p0 : typ G b A0 kA) :
    LRC G A k (idPackC G A k PA kA A0 a b)
| LRCparam G A k kI k' I PI (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A (tparam kI k' I) k)
    (k0 : kle (kpi kI (usort k')) k) (i : isty G I kI)
    (X : forall D r (w : wren D r G), LRC D (ren r I) kI (PI D r w)) :
    LRC G A k (paramPackC G A k I PI kI k')
(** Closure under equivalence of packs. *)
| LRCconv G A k P Q (X : LRC G A k P) (E : PackEq P Q) :
    LRC G A k Q.

(** The rules without [LRCconv] at the root. *)
Inductive LRC0 : ctx -> tm -> kind -> Pack -> Prop :=
| LRC0prop G A (w : wf G) (h : haspred G) (i : isty G A kP) :
    LRC0 G A kP (propPack G A kP)
| LRC0U G A k k' (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A (tsort k') k)
    (k0 : kle (usort k') k) :
    LRC0 G A k (uPackC G A k k')
| LRC0ne G A k N (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A N k) (n0 : neutral phs N) :
    LRC0 G A k (nePackC G A k N)
| LRC0unit G A k (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A tunitT k) (k0 : kle (kT 0) k) :
    LRC0 G A k (unitPackC G A k)
| LRC0pi G A k kA kB F Gc PF PG (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A (tpi kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LRC0 G A k
      (mkPack (fun B => binderEqC G A k PF PG B (tpi kA kB))
              (funTmC G A k PF PG (tapp kB) Gc kB)
              (funTmEqC G A k PF PG (tapp kB) Gc kB))
| LRC0sig G A k kA kB F Gc PF PG (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A (tsig kA kB F Gc) k)
    (k0 : kle (ksig kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LRC0 G A k
      (mkPack (fun B => binderEqC G A k PF PG B (tsig kA kB))
              (sigTmC G A k PF PG Gc kB kA F)
              (sigTmEqC G A k PF PG Gc kB kA F))
| LRC0sum G A k k0 A1 A2 P1 P2 (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A (tsum k0 A1 A2) k)
    (k1 : kle k0 k) (X1 : LRC G A1 k0 P1) (X2 : LRC G A2 k0 P2) :
    LRC0 G A k (sumPackC G A k P1 k0 P2 A1 A2)
| LRC0id G A k kA A0 a b PA (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A (tid kA A0 a b) k)
    (k0 : kle (kT (lvl kA)) k) (X : LRC G A0 kA PA) (p : typ G a A0 kA) (p0 : typ G b A0 kA) :
    LRC0 G A k (idPackC G A k PA kA A0 a b)
| LRC0param G A k kI k' I PI (w : wf G) (h : haspred G) (n : notP k) (r : redTy G A (tparam kI k' I) k)
    (k0 : kle (kpi kI (usort k')) k) (i : isty G I kI)
    (X : forall D r (w : wren D r G), LRC D (ren r I) kI (PI D r w)) :
    LRC0 G A k (paramPackC G A k I PI kI k').
