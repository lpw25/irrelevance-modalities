(** * Phase c: the logical relation.

    Worlds are contexts with [¶]; families of packs are indexed by
    weakenings ([wren]), as in layer e, so that packs can be built from
    layer-e derivations (packability). Types are analysed by phase-e
    reduction ([redTy]), terms by phase-c reduction ([redTmC]). Packs
    record judgements at the world; equal elements carry the typings of
    both sides. Normal-form data (of neutrals and of codes) is asked at
    every weakening of the world, so that weakening of packs does not
    need renaming of normal forms. Universes need no levels: the type
    structure of a code comes from packability, not from the universe
    pack. See notes §29-§30. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRenC NRed NLRe NNfE CNf.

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

  Definition funTmC (irr : Prop) (f : tm) : Prop :=
    typ G f A k /\
    (forall D r w a (h : pTm (PF D r w) a), elimOk A k elim Cod kC D r a ->
       pTm (PG D r w a h) (elim (ren r f) a)) /\
    (forall D r w a b (h : pTm (PF D r w) a), pTm (PF D r w) b ->
       (irr \/ pTmEq (PF D r w) a b) -> elimOk A k elim Cod kC D r a -> elimOk2 A k elim Cod kC D r a b ->
       pTmEq (PG D r w a h) (elim (ren r f) a) (elim (ren r f) b)).

  Definition funTmEqC (irr : Prop) (f g : tm) : Prop :=
    funTmC irr f /\ funTmC irr g /\ tmeq G f g A k /\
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

(** [∃]: a binder like [∀]; elements are positive: weak-head normal
    forms [pack a t] (at phase c), with [a] and [t] reducible at every
    world, or neutrals. The witnesses of equal packs need not be equal. *)
Section PacksExC.
  Variable G : ctx.
  Variable A : tm.
  Variable k : kind.
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variables (kA kB : kind).

  Definition exTmC (p : tm) : Prop :=
    typ G p A k /\ exists v, redTmC G p v A k /\
      ((exists a t, v = tpack kA kB a t /\ exWit G PF PG a t) \/ (neutral phc v /\ neNfC G v A k)).

  Definition exTmEqC (p q : tm) : Prop :=
    typ G p A k /\ typ G q A k /\ tmeq G p q A k /\
      exists vp vq, redTmC G p vp A k /\ redTmC G q vq A k /\
      ((exists a t b u, vp = tpack kA kB a t /\ vq = tpack kA kB b u /\ exWitEq G PF PG a t b u) \/
       (neutral phc vp /\ neutral phc vq /\ neNfC2 G vp vq A k)).
End PacksExC.

(** ** Other packs *)
Section Packs2C.
  Variable G : ctx.
  Variable A : tm.
  Variable k : kind.

  (** Universes: elements are typed codes with normal forms (a common
      one, for equal codes). *)
  Definition uPackC (k' : kind) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ redTy G B (tsort k') k)
      (fun X => typ G X A k /\ nfK G X A k)
      (fun X Y => typ G X A k /\ typ G Y A k /\ tmeq G X Y A k /\ nfK2 G X Y A k).

  (** Neutral types. *)
  Definition nePackC (N : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists N', redTy G B N' k /\ neutral phe N' /\ tyeq G N N' k)
      (fun t => typ G t A k /\ exists n, redTmC G t n A k /\ neutral phc n /\ neNfC G n A k)
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\
         exists n m, redTmC G t n A k /\ redTmC G u m A k /\ neutral phc n /\ neutral phc m /\ neNfC2 G n m A k).

  (** The relevant unit (η). *)
  Definition unitPackC : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ redTy G B tunitT k)
      (fun t => typ G t A k)
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k).

  (** [○ₑ A₀]: [A₀] is a type only under [¶ₑ]; elements are compared at
      phase e there, which is decided by layer e. *)
  Definition openePackC (A0 : tm) (kA : kind) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0', redTy G B (topen Pe kA A0') k /\ tyeq (erestr Pe :: G) A0 A0' kA)
      (fun t => typ G t A k)
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k).

  Variable PA : Pack.
  Variable kA : kind.

  (** [Id]: canonical elements [refl x]; the endpoints are typed under
      [¶ₑ] and compared there. *)
  Definition idPackC (A0 a b : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0' a' b', redTy G B (tid kA A0' a' b') k /\
         pEq PA A0' /\ tmeq (erestr Pe :: G) a a' A0 kA /\ tmeq (erestr Pe :: G) b b' A0 kA)
      (fun p => typ G p A k /\ exists w, redTmC G p w A k /\
         ((exists x, w = trefl kA x /\ pTm PA x) \/ (neutral phc w /\ neNfC G w A k)))
      (fun p q => typ G p A k /\ typ G q A k /\ tmeq G p q A k /\
         exists wp wq, redTmC G p wp A k /\ redTmC G q wq A k /\
         ((exists x y, wp = trefl kA x /\ wq = trefl kA y /\ pTmEq PA x y) \/
          (neutral phc wp /\ neutral phc wq /\ neNfC2 G wp wq A k))).

  (** [○ A₀]: η through [unbox_c]. *)
  Definition opencPackC (A0 : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0', redTy G B (topen Pc kA A0') k /\ pEq PA A0')
      (fun t => typ G t A k /\ pTm PA (tunbox Pc t))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ pTmEq PA (tunbox Pc t) (tunbox Pc u)).

  (** [●ₑ A₀]: data, [cbox]. *)
  Definition closedPackC (A0 : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0', redTy G B (tclosed Pe kA A0') k /\ pEq PA A0')
      (fun t => typ G t A k /\ exists w, redTmC G t w A k /\
         ((exists a, w = tcbox Pe a /\ pTm PA a) \/ (neutral phc w /\ neNfC G w A k)))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\
         exists wt wu, redTmC G t wt A k /\ redTmC G u wu A k /\
         ((exists a a', wt = tcbox Pe a /\ wu = tcbox Pe a' /\ pTmEq PA a a') \/
          (neutral phc wt /\ neutral phc wu /\ neNfC2 G wt wu A k))).

  (** [♭A₀]: data, [A₀♭] at [G, ♭] (the pack [PA] is at that world). *)
  Definition flatPackC (A0 : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0', redTy G B (tflat kA A0') k /\ pEq PA A0')
      (fun t => typ G t A k /\ exists w, redTmC G t w A k /\
         ((exists a, w = tfint a /\ pTm PA a) \/ (neutral phc w /\ neNfC G w A k)))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\
         exists wt wu, redTmC G t wt A k /\ redTmC G u wu A k /\
         ((exists a a', wt = tfint a /\ wu = tfint a' /\ pTmEq PA a a') \/
          (neutral phc wt /\ neutral phc wu /\ neNfC2 G wt wu A k))).

  (** [♯A₀]: η through [♮]. *)
  Definition sharpPackC (A0 : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0', redTy G B (tsharp kA A0') k /\ pEq PA A0')
      (fun t => typ G t A k /\ pTm PA (tsel t))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ pTmEq PA (tsel t) (tsel u)).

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

(** ** The relation *)
Inductive LRC : ctx -> tm -> kind -> Pack -> Prop :=
| LRCprop G A (w : wf G) (h : haspred G Pc) (i : isty G A kP) :
    LRC G A kP (propPack G A kP)
| LRCU G A k k' (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tsort k') k)
    (k0 : kle (usort k') k) :
    LRC G A k (uPackC G A k k')
| LRCne G A k N (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A N k) (n0 : neutral phe N) :
    LRC G A k (nePackC G A k N)
| LRCunit G A k (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A tunitT k) (k0 : kle (kT 0) k) :
    LRC G A k (unitPackC G A k)
| LRCpi G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tpi kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LRC G A k
      (mkPack (fun B => binderEqC G A k PF PG B (tpi kA kB))
              (funTmC G A k PF PG (tapp kB) Gc kB False)
              (funTmEqC G A k PF PG (tapp kB) Gc kB False))
| LRCfall G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tfall kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i1 : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LRC G A k
      (mkPack (fun B => binderEqC G A k PF PG B (tfall kA kB))
              (funTmC G A k PF PG (tinst kB) Gc kB True)
              (funTmEqC G A k PF PG (tinst kB) Gc kB True))
| LRCexists G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (texists kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i1 : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LRC G A k
      (mkPack (fun B => binderEqC G A k PF PG B (texists kA kB))
              (exTmC G A k PF PG kA kB)
              (exTmEqC G A k PF PG kA kB))
| LRCsig G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tsig kA kB F Gc) k)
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
| LRCsum G A k k0 A1 A2 P1 P2 (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tsum k0 A1 A2) k)
    (k1 : kle k0 k) (X1 : LRC G A1 k0 P1) (X2 : LRC G A2 k0 P2) :
    LRC G A k (sumPackC G A k P1 k0 P2 A1 A2)
| LRCid G A k kA A0 a b PA (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tid kA A0 a b) k)
    (k0 : kle (kT (lvl kA)) k) (X : LRC G A0 kA PA)
    (p : typ (erestr Pe :: G) a A0 kA) (p0 : typ (erestr Pe :: G) b A0 kA) :
    LRC G A k (idPackC G A k PA kA A0 a b)
| LRCopenc G A k k0 A0 PA (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (topen Pc k0 A0) k)
    (k1 : kle k0 k) (X : LRC G A0 k0 PA) :
    LRC G A k (opencPackC G A k PA k0 A0)
| LRCopene G A k k0 A0 (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (topen Pe k0 A0) k)
    (k1 : kle k0 k) (i : isty (erestr Pe :: G) A0 k0) :
    LRC G A k (openePackC G A k A0 k0)
| LRCclosed G A k k0 A0 PA (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tclosed Pe k0 A0) k)
    (k1 : kle (kG (lvl k0)) k) (X : LRC G A0 k0 PA) :
    LRC G A k (closedPackC G A k PA k0 A0)
| LRCflat G A k k0 A0 PA (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tflat k0 A0) k)
    (k1 : kle k0 k) (X : LRC (elock Mflat :: G) A0 k0 PA) :
    LRC G A k (flatPackC G A k PA k0 A0)
| LRCsharp G A k k0 A0 PA (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tsharp k0 A0) k)
    (k1 : kle k0 k) (X : LRC G A0 k0 PA) :
    LRC G A k (sharpPackC G A k PA k0 A0)
(** Closure under equivalence of packs. *)
| LRCconv G A k P Q (X : LRC G A k P) (E : PackEq P Q) :
    LRC G A k Q.

(** The rules without [LRCconv] at the root. *)
Inductive LRC0 : ctx -> tm -> kind -> Pack -> Prop :=
| LRC0prop G A (w : wf G) (h : haspred G Pc) (i : isty G A kP) :
    LRC0 G A kP (propPack G A kP)
| LRC0U G A k k' (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tsort k') k)
    (k0 : kle (usort k') k) :
    LRC0 G A k (uPackC G A k k')
| LRC0ne G A k N (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A N k) (n0 : neutral phe N) :
    LRC0 G A k (nePackC G A k N)
| LRC0unit G A k (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A tunitT k) (k0 : kle (kT 0) k) :
    LRC0 G A k (unitPackC G A k)
| LRC0pi G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tpi kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LRC0 G A k
      (mkPack (fun B => binderEqC G A k PF PG B (tpi kA kB))
              (funTmC G A k PF PG (tapp kB) Gc kB False)
              (funTmEqC G A k PF PG (tapp kB) Gc kB False))
| LRC0fall G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tfall kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i1 : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LRC0 G A k
      (mkPack (fun B => binderEqC G A k PF PG B (tfall kA kB))
              (funTmC G A k PF PG (tinst kB) Gc kB True)
              (funTmEqC G A k PF PG (tinst kB) Gc kB True))
| LRC0exists G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (texists kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i1 : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LRC D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LRC D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LRC0 G A k
      (mkPack (fun B => binderEqC G A k PF PG B (texists kA kB))
              (exTmC G A k PF PG kA kB)
              (exTmEqC G A k PF PG kA kB))
| LRC0sig G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tsig kA kB F Gc) k)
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
| LRC0sum G A k k0 A1 A2 P1 P2 (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tsum k0 A1 A2) k)
    (k1 : kle k0 k) (X1 : LRC G A1 k0 P1) (X2 : LRC G A2 k0 P2) :
    LRC0 G A k (sumPackC G A k P1 k0 P2 A1 A2)
| LRC0id G A k kA A0 a b PA (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tid kA A0 a b) k)
    (k0 : kle (kT (lvl kA)) k) (X : LRC G A0 kA PA)
    (p : typ (erestr Pe :: G) a A0 kA) (p0 : typ (erestr Pe :: G) b A0 kA) :
    LRC0 G A k (idPackC G A k PA kA A0 a b)
| LRC0openc G A k k0 A0 PA (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (topen Pc k0 A0) k)
    (k1 : kle k0 k) (X : LRC G A0 k0 PA) :
    LRC0 G A k (opencPackC G A k PA k0 A0)
| LRC0opene G A k k0 A0 (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (topen Pe k0 A0) k)
    (k1 : kle k0 k) (i : isty (erestr Pe :: G) A0 k0) :
    LRC0 G A k (openePackC G A k A0 k0)
| LRC0closed G A k k0 A0 PA (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tclosed Pe k0 A0) k)
    (k1 : kle (kG (lvl k0)) k) (X : LRC G A0 k0 PA) :
    LRC0 G A k (closedPackC G A k PA k0 A0)
| LRC0flat G A k k0 A0 PA (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tflat k0 A0) k)
    (k1 : kle k0 k) (X : LRC (elock Mflat :: G) A0 k0 PA) :
    LRC0 G A k (flatPackC G A k PA k0 A0)
| LRC0sharp G A k k0 A0 PA (w : wf G) (h : haspred G Pc) (n : notP k) (r : redTy G A (tsharp k0 A0) k)
    (k1 : kle k0 k) (X : LRC G A0 k0 PA) :
    LRC0 G A k (sharpPackC G A k PA k0 A0).
