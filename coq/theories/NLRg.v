(** * A logical relation for the lower phases, over ¶e-structured types.

    Layers c and 0 of the normalisation proof are instances of one
    relation, parametrised by
    - [ph], the phase at which terms are reduced ([phc] or [ph0]);
    - [fi], whether arguments of [∀] are irrelevant ([True] at [phc],
      [False] at [ph0]).

    Like layer e, the relation lives at contexts that prove [¶e], and
    types are analysed by [¶e]-reduction. This is what makes types
    invariant under type equality at every phase: type equality at [¶c]
    is code equality at [¶e] (Decode-Erased), and at phase 0 it is code
    equality at [¶c], which implies it. A term [t : A] of a lower-phase
    context [Γ] is studied at [Γ, ¶e], where it is still typed, but it is
    reduced at [ph].

    Differences from layer e:
    - only propositions are irrelevant: ghosts are relevant at [ph];
    - the domain of [∀] is a reducibility family, as for [Π];
    - terms embedded in types (the endpoints of [Id], the boundary of an
      extension type) need only be typed, and are compared declaratively
      (at [¶e], since contexts prove it). So every type has a pack,
      whatever its embedded terms are (they may be typed only under [¶e]);
    - [○_P A] asks for [unbox] only where [P] holds at [ph];
    - closed modalities and extension types of relevant (ghost) sort have
      structure: [cbox], and η through [outS]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NLRe.

Section Gen.
  Variable ph : phase.
  Variable fi : Prop.

  Definition redTmg (G : ctx) (t u A : tm) (k : kind) : Prop :=
    reds ph t u /\ typ G t A k /\ typ G u A k /\ tmeq G t u A k.

  Definition wnfg (G : ctx) (t A : tm) (k : kind) : Prop :=
    exists w, redTmg G t w A k /\ whnf ph w.

  Definition hasnfg (t : tm) : Prop := exists w, reds ph t w /\ whnf ph w.

  Section Packs.
    Variable G : ctx.
    Variable A : tm.
    Variable k : kind.
    Variable PF : forall D r, wren D r G -> Pack.
    Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
    Variable elim : tm -> tm -> tm.
    Variables (Cod : tm) (kC : kind).

    Definition funTmg (irr : Prop) (f : tm) : Prop :=
      typ G f A k /\ (notP k ->
        wnfg G f A k /\
        (forall D r w a (h : pTm (PF D r w) a), elimOk A k elim Cod kC D r a ->
           pTm (PG D r w a h) (elim (ren r f) a)) /\
        (forall D r w a b (h : pTm (PF D r w) a), pTm (PF D r w) b ->
           (irr \/ pTmEq (PF D r w) a b) -> elimOk A k elim Cod kC D r a -> elimOk2 A k elim Cod kC D r a b ->
           pTmEq (PG D r w a h) (elim (ren r f) a) (elim (ren r f) b))).

    Definition funTmEqg (irr : Prop) (f g : tm) : Prop :=
      funTmg irr f /\ funTmg irr g /\ tmeq G f g A k /\ (notP k ->
        forall D r w a (h : pTm (PF D r w) a), elimOk A k elim Cod kC D r a ->
          pTmEq (PG D r w a h) (elim (ren r f) a) (elim (ren r g) a)).

    Variables (kA : kind) (Dom : tm).

    Definition sigTmg (p : tm) : Prop :=
      typ G p A k /\ (notP k ->
        wnfg G p A k /\
        forall D r w, projOk G A k PF Cod kC kA Dom D r w ->
          exists h : pTm (PF D r w) (tfst kA kC (ren r p)), pTm (PG D r w _ h) (tsnd kA kC (ren r p))).

    Definition sigTmEqg (p q : tm) : Prop :=
      sigTmg p /\ sigTmg q /\ tmeq G p q A k /\ (notP k ->
        forall D r w, projOk G A k PF Cod kC kA Dom D r w ->
          pTmEq (PF D r w) (tfst kA kC (ren r p)) (tfst kA kC (ren r q)) /\
          forall h : pTm (PF D r w) (tfst kA kC (ren r p)),
            pTmEq (PG D r w _ h) (tsnd kA kC (ren r p)) (tsnd kA kC (ren r q))).
  End Packs.

  Section Packs2.
    Variable G : ctx.
    Variable A : tm.
    Variable k : kind.

    Definition nePackg (N : tm) : Pack :=
      mkPack
        (fun B => tyeq G A B k /\ exists N', redTy G B N' k /\ neutral phe N' /\ tyeq G N N' k)
        (fun t => typ G t A k /\ (notP k -> exists n, redTmg G t n A k /\ neutral ph n))
        (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (notP k ->
           exists n m, redTmg G t n A k /\ redTmg G u m A k /\ neutral ph n /\ neutral ph m)).

    Variable rec : ctx -> tm -> kind -> Pack -> Prop.

    Definition uPackg (k' : kind) : Pack :=
      mkPack
        (fun B => tyeq G A B k /\ redTy G B (tsort k') k)
        (fun X => typ G X A k /\ (notP k -> hasnfg X /\
           (k = usort k' -> exists P, inhabited (rec G X k' P))))
        (fun X Y => typ G X A k /\ typ G Y A k /\ tmeq G X Y A k /\ (notP k -> hasnfg X /\ hasnfg Y /\
           (k = usort k' ->
            exists P, inhabited (rec G X k' P) /\ (exists P', inhabited (rec G Y k' P')) /\ pEq P Y))).

    Definition unitPackg : Pack :=
      mkPack
        (fun B => tyeq G A B k /\ redTy G B tunitT k)
        (fun t => typ G t A k /\ (notP k -> wnfg G t A k))
        (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (notP k -> wnfg G t A k /\ wnfg G u A k)).

    Variable PA : Pack.
    Variable kA : kind.

    (** The endpoints are compared declaratively. *)
    Definition idPackg (A0 a b : tm) : Pack :=
      mkPack
        (fun B => tyeq G A B k /\ exists A0' a' b', redTy G B (tid kA A0' a' b') k /\
           pEq PA A0' /\ tmeq G a a' A0 kA /\ tmeq G b b' A0 kA)
        (fun p => typ G p A k /\ (notP k -> exists w, redTmg G p w A k /\
           ((exists x, w = trefl kA x /\ pTm PA x /\ tmeq G a x A0 kA /\ tmeq G b x A0 kA) \/
            (neutral ph w))))
        (fun p q => typ G p A k /\ typ G q A k /\ tmeq G p q A k /\ (notP k ->
           exists wp wq, redTmg G p wp A k /\ redTmg G q wq A k /\
           ((exists x y, wp = trefl kA x /\ wq = trefl kA y /\ pTmEq PA x y /\
                tmeq G a x A0 kA /\ tmeq G b x A0 kA /\ tmeq G a y A0 kA /\ tmeq G b y A0 kA) \/
            (neutral ph wp /\ neutral ph wq)))).

    (** [○_P A₀]: η through [unbox] where [P] holds at [ph]. *)
    Definition openPackg (P : pred) (A0 : tm) : Pack :=
      mkPack
        (fun B => tyeq G A B k /\ exists A0', redTy G B (topen P kA A0') k /\ pEq PA A0')
        (fun t => typ G t A k /\ (notP k -> wnfg G t A k /\
           (holds ph P = true -> k = kA -> pTm PA (tunbox P t))))
        (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (notP k ->
           wnfg G t A k /\ wnfg G u A k /\ (holds ph P = true -> k = kA -> pTmEq PA (tunbox P t) (tunbox P u)))).

    (** [●_P A₀]: [cbox], at its own (ghost) sort. *)
    Definition closedPackg (P : pred) (A0 : tm) : Pack :=
      mkPack
        (fun B => tyeq G A B k /\ exists A0', redTy G B (tclosed P kA A0') k /\ pEq PA A0')
        (fun t => typ G t A k /\ (notP k -> exists w, redTmg G t w A k /\
           ((exists a, w = tcbox P a /\ pTm PA a) \/ neutral ph w)))
        (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (notP k ->
           exists wt wu, redTmg G t wt A k /\ redTmg G u wu A k /\
           ((exists a a', wt = tcbox P a /\ wu = tcbox P a' /\ pTmEq PA a a') \/
            (neutral ph wt /\ neutral ph wu)))).

    Variable PB : Pack.

    Definition sumPackg (A1 A2 : tm) : Pack :=
      mkPack
        (fun B => tyeq G A B k /\ exists A1' A2', redTy G B (tsum kA A1' A2') k /\
           pEq PA A1' /\ pEq PB A2')
        (fun t => typ G t A k /\ (notP k -> exists w, redTmg G t w A k /\
           ((exists a, w = tinl kA a /\ pTm PA a) \/
            (exists b, w = tinr kA b /\ pTm PB b) \/ neutral ph w)))
        (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (notP k ->
           exists wt wu, redTmg G t wt A k /\ redTmg G u wu A k /\
           ((exists a a', wt = tinl kA a /\ wu = tinl kA a' /\ pTmEq PA a a') \/
            (exists b b', wt = tinr kA b /\ wu = tinr kA b' /\ pTmEq PB b b') \/
            (neutral ph wt /\ neutral ph wu)))).
  End Packs2.


  (** [{A₀ | P ↪ b}]: η through [outS], at its own (ghost) sort. The
      boundary of [outS] is any term equal to [b], at any world, so that the
      clause is invariant under conversion of the boundary. Where [P]
      holds at the phase, [outS] reduces to its boundary whatever its
      argument, so the clause is asked only where [P] does not hold. *)
  Section ExtPack.
    Variables (G : ctx) (A : tm) (k : kind) (PF : forall D r, wren D r G -> Pack) (kA : kind) (P : pred) (A0 b : tm).

    Definition extPackg : Pack :=
      mkPack
        (fun B => tyeq G A B k /\ exists A0' b', redTy G B (text P kA A0' b') k /\
           (forall D r w, pEq (PF D r w) (ren r A0')) /\ tmeq G b b' A0 kA)
        (fun t => typ G t A k /\ (notP k -> wnfg G t A k /\
           (holds ph P = false -> k = kpred P (lvl kA) -> forall D r (w : wren D r G) b',
              typ D b' (ren r A0) kA -> tmeq D (ren r b) b' (ren r A0) kA -> pTm (PF D r w) (toutS P b' (ren r t)))))
        (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (notP k ->
           wnfg G t A k /\ wnfg G u A k /\
           (holds ph P = false -> k = kpred P (lvl kA) -> forall D r (w : wren D r G) b',
              typ D b' (ren r A0) kA -> tmeq D (ren r b) b' (ren r A0) kA ->
              pTmEq (PF D r w) (toutS P b' (ren r t)) (toutS P b' (ren r u))))).
  End ExtPack.

  (** ** The relation at a level *)
  Inductive LRg (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop) : ctx -> tm -> kind -> Pack -> Prop :=
  | LRgprop G A (w : wf G) (h : haspred G Pe) (i : isty G A kP) :
      LRg l rec G A kP (propPack G A kP)
  | LRgU G A k k' (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsort k') k)
      (k0 : kle (usort k') k) (l0 : rank k' < l) :
      LRg l rec G A k (uPackg G A k rec k')
  | LRgne G A k N (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A N k) (n0 : neutral phe N) :
      LRg l rec G A k (nePackg G A k N)
  | LRgunit G A k (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A tunitT k) (k0 : kle (kT 0) k) :
      LRg l rec G A k (unitPackg G A k)
  | LRgpi G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tpi kA kB F Gc) k)
      (k0 : kle (kpi kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
      (l0 : forall D r (w : wren D r G), LRg l rec D (ren r F) kA (PF D r w))
      (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
         LRg l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
      (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
         pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
      LRg l rec G A k
        (mkPack (fun B => binderEq G A k PF PG B (tpi kA kB))
                (funTmg G A k PF PG (tapp kB) Gc kB False)
                (funTmEqg G A k PF PG (tapp kB) Gc kB False))
  | LRgfall G A k i kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tfall i kB F Gc) k)
      (k0 : kle (kpi (kG i) kB) k) (i1 : isty G F (kG i)) (i0 : isty (evar F (kG i) :: G) Gc kB)
      (l0 : forall D r (w : wren D r G), LRg l rec D (ren r F) (kG i) (PF D r w))
      (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
         LRg l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
      (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
         pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
      LRg l rec G A k
        (mkPack (fun B => binderEq G A k PF PG B (tfall i kB))
                (funTmg G A k PF PG (tinst kB) Gc kB fi)
                (funTmEqg G A k PF PG (tinst kB) Gc kB fi))
  | LRgsig G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsig kA kB F Gc) k)
      (k0 : kle (ksig kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
      (l0 : forall D r (w : wren D r G), LRg l rec D (ren r F) kA (PF D r w))
      (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
         LRg l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
      (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
         pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
      LRg l rec G A k
        (mkPack (fun B => binderEq G A k PF PG B (tsig kA kB))
                (sigTmg G A k PF PG Gc kB kA F)
                (sigTmEqg G A k PF PG Gc kB kA F))
  | LRgsum G A k k0 A1 A2 P1 P2 (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsum k0 A1 A2) k)
      (k1 : kle k0 k) (X1 : LRg l rec G A1 k0 P1) (X2 : LRg l rec G A2 k0 P2) :
      LRg l rec G A k (sumPackg G A k P1 k0 P2 A1 A2)
  | LRgid G A k kA A0 a b PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tid kA A0 a b) k)
      (k0 : kle (kT (lvl kA)) k) (X : LRg l rec G A0 kA PA) (p : typ G a A0 kA) (p0 : typ G b A0 kA) :
      LRg l rec G A k (idPackg G A k PA kA A0 a b)
  | LRgopen G A k P k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (topen P k0 A0) k)
      (k1 : kle k0 k) (X : LRg l rec G A0 k0 PA) :
      LRg l rec G A k (openPackg G A k PA k0 P A0)
  | LRgclosed G A k P k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tclosed P k0 A0) k)
      (k1 : kle (kpred P (lvl k0)) k) (X : LRg l rec G A0 k0 PA) :
      LRg l rec G A k (closedPackg G A k PA k0 P A0)
  | LRgext G A k P k0 A0 b PF (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (text P k0 A0 b) k)
      (k1 : kle (kpred P (lvl k0)) k) (i : isty G A0 k0)
      (X : forall D r (w : wren D r G), LRg l rec D (ren r A0) k0 (PF D r w)) (p : typ G b A0 k0) :
      LRg l rec G A k (extPackg G A k PF k0 P A0 b)
  | LRgconv G A k P Q (X : LRg l rec G A k P) (E : PackEq P Q) :
      LRg l rec G A k Q.

  (** The rules without [LRgconv] at the root. *)
  Inductive LRg0 (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop) : ctx -> tm -> kind -> Pack -> Prop :=
  | LRg0prop G A (w : wf G) (h : haspred G Pe) (i : isty G A kP) :
      LRg0 l rec G A kP (propPack G A kP)
  | LRg0U G A k k' (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsort k') k)
      (k0 : kle (usort k') k) (l0 : rank k' < l) :
      LRg0 l rec G A k (uPackg G A k rec k')
  | LRg0ne G A k N (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A N k) (n0 : neutral phe N) :
      LRg0 l rec G A k (nePackg G A k N)
  | LRg0unit G A k (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A tunitT k) (k0 : kle (kT 0) k) :
      LRg0 l rec G A k (unitPackg G A k)
  | LRg0pi G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tpi kA kB F Gc) k)
      (k0 : kle (kpi kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
      (l0 : forall D r (w : wren D r G), LRg l rec D (ren r F) kA (PF D r w))
      (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
         LRg l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
      (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
         pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
      LRg0 l rec G A k
        (mkPack (fun B => binderEq G A k PF PG B (tpi kA kB))
                (funTmg G A k PF PG (tapp kB) Gc kB False)
                (funTmEqg G A k PF PG (tapp kB) Gc kB False))
  | LRg0fall G A k i kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tfall i kB F Gc) k)
      (k0 : kle (kpi (kG i) kB) k) (i1 : isty G F (kG i)) (i0 : isty (evar F (kG i) :: G) Gc kB)
      (l0 : forall D r (w : wren D r G), LRg l rec D (ren r F) (kG i) (PF D r w))
      (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
         LRg l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
      (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
         pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
      LRg0 l rec G A k
        (mkPack (fun B => binderEq G A k PF PG B (tfall i kB))
                (funTmg G A k PF PG (tinst kB) Gc kB fi)
                (funTmEqg G A k PF PG (tinst kB) Gc kB fi))
  | LRg0sig G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsig kA kB F Gc) k)
      (k0 : kle (ksig kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
      (l0 : forall D r (w : wren D r G), LRg l rec D (ren r F) kA (PF D r w))
      (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
         LRg l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
      (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
         pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
      LRg0 l rec G A k
        (mkPack (fun B => binderEq G A k PF PG B (tsig kA kB))
                (sigTmg G A k PF PG Gc kB kA F)
                (sigTmEqg G A k PF PG Gc kB kA F))
  | LRg0sum G A k k0 A1 A2 P1 P2 (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsum k0 A1 A2) k)
      (k1 : kle k0 k) (X1 : LRg l rec G A1 k0 P1) (X2 : LRg l rec G A2 k0 P2) :
      LRg0 l rec G A k (sumPackg G A k P1 k0 P2 A1 A2)
  | LRg0id G A k kA A0 a b PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tid kA A0 a b) k)
      (k0 : kle (kT (lvl kA)) k) (X : LRg l rec G A0 kA PA) (p : typ G a A0 kA) (p0 : typ G b A0 kA) :
      LRg0 l rec G A k (idPackg G A k PA kA A0 a b)
  | LRg0open G A k P k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (topen P k0 A0) k)
      (k1 : kle k0 k) (X : LRg l rec G A0 k0 PA) :
      LRg0 l rec G A k (openPackg G A k PA k0 P A0)
  | LRg0closed G A k P k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tclosed P k0 A0) k)
      (k1 : kle (kpred P (lvl k0)) k) (X : LRg l rec G A0 k0 PA) :
      LRg0 l rec G A k (closedPackg G A k PA k0 P A0)
  | LRg0ext G A k P k0 A0 b PF (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (text P k0 A0 b) k)
      (k1 : kle (kpred P (lvl k0)) k) (i : isty G A0 k0)
      (X : forall D r (w : wren D r G), LRg l rec D (ren r A0) k0 (PF D r w)) (p : typ G b A0 k0) :
      LRg0 l rec G A k (extPackg G A k PF k0 P A0 b).

  Fixpoint LRgl (l : nat) : ctx -> tm -> kind -> Pack -> Prop :=
    match l with
    | 0 => LRg 0 (fun _ _ _ _ => False)
    | S l' => LRg (S l') (LRgl l')
    end.
End Gen.
