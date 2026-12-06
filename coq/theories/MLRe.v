(** * Layer e, second pass: neutrals carry normal forms.

    The same relation as [NLRe], except that neutral terms (in neutral
    types and as the neutral alternatives of sums and identity types) and
    neutral types come with their normal forms ([NNfE]): related
    neutrals have a common normal form. Its properties use the first
    pass: the normal forms' metatheory (uniqueness, renaming) is proved
    from layer-e injectivity. Everything else is shared with [NLRe]. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NRed NLRe NNfE.

(** A neutral with a normal form, inferring a type equal to [A]. *)
Definition neNf (G : ctx) (n A : tm) : Prop :=
  exists v T kn, nfneE G n v T kn /\ rel kn /\ tyeqc G T A.

(** Two neutrals with a common normal form. *)
Definition neNf2 (G : ctx) (n m A : tm) : Prop :=
  exists v T kn T' kn', nfneE G n v T kn /\ rel kn /\ tyeqc G T A /\
    nfneE G m v T' kn' /\ rel kn' /\ tyeqc G T' A.

(** Two neutral types with a common normal form. *)
Definition nfTyEq (G : ctx) (N N' : tm) (k : kind) : Prop := exists v, nfcE G N k v /\ nfcE G N' k v.

Section Packs2.
  Variable G : ctx.
  Variable A : tm.
  Variable k : kind.

  (** Neutral types. *)
  Definition nePack2 (N : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists N', redTy G B N' k /\ neutral phe N' /\ tyeq G N N' k /\
         nfTyEq G N N' k)
      (fun t => typ G t A k /\ (rel k -> exists n, redTm G t n A k /\ neutral phe n /\ neNf G n A))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (rel k ->
         exists n m, redTm G t n A k /\ redTm G u m A k /\ neutral phe n /\ neutral phe m /\ neNf2 G n m A)).

  Variable PA : Pack.
  Variable kA : kind.

  Definition idPack2 (A0 a b : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0' a' b', redTy G B (tid kA A0' a' b') k /\
         pEq PA A0' /\ pTmEq PA a a' /\ pTmEq PA b b')
      (fun p => typ G p A k /\ (rel k -> exists w, redTm G p w A k /\
         ((exists x, w = trefl kA x /\ pTm PA x /\ pTmEq PA a x /\ pTmEq PA b x) \/
          (neutral phe w /\ neNf G w A))))
      (fun p q => typ G p A k /\ typ G q A k /\ tmeq G p q A k /\ (rel k ->
         exists wp wq, redTm G p wp A k /\ redTm G q wq A k /\
         ((exists x y, wp = trefl kA x /\ wq = trefl kA y /\ pTmEq PA x y /\
              pTmEq PA a x /\ pTmEq PA b x /\ pTmEq PA a y /\ pTmEq PA b y) \/
          (neutral phe wp /\ neutral phe wq /\ neNf2 G wp wq A)))).

  (** [♭A₀]: as [flatPack], with normal forms for neutrals. *)
  Definition flatPack2 (A0 : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A0', redTy G B (tflat kA A0') k /\ pEq PA A0')
      (fun t => typ G t A k /\ (rel k -> exists w, redTm G t w A k /\
         ((exists a, w = tfint a /\ pTm PA a) \/ (neutral phe w /\ neNf G w A))))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (rel k ->
         exists wt wu, redTm G t wt A k /\ redTm G u wu A k /\
         ((exists a a', wt = tfint a /\ wu = tfint a' /\ pTmEq PA a a') \/
          (neutral phe wt /\ neutral phe wu /\ neNf2 G wt wu A)))).

  Variable PB : Pack.

  Definition sumPack2 (A1 A2 : tm) : Pack :=
    mkPack
      (fun B => tyeq G A B k /\ exists A1' A2', redTy G B (tsum kA A1' A2') k /\
         pEq PA A1' /\ pEq PB A2')
      (fun t => typ G t A k /\ (rel k -> exists w, redTm G t w A k /\
         ((exists a, w = tinl kA a /\ pTm PA a) \/
          (exists b, w = tinr kA b /\ pTm PB b) \/ (neutral phe w /\ neNf G w A))))
      (fun t u => typ G t A k /\ typ G u A k /\ tmeq G t u A k /\ (rel k ->
         exists wt wu, redTm G t wt A k /\ redTm G u wu A k /\
         ((exists a a', wt = tinl kA a /\ wu = tinl kA a' /\ pTmEq PA a a') \/
          (exists b b', wt = tinr kA b /\ wu = tinr kA b' /\ pTmEq PB b b') \/
          (neutral phe wt /\ neutral phe wu /\ neNf2 G wt wu A)))).
End Packs2.

(** [∃]: as [exTm]/[exTmEq], with normal forms for neutrals. *)
Section PacksEx2.
  Variable G : ctx.
  Variable A : tm.
  Variable k : kind.
  Variable PF : forall D r, wren D r G -> Pack.
  Variable PG : forall D r (w : wren D r G) a, pTm (PF D r w) a -> Pack.
  Variables (kA kB : kind).

  Definition exTm2 (p : tm) : Prop :=
    typ G p A k /\ (rel k -> exists v, redTm G p v A k /\
      ((exists a t, v = tpack kA kB a t /\ exWit G PF PG a t) \/ (neutral phe v /\ neNf G v A))).

  Definition exTmEq2 (p q : tm) : Prop :=
    typ G p A k /\ typ G q A k /\ tmeq G p q A k /\ (rel k ->
      exists vp vq, redTm G p vp A k /\ redTm G q vq A k /\
      ((exists a t b u, vp = tpack kA kB a t /\ vq = tpack kA kB b u /\ exWitEq G PF PG a t b u) \/
       (neutral phe vp /\ neutral phe vq /\ neNf2 G vp vq A))).
End PacksEx2.

(** ** The relation at a level *)
Inductive LR2 (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop) : ctx -> tm -> kind -> Pack -> Prop :=
| LRprop2 G A (w : wf G) (h : haspred G Pe) (i : isty G A kP) :
    LR2 l rec G A kP (propPack G A kP)
| LRU2 G A k k' (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsort k') k)
    (k0 : kle (usort k') k) (l0 : rank k' < l) :
    LR2 l rec G A k (uPack G A k rec k')
| LRne2 G A k N (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A N k) (n0 : neutral phe N)
    (nf : exists v, nfcE G N k v) :
    LR2 l rec G A k (nePack2 G A k N)
| LRunit2 G A k (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A tunitT k) (k0 : kle (kT 0) k) :
    LR2 l rec G A k (unitPack G A k)
| LRpi2 G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tpi kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LR2 l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (tpi kA kB))
              (funTm G A k PF PG (tapp kB) Gc kB False)
              (funTmEq G A k PF PG (tapp kB) Gc kB False))
| LRfall2 G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tfall kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i1 : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b))
    (l2 : forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w))
    (c : tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk Gc) (ren (upr S) Gc) kB) :
    LR2 l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (tfall kA kB))
              (funTm G A k PF PG (tinst kB) Gc kB True)
              (funTmEq G A k PF PG (tinst kB) Gc kB True))
| LRexists2 G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (texists kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i1 : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b))
    (l2 : forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w))
    (c : tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk Gc) (ren (upr S) Gc) kB) :
    LR2 l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (texists kA kB))
              (exTm2 G A k PF PG kA kB)
              (exTmEq2 G A k PF PG kA kB))
| LRsig2 G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsig kA kB F Gc) k)
    (k0 : kle (ksig kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LR2 l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (tsig kA kB))
              (sigTm G A k PF PG Gc kB kA F)
              (sigTmEq G A k PF PG Gc kB kA F))
| LRsum2 G A k k0 A1 A2 P1 P2 (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsum k0 A1 A2) k)
    (k1 : kle k0 k) (X1 : LR2 l rec G A1 k0 P1) (X2 : LR2 l rec G A2 k0 P2) :
    LR2 l rec G A k (sumPack2 G A k P1 k0 P2 A1 A2)
| LRid2 G A k kA A0 a b PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tid kA A0 a b) k)
    (k0 : kle (kT (lvl kA)) k) (X : LR2 l rec G A0 kA PA) (p : pTm PA a) (p0 : pTm PA b) :
    LR2 l rec G A k (idPack2 G A k PA kA A0 a b)
| LRopen2 G A k P k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (topen P k0 A0) k)
    (k1 : kle k0 k) (X : LR2 l rec G A0 k0 PA) :
    LR2 l rec G A k (openPack G A k PA k0 P A0)
| LRclosed2 G A k P k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tclosed P k0 A0) k)
    (k1 : kle (kpred P (lvl k0)) k) (X : LR2 l rec G A0 k0 PA) :
    LR2 l rec G A k (closedPack G A k PA k0 P A0)
| LRflat2 G A k k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tflat k0 A0) k)
    (k1 : kle k0 k) (X : LR2 l rec (elock Mflat :: G) A0 k0 PA) :
    LR2 l rec G A k (flatPack2 G A k PA k0 A0)
| LRsharp2 G A k k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsharp k0 A0) k)
    (k1 : kle k0 k) (X : LR2 l rec G A0 k0 PA) :
    LR2 l rec G A k (sharpPack G A k PA k0 A0)
(** Closure under equivalence of packs, so that families of packs can be
    chosen canonically. *)
| LRconv2 G A k P Q (X : LR2 l rec G A k P) (E : PackEq P Q) :
    LR2 l rec G A k Q.

(** The rules without [LRconv2] at the root (premises are [LR2]): every
    derivation is equivalent to one of these, which is what inversion
    needs. *)
Inductive LR02 (l : nat) (rec : ctx -> tm -> kind -> Pack -> Prop) : ctx -> tm -> kind -> Pack -> Prop :=
| LR0prop2 G A (w : wf G) (h : haspred G Pe) (i : isty G A kP) :
    LR02 l rec G A kP (propPack G A kP)
| LR0U2 G A k k' (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsort k') k)
    (k0 : kle (usort k') k) (l0 : rank k' < l) :
    LR02 l rec G A k (uPack G A k rec k')
| LR0ne2 G A k N (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A N k) (n0 : neutral phe N)
    (nf : exists v, nfcE G N k v) :
    LR02 l rec G A k (nePack2 G A k N)
| LR0unit2 G A k (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A tunitT k) (k0 : kle (kT 0) k) :
    LR02 l rec G A k (unitPack G A k)
| LR0pi2 G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tpi kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LR02 l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (tpi kA kB))
              (funTm G A k PF PG (tapp kB) Gc kB False)
              (funTmEq G A k PF PG (tapp kB) Gc kB False))
| LR0fall2 G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tfall kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i1 : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b))
    (l2 : forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w))
    (c : tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk Gc) (ren (upr S) Gc) kB) :
    LR02 l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (tfall kA kB))
              (funTm G A k PF PG (tinst kB) Gc kB True)
              (funTmEq G A k PF PG (tinst kB) Gc kB True))
| LR0exists2 G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (texists kA kB F Gc) k)
    (k0 : kle (kpi kA kB) k) (i1 : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b))
    (l2 : forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w))
    (c : tyeq (erestr Pc :: evar (wk F) kA :: evar F kA :: G) (wk Gc) (ren (upr S) Gc) kB) :
    LR02 l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (texists kA kB))
              (exTm2 G A k PF PG kA kB)
              (exTmEq2 G A k PF PG kA kB))
| LR0sig2 G A k kA kB F Gc PF PG (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsig kA kB F Gc) k)
    (k0 : kle (ksig kA kB) k) (i : isty G F kA) (i0 : isty (evar F kA :: G) Gc kB)
    (l0 : forall D r (w : wren D r G), LR2 l rec D (ren r F) kA (PF D r w))
    (l1 : forall D r (w : wren D r G) a (h : pTm (PF D r w) a),
       LR2 l rec D (inst1 (ren (upr r) Gc) a) kB (PG D r w a h))
    (p : forall D r (w : wren D r G) a b (ha : pTm (PF D r w) a), pTm (PF D r w) b ->
       pTmEq (PF D r w) a b -> pEq (PG D r w a ha) (inst1 (ren (upr r) Gc) b)) :
    LR02 l rec G A k
      (mkPack (fun B => binderEq G A k PF PG B (tsig kA kB))
              (sigTm G A k PF PG Gc kB kA F)
              (sigTmEq G A k PF PG Gc kB kA F))
| LR0sum2 G A k k0 A1 A2 P1 P2 (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsum k0 A1 A2) k)
    (k1 : kle k0 k) (X1 : LR2 l rec G A1 k0 P1) (X2 : LR2 l rec G A2 k0 P2) :
    LR02 l rec G A k (sumPack2 G A k P1 k0 P2 A1 A2)
| LR0id2 G A k kA A0 a b PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tid kA A0 a b) k)
    (k0 : kle (kT (lvl kA)) k) (X : LR2 l rec G A0 kA PA) (p : pTm PA a) (p0 : pTm PA b) :
    LR02 l rec G A k (idPack2 G A k PA kA A0 a b)
| LR0open2 G A k P k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (topen P k0 A0) k)
    (k1 : kle k0 k) (X : LR2 l rec G A0 k0 PA) :
    LR02 l rec G A k (openPack G A k PA k0 P A0)
| LR0closed2 G A k P k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tclosed P k0 A0) k)
    (k1 : kle (kpred P (lvl k0)) k) (X : LR2 l rec G A0 k0 PA) :
    LR02 l rec G A k (closedPack G A k PA k0 P A0)
| LR0flat2 G A k k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tflat k0 A0) k)
    (k1 : kle k0 k) (X : LR2 l rec (elock Mflat :: G) A0 k0 PA) :
    LR02 l rec G A k (flatPack2 G A k PA k0 A0)
| LR0sharp2 G A k k0 A0 PA (w : wf G) (h : haspred G Pe) (n : notP k) (r : redTy G A (tsharp k0 A0) k)
    (k1 : kle k0 k) (X : LR2 l rec G A0 k0 PA) :
    LR02 l rec G A k (sharpPack G A k PA k0 A0).

Fixpoint LRl2 (l : nat) : ctx -> tm -> kind -> Pack -> Prop :=
  match l with
  | 0 => LR2 0 (fun _ _ _ _ => False)
  | S l' => LR2 (S l') (LRl2 l')
  end.
