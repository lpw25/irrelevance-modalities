(** * Readback experiment, stage 2: crisp variables, ♭, ○ and H

    This extends the relation of [RBRel.v] to the modal fragment
    ([notes/rocq-readback.md]). Every derivation of the relation yields a
    correctly typed Rocq value, by construction. So the readback is
    sound outright, and conservativity reduces to the *existence* of a
    derivation, at the standard reading of its type, for each normal form
    of an MLTT type. The rules here are the readings on offer.

    **Two modes.**
    - *Ordinary* ([RMTy], [RMTm]): terms at phase 0, read as standard
      values.
    - *Shape* ([RSTy], [RS]): crisp terms and terms under the phase,
      read as points of a glue code.

    **Glue codes** ([GCode]) give, for a crisp type, its standard type,
    its shape points, an SProp validity on them, and a *total* standard
    map. They have no lift: a lift is extra structure ([Lft]), required
    only where a function glue needs it at its domain.

    **Simplification for this stage.** Shape points carry no junk, so
    ○-Cong and junk ¶-terms are left out. They are not involved in the
    [Param] conflicts of [notes/two-step.md] E46–E48. A total standard
    map holds at codes, at [Param] points and at functions out of them,
    which are the cases studied here.

    **Contents.**
    - crisp variables carry a pack (a valid shape point), with the
      ordinary reading given by the standard map;
    - [♭A] reads as the packs of [A]'s glue code, and [♭○A] as its shape
      points;
    - [let u♭ := M in N] binds the pack;
    - [H] is [J] over packs ([Hsem]); this needs only that validity is
      SProp-valued.
    - [Param(I)] is left as a parameter ([ParamSI]): its ordinary reading,
      its shape points and their fibres. The application of a crisp
      function out of [Param(I)] to an ordinary argument needs a lift
      at [Param(I)]; that is the rule [RMTm_capp], with premise [Lft]. *)

From Coq Require Import Arith Lia.
From IGTT Require Import RBSyn RBRel.

Inductive sUnit : SProp := stt.

(** Points with an SProp property. Primitive projections give the
    η-rule, so two such points with the same first component are
    judgementally equal. *)
Set Primitive Projections.
Record PkV {P : Type} (V : P -> SProp) : Type := mkPk { ppt : P; ppv : V ppt }.
Unset Primitive Projections.
Arguments mkPk {P V} _ _. Arguments ppt {P V} _. Arguments ppv {P V} _.

(** ** Glue codes *)

Polymorphic Cumulative Record GCode@{i} := {
  gS : Type@{i};               (* the standard type *)
  gP : Type@{i};               (* shape points *)
  gV : gP -> SProp;            (* validity *)
  gstd : gP -> gS              (* the standard value of a shape point *)
}.

(** Packs: valid shape points. The ordinary reading of [♭A]. *)
Definition Pk (G : GCode@{u1}) : Type@{u1} := PkV (gV G).

(** A lift: standard values have shape points, valid and with the same
    standard value. *)
Record Lft (G : GCode@{u1}) : Type@{ut} := {
  glift : gS G -> gP G;
  gVlift : forall x, gV G (glift x);
  gstd_lift : forall x, gstd G (glift x) = x
}.
Arguments glift {G}. Arguments gVlift {G}. Arguments gstd_lift {G}.

(** The trivial glue code of a standard type: shapes are standard values. *)
Definition trivG (S : Type@{u0}) : GCode@{u0} :=
  {| gS := S; gP := S; gV := fun _ => sUnit; gstd := fun x => x |}.

Definition trivLft (S : Type@{u0}) : Lft (trivG S) :=
  Build_Lft (trivG S) (fun x => x) (fun _ => stt) (fun _ => eq_refl).

(** The universe: shape points are glue codes, and their standard value is
    the standard type. *)
Definition GU0 : GCode@{u1} :=
  {| gS := Type@{u0}; gP := GCode@{u0}; gV := fun _ => sUnit; gstd := gS |}.

Definition LftU0 : Lft GU0 :=
  Build_Lft GU0 trivG (fun _ => stt) (fun _ => eq_refl).

(** [○A]: the shape points of [A], all valid, with a trivial standard
    value. *)
Definition opG (G : GCode@{u1}) : GCode@{u1} :=
  {| gS := unit; gP := gP G; gV := fun _ => sUnit; gstd := fun _ => tt |}.

(** Dependent functions. The standard value of a shape function is its
    action on lifts, so the domain needs a lift. *)
Definition piG (G : GCode@{u1}) (L : Lft G) (H : gP G -> GCode@{u1}) : GCode@{u1} :=
  {| gS := forall x : gS G, gS (H (glift L x));
     gP := forall p : gP G, gP (H p);
     gV := fun f => forall p, gV G p -> gV (H p) (f p);
     gstd := fun f x => gstd (H (glift L x)) (f (glift L x)) |}.

(** ** H as J over packs *)

Definition U1 {P : Type} : P -> SProp := fun _ => sUnit.

Lemma box_path_eta {P : Type} (a : P) :
  forall z (q : mkPk (V := U1) a stt = z),
    q = f_equal (fun g' => mkPk (V := U1) g' stt) (f_equal ppt q).
Proof. intros z q. destruct q. reflexivity. Defined.

(** The semantics of [H]: a path between the boxes [(box a)♭] and
    [(box b)♭] in [♭○A] (shape points) gives a path between the packs of
    [a] and [b] in [♭A], because validity is SProp-valued, and [J] in
    [♭A] transports the motive. *)
Definition Hsem {P : Type} {V : P -> SProp} (a : P) (va : V a)
    (M : forall y : PkV V, mkPk (V := U1) a stt = mkPk (V := U1) (ppt y) stt -> Type)
    (d : M (mkPk a va) eq_refl)
    (b : P) (vb : V b)
    (q : mkPk (V := U1) a stt = mkPk (V := U1) b stt) :
    M (mkPk b vb) q.
Proof.
  rewrite (box_path_eta a _ q).
  generalize (f_equal ppt q). clear q. cbn. intros r. revert vb.
  destruct r. intros vb. exact d.
Defined.

(** H-β holds judgementally. *)
Lemma Hsem_beta {P : Type} {V : P -> SProp} (a : P) (va : V a) M d :
  @Hsem P V a va M d a va eq_refl = d.
Proof. reflexivity. Qed.

(** ** The stand-in for [Param(I)]

    Index types are standard types with trivial glue. A stand-in gives
    the ordinary reading of [Param(I)], the glue code of its shape
    points, the standard map between them, and the fibres. Ordinary
    fibres and shape fibres agree through the standard map. *)

Record ParamSI (SI : Type@{u0}) := {
  pR : Type@{u1};                                  (* ordinary Param(I) *)
  pRapp : pR -> SI -> Type@{u0};                  (* ordinary F·a *)
  pG : GCode@{u1};                                 (* shape points of Param(I) *)
  pG_std : gS pG = pR;
  pGapp : gP pG -> SI -> GCode@{u0};               (* shape fibres *)
  pGapp_std : forall p i,
      gS (pGapp p i) = pRapp (match pG_std in _ = X return X with eq_refl => gstd pG p end) i
}.

(** Observations (E48(b)): an ordinary [Param(I)] value determines the
    code that each crisp function into [U₀] returns on it. A value with a
    shape point [s] observes by application at [s]. *)
Record ParamObs {SI : Type@{u0}} (PS : ParamSI SI) := {
  pobs : pR SI PS -> (gP (pG SI PS) -> GCode@{u0}) -> GCode@{u0}
}.

(** The glue code of [Param(I) → U₀] under observational reading: shape
    functions, with standard value read through the observations. No
    lift at [Param(I)] is needed. *)
Definition funGobs {SI} (PS : ParamSI SI) (O : ParamObs PS) : GCode@{u1} :=
  {| gS := pR SI PS -> Type@{u0};
     gP := gP (pG SI PS) -> GCode@{u0};
     gV := fun f => forall p, gV (pG SI PS) p -> sUnit;
     gstd := fun f V => gS (pobs PS O V f) |}.

(** ** Semantic contexts with crisp variables *)

Record MCtx := {
  ME : Type@{ut};
  MV : nat -> option {T : ME -> Type@{ut} & forall e, T e};
  MVc : nat -> option {G : ME -> GCode@{u1} & forall e, gP (G e)}
}.

Definition sc {E : Type@{ut}} (G : E -> GCode@{u1}) (g : forall e, gP (G e)) :
    {G : E -> GCode@{u1} & forall e, gP (G e)} :=
  existT (fun G : E -> GCode@{u1} => forall e, gP (G e)) G g.

Definition shiftV {E : Type@{ut}} {A : E -> Type@{ut}}
    (o : option {T : E -> Type@{ut} & forall e, T e}) :
    option {T : sigT A -> Type@{ut} & forall e, T e} :=
  match o with
  | Some (existT _ T p) => Some (sv (fun e => T (projT1 e)) (fun e => p (projT1 e)))
  | None => None
  end.

Definition shiftC {E : Type@{ut}} {A : E -> Type@{ut}}
    (o : option {G : E -> GCode@{u1} & forall e, gP (G e)}) :
    option {G : sigT A -> GCode@{u1} & forall e, gP (G e)} :=
  match o with
  | Some (existT _ G g) => Some (sc (fun e => G (projT1 e)) (fun e => g (projT1 e)))
  | None => None
  end.

(** An ordinary variable. *)
Definition mext (C : MCtx) (A : ME C -> Type@{ut}) : MCtx :=
  {| ME := sigT A;
     MV := fun n => match n with
                    | 0 => Some (sv (fun e => A (projT1 e)) (fun e => projT2 e))
                    | S n => shiftV (MV C n) end;
     MVc := fun n => match n with 0 => None | S n => shiftC (MVc C n) end |}.

(** A crisp variable: the environment holds its pack. *)
Definition mextc (C : MCtx) (G : ME C -> GCode@{u1}) : MCtx :=
  {| ME := {e : ME C & Pk (G e)};
     MV := fun n => match n with
                    | 0 => Some (sv (fun e => gS (G (projT1 e)))
                                    (fun e => gstd (G (projT1 e)) (ppt (projT2 e))))
                    | S n => shiftV (MV C n) end;
     MVc := fun n => match n with
                     | 0 => Some (sc (fun e => G (projT1 e)) (fun e => ppt (projT2 e)))
                     | S n => shiftC (MVc C n) end |}.

(** A shape variable, bound by a crisp [Π] read in shape mode: a shape
    point with no validity. *)
Definition mexts (C : MCtx) (G : ME C -> GCode@{u1}) : MCtx :=
  {| ME := {e : ME C & gP (G e)};
     MV := fun n => match n with
                    | 0 => Some (sv (fun e => gS (G (projT1 e)))
                                    (fun e => gstd (G (projT1 e)) (projT2 e)))
                    | S n => shiftV (MV C n) end;
     MVc := fun n => match n with
                     | 0 => Some (sc (fun e => G (projT1 e)) (fun e => projT2 e))
                     | S n => shiftC (MVc C n) end |}.

(** The motive context of [H]: a crisp variable, then the path from
    [(box a)♭] to [(box y)♭] in [♭○A]. *)
Definition Hctx (C : MCtx) (G : ME C -> GCode@{u1}) (ga : forall e, gP (G e)) : MCtx :=
  mext (mextc C G)
       (fun e' => mkPk (V := U1) (ga (projT1 e')) stt = mkPk (V := U1) (ppt (projT2 e')) stt).

(** ** The relation *)

Section Rel.

(** The stand-in for [Param(I)] at one closed index type [I], read as
    [SI]. *)
Variable I : tm.
Variable SI : Type@{u0}.
Variable PS : ParamSI SI.
Variable PO : ParamObs PS.

Inductive RMTy : forall C : MCtx, tm -> (ME C -> Type@{ut}) -> Type :=
| RMTy_el C l A X :
    RMTm C A (fun _ => Ulv l) X -> RMTy C A (fun e => El l (X e))
| RMTy_U C l : RMTy C (tU l) (fun _ => Ulv l)
| RMTy_pi C A B SA SB :
    RMTy C A SA -> RMTy (mext C SA) B SB ->
    RMTy C (pi A B) (fun e => forall x : SA e, SB (existT _ e x))
| RMTy_id C A a b SA va vb :
    RMTy C A SA -> RMTm C a SA va -> RMTm C b SA vb ->
    RMTy C (tid A a b) (fun e => va e = vb e)
| RMTy_bool C : RMTy C tbool (fun _ => bool)
| RMTy_conv C A T T' :
    RMTy C A T -> (forall e, T e = T' e) -> RMTy C A T'
(* the modal types *)
| RMTy_flat C A G :
    RSTy C A G -> RMTy C (tflat A) (fun e => Pk (G e))
| RMTy_op C A : RMTy C (top A) (fun _ => unit)
| RMTy_param C : RMTy C (tparam I) (fun _ => pR SI PS)

with RMTm : forall C : MCtx, tm -> forall T : ME C -> Type@{ut}, (forall e, T e) -> Type :=
| RMTm_var C n T p :
    MV C n = Some (sv T p) -> RMTm C (var n) T p
| RMTm_U0 C : RMTm C (tU L0) (fun _ => Ulv L1) (fun _ => U0code)
| RMTm_pi C l A B X Y :
    RMTm C A (fun _ => Ulv l) X ->
    RMTm (mext C (fun e => El l (X e))) B (fun _ => Ulv l) Y ->
    RMTm C (pi A B) (fun _ => Ulv l) (fun e => mkPi l (X e) (fun x => Y (existT _ e x)))
| RMTm_lam C A b SA SB vb :
    RMTy C A SA -> RMTm (mext C SA) b SB vb ->
    RMTm C (lam A b) (fun e => forall x : SA e, SB (existT _ e x))
         (fun e x => vb (existT _ e x))
| RMTm_app C f a SA SB vf va :
    RMTm C f (fun e => forall x : SA e, SB (existT _ e x)) vf ->
    RMTm C a SA va ->
    RMTm C (app f a) (fun e => SB (existT _ e (va e))) (fun e => vf e (va e))
| RMTm_rfl C a SA va :
    RMTm C a SA va -> RMTm C (rfl a) (fun e => va e = va e) (fun e => eq_refl)
| RMTm_J C A a Cm d b p SA va SC vd vb vp :
    RMTy C A SA -> RMTm C a SA va ->
    RMTy (mext (mext C SA) (fun e' => va (projT1 e') = projT2 e')) Cm SC ->
    RMTm C d (fun e => SC (existT _ (existT _ e (va e)) eq_refl)) vd ->
    RMTm C b SA vb ->
    RMTm C p (fun e => va e = vb e) vp ->
    RMTm C (tJ A a Cm d b p)
         (fun e => SC (existT _ (existT _ e (vb e)) (vp e)))
         (fun e => match vp e as q in _ = y
                         return SC (existT _ (existT _ e y) q) with
                   | eq_refl => vd e end)
| RMTm_conv C t T T' v (H : forall e, T e = T' e) :
    RMTm C t T v -> RMTm C t T' (fun e => cast (H e) (v e))
(* a crisp term used ordinarily: the standard value of its shape point *)
| RMTm_crisp C t G g :
    RS C t G g -> RMTm C t (fun e => gS (G e)) (fun e => gstd (G e) (g e))
(* ♭ *)
| RMTm_fint C a G g (v : forall e, gV (G e) (g e)) :
    RS C a G g -> RMTm C (tfint a) (fun e => Pk (G e)) (fun e => mkPk (g e) (v e))
| RMTm_flet C A Cm M N G SC vM vN :
    RSTy C A G ->
    RMTy (mext C (fun e => Pk (G e))) Cm SC ->
    RMTm C M (fun e => Pk (G e)) vM ->
    RMTm (mextc C G) N (fun e' => SC (existT _ (projT1 e') (projT2 e'))) vN ->
    RMTm C (tflet A Cm M N) (fun e => SC (existT _ e (vM e)))
         (fun e => vN (existT _ e (vM e)))
(* ○ is trivial at phase 0 *)
| RMTm_box C a : RMTm C (tbox a) (fun _ => unit) (fun _ => tt)
(* H, as J over packs *)
| RMTm_H C A Cm d a b p G ga gb (va : forall e, gV (G e) (ga e))
    (vb : forall e, gV (G e) (gb e)) SC vd vp :
    RSTy C A G -> RS C a G ga -> RS C b G gb ->
    RMTy (Hctx C G ga) Cm SC ->
    RMTm C d (fun e => SC (existT _ (existT _ e (mkPk (ga e) (va e))) eq_refl)) vd ->
    RMTm C p (fun e => mkPk (V := U1) (ga e) stt = mkPk (V := U1) (gb e) stt) vp ->
    RMTm C (tH A Cm d a b p)
         (fun e => SC (existT _ (existT _ e (mkPk (gb e) (vb e))) (vp e)))
         (fun e => Hsem (V := gV (G e)) (ga e) (va e)
                        (fun y q => SC (existT _ (existT _ e y) q))
                        (vd e) (gb e) (vb e) (vp e))
(* Param *)
| RMTm_papp C F a vF va :
    RMTm C F (fun _ => pR SI PS) vF -> RMTm C a (fun _ => SI) va ->
    RMTm C (tpapp F a) (fun _ => Ulv L0) (fun e => pRapp SI PS (vF e) (va e))
(* A crisp function out of Param(I), applied to an ordinary argument.
   Its standard value is its action on the lift of the argument: this is
   where a lift at Param(I) is needed. *)
| RMTm_capp C f a (L : Lft (pG SI PS)) H gf va :
    RS C f (fun e => piG (pG SI PS) L (H e)) gf ->
    RMTm C a (fun _ => gS (pG SI PS)) va ->
    RMTm C (app f a) (fun e => gS (H e (glift L (va e))))
         (fun e => gstd (H e (glift L (va e))) (gf e (glift L (va e))))

(* The same application, with the observational reading: no lift. *)
| RMTm_oapp C f a gf va :
    RS C f (fun _ => funGobs PS PO) gf ->
    RMTm C a (fun _ => pR SI PS) va ->
    RMTm C (app f a) (fun _ => Ulv L0) (fun e => gS (pobs PS PO (va e) (gf e)))

with RSTy : forall C : MCtx, tm -> (ME C -> GCode@{u1}) -> Type :=
| RSTy_el C A X : RS C A (fun _ => GU0) X -> RSTy C A (fun e => X e)
| RSTy_U0 C : RSTy C (tU L0) (fun _ => GU0)
| RSTy_op C A G : RSTy C A G -> RSTy C (top A) (fun e => opG (G e))
| RSTy_pi C A B G (L : forall e, Lft (G e)) H :
    RSTy C A G -> RSTy (mexts C G) B H ->
    RSTy C (pi A B) (fun e => piG (G e) (L e) (fun p => H (existT _ e p)))
| RSTy_param C : RSTy C (tparam I) (fun _ => pG SI PS)
| RSTy_paramU C : RSTy C (pi (tparam I) (tU L0)) (fun _ => funGobs PS PO)

with RS : forall C : MCtx, tm -> forall G : ME C -> GCode@{u1}, (forall e, gP (G e)) -> Type :=
| RS_var C n G g : MVc C n = Some (sc G g) -> RS C (var n) G g
| RS_box C a G g : RS C a G g -> RS C (tbox a) (fun e => opG (G e)) g
| RS_app C f a G (L : forall e, Lft (G e)) H gf ga :
    RS C f (fun e => piG (G e) (L e) (H e)) gf -> RS C a G ga ->
    RS C (app f a) (fun e => H e (ga e)) (fun e => gf e (ga e))
| RS_lam C A b G (L : forall e, Lft (G e)) H gb :
    RSTy C A G -> RS (mexts C G) b (fun e' => H (projT1 e') (projT2 e')) gb ->
    RS C (lam A b) (fun e => piG (G e) (L e) (H e)) (fun e p => gb (existT _ e p))
| RS_papp C F a gF va :
    RS C F (fun _ => pG SI PS) gF -> RMTm C a (fun _ => SI) va ->
    RS C (tpapp F a) (fun _ => GU0) (fun e => pGapp SI PS (gF e) (va e)).

End Rel.
