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

(** Elements of a strict proposition, as a type. *)
Record Bx (P : SProp) : Type := bx { unbx : P }.

(** The squash of a type into [SProp]: paths that a reading may use only
    irrelevantly, as the path of a [coe]. *)
Inductive Sq (A : Type) : SProp := sq : A -> Sq A.
Arguments sq {A} _.
Arguments bx {P} _. Arguments unbx {P} _.

(** Points with an SProp property. Primitive projections give the
    η-rule, so two such points with the same first component are
    judgementally equal. *)
Set Primitive Projections.
Record PkV {P : Type} (V : P -> SProp) : Type := mkPk { ppt : P; ppv : V ppt }.
Unset Primitive Projections.
Arguments mkPk {P V} _ _. Arguments ppt {P V} _. Arguments ppv {P V} _.
Definition U1 {P : Type} : P -> SProp := fun _ => sUnit.

(** ** Glue codes *)

Polymorphic Cumulative Record GCode@{i} := {
  gS : Type@{i};               (* the standard type *)
  gP : Type@{i};               (* shape points *)
  gV : gP -> SProp;            (* validity *)
  gstd : forall p, gV p -> gS; (* the standard value of a valid shape point *)
  (* shape points form an algebra for partiality (notes/two-step.md E40):
     a point defined when [D] holds. [glat sFalse _] is the error point,
     the shape of junk such as [exfalso ⋆] under [¶]. *)
  glat : forall D : SProp, (D -> gP) -> gP;
  gVlat : forall D k (d : D), gV (k d) -> gV (glat D k)
}.

(** Strict pairs of propositions. *)
Record sAnd (A : SProp) (B : A -> SProp) : SProp := sand { sfst : A; ssnd : B sfst }.
Arguments sand {A B} _ _. Arguments sfst {A B} _. Arguments ssnd {A B} _.

Inductive sFalse : SProp := .

(** Partial values: a definedness proposition and a value guarded by
    it. They are the shape points of data, and of indices (E57). *)
Inductive Lp (A : Type@{u0}) : Type@{u0} := lp (D : SProp) (k : D -> A).
Arguments lp {A} D k.
Definition lpD {A} (x : Lp A) : SProp := match x with lp D _ => D end.
Definition lpval {A} (x : Lp A) : lpD x -> A := match x with lp _ k => k end.
Definition lpnow {A} (a : A) : Lp A := lp sUnit (fun _ => a).
Definition lpLat {A} (D : SProp) (k : D -> Lp A) : Lp A :=
  lp (sAnd D (fun d => lpD (k d))) (fun s => lpval (k (sfst s)) (ssnd s)).
(** The error point: never defined. *)
Definition lperr {A} : Lp A := lp sFalse (fun f => match f with end).

(** A level-0 glue code at level 1, with projections that compute. *)
Definition up (X : GCode@{u0}) : GCode@{u1} :=
  {| gS := gS X; gP := gP X; gV := gV X; gstd := gstd X;
     glat := glat X; gVlat := gVlat X |}.

(** Packs: valid shape points. The ordinary reading of [♭A]. *)
Definition Pk (G : GCode@{u1}) : Type@{u1} := PkV (gV G).

(** A lift: standard values have valid shape points. The law
    [gstd (glift x) = x] holds in the instances, but at function types it
    needs function extensionality, and no rule here uses it, so it is
    not a field. *)
Polymorphic Record Lft@{i} (G : GCode@{i}) : Type@{i} := {
  glift : gS G -> gP G;
  gVlift : forall x, gV G (glift x)
}.
Arguments glift {G}. Arguments gVlift {G}.

Definition upLft (X : GCode@{u0}) (L : Lft@{u0} X) : Lft@{u1} (up X) :=
  Build_Lft (up X) (glift L) (gVlift L).

(** The trivial glue code of a standard type: shapes are partial
    standard values, valid when defined. *)
Definition trivG (S : Type@{u0}) : GCode@{u0} :=
  {| gS := S; gP := Lp S; gV := lpD; gstd := lpval;
     glat := lpLat; gVlat := fun D k d v => sand d v |}.

Definition trivLft (S : Type@{u0}) : Lft (trivG S) :=
  Build_Lft (trivG S) lpnow (fun _ => stt).

(** Identity types in shape mode ([notes/two-step.md] E64). A shape
    of [Id(A, a, b)] is either a shape equality [ga = gb] (the shape of
    [refl], so that [J]-β holds judgementally in shape mode) or a
    partial proof of the equation of the standard values (a raw path,
    E63). The standard type is guarded by the endpoints' validity, so
    the code is defined for any endpoints, e.g. a bound shape variable.
    [idstd] is its standard map; [RMTm_crisp_id] uses it at valid
    endpoints, where it has the ordinary identity type judgementally. *)
Definition IdT (G : GCode@{u1}) (ga gb : gP G) : Prop :=
  forall (va : gV G ga) (vb : gV G gb), gstd G ga va = gstd G gb vb.

Inductive IdS (G : GCode@{u1}) (ga gb : gP G) : Type@{u1} :=
| ids_refl (e : ga = gb)
| ids_raw (l : Lp (IdT G ga gb)).
Arguments ids_refl {G ga gb} e. Arguments ids_raw {G ga gb} l.

Definition idsV {G : GCode@{u1}} {ga gb : gP G} (x : IdS G ga gb) : SProp :=
  match x with ids_refl _ => sUnit | ids_raw l => lpD l end.

Definition eq_std {G : GCode@{u1}} {ga gb : gP G} (e : ga = gb) : IdT G ga gb :=
  fun va => match e in _ = g return forall vg : gV G g, gstd G ga va = gstd G g vg with
            | eq_refl => fun vg => eq_refl end.

Definition idstd {G : GCode@{u1}} {ga gb : gP G} (x : IdS G ga gb) : idsV x -> IdT G ga gb :=
  match x return idsV x -> IdT G ga gb with
  | ids_refl e => fun _ => eq_std e
  | ids_raw l => lpval l end.

Definition idG (G : GCode@{u1}) (ga gb : gP G) : GCode@{u1} :=
  {| gS := IdT G ga gb; gP := IdS G ga gb; gV := idsV; gstd := idstd;
     glat := fun D k => ids_raw (lp (sAnd D (fun d => idsV (k d)))
                                    (fun s => idstd (k (sfst s)) (ssnd s)));
     gVlat := fun D k d v => sand d v |}.

(** Identity types of [○A] in shape mode. The ordinary reading of such a
    path, as [H] uses it, is an equality of shapes ([mkPk ga = mkPk gb]),
    so a raw shape is a partial shape equality. *)
Definition IdOpT (G : GCode@{u1}) (ga gb : gP G) : Prop :=
  mkPk (V := U1) ga stt = mkPk (V := U1) gb stt.

Inductive IdOpS (G : GCode@{u1}) (ga gb : gP G) : Type@{u1} :=
| iop_refl (e : ga = gb)
| iop_raw (l : Lp (IdOpT G ga gb)).
Arguments iop_refl {G ga gb} e. Arguments iop_raw {G ga gb} l.

Definition iopV {G : GCode@{u1}} {ga gb : gP G} (x : IdOpS G ga gb) : SProp :=
  match x with iop_refl _ => sUnit | iop_raw l => lpD l end.

Definition iopstd {G : GCode@{u1}} {ga gb : gP G} (x : IdOpS G ga gb) : iopV x -> IdOpT G ga gb :=
  match x return iopV x -> IdOpT G ga gb with
  | iop_refl e => fun _ => f_equal (fun g => mkPk (V := U1) g stt) e
  | iop_raw l => lpval l end.

Definition idOpG (G : GCode@{u1}) (ga gb : gP G) : GCode@{u1} :=
  {| gS := IdOpT G ga gb; gP := IdOpS G ga gb; gV := iopV; gstd := iopstd;
     glat := fun D k => iop_raw (lp (sAnd D (fun d => iopV (k d)))
                                    (fun s => iopstd (k (sfst s)) (ssnd s)));
     gVlat := fun D k d v => sand d v |}.

(** A partial glue code: defined when [D] holds. *)
Polymorphic Definition codeLatP@{i} (D : SProp) (k : D -> GCode@{i}) : GCode@{i} :=
  {| gS := forall d : D, gS (k d);
     gP := forall d : D, gP (k d);
     gV := fun p => forall d, gV (k d) (p d);
     gstd := fun p v d => gstd (k d) (p d) (v d);
     glat := fun D' k' d => glat (k d) D' (fun d' => k' d' d);
     gVlat := fun D' k' d' v d => gVlat (k d) D' (fun d'' => k' d'' d) d' (v d) |}.

Definition codeLat (D : SProp) (k : D -> GCode@{u0}) : GCode@{u0} := codeLatP@{u0} D k.

(** [H] in shape mode: the result code and shape. On [refl], transport
    along the shape equality, so [H]-β holds judgementally. On a raw
    path, wait for it to be defined, then use [Hsem] on the shape
    equality it provides. *)
Definition hcode (G : GCode@{u1}) (ga : gP G) (GC : forall y, IdOpT G ga y -> GCode@{u1})
    (gb : gP G) (gp : IdOpS G ga gb) : GCode@{u1} :=
  match gp with
  | iop_refl e => GC gb (f_equal (fun g => mkPk (V := U1) g stt) e)
  | iop_raw l => codeLatP (lpD l) (fun dd => GC gb (lpval l dd)) end.


(** The universe: shape points are glue codes, and their standard value is
    the standard type. *)
Definition GU0 : GCode@{u1} :=
  {| gS := Type@{u0}; gP := GCode@{u0}; gV := fun _ => sUnit; gstd := fun X _ => gS X;
     glat := codeLat; gVlat := fun _ _ _ _ => stt |}.

Definition LftU0 : Lft GU0 :=
  Build_Lft GU0 trivG (fun _ => stt).

(** [♯A]: the shape points and validity of [A]. Its ordinary reading is
    [unit]: an ordinary element of [♯A] can never be eliminated, since
    [M_♮] needs a crisp [M] and there is no crisp identity induction.
    A crisp element is a pack, and [M_♮] is [A]'s standard value. *)
Definition sharpG (G : GCode@{u1}) : GCode@{u1} :=
  {| gS := unit; gP := gP G; gV := gV G; gstd := fun _ _ => tt;
     glat := glat G; gVlat := gVlat G |}.

(** [♭A] in shape mode: the shape points and validity of [A]; the
    standard value of a valid shape point is its pack, the ordinary
    reading of [♭A]. *)
Definition flatG (G : GCode@{u1}) : GCode@{u1} :=
  {| gS := Pk G; gP := gP G; gV := gV G; gstd := fun p v => mkPk p v;
     glat := glat G; gVlat := gVlat G |}.

(** [○A]: the shape points of [A], all valid, with a trivial standard
    value. *)
Definition opG (G : GCode@{u1}) : GCode@{u1} :=
  {| gS := unit; gP := gP G; gV := fun _ => sUnit; gstd := fun _ _ => tt;
     glat := glat G; gVlat := fun _ _ _ _ => stt |}.

(** Dependent functions. The standard value of a shape function is its
    action on lifts, so the domain needs a lift. *)
Polymorphic Definition piG@{i} (G : GCode@{i}) (L : Lft@{i} G) (H : gP G -> GCode@{i}) :
    GCode@{i} :=
  {| gS := forall x : gS G, gS (H (glift L x));
     gP := forall p : gP G, gP (H p);
     gV := fun f => forall p, gV G p -> gV (H p) (f p);
     gstd := fun f vf x => gstd (H (glift L x)) (f (glift L x)) (vf _ (gVlift L x));
     glat := fun D k p => glat (H p) D (fun d => k d p);
     gVlat := fun D k d vk p vp => gVlat (H p) D (fun d' => k d' p) d (vk p vp) |}.

(** ** H as J over packs *)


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

Definition hshape (G : GCode@{u1}) (ga : gP G) (GC : forall y, IdOpT G ga y -> GCode@{u1})
    (gd : gP (GC ga eq_refl)) (gb : gP G) (gp : IdOpS G ga gb) : gP (hcode G ga GC gb gp) :=
  match gp as x return gP (hcode G ga GC gb x) with
  | iop_refl e => match e as e0 in _ = g
                    return gP (GC g (f_equal (fun g' => mkPk (V := U1) g' stt) e0)) with
                  | eq_refl => gd end
  | iop_raw l => fun dd => Hsem (V := U1) ga stt (fun y q => gP (GC (ppt y) q)) gd gb stt (lpval l dd)
  end.

(** ** The stand-in for [Param(I)]

    Index types are standard types with trivial glue.

    **Shape points are shape-constant** (Param-Irr in the shape world): a
    shape point of [Param(I)] is one common shape type [P] with, at each
    index, a fibre structure on [P] ([GOn P]: a standard type, a
    validity, a standard map and a lift). The fibres' glue codes all have
    shape type [P].

    The ordinary reading is the open choice. A stand-in gives it, its
    fibres, and the standard map from shape points, which agrees with
    the fibres. *)

Record GOn (P : Type@{u0}) := {
  oS : Type@{u0};
  oV : P -> SProp;
  ostd : forall p, oV p -> oS;
  olift : oS -> P;
  oVlift : forall x, oV (olift x);
  (* shapes are algebras for partiality (notes/two-step.md E40,
     RBPartial.v): a shape point defined when [D] holds *)
  olat : forall D : SProp, (D -> P) -> P;
  oVlat : forall D k (d : D), oV (k d) -> oV (olat D k)
}.
Arguments oS {P}. Arguments oV {P}. Arguments ostd {P}. Arguments olift {P}.
Arguments oVlift {P}. Arguments olat {P}. Arguments oVlat {P}.

Definition onG {P : Type@{u0}} (f : GOn P) : GCode@{u0} :=
  {| gS := oS f; gP := P; gV := oV f; gstd := ostd f; glat := olat f; gVlat := oVlat f |}.

(** A pointwise product of fibre structures over a proposition: the
    partiality algebra of [Param] shapes. *)
Definition goPi (D : SProp) (F : D -> Type@{u0}) (g : forall d, GOn (F d)) :
    GOn (forall d, F d) :=
  {| oS := forall d, oS (g d);
     oV := fun p => forall d, oV (g d) (p d);
     ostd := fun p v d => ostd (g d) (p d) (v d);
     olift := fun x d => olift (g d) (x d);
     oVlift := fun x d => oVlift (g d) (x d);
     olat := fun D' k' d => olat (g d) D' (fun d' => k' d' d);
     oVlat := fun D' k' d' v d => oVlat (g d) D' (fun d'' => k' d'' d) d' (v d) |}.

Definition onLft {P : Type@{u0}} (f : GOn P) : Lft@{u0} (onG f) :=
  Build_Lft (onG f) (olift f) (oVlift f).

(** Function types between fibre structures on fixed shapes. The lift
    of a function waits for the validity of its argument ([olat]), so it
    needs no standard value of an invalid shape point. *)
Definition arrowOn {P Q : Type@{u0}} (f : GOn P) (g : GOn Q) : GOn (P -> Q) :=
  {| oS := oS f -> oS g;
     oV := fun h => forall p, oV f p -> oV g (h p);
     ostd := fun h vh x => ostd g (h (olift f x)) (vh _ (oVlift f x));
     olift := fun k p => olat g (oV f p) (fun v => olift g (k (ostd f p v)));
     oVlift := fun k p vp => oVlat g _ _ vp (oVlift g _);
     olat := fun D k p => olat g D (fun d => k d p);
     oVlat := fun D k d vk p vp => oVlat g D (fun d => k d p) d (vk p vp) |}.

(** Partial indices. Under [¶] an index may be junk: [exfalso ⋆], or
    the error index [ε_I] that erasure puts for the index of [unpack]
    (Lemma erasure of the paper). So a shape point of [Param(I)] is a
    family over the index's *shape points*, partial values ([Lp]). *)

(** The glue code of an index type: partial values, valid when
    defined. *)
Definition idxG (S : Type@{u0}) : GCode@{u0} := trivG S.
Definition idxLft (S : Type@{u0}) : Lft (idxG S) := trivLft S.

Definition PShape (SI : Type@{u0}) : Type@{u1} := {P : Type@{u0} & Lp SI -> GOn P}.

Definition pGapp {SI : Type@{u0}} (s : PShape SI) (i : Lp SI) : GCode@{u0} :=
  onG (projT2 s i).

Record ParamSI (SI : Type@{u0}) := {
  pR : Type@{u1};                                  (* ordinary Param(I) *)
  pRapp : pR -> SI -> Type@{u0};                  (* ordinary F·a *)
  pV : PShape SI -> SProp;                         (* validity of shape points *)
  pstd : forall s, pV s -> pR;                    (* standard value of a valid one *)
  pstd_app : forall (s : PShape SI) (v : pV s) (i : SI), oS (projT2 s (lpnow i)) = pRapp (pstd s v) i;
  (* validity of the partial shape point [pslat D k] (below) *)
  pVlat : forall (D : SProp) (k : D -> PShape SI) (d : D), pV (k d) ->
          pV (existT (fun P => Lp SI -> GOn P) (forall d, projT1 (k d))
                     (fun i => goPi D (fun d => projT1 (k d)) (fun d => projT2 (k d) i)))
}.
Arguments pR {SI}. Arguments pRapp {SI}. Arguments pV {SI}. Arguments pstd {SI}.
Arguments pVlat {SI}.

Definition pG {SI} (PS : ParamSI SI) : GCode@{u1} :=
  {| gS := pR PS; gP := PShape SI; gV := pV PS; gstd := pstd PS;
     glat := fun D k => existT (fun P => Lp SI -> GOn P) (forall d, projT1 (k d))
                          (fun i => goPi D (fun d => projT1 (k d)) (fun d => projT2 (k d) i));
     gVlat := pVlat PS |}.

(** Observations (E48(b)): an ordinary [Param(I)] value determines the
    code that each code-valued function of a shape point returns on it. *)
Record ParamObs {SI : Type@{u0}} (PS : ParamSI SI) := {
  pobs : pR PS -> (PShape SI -> GCode@{u0}) -> GCode@{u0}
}.
Arguments pobs {SI PS}.

(** The glue code of [Param(I) → U₀] under observational reading: shape
    functions, with standard value read through the observations. No
    lift at [Param(I)] is needed. *)
Definition funGobs {SI} (PS : ParamSI SI) (O : ParamObs PS) : GCode@{u1} :=
  {| gS := pR PS -> Type@{u0};
     gP := PShape SI -> GCode@{u0};
     gV := fun f => forall p, pV PS p -> sUnit;
     gstd := fun f _ V => gS (pobs O V f);
     glat := fun D k s => codeLat D (fun d => k d s);
     gVlat := fun _ _ _ _ _ _ => stt |}.

(** **The observational stand-in is definable.** Read an ordinary
    [Param(I)] value as a continuation on shape points: what it returns
    for every code-valued function of a shape point. A shape point [s]
    reads as evaluation at [s]. Fibres and observations are then
    applications, and every coherence holds judgementally. No lift from
    ordinary values to shape points is needed. *)
Section Cont.
Variable SI : Type@{u0}.

Definition contR : Type@{u1} := (PShape SI -> GCode@{u0}) -> GCode@{u0}.

Definition contSI : ParamSI SI :=
  {| pR := contR;
     pRapp := fun V i => gS (V (fun s => pGapp s (lpnow i)));
     pV := fun _ => sUnit;
     pstd := fun s _ k => k s;
     pstd_app := fun s v i => eq_refl;
     pVlat := fun _ _ _ _ => stt |}.

Definition contObs : ParamObs contSI := Build_ParamObs SI contSI (fun (V : contR) k => V k).

(** A value with a shape point observes by evaluation. *)
Lemma contObs_eval (s : PShape SI) k : pobs contObs (pstd contSI s stt) k = k s.
Proof. reflexivity. Qed.
End Cont.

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
                                    (fun e => gstd (G (projT1 e)) (ppt (projT2 e)) (ppv (projT2 e))))
                    | S n => shiftV (MV C n) end;
     MVc := fun n => match n with
                     | 0 => Some (sc (fun e => G (projT1 e)) (fun e => ppt (projT2 e)))
                     | S n => shiftC (MVc C n) end |}.

(** A shape variable, bound by a crisp [Π] read in shape mode: a shape
    point with no validity, so it has no ordinary reading. *)
Definition mexts (C : MCtx) (G : ME C -> GCode@{u1}) : MCtx :=
  {| ME := {e : ME C & gP (G e)};
     MV := fun n => match n with
                    | 0 => None
                    | S n => shiftV (MV C n) end;
     MVc := fun n => match n with
                     | 0 => Some (sc (fun e => G (projT1 e)) (fun e => projT2 e))
                     | S n => shiftC (MVc C n) end |}.

(** A shape variable of a glue code all of whose shape points are valid
    (the index of [plam], at trivial glue): it keeps its ordinary
    reading. *)
Definition mextsv (C : MCtx) (G : ME C -> GCode@{u1}) (av : forall e p, gV (G e) p) : MCtx :=
  {| ME := {e : ME C & gP (G e)};
     MV := fun n => match n with
                    | 0 => Some (sv (fun e => gS (G (projT1 e)))
                                    (fun e => gstd (G (projT1 e)) (projT2 e) (av _ (projT2 e))))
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
(* [○A] read by its shapes: the per-occurrence alternative that [H]'s path
   uses (its identity type is shape equality). *)
| RMTy_opS C A G : RSTy C A G -> RMTy C (top A) (fun e => PkV (@U1 (gP (G e))))
| RMTy_sharp C A : RMTy C (tsharp A) (fun _ => unit)
| RMTy_param C : RMTy C (tparam I) (fun _ => pR PS)
(* strict propositions: the universe, and El of a proposition *)
| RMTy_sprop C : RMTy C tsprop (fun _ => SProp)
| RMTy_elP C A P : RMTm C A (fun _ => SProp) P -> RMTy C A (fun e => Bx (P e))
(* A union ∃(i : X). T. Its ordinary reading [U] is a per-occurrence
   choice; [pack] and [unpack] below fix how it is used. E47.3: a reading
   by shape points is refuted with funext, so [U] is observational. *)
| RMTy_exists C X T SX ST (U : ME C -> Type@{ut}) :
    RMTy C X SX -> RMTy (mext C SX) T ST -> RMTy C (texists X T) U
| RMTy_forall C X T SX ST (W : ME C -> Type@{ut}) :
    RMTy C X SX -> RMTy (mext C SX) T ST -> RMTy C (tforall X T) W

with RMTm : forall C : MCtx, tm -> forall T : ME C -> Type@{ut}, (forall e, T e) -> Type :=
| RMTm_var C n T p :
    MV C n = Some (sv T p) -> RMTm C (var n) T p
| RMTm_U0 C : RMTm C (tU L0) (fun _ => Ulv L1) (fun _ => U0code)
| RMTm_pi C l A B X Y :
    RMTm C A (fun _ => Ulv l) X ->
    RMTm (mext C (fun e => El l (X e))) B (fun _ => Ulv l) Y ->
    RMTm C (pi A B) (fun _ => Ulv l) (fun e => mkPi l (X e) (fun x => Y (existT _ e x)))
(* the codes of [Bool] and of identity types *)
| RMTm_boolcode C l : RMTm C tbool (fun _ => Ulv l) (fun _ => mkBool l)
| RMTm_idcode C l A a b X va vb :
    RMTm C A (fun _ => Ulv l) X ->
    RMTm C a (fun e => El l (X e)) va -> RMTm C b (fun e => El l (X e)) vb ->
    RMTm C (tid A a b) (fun _ => Ulv l) (fun e => mkId l (X e) (va e) (vb e))
(* codes of the modal types, unions and intersections; the reading of a
   union or intersection code is a per-occurrence choice, as for the types *)
| RMTm_flatcode C A X :
    RS C A (fun _ => GU0) X -> RMTm C (tflat A) (fun _ => Ulv L0) (fun e => PkV (gV (X e)))
| RMTm_opcode C l A : RMTm C (top A) (fun _ => Ulv l) (fun _ => mkUnit l)
| RMTm_sharpcode C l A : RMTm C (tsharp A) (fun _ => Ulv l) (fun _ => mkUnit l)
| RMTm_existscode C l X T SX ST (U : ME C -> Ulv l) :
    RMTy C X SX -> RMTy (mext C SX) T ST -> RMTm C (texists X T) (fun _ => Ulv l) U
| RMTm_forallcode C l X T SX ST (W : ME C -> Ulv l) :
    RMTy C X SX -> RMTy (mext C SX) T ST -> RMTm C (tforall X T) (fun _ => Ulv l) W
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
| RMTm_true C : RMTm C ttrue (fun _ => bool) (fun _ => true)
| RMTm_false C : RMTm C tfalse (fun _ => bool) (fun _ => false)
| RMTm_if C Cm c t f SC vc vt vf :
    RMTy (mext C (fun _ => bool)) Cm SC ->
    RMTm C c (fun _ => bool) vc ->
    RMTm C t (fun e => SC (existT _ e true)) vt ->
    RMTm C f (fun e => SC (existT _ e false)) vf ->
    RMTm C (tif Cm c t f) (fun e => SC (existT _ e (vc e)))
        (fun e => match vc e as z return SC (existT _ e z) with
                  | true => vt e | false => vf e end)
| RMTm_conv C t T T' v (H : forall e, T e = T' e) :
    RMTm C t T v -> RMTm C t T' (fun e => cast (H e) (v e))
(* a crisp term used ordinarily: the standard value of its shape point *)
| RMTm_crisp C t G g (v : forall e, gV (G e) (g e)) :
    RS C t G g -> RMTm C t (fun e => gS (G e)) (fun e => gstd (G e) (g e) (v e))
(* a crisp path used ordinarily, at valid endpoints *)
| RMTm_crisp_id C p G ga gb gp (vp : forall e, gV (idG (G e) (ga e) (gb e)) (gp e))
    (va : forall e, gV (G e) (ga e)) (vb : forall e, gV (G e) (gb e)) :
    RS C p (fun e => idG (G e) (ga e) (gb e)) gp ->
    RMTm C p (fun e => gstd (G e) (ga e) (va e) = gstd (G e) (gb e) (vb e))
         (fun e => idstd (gp e) (vp e) (va e) (vb e))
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
| RMTm_boxS C a G g :
    RS C a G g -> RMTm C (tbox a) (fun e => PkV (@U1 (gP (G e)))) (fun e => mkPk (g e) stt)
(* ⊥ and exfalso *)
| RMTm_empty C : RMTm C tempty (fun _ => SProp) (fun _ => sFalse)
| RMTm_exfalso C A p SA vp :
    RMTy C A SA -> RMTm C p (fun _ => Bx sFalse) vp ->
    RMTm C (texfalso A p) SA (fun e => match unbx (vp e) return SA e with end)
(* ♯: ordinary elements are [tt]; [M_♮] of a crisp [M] is the standard
   value of its pack's shape, read at [A]'s glue *)
| RMTm_sin C a : RMTm C (tsin a) (fun _ => unit) (fun _ => tt)
| RMTm_sel C M G g (v : forall e, gV (G e) (g e)) :
    RS C M (fun e => sharpG (G e)) g ->
    RMTm C (tsel M) (fun e => gS (G e)) (fun e => gstd (G e) (g e) (v e))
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
(* Param: its code in U₁, and application *)
| RMTm_paramcode C : RMTm C (tparam I) (fun _ => Ulv L1) (fun _ => pR PS)
| RMTm_papp C F a vF va :
    RMTm C F (fun _ => pR PS) vF -> RMTm C a (fun _ => SI) va ->
    RMTm C (tpapp F a) (fun _ => Ulv L0) (fun e => pRapp PS (vF e) (va e))
(* A crisp function out of Param(I), applied to an ordinary argument.
   Its standard value is its action on the lift of the argument: this is
   where a lift at Param(I) is needed. *)
| RMTm_capp C f a (L : Lft (pG PS)) H gf va
    (vf : forall e, gV (piG (pG PS) L (H e)) (gf e)) :
    RS C f (fun e => piG (pG PS) L (H e)) gf ->
    RMTm C a (fun _ => gS (pG PS)) va ->
    RMTm C (app f a) (fun e => gS (H e (glift L (va e))))
         (fun e => gstd (H e (glift L (va e))) (gf e (glift L (va e)))
                        (vf e _ (gVlift L (va e))))

(* The same application, with the observational reading: no lift. *)
(* pack: a map [pk] from each fibre into the union reading *)
| RMTm_pack C a t SX ST (U : ME C -> Type@{ut})
    (pk : forall e (i : SX e), ST (existT _ e i) -> U e) va vt :
    RMTm C a SX va -> RMTm C t (fun e => ST (existT _ e (va e))) vt ->
    RMTm C (tpack a t) U (fun e => pk e (va e) (vt e))
(* unpack, into a motive that does not depend on the union element: the
   body [c], read on fibres, factors through [pk] as [chat]. The
   factorization is where structure-constancy of [c] is used; producing
   [chat] in general is a parametricity lemma for structure-constant
   terms (conservative-model.md §28.4, to do). *)
| RMTm_unpack C s Cm c SX ST (U : ME C -> Type@{ut}) SC
    (pk : forall e (i : SX e), ST (existT _ e i) -> U e) vs vc
    (chat : forall e, U e -> SC e)
    (fact : forall e i x, vc (existT _ (existT _ e i) x) = chat e (pk e i x)) :
    RMTy (mext C U) Cm (fun e => SC (projT1 e)) ->
    RMTm C s U vs ->
    RMTm (mext (mext C SX) ST) c (fun e' => SC (projT1 (projT1 e'))) vc ->
    RMTm C (tunpack s Cm c) SC (fun e => chat e (vs e))
(* coe in a shape-constant family: a transport [trP] that sees the path
   only through its squash, so that [coe_e v ≡ coe_e' v] (E47.1) holds
   judgementally in the reading. *)
| RMTm_coe C X P e v SX SP va vb ve vv
    (trP : forall env a b, Sq (a = b) ->
           SP (existT _ env a) -> SP (existT _ env b)) :
    RMTy C X SX -> RMTy (mext C SX) P SP ->
    RMTm C e (fun env => va env = vb env) ve ->
    RMTm C v (fun env => SP (existT _ env (va env))) vv ->
    RMTm C (tcoe P e v) (fun env => SP (existT _ env (vb env)))
         (fun env => trP env (va env) (vb env) (sq (ve env)) (vv env))
(* An intersection ∀(i : X). T. Like the union, its reading [W] is a
   per-occurrence choice, fixed by its instantiation map. *)
| RMTm_inst C g a SX ST (W : ME C -> Type@{ut})
    (ins : forall e (i : SX e), W e -> ST (existT _ e i)) vg va :
    RMTm C g W vg -> RMTm C a SX va ->
    RMTm C (tinst g a) (fun e => ST (existT _ e (va e))) (fun e => ins e (va e) (vg e))
(* Λ(i : X). t, with [t] structure-constant in [i]: its reading on
   fibres is the instantiation of one element [w] of the intersection.
   As for [unpack], producing [w] in general is the parametricity lemma
   for structure-constant terms. *)
| RMTm_gen C X t SX ST (W : ME C -> Type@{ut})
    (ins : forall e (i : SX e), W e -> ST (existT _ e i)) vt (w : forall e, W e)
    (fact : forall e i, ins e i (w e) = vt (existT _ e i)) :
    RMTy C X SX -> RMTm (mext C SX) t ST vt ->
    RMTm C (tgen X t) W w
| RMTm_oapp C f a gf va :
    RS C f (fun _ => funGobs PS PO) gf ->
    RMTm C a (fun _ => pR PS) va ->
    RMTm C (app f a) (fun _ => Ulv L0) (fun e => gS (pobs PO (va e) (gf e)))

with RSTy : forall C : MCtx, tm -> (ME C -> GCode@{u1}) -> Type :=
| RSTy_el C A X : RS C A (fun _ => GU0) X -> RSTy C A (fun e => up (X e))
| RSTy_U0 C : RSTy C (tU L0) (fun _ => GU0)
| RSTy_bool C : RSTy C tbool (fun _ => up (trivG bool))
| RSTy_flat C A G : RSTy C A G -> RSTy C (tflat A) (fun e => flatG (G e))
| RSTy_idop C A a b G ga gb :
    RSTy C A G -> RS C a (fun e => opG (G e)) ga -> RS C b (fun e => opG (G e)) gb ->
    RSTy C (tid (top A) a b) (fun e => idOpG (G e) (ga e) (gb e))
| RSTy_op C A G : RSTy C A G -> RSTy C (top A) (fun e => opG (G e))
| RSTy_sharp C A G : RSTy C A G -> RSTy C (tsharp A) (fun e => sharpG (G e))
| RSTy_pi C A B G (L : forall e, Lft (G e)) H :
    RSTy C A G -> RSTy (mexts C G) B H ->
    RSTy C (pi A B) (fun e => piG (G e) (L e) (fun p => H (existT _ e p)))
| RSTy_id C A a b G ga gb :
    RSTy C A G -> RS C a G ga -> RS C b G gb ->
    RSTy C (tid A a b) (fun e => idG (G e) (ga e) (gb e))
(* Unions and intersections as types, in shape mode, by erasure: the
   fibre's glue at an error index (a per-occurrence choice, as for
   [RS_unpack]). *)
| RSTy_exists C X T GX (errX : forall e, gP (GX e)) GT :
    RSTy C X GX -> RSTy (mexts C GX) T GT ->
    RSTy C (texists X T) (fun e => GT (existT _ e (errX e)))
| RSTy_forall C X T GX (errX : forall e, gP (GX e)) GT :
    RSTy C X GX -> RSTy (mexts C GX) T GT ->
    RSTy C (tforall X T) (fun e => GT (existT _ e (errX e)))
| RSTy_param C : RSTy C (tparam I) (fun _ => pG PS)
| RSTy_paramU C : RSTy C (pi (tparam I) (tU L0)) (fun _ => funGobs PS PO)

with RS : forall C : MCtx, tm -> forall G : ME C -> GCode@{u1}, (forall e, gP (G e)) -> Type :=
| RS_var C n G g : MVc C n = Some (sc G g) -> RS C (var n) G g
| RS_box C a G g : RS C a G g -> RS C (tbox a) (fun e => opG (G e)) g
| RS_refl C a G ga :
    RS C a G ga -> RS C (rfl a) (fun e => idG (G e) (ga e) (ga e)) (fun e => ids_refl eq_refl)
(* [J] in shape mode. On the shape of [refl] it transports along the shape
   equality, so [J]-β holds judgementally. On a raw path it uses a
   coercion of the motive's shapes along raw paths, a premise here: it is
   the raw-path action of E61/E63, which the fundamental lemma supplies. *)
| RS_J C A a Cm d b p G ga gb
    (GC : forall e (y : gP (G e)), IdS (G e) (ga e) y -> GCode@{u1}) gd gp
    (coeR : forall e (l : Lp (IdT (G e) (ga e) (gb e))),
        gP (GC e (ga e) (ids_refl eq_refl)) -> gP (GC e (gb e) (ids_raw l))) :
    RSTy C A G -> RS C a G ga -> RS C b G gb ->
    RS C d (fun e => GC e (ga e) (ids_refl eq_refl)) gd ->
    RS C p (fun e => idG (G e) (ga e) (gb e)) gp ->
    RS C (tJ A a Cm d b p) (fun e => GC e (gb e) (gp e))
       (fun e => match gp e as q return gP (GC e (gb e) q) with
                 | ids_refl q => match q as q0 in _ = g
                                   return gP (GC e g (ids_refl q0)) with
                                 | eq_refl => gd e end
                 | ids_raw l => coeR e l (gd e) end)
| RS_app C f a G (L : forall e, Lft (G e)) H gf ga :
    RS C f (fun e => piG (G e) (L e) (H e)) gf -> RS C a G ga ->
    RS C (app f a) (fun e => H e (ga e)) (fun e => gf e (ga e))
| RS_lam C A b G (L : forall e, Lft (G e)) H gb :
    RSTy C A G -> RS (mexts C G) b (fun e' => H (projT1 e') (projT2 e')) gb ->
    RS C (lam A b) (fun e => piG (G e) (L e) (H e)) (fun e p => gb (existT _ e p))
| RS_papp C F a gF ga :
    RS C F (fun _ => pG PS) gF -> RS C a (fun _ => up (idxG SI)) ga ->
    RS C (tpapp F a) (fun _ => GU0) (fun e => pGapp (gF e) (ga e))
(* Unions in shape mode, by erasure (Lemma erasure of the paper):
   [⌊pack(a, t)⌋ = ⌊t⌋], and [⌊unpack s as (i, x) in c⌋ = ⌊c⌋[ε/i][⌊s⌋/x]].
   The union is read at its fibre's glue code, a per-occurrence choice;
   the index of [unpack] is the error point of the index's glue, and
   so is the index at which the body's glue is taken: only its shape is
   constant in the index (Param-Irr), not its validity. *)
(* [a♯] in shape mode: [a]'s shape. Behind the ♯-lock every variable is
   crisp; ordinary ones are read by lifting ([RS_lift]). *)
| RS_sin C a G g : RS C a G g -> RS C (tsin a) (fun e => sharpG (G e)) g
(* [♭] and [M_♮] in shape mode: [⌊a♭⌋ = ⌊a⌋], [⌊M_♮⌋ = ⌊M⌋]; [let u♭ := M in N]
   binds [u] to [M]'s shape. *)
| RS_reflop C a G ga :
    RS C a (fun e => opG (G e)) ga ->
    RS C (rfl a) (fun e => idOpG (G e) (ga e) (ga e)) (fun e => iop_refl eq_refl)
(* [H] in shape mode. The motive binds a crisp [y] and an ordinary path [q],
   read as a shape equality, as in [RMTm_H]. *)
| RS_H C A Cm d a b p G ga gb (GC : forall e y, IdOpT (G e) (ga e) y -> GCode@{u1}) gd gp :
    RSTy C A G -> RS C a G ga -> RS C b G gb ->
    RSTy (mext (mexts C G) (fun e' => IdOpT (G (projT1 e')) (ga (projT1 e')) (projT2 e'))) Cm
         (fun e'' => GC (projT1 (projT1 e'')) (projT2 (projT1 e'')) (projT2 e'')) ->
    RS C d (fun e => GC e (ga e) eq_refl) gd ->
    RS C p (fun e => idOpG (G e) (ga e) (gb e)) gp ->
    RS C (tH A Cm d a b p) (fun e => hcode (G e) (ga e) (GC e) (gb e) (gp e))
       (fun e => hshape (G e) (ga e) (GC e) (gd e) (gb e) (gp e))
| RS_fint C a G g : RS C a G g -> RS C (tfint a) (fun e => flatG (G e)) g
| RS_sel C M G g : RS C M (fun e => sharpG (G e)) g -> RS C (tsel M) G g
| RS_flet C A Cm M N G (GN : forall e, gP (G e) -> GCode@{u1}) gM gN :
    RS C M (fun e => flatG (G e)) gM ->
    RS (mexts C G) N (fun e' => GN (projT1 e') (projT2 e')) gN ->
    RS C (tflet A Cm M N) (fun e => GN e (gM e)) (fun e => gN (existT _ e (gM e)))
(* junk: under [¶] every type is inhabited, [exfalso_A(⋆)]. In shape
   mode it is the error point of [A]'s glue; its proof has no reading. *)
| RS_exfalso C A p G :
    RSTy C A G -> RS C (texfalso A p) G (fun e => glat (G e) sFalse (fun f => match f with end))
| RS_pack C a t G g :
    RS C t G g -> RS C (tpack a t) G g
(* [⌊Λ i. t⌋ = ⌊t⌋[ε/i]], [⌊g@a⌋ = ⌊g⌋], [⌊coe_e v⌋ = ⌊v⌋] (erasure). *)
| RS_gen C X t GX (errX : forall e, gP (GX e)) GT g :
    RS (mexts C GX) t GT g ->
    RS C (tgen X t) (fun e => GT (existT _ e (errX e))) (fun e => g (existT _ e (errX e)))
| RS_inst C g a G gg : RS C g G gg -> RS C (tinst g a) G gg
| RS_coe C P q v G g : RS C v G g -> RS C (tcoe P q v) G g
(* a crisp [if]: wait for the scrutinee's shape to be defined *)
| RS_if C Cm c t f G gc gt gf :
    RS C c (fun _ => up (trivG bool)) gc -> RS C t G gt -> RS C f G gf ->
    RS C (tif Cm c t f) G
       (fun e => glat (G e) (lpD (gc e)) (fun d => if lpval (gc e) d then gt e else gf e))
| RS_unpack C s Cm c GX (errX : forall e, gP (GX e)) G
    (GC : forall e, gP (GX e) -> GCode@{u1}) gs gc :
    RS C s G gs ->
    RS (mexts (mexts C GX) (fun e' => G (projT1 e'))) c
       (fun e'' => GC (projT1 (projT1 e'')) (projT2 (projT1 e''))) gc ->
    RS C (tunpack s Cm c) (fun e => GC e (errX e))
       (fun e => gc (existT _ (existT _ e (errX e)) (gs e)))
(* Under [¶] every variable is crisp. An ordinary term read in shape
   mode is the lift of its ordinary value. *)
| RS_lift C a G (L : forall e, Lft (G e)) va :
    RMTm C a (fun e => gS (G e)) va -> RS C a G (fun e => glift (L e) (va e))
(* An ordinary code read in shape mode as any glue code with the same
   standard type. This is the per-occurrence freedom for codes; E48(a)
   uses it to relabel J motives along paths. *)
| RS_code C a va (gc : forall e, GCode@{u0}) (H : forall e, gS (gc e) = va e) :
    RMTm C a (fun _ => Ulv L0) va -> RS C a (fun _ => GU0) gc
(* a crisp function out of Param(I), applied in shape mode *)
| RS_oapp C f a gf ga :
    RS C f (fun _ => funGobs PS PO) gf -> RS C a (fun _ => pG PS) ga ->
    RS C (app f a) (fun _ => GU0) (fun e => gf e (ga e))
(* a family of codes over the index, as a shape point of Param(I) *)
| RS_plam C T (P : ME C -> Type@{u0})
    (F : forall e : ME C, Lp SI -> GOn (P e)) :
    RS (mexts C (fun _ => up (idxG SI))) T (fun _ => GU0)
       (fun e' => onG (F (projT1 e') (projT2 e'))) ->
    RS C (tplam I T) (fun _ => pG PS)
       (fun e => existT (fun P0 : Type@{u0} => Lp SI -> GOn P0) (P e) (F e))
(* a Π code, in shape mode *)
| RS_picode C A B X (L : forall e, Lft@{u0} (X e)) Y :
    RS C A (fun _ => GU0) X ->
    RS (mexts C (fun e => up (X e))) B (fun _ => GU0) Y ->
    RS C (pi A B) (fun _ => GU0) (fun e => piG@{u0} (X e) (L e) (fun p => Y (existT _ e p)))
(* Observing an ordinary Param(I) value (E48(b), continuation form): a code
   that depends on an ordinary [a : Param(I)] reads, in shape mode with
   [a] replaced by a shape variable, as a function of the shape point;
   the ordinary value [a] then supplies the code by observation. Nested
   uses observe several values jointly. *)
| RS_obs C t0 a g va :
    RS (mexts C (fun _ => pG PS)) t0 (fun _ => GU0) g ->
    RMTm C a (fun _ => pR PS) va ->
    RS C (inst1 t0 a) (fun _ => GU0) (fun e => pobs PO (va e) (fun s => g (existT _ e s))).

End Rel.
