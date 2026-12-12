(** * The switch tower at low dimension, with judgemental boundaries

    [notes/tower.md] §2–§4. Coq's [Type] has no UIP, so it is a faithful
    model of the identity types of [N]. This file builds the Reedy
    ("last direction is the identity direction") cubes of dimension
    1, 2 and 3 and checks, by type-checking, that:

    - the switch transfer [coe^k] along a [(k+1)]-cell in [U] exists for
      [k = 0, 1, 2], and the boundary of its output is *judgementally*
      [coe^(k-1)] of the boundary of its input, along the faces of the
      [(k+1)]-cell (so the switch squares close, and the cubes of switch
      squares close);
    - degeneracies in the last direction are [eq_refl], judgementally
      well typed, and every transfer computes to the identity on them
      (case (D) of the fundamental lemma);
    - all of it is "contraction of a free vertical tube" by [J]: the
      generic operations are defined by eliminating the vertical cells
      in order of dimension.

    Conventions. A square has directions 1 and 2; direction 2 is last
    (vertical). Vertices [a_ij] ([i] = direction 1, [j] = direction 2),
    bottom/top edges [p0 : a00 = a10], [p1 : a01 = a11] (direction 1),
    left/right edges [q0 : a00 = a01], [q1 : a10 = a11] (direction 2).
    The switch direction is always the last one. *)

Set Universe Polymorphism.

Definition coe {X Y : Type} (p : X = Y) (x : X) : Y := match p with eq_refl => x end.

(** ** Dimension 2 in a type *)

Definition tr2 {B : Type} {x x' y y' : B} (q0 : x = x') (q1 : y = y') (p : x = y) : x' = y' :=
  match q1 in _ = y1 return x' = y1 with
  | eq_refl => match q0 in _ = x1 return x1 = y with eq_refl => p end
  end.

(** [Sq p0 p1 q0 q1]: the square with bottom [p0], top [p1] and
    vertical sides [q0], [q1]. Its boundary is its index:
    judgemental by construction. *)
Definition Sq {B : Type} {a00 a10 a01 a11 : B}
  (p0 : a00 = a10) (p1 : a01 = a11) (q0 : a00 = a01) (q1 : a10 = a11) : Type :=
  tr2 q0 q1 p0 = p1.

(** Degeneracy in the last direction is [eq_refl]. *)
Definition Sq_deg {B} {a b : B} (p : a = b) : Sq p p eq_refl eq_refl := eq_refl.

(** ** Dimension 3 in a type: [tr3] transports a square along a
    vertical tube (four vertical edges, four vertical squares). *)

Section Cube3.
Context {B : Type}.

Definition tr3
  {a000 a100 a010 a110 a001 a101 a011 a111 : B}
  {pb0 : a000 = a100} {pt0 : a010 = a110} {ql0 : a000 = a010} {qr0 : a100 = a110}
  {pb1 : a001 = a101} {pt1 : a011 = a111} {ql1 : a001 = a011} {qr1 : a101 = a111}
  (z00 : a000 = a001) (z10 : a100 = a101) (z01 : a010 = a011) (z11 : a110 = a111)
  (Vb : Sq pb0 pb1 z00 z10) (Vt : Sq pt0 pt1 z01 z11)
  (Vl : Sq ql0 ql1 z00 z01) (Vr : Sq qr0 qr1 z10 z11)
  (s : Sq pb0 pt0 ql0 qr0) : Sq pb1 pt1 ql1 qr1.
Proof.
  destruct z00, z10, z01, z11. unfold Sq in *; simpl in *.
  destruct Vb, Vt, Vl, Vr. exact s.
Defined.

Definition Cube3
  {a000 a100 a010 a110 a001 a101 a011 a111 : B}
  {pb0 : a000 = a100} {pt0 : a010 = a110} {ql0 : a000 = a010} {qr0 : a100 = a110}
  {pb1 : a001 = a101} {pt1 : a011 = a111} {ql1 : a001 = a011} {qr1 : a101 = a111}
  (s0 : Sq pb0 pt0 ql0 qr0) (s1 : Sq pb1 pt1 ql1 qr1)
  {z00 : a000 = a001} {z10 : a100 = a101} {z01 : a010 = a011} {z11 : a110 = a111}
  (Vb : Sq pb0 pb1 z00 z10) (Vt : Sq pt0 pt1 z01 z11)
  (Vl : Sq ql0 ql1 z00 z01) (Vr : Sq qr0 qr1 z10 z11) : Type :=
  tr3 z00 z10 z01 z11 Vb Vt Vl Vr s0 = s1.

(** Degeneracy in the last direction: the vertical tube is all [eq_refl]
    (the vertical squares are themselves degenerate squares), and [tr3]
    computes away. *)
Definition Cube3_deg {a00 a10 a01 a11 : B} {p0 : a00 = a10} {p1 : a01 = a11}
  {q0 : a00 = a01} {q1 : a10 = a11} (s : Sq p0 p1 q0 q1) :
  Cube3 s s (Sq_deg p0) (Sq_deg p1) (Sq_deg q0) (Sq_deg q1) := eq_refl.
End Cube3.

(** ** Cells over cells in [U] *)

(** A 1-cell over [α : X = Y]: [coe α x = y] (transport presentation). *)
Definition PO {X Y : Type} (α : X = Y) (x : X) (y : Y) : Type := coe α x = y.

(** Transport of a 1-cell over the bottom edge of a [U]-square to the top
    edge, along the vertical data of the square (two vertical edges in
    [U], the [U]-square, two vertical 1-cells over the vertical edges). *)
Definition trO2 {X00 X10 X01 X11 : Type}
  {α0 : X00 = X10} {α1 : X01 = X11} {β0 : X00 = X01} {β1 : X10 = X11}
  (σ : Sq α0 α1 β0 β1)
  {x00 : X00} {x10 : X10} {x01 : X01} {x11 : X11}
  (s0 : PO β0 x00 x01) (s1 : PO β1 x10 x11) (r0 : PO α0 x00 x10) : PO α1 x01 x11.
Proof.
  destruct β0, β1. unfold Sq in σ; simpl in σ. destruct σ.
  unfold PO in *; simpl in *. destruct s0, s1. exact r0.
Defined.

(** [SqO σ r0 r1 s0 s1]: a 2-cell over the [U]-square [σ], with bottom
    [r0], top [r1], vertical sides [s0], [s1]. *)
Definition SqO {X00 X10 X01 X11 : Type}
  {α0 : X00 = X10} {α1 : X01 = X11} {β0 : X00 = X01} {β1 : X10 = X11}
  (σ : Sq α0 α1 β0 β1)
  {x00 : X00} {x10 : X10} {x01 : X01} {x11 : X11}
  (r0 : PO α0 x00 x10) (r1 : PO α1 x01 x11) (s0 : PO β0 x00 x01) (s1 : PO β1 x10 x11) : Type :=
  trO2 σ s0 s1 r0 = r1.

(** Degeneracies in the last direction, over degenerate [U]-cells. *)
Definition PO_deg {X} (x : X) : PO (@eq_refl _ X) x x := eq_refl.
Definition SqO_deg {X Y} {α : X = Y} {x : X} {y : Y} (r : PO α x y) :
  SqO (Sq_deg α) r r (PO_deg x) (PO_deg y) := eq_refl.

(** ** The switch transfer, dimensions 0, 1, 2 *)

(** [coe^0]: the switch at dimension 0 is transport. *)
Definition coe0 {T A : Type} (ζ : T = A) (n : T) : A := coe ζ n.

(** [coe^1]: transfer a 1-cell over the bottom edge [αT] of a [U]-square
    [Z] (bottom = [T]-edge, top = [A]-edge, vertical = the switch paths
    [ζ0], [ζ1]) to a 1-cell over the top edge. The endpoints of the
    output are judgementally [coe0 ζi ni]. *)
Definition coe1 {T0 T1 A0 A1 : Type} {αT : T0 = T1} {αA : A0 = A1}
  {ζ0 : T0 = A0} {ζ1 : T1 = A1} (Z : Sq αT αA ζ0 ζ1)
  {n0 : T0} {n1 : T1} (r : PO αT n0 n1) : PO αA (coe0 ζ0 n0) (coe0 ζ1 n1).
Proof.
  destruct ζ0, ζ1. unfold Sq in Z; simpl in Z. destruct Z. exact r.
Defined.

(** The filler: [coe^1] is connected to its input by a 2-cell over [Z]
    whose vertical sides are the [coe^0]-fillers ([eq_refl]). *)
Definition coe1_fill {T0 T1 A0 A1 : Type} {αT : T0 = T1} {αA : A0 = A1}
  {ζ0 : T0 = A0} {ζ1 : T1 = A1} (Z : Sq αT αA ζ0 ζ1)
  {n0 : T0} {n1 : T1} (r : PO αT n0 n1) :
  SqO Z r (coe1 Z r) (eq_refl : PO ζ0 n0 (coe0 ζ0 n0)) (eq_refl : PO ζ1 n1 (coe0 ζ1 n1)).
Proof.
  destruct ζ0, ζ1. unfold Sq in Z; simpl in Z. destruct Z. destruct r. reflexivity.
Defined.

(** [coe^1] computes to the identity along a degenerate square. *)
Definition coe1_deg {T0 T1} {α : T0 = T1} {n0 n1} (r : PO α n0 n1) :
  coe1 (Sq_deg α) r = r := eq_refl.

(** [coe^2]: transfer a 2-cell over the bottom face [ST] of a [U]-cube
    [W] to a 2-cell over its top face [SA]. The cube's vertical tube
    consists of the switch paths [ζij] and the four vertical squares
    [Vb], [Vt], [Vl], [Vr]. The output's four edges are *judgementally*
    [coe1] of the input's edges along the vertical squares: this is
    the statement that the squares of switch squares close. *)
Section Coe2.
Context {T00 T10 T01 T11 A00 A10 A01 A11 : Type}
  {tb : T00 = T10} {tt : T01 = T11} {tl : T00 = T01} {tr : T10 = T11}
  {ab : A00 = A10} {at_ : A01 = A11} {al : A00 = A01} {ar : A10 = A11}
  {ζ00 : T00 = A00} {ζ10 : T10 = A10} {ζ01 : T01 = A01} {ζ11 : T11 = A11}
  {ST : Sq tb tt tl tr} {SA : Sq ab at_ al ar}
  {Vb : Sq tb ab ζ00 ζ10} {Vt : Sq tt at_ ζ01 ζ11}
  {Vl : Sq tl al ζ00 ζ01} {Vr : Sq tr ar ζ10 ζ11}.

Definition coe2 (W : Cube3 ST SA Vb Vt Vl Vr)
  {n00 : T00} {n10 : T10} {n01 : T01} {n11 : T11}
  {rb : PO tb n00 n10} {rt : PO tt n01 n11} {rl : PO tl n00 n01} {rr : PO tr n10 n11}
  (c : SqO ST rb rt rl rr) :
  SqO SA (coe1 Vb rb) (coe1 Vt rt) (coe1 Vl rl) (coe1 Vr rr).
Proof.
  destruct ζ00, ζ10, ζ01, ζ11.
  unfold Sq in Vb, Vt, Vl, Vr; simpl in Vb, Vt, Vl, Vr.
  destruct Vb, Vt, Vl, Vr. unfold Cube3 in W; simpl in W. destruct W. exact c.
Defined.
End Coe2.

(** [coe^2] computes to the identity along a degenerate cube. *)
Definition coe2_deg {X00 X10 X01 X11 : Type}
  {p0 : X00 = X10} {p1 : X01 = X11} {q0 : X00 = X01} {q1 : X10 = X11} (S : Sq p0 p1 q0 q1)
  {n00 n10 n01 n11} {rb : PO p0 n00 n10} {rt : PO p1 n01 n11} {rl : PO q0 n00 n01} {rr : PO q1 n10 n11}
  (c : SqO S rb rt rl rr) :
  coe2 (Cube3_deg S) c = c := eq_refl.

(** ** The switch cases of [fund^1] and [fund^2], abstractly

    The data are the readings and induction hypotheses, as the
    fundamental lemma produces them; the switch cells are defined with
    no further coherence, and their types are the types the fundamental
    lemma demands (checked by Coq). *)

Section Switch1.
(** A 1-cube of switches [n_i ⇐ A_i], [n_i ⇒ T_i]. *)
Context {T0 T1 A0 A1 : Type}
  (fT : T0 = T1)            (* fund^1 (T0, T1) *)
  (fA : A0 = A1)            (* fund^1 (A0, A1) *)
  (ζ0 : T0 = A0) (ζ1 : T1 = A1)   (* fund^1 (Ti, Ai): the switch paths *)
  (Z : Sq fT fA ζ0 ζ1)      (* fund^2 of the square of switch types *)
  (n0 : T0) (n1 : T1)       (* readings of the neutrals *)
  (fn : PO fT n0 n1).       (* fund^1 (n0, n1) *)

(** The readings of the switches. *)
Definition R0 : A0 := coe0 ζ0 n0.
Definition R1 : A1 := coe0 ζ1 n1.

Definition fund1_switch : PO fA R0 R1 := coe1 Z fn.
End Switch1.

Section Switch2.
(** A 2-cube of switches. Its faces are 1-cubes of switches, whose
    [fund^1] is [fund1_switch] of the corresponding faces of the data. *)
Context {T00 T10 T01 T11 A00 A10 A01 A11 : Type}
  (* fund^1 and fund^2 of the T-square and of the A-square *)
  {tb : T00 = T10} {tt : T01 = T11} {tl : T00 = T01} {tr : T10 = T11} (ST : Sq tb tt tl tr)
  {ab : A00 = A10} {at_ : A01 = A11} {al : A00 = A01} {ar : A10 = A11} (SA : Sq ab at_ al ar)
  (* switch paths and switch squares (fund^1, fund^2 of the vertical faces) *)
  {ζ00 : T00 = A00} {ζ10 : T10 = A10} {ζ01 : T01 = A01} {ζ11 : T11 = A11}
  (Vb : Sq tb ab ζ00 ζ10) (Vt : Sq tt at_ ζ01 ζ11) (Vl : Sq tl al ζ00 ζ01) (Vr : Sq tr ar ζ10 ζ11)
  (* fund^3 of the cube of switch types *)
  (W : Cube3 ST SA Vb Vt Vl Vr)
  (* readings and fund^1, fund^2 of the neutrals *)
  {n00 : T00} {n10 : T10} {n01 : T01} {n11 : T11}
  {rb : PO tb n00 n10} {rt : PO tt n01 n11} {rl : PO tl n00 n01} {rr : PO tr n10 n11}
  (c : SqO ST rb rt rl rr).

(** The boundary demanded by [fund^2] of the 2-cube of switches: its
    edges are [fund^1] of the edge 1-cubes, i.e. [fund1_switch]. *)
Definition fund2_switch :
  SqO SA (fund1_switch tb ab ζ00 ζ10 Vb n00 n10 rb)
         (fund1_switch tt at_ ζ01 ζ11 Vt n01 n11 rt)
         (fund1_switch tl al ζ00 ζ01 Vl n00 n01 rl)
         (fund1_switch tr ar ζ10 ζ11 Vr n10 n11 rr)
  := coe2 W c.
End Switch2.

(** ** Case (D): degenerate cubes

    In a cube whose last direction is degenerate (a switch with [T ≡ A],
    or a variable of the context from before the switch), [fund] is
    *defined* as the degeneracy. The readings then agree judgementally
    with the non-switched ones: *)
Definition switch_trivial {T} (n : T) : coe0 eq_refl n = n := eq_refl.
Definition fund1_switch_deg {T0 T1} (fT : T0 = T1) n0 n1 (fn : PO fT n0 n1) :
  fund1_switch fT fT eq_refl eq_refl (Sq_deg fT) n0 n1 fn = fn := eq_refl.

(** ** Transfer in a non-last direction

    [σ^k] at a switch transfers along the switch direction of a cube
    whose last direction is the substitution ([notes/tower.md] §7). By
    contraction, transfer exists in any direction. At [k = 1]: transfer
    a 1-cell over the left side [q0] of a [U]-square to its right side
    [q1], along direction 1 (the bottom and top edges [p0], [p1]). *)
Definition coe1_dir1 {X00 X10 X01 X11 : Type}
  {p0 : X00 = X10} {p1 : X01 = X11} {q0 : X00 = X01} {q1 : X10 = X11}
  (Z : Sq p0 p1 q0 q1) {x00 : X00} {x01 : X01} (r : PO q0 x00 x01) :
  PO q1 (coe0 p0 x00) (coe0 p1 x01).
Proof.
  destruct p0. unfold Sq in Z. destruct Z. destruct q1. destruct q0. exact r.
Defined.
