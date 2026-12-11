(** * Constructor lifts and identity raw paths: dependent lifts without 2-cells

    [notes/two-step.md] E66. Two changes to the raw-path glue of
    [RBRawL] and [RBRaw2]:
    - shape points are [cS + cP0]: a lifted standard value ([inl]) or a
      structured shape ([inr]). Then [std ∘ lift] is the identity
      judgementally;
    - raw paths have an identity constructor [rid], and a family acts on
      the other raw paths only. Its action on [rid] is the identity
      relation, judgementally.

    [toLift] is defined by cases on the shape, and is [rid] at a lift.
    So the family's type equation at a lift point is [eq_refl], and the
    lift of a dependent function type relates correctly to itself with
    no 2-cell ([liftD_resp]). Its standard value is the given function,
    judgementally ([liftD_std]). Dependent respect follows from the
    respect data ([respect_dep]).

    Validity asks for respect along [toLift] only: each shape function
    carries, for every valid point, a relation between its value there
    and its value at the lift of the point's standard value.

    No axioms. *)

From IGTT Require Import RBRel RBMod RBRawU.
Import EqNotations.
Set Universe Polymorphism.

(** Codes: lifted standard values or structured shapes. *)
Record Code := {
  cS : Type;
  cP0 : Type;
  cV0 : cP0 -> SProp;
  cunl0 : forall p, cV0 p -> cS;
  clat0 : forall D : SProp, (D -> cS + cP0) -> cP0;
  cVlat0 : forall D k (d : D),
      match k d with inl _ => sUnit | inr p => cV0 p end -> cV0 (clat0 D k)
}.

Definition cP (C : Code) : Type := (cS C + cP0 C)%type.
Definition cV {C : Code} (p : cP C) : SProp :=
  match p with inl _ => sUnit | inr p0 => cV0 C p0 end.
Definition cunl {C : Code} (p : cP C) : cV p -> cS C :=
  match p return cV p -> cS C with inl x => fun _ => x | inr p0 => cunl0 C p0 end.

(** The partiality law, as a field of the instances that need it. *)
Definition LatLaw (C : Code) : Type :=
  forall D (k : D -> cP C) (d : D) (v : cV (k d)) (v' : cV0 C (clat0 C D k)),
    cunl0 C (clat0 C D k) v' = cunl (k d) v.

(** Heterogeneous relations between two codes, over a type equation,
    with [Phi] and [Psi]. *)
Record HC (X Y : Code) := {
  hcT : cS X = cS Y;
  hcR : cP X -> cP Y -> Type;
  hcRv : forall a b, hcR a b -> SProp;
  hcPhi : forall a b (r : hcR a b) (va : cV a) (vb : cV b),
      hcRv a b r -> rew [fun T => T] hcT in cunl a va = cunl b vb;
  hcPsi : forall a b (va : cV a) (vb : cV b),
      rew [fun T => T] hcT in cunl a va = cunl b vb -> {r : hcR a b & Bx (hcRv a b r)}
}.
Arguments hcT {X Y}. Arguments hcR {X Y}. Arguments hcRv {X Y} _ {a b}.
Arguments hcPhi {X Y} _ a b r va vb _. Arguments hcPsi {X Y} _ a b va vb _.

(** The identity relation on a code. *)
Definition hcId (X : Code) : HC X X.
Proof.
  refine {| hcT := eq_refl;
            hcR := fun a b => Lq (forall va vb, cunl a va = cunl b vb);
            hcRv := fun a b r => lqD r |}.
  - intros a b r va vb vr. exact (lqval r vr va vb).
  - intros a b va vb e. exists (lq sUnit (fun _ _ _ => e)). exact (bx stt).
Defined.

Section Dep.
Variable A : Code.

(** A family relates its code at a structured point to its code at the
    lift of the point's standard value. At a lift point it is the
    identity relation, judgementally. No other raw paths are needed. *)
Variables (F : cP A -> Code)
  (Ft : forall p0 (vp : cV0 A p0), HC (F (inr p0)) (F (inl (cunl0 A p0 vp))))
  (Flat : forall p, LatLaw (F p)).

Definition Fa (p : cP A) : forall vp : cV p, HC (F p) (F (inl (cunl p vp))) :=
  match p as p' return forall vp : cV p', HC (F p') (F (inl (cunl p' vp))) with
  | inl x => fun _ => hcId (F (inl x))
  | inr p0 => Ft p0 end.

(** The type equation at [p]. At a lift it is [eq_refl], judgementally. *)
Definition T (p : cP A) (vp : cV p) : cS (F p) = cS (F (inl (cunl p vp))) :=
  hcT (Fa p vp).

Example T_lift x v : T (inl x) v = eq_refl := eq_refl.

(** Dependent shape functions, with respect along [toLift]. *)
Definition dP : Type :=
  {f : forall p, cP (F p) &
   forall p (vp : cV p), hcR (Fa p vp) (f p) (f (inl (cunl p vp)))}.

Definition dV (f : dP) : SProp :=
  sAnd (forall p, cV p -> cV (projT1 f p))
       (fun _ => forall p (vp : cV p), hcRv _ (projT2 f p vp)).

Definition dStd (f : dP) (v : dV f) : forall x : cS A, cS (F (inl x)) :=
  fun x => cunl (projT1 f (inl x)) (sfst v (inl x) stt).

(** Dependent respect. *)
Lemma respect_dep (f : dP) (v : dV f) p (vp : cV p) :
  rew [fun T => T] T p vp in cunl (projT1 f p) (sfst v p vp) = dStd f v (cunl p vp).
Proof.
  apply (hcPhi _ _ _ (projT2 f p vp)). exact (ssnd v p vp).
Qed.

(** The lift: a lift point goes to a lift; a structured point waits for
    its validity, then casts back along [T]. *)
Definition lk (k : forall x, cS (F (inl x))) (p0 : cP0 A) (v : cV0 A p0) : cP (F (inr p0)) :=
  inl (rew <- [fun T => T] T (inr p0) v in k (cunl0 A p0 v)).

Definition liftD_fun (k : forall x, cS (F (inl x))) (p : cP A) : cP (F p) :=
  match p as p' return cP (F p') with
  | inl x => inl (k x)
  | inr p0 => inr (clat0 (F (inr p0)) (cV0 A p0) (lk k p0))
  end.

Definition lk_v k p0 (vp : cV0 A p0) : cV0 (F (inr p0)) (clat0 (F (inr p0)) (cV0 A p0) (lk k p0)) :=
  cVlat0 (F (inr p0)) (cV0 A p0) (lk k p0) vp stt.

Definition liftD_resp (k : forall x, cS (F (inl x))) :
  forall p (vp : cV p), hcR (Fa p vp) (liftD_fun k p) (liftD_fun k (inl (cunl p vp))).
Proof.
  intros [x | p0] vp.
  - (* at a lift: the identity relation *)
    exact (lq sUnit (fun _ _ _ => eq_refl)).
  - (* at a structured point: [Psi], by [rew_opp_r]; no 2-cell *)
    refine (projT1 (hcPsi _ (liftD_fun k (inr p0)) (inl (k (cunl0 A p0 vp)))
                          (lk_v k p0 vp) stt _)).
    cbn. rewrite (Flat (inr p0) (cV0 A p0) (lk k p0) vp stt). cbn.
    apply (rew_opp_r (fun T => T)).
Defined.

Definition liftD (k : forall x, cS (F (inl x))) : dP :=
  existT _ (liftD_fun k) (liftD_resp k).

Lemma liftD_valid k : dV (liftD k).
Proof.
  apply sand.
  - intros [x | p0] vp; cbn.
    + exact stt.
    + exact (lk_v k p0 vp).
  - intros [x | p0] vp; cbn.
    + exact stt.
    + exact (unbx (projT2 (hcPsi _ _ _ _ _ _))).
Qed.

(** Its standard value is the given function, judgementally. *)
Lemma liftD_std k (v : dV (liftD k)) : dStd (liftD k) v = k.
Proof. reflexivity. Qed.

End Dep.

(** ** Operations on relations: composition, inverse, transport *)

Lemma tr_trans {X Y Z : Type} (e1 : X = Y) (e2 : Y = Z) (x : X) :
  rew [fun T => T] eq_trans e1 e2 in x = rew [fun T => T] e2 in rew [fun T => T] e1 in x.
Proof. destruct e2. reflexivity. Qed.

Lemma tr_sym {X Y : Type} (e : X = Y) (x : X) (y : Y) :
  rew [fun T => T] e in x = y -> rew [fun T => T] eq_sym e in y = x.
Proof. intros H. destruct H. destruct e. reflexivity. Qed.

Lemma tr_sym' {X Y : Type} (e : X = Y) (x : X) (y : Y) :
  rew [fun T => T] eq_sym e in y = x -> rew [fun T => T] e in x = y.
Proof. intros H. destruct H. destruct e. reflexivity. Qed.

Definition hcComp {X Y Z : Code} (H1 : HC X Y) (H2 : HC Y Z) : HC X Z.
Proof.
  refine {| hcT := eq_trans (hcT H1) (hcT H2);
            hcR := fun a c => {b : cP Y & (hcR H1 a b * hcR H2 b c)%type};
            hcRv := fun a c r => sAnd (cV (projT1 r))
                                   (fun _ => sAnd (hcRv H1 (fst (projT2 r)))
                                                  (fun _ => hcRv H2 (snd (projT2 r)))) |}.
  - intros a c [b [r1 r2]] va vc v. cbn in *.
    rewrite <- (hcPhi H2 b c r2 (sfst v) vc (ssnd (ssnd v))),
            <- (hcPhi H1 a b r1 va (sfst v) (sfst (ssnd v))).
    apply tr_trans.
  - intros a c va vc e.
    pose (b := inl (rew [fun T => T] hcT H1 in cunl a va) : cP Y).
    destruct (hcPsi H1 a b va stt eq_refl) as [r1 [v1]].
    assert (e2 : rew [fun T => T] hcT H2 in cunl b stt = cunl c vc).
    { rewrite <- e. cbn. symmetry. apply tr_trans. }
    destruct (hcPsi H2 b c stt vc e2) as [r2 [v2]].
    exists (existT _ b (r1, r2)). constructor. exact (sand stt (sand v1 v2)).
Defined.

Definition hcInv {X Y : Code} (H : HC X Y) : HC Y X.
Proof.
  refine {| hcT := eq_sym (hcT H); hcR := fun b a => hcR H a b;
            hcRv := fun b a r => hcRv H r |}.
  - intros b a r vb va vr. apply tr_sym. exact (hcPhi H a b r va vb vr).
  - intros b a vb va e. apply (hcPsi H a b va vb). apply tr_sym'. exact e.
Defined.

Definition hcJ {B : Code} (C : cP B -> Code) {x y : cS B} (e : x = y) :
    HC (C (inl x)) (C (inl y)) :=
  match e in _ = y' return HC (C (inl x)) (C (inl y')) with eq_refl => hcId _ end.

(** ** Dependent composition, by construction

    For [g : A → B] with respect data (an equation, since its codomain
    is not dependent) and a dependent [f : Π(y : B). C y], the family
    [x ↦ C(g x)] relates its code at [p] to its code at the lift of
    [p]'s standard value by a composite: [C]'s relation at [g p], then
    transport along [g]'s respect equation, then the inverse of [C]'s
    relation at [g(lift(std p))]. The function [x ↦ f(g x)] has respect
    data over that composite, assembled from [f]'s respect data and the
    transport. No coherence between relations is needed. *)
Section Comp.
Variables (A B : Code) (g : cP A -> cP B) (gV : forall p, cV p -> cV (g p))
  (grho : forall p (vp : cV p),
      cunl (g p) (gV p vp) = cunl (g (inl (cunl p vp))) (gV (inl (cunl p vp)) stt)).
Variables (C : cP B -> Code)
  (Ct : forall q0 (vq : cV0 B q0), HC (C (inr q0)) (C (inl (cunl0 B q0 vq)))).

Definition CgFt (p0 : cP0 A) (vp : cV0 A p0) : HC (C (g (inr p0))) (C (g (inl (cunl0 A p0 vp)))) :=
  hcComp (Fa B C Ct (g (inr p0)) (gV (inr p0) vp))
         (hcComp (hcJ C (grho (inr p0) vp))
                 (hcInv (Fa B C Ct (g (inl (cunl0 A p0 vp))) (gV (inl (cunl0 A p0 vp)) stt)))).

Definition hcJ_rel (f : dP B C Ct) {x y : cS B} (e : x = y) :
    hcR (hcJ C e) (projT1 f (inl x)) (projT1 f (inl y)) :=
  match e in _ = y' return hcR (hcJ C e) (projT1 f (inl x)) (projT1 f (inl y')) with
  | eq_refl => lq sUnit (fun _ _ _ => eq_refl) end.

Definition hcJ_rel_v (f : dP B C Ct) {x y : cS B} (e : x = y) : hcRv _ (hcJ_rel f e) :=
  match e as e' in _ = y' return hcRv _ (hcJ_rel f e') with eq_refl => stt end.

Definition compose (f : dP B C Ct) (vf : dV B C Ct f) : dP A (fun p => C (g p)) CgFt.
Proof.
  refine (existT _ (fun p => projT1 f (g p)) _).
  intros [x | p0] vp.
  - exact (lq sUnit (fun _ _ _ => eq_refl)).
  - cbn. refine (existT _ (projT1 f (inl (cunl (g (inr p0)) (gV (inr p0) vp))))
                        (projT2 f (g (inr p0)) (gV (inr p0) vp), _)).
    refine (existT _ (projT1 f (inl (cunl (g (inl (cunl0 A p0 vp))) (gV (inl (cunl0 A p0 vp)) stt))))
                     (hcJ_rel f (grho (inr p0) vp), _)).
    exact (projT2 f (g (inl (cunl0 A p0 vp))) (gV (inl (cunl0 A p0 vp)) stt)).
Defined.

Lemma compose_valid f vf : dV A (fun p => C (g p)) CgFt (compose f vf).
Proof.
  apply sand.
  - intros p vp. exact (sfst vf _ (gV p vp)).
  - intros [x | p0] vp; cbn.
    + exact stt.
    + apply sand. { apply (sfst vf). exact stt. }
      apply sand. { apply (ssnd vf). }
      apply sand. { apply (sfst vf). exact stt. }
      apply sand. { apply hcJ_rel_v. }
      apply (ssnd vf).
Qed.

(** Dependent respect for the composite, from the general lemma. *)
Lemma compose_respect f vf p (vp : cV p) :
  rew [fun T => T] T A (fun p => C (g p)) CgFt p vp
    in cunl (projT1 (compose f vf) p) (sfst (compose_valid f vf) p vp)
  = dStd A (fun p => C (g p)) CgFt (compose f vf) (compose_valid f vf) (cunl p vp).
Proof. apply respect_dep. Qed.
End Comp.
