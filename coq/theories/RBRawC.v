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

(** Raw paths in [A], with an identity constructor. *)
Inductive Rw (p : cP A) : cP A -> Type :=
| rid : Rw p p
| rraw q : Lq (forall vp vq, cunl p vp = cunl q vq) -> Rw p q.
Arguments rid {p}. Arguments rraw {p} q _.

Definition Rwv {p q} (r : Rw p q) : SProp :=
  match r with rid => sUnit | rraw _ l => lqD l end.

(** [toLift], by cases on the shape: [rid] at a lift. *)
Definition toLift (p : cP A) : forall vp : cV p, Rw p (inl (cunl p vp)) :=
  match p as p' return forall vp : cV p', Rw p' (inl (cunl p' vp)) with
  | inl x => fun _ => rid
  | inr p0 => fun vp => rraw (p := inr p0) (inl (cunl0 A p0 vp))
                          (lq sUnit (fun _ (_ : cV (inr p0)) _ => eq_refl))
  end.

Definition toLift_v (p : cP A) (vp : cV p) : Rwv (toLift p vp) :=
  match p as p' return forall vp : cV p', Rwv (toLift p' vp) with
  | inl x => fun _ => stt | inr p0 => fun _ => stt end vp.

(** A family, acting on non-identity raw paths, guarded by their
    definedness. Its action on [rid] is the identity relation. *)
Variables (F : cP A -> Code)
  (Fa' : forall p q (l : Lq (forall vp vq, cunl p vp = cunl q vq)), lqD l -> HC (F p) (F q))
  (Flat : forall p, LatLaw (F p)).

Definition Fa {p q} (r : Rw p q) : Rwv r -> HC (F p) (F q) :=
  match r in Rw _ q' return Rwv r -> HC (F p) (F q') with
  | rid => fun _ => hcId (F p)
  | rraw q' l => Fa' p q' l end.

(** The type equation at [p]'s lift path. At a lift it is [eq_refl],
    judgementally. *)
Definition T (p : cP A) (vp : cV p) : cS (F p) = cS (F (inl (cunl p vp))) :=
  hcT (Fa (toLift p vp) (toLift_v p vp)).

Example T_lift x v : T (inl x) v = eq_refl := eq_refl.

(** Dependent shape functions, with respect along [toLift]. *)
Definition dP : Type :=
  {f : forall p, cP (F p) &
   forall p (vp : cV p), hcR (Fa (toLift p vp) (toLift_v p vp)) (f p) (f (inl (cunl p vp)))}.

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
  forall p (vp : cV p), hcR (Fa (toLift p vp) (toLift_v p vp))
                            (liftD_fun k p) (liftD_fun k (inl (cunl p vp))).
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
