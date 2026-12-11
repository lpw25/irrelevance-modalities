(** * A fundamental lemma in the E66 style, for a simply typed fragment

    [notes/two-step.md] E66. Codes have shapes [cS + cP0]: lifted
    standard values or structured shapes. A structured shape of a
    function type is a shape function with *respect data*: at each
    point, an (partial) equation between its standard value there and at
    the lift of the point's standard value. Validity asks the data to be
    defined. Nothing else (no raw paths, no levels).

    The fragment: simply typed λ-terms over base types, with crisp
    constants that are arbitrary valid packs of any (higher-order) type.
    The shape reading [sem] of a term in an environment of shapes comes
    with:
    - validity in valid environments ([sv]);
    - *coherence*: the standard value of the shape reading is the
      ordinary reading of the term in the standard environment ([sc]).

    Coherence is the property E61 needs: an application [u b] of an
    opaque crisp [u] to a syntactic argument has, as standard value,
    [u]'s standard function at [b]'s standard value ([app_std], from the
    respect data). Respect data of λ-abstractions is produced from the
    coherence of their bodies, by the same recursion.

    Function extensionality is a section hypothesis. No axioms. *)

From Coq Require Import List.
From IGTT Require Import RBRel RBMod RBRawU.
Import EqNotations ListNotations.

Set Universe Polymorphism.

Section Mini.

Hypothesis fext : forall (X : Type) (Y : X -> Type) (f g : forall x, Y x),
    (forall x, f x = g x) -> f = g.

(** ** Codes *)

Definition sV {S P0 : Type} (V0 : P0 -> SProp) (p : S + P0) : SProp :=
  match p with inl _ => sUnit | inr p0 => V0 p0 end.
Definition sU {S P0 : Type} (V0 : P0 -> SProp) (u0 : forall p, V0 p -> S) (p : S + P0) :
    sV V0 p -> S :=
  match p return sV V0 p -> S with inl x => fun _ => x | inr p0 => u0 p0 end.

Record Code := {
  cS : Type;
  cP0 : Type;
  cV0 : cP0 -> SProp;
  cunl0 : forall p, cV0 p -> cS;
  clat0 : forall D : SProp, (D -> cS + cP0) -> cP0;
  cVlat0 : forall D k (d : D), sV cV0 (k d) -> cV0 (clat0 D k);
  clat_law : forall D k (d : D) (v : sV cV0 (k d)) (v' : cV0 (clat0 D k)),
      cunl0 (clat0 D k) v' = sU cV0 cunl0 (k d) v
}.

Definition cP (C : Code) : Type := (cS C + cP0 C)%type.
Definition cV {C : Code} (p : cP C) : SProp := sV (cV0 C) p.
Definition cunl {C : Code} (p : cP C) : cV p -> cS C := sU (cV0 C) (cunl0 C) p.

(** Base types: partial values. *)
Definition baseC (S : Type) : Code.
Proof.
  refine {| cS := S; cP0 := Lq S; cV0 := lqD; cunl0 := lqval;
            clat0 := fun D k => lq (sAnd D (fun d => sV lqD (k d)))
                                   (fun s => sU lqD lqval (k (sfst s)) (ssnd s));
            cVlat0 := fun D k d v => sand d v |}.
  intros D k d v v'. reflexivity.
Defined.

(** Function types. *)
Section Arr.
Variables A B : Code.

Definition aP0 : Type :=
  {h : cP A -> cP B &
   forall p (vp : cV p),
     Lq (forall (v1 : cV (h p)) (v2 : cV (h (inl (cunl p vp)))),
           cunl (h p) v1 = cunl (h (inl (cunl p vp))) v2)}.

Definition aV0 (h : aP0) : SProp :=
  sAnd (forall p, cV p -> cV (projT1 h p))
       (fun _ => forall p vp, lqD (projT2 h p vp)).

Definition aunl0 (h : aP0) (v : aV0 h) : cS A -> cS B :=
  fun x => cunl (projT1 h (inl x)) (sfst v (inl x) stt).

Definition aP : Type := ((cS A -> cS B) + aP0)%type.
Definition aV (F : aP) : SProp := sV aV0 F.
Definition aunl (F : aP) : aV F -> cS A -> cS B := sU aV0 aunl0 F.

(** Application of a function shape to a shape. A lifted function at a
    lifted argument is the lifted result. At a structured argument it
    waits for the argument's validity. *)
Definition app (F : aP) (p : cP A) : cP B :=
  match F with
  | inl k => match p with
             | inl x => inl (k x)
             | inr p0 => inr (clat0 B (cV0 A p0) (fun v => inl (k (cunl0 A p0 v))))
             end
  | inr h => projT1 h p
  end.

Definition app_valid (F : aP) (vF : aV F) (p : cP A) (vp : cV p) : cV (app F p).
Proof.
  destruct F as [k | h].
  - destruct p as [x | p0].
    + exact stt.
    + exact (cVlat0 B (cV0 A p0) (fun v => inl (k (cunl0 A p0 v))) vp stt).
  - exact (sfst vF p vp).
Defined.

(** The standard value of an application is the standard function at the
    standard argument: respect, from the respect data. *)
Lemma app_std (F : aP) (vF : aV F) (p : cP A) (vp : cV p) (va : cV (app F p)) :
  cunl (app F p) va = aunl F vF (cunl p vp).
Proof.
  destruct F as [k | h].
  - destruct p as [x | p0].
    + reflexivity.
    + cbn. exact (clat_law B (cV0 A p0) (fun v => inl (k (cunl0 A p0 v))) vp stt va).
  - cbn. exact (lqval (projT2 h p vp) (ssnd vF p vp) va _).
Qed.

Lemma app_std_inl (F : aP) (vF : aV F) x (va : cV (app F (inl x))) :
  cunl (app F (inl x)) va = aunl F vF x.
Proof. exact (app_std F vF (inl x) stt va). Qed.

(** Partial function shapes, pointwise. *)
Definition aLat (D : SProp) (k : D -> aP) : aP0.
Proof.
  refine (existT _ (fun p => inr (clat0 B D (fun d => app (k d) p))) _).
  intros p vp.
  refine (lq (sAnd D (fun d => aV (k d))) _).
  intros s v1 v2.
  exact (eq_trans (clat_law B D _ (sfst s) (app_valid (k (sfst s)) (ssnd s) p vp) v1)
          (eq_trans (app_std (k (sfst s)) (ssnd s) p vp _)
            (eq_sym (eq_trans (clat_law B D _ (sfst s) (app_valid (k (sfst s)) (ssnd s) (inl (cunl p vp)) stt) v2)
                              (app_std (k (sfst s)) (ssnd s) (inl (cunl p vp)) stt _))))).
Defined.

Lemma aVlat D (k : D -> aP) (d : D) : aV (k d) -> aV0 (aLat D k).
Proof.
  intros v. apply sand.
  - intros p vp. exact (cVlat0 B D _ d (app_valid (k d) v p vp)).
  - intros p vp. exact (sand d v).
Qed.

Lemma aLat_law D (k : D -> aP) (d : D) (v : aV (k d)) (v' : aV0 (aLat D k)) :
  aunl0 (aLat D k) v' = aunl (k d) v.
Proof.
  apply fext. intros x. unfold aunl0. cbn.
  rewrite (clat_law B D _ d (app_valid (k d) v (inl x) stt)).
  apply app_std_inl.
Qed.

Definition arrC : Code :=
  {| cS := cS A -> cS B; cP0 := aP0; cV0 := aV0; cunl0 := aunl0;
     clat0 := aLat; cVlat0 := aVlat; clat_law := aLat_law |}.
End Arr.

(** ** Simple types and their codes *)

Inductive ty := tbase (S0 : Type) | tarr (A B : ty).

Fixpoint code (A : ty) : Code :=
  match A with tbase S0 => baseC S0 | tarr A B => arrC (code A) (code B) end.

(** ** Terms, with crisp constants: arbitrary valid packs *)

Inductive mem : list ty -> ty -> Type :=
| here G A : mem (A :: G) A
| there G A B : mem G A -> mem (B :: G) A.

Inductive tm (G : list ty) : ty -> Type :=
| tvar A : mem G A -> tm G A
| tlam A B : tm (A :: G) B -> tm G (tarr A B)
| tapp A B : tm G (tarr A B) -> tm G A -> tm G B
| tcst A (p : cP (code A)) : cV p -> tm G A.
Arguments tvar {G A} _. Arguments tlam {G A B} _. Arguments tapp {G A B} _ _.
Arguments tcst {G A} p _.

(** Environments of shapes, and of standard values. *)
Fixpoint Env (G : list ty) : Type :=
  match G with nil => unit | A :: G => (Env G * cP (code A))%type end.
Fixpoint OEnv (G : list ty) : Type :=
  match G with nil => unit | A :: G => (OEnv G * cS (code A))%type end.
Fixpoint EnvV {G} : Env G -> SProp :=
  match G with nil => fun _ => sUnit | A :: G => fun r => sAnd (EnvV (fst r)) (fun _ => cV (snd r)) end.
Fixpoint stdEnv {G} : forall r : Env G, EnvV r -> OEnv G :=
  match G with
  | nil => fun _ _ => tt
  | A :: G => fun r v => (stdEnv (fst r) (sfst v), cunl (snd r) (ssnd v)) end.

Fixpoint look {G A} (m : mem G A) : Env G -> cP (code A) :=
  match m in mem G A return Env G -> cP (code A) with
  | here _ _ => fun r => snd r
  | there _ _ _ m => fun r => look m (fst r) end.
Fixpoint olook {G A} (m : mem G A) : OEnv G -> cS (code A) :=
  match m in mem G A return OEnv G -> cS (code A) with
  | here _ _ => fun r => snd r
  | there _ _ _ m => fun r => olook m (fst r) end.
Fixpoint lookV {G A} (m : mem G A) : forall r : Env G, EnvV r -> cV (look m r) :=
  match m in mem G A return forall r : Env G, EnvV r -> cV (look m r) with
  | here _ _ => fun r v => ssnd v
  | there _ _ _ m => fun r v => lookV m (fst r) (sfst v) end.
Lemma look_std {G A} (m : mem G A) (r : Env G) (v : EnvV r) :
  cunl (look m r) (lookV m r v) = olook m (stdEnv r v).
Proof. induction m; cbn; [reflexivity | apply IHm]. Qed.

(** The ordinary reading. A crisp constant is read by its standard
    value. *)
Fixpoint oint {G A} (t : tm G A) : OEnv G -> cS (code A) :=
  match t with
  | tvar m => olook m
  | tlam t => fun r x => oint t (r, x)
  | tapp f a => fun r => oint f r (oint a r)
  | tcst p v => fun _ => cunl p v
  end.

(** ** The shape reading, with validity and coherence *)

Record Sem {G A} (t : tm G A) := {
  sf : Env G -> cP (code A);
  sv : forall r, EnvV r -> cV (sf r);
  sc : forall r (v : EnvV r), cunl (sf r) (sv r v) = oint t (stdEnv r v)
}.
Arguments sf {G A t} _ _. Arguments sv {G A t} _ _ _. Arguments sc {G A t} _ _ _.

Definition lamResp {G A B} (t : tm (A :: G) B) (s : Sem t) (r : Env G) (p : cP (code A)) (vp : cV p) :
  Lq (forall (v1 : cV (sf s (r, p))) (v2 : cV (sf s (r, inl (cunl p vp)))),
        cunl (sf s (r, p)) v1 = cunl (sf s (r, inl (cunl p vp))) v2).
Proof.
  refine (lq (sAnd (EnvV r) (fun _ => cV p)) _).
  intros w v1 v2.
  exact (eq_trans (sc s (r, p) (sand (sfst w) (ssnd w)))
                  (eq_sym (sc s (r, inl (cunl p vp)) (sand (sfst w) stt)))).
Defined.

Definition hlam {G A B} (t : tm (A :: G) B) (s : Sem t) (r : Env G) : aP0 (code A) (code B) :=
  existT (fun h : cP (code A) -> cP (code B) =>
            forall p (vp : cV p),
              Lq (forall (v1 : cV (h p)) (v2 : cV (h (inl (cunl p vp)))),
                    cunl (h p) v1 = cunl (h (inl (cunl p vp))) v2))
         (fun p => sf s (r, p)) (lamResp t s r).

Lemma hlam_valid {G A B} (t : tm (A :: G) B) (s : Sem t) (r : Env G) :
  EnvV r -> aV0 (code A) (code B) (hlam t s r).
Proof.
  intros v. apply sand.
  - intros p vp. exact (sv s (r, p) (sand v vp)).
  - intros p vp. exact (sand v vp).
Qed.

Definition sem_lam {G A B} (t : tm (A :: G) B) (s : Sem t) : Sem (tlam t).
Proof.
  refine {| sf := fun r => inr (hlam t s r) : cP (code (tarr A B));
            sv := fun r v => hlam_valid t s r v |}.
  intros r v. apply fext. intros x. exact (sc s (r, inl x) (sand v stt)).
Defined.

Definition sem_app {G A B} (f : tm G (tarr A B)) (a : tm G A) (sf' : Sem f) (sa : Sem a) :
    Sem (tapp f a).
Proof.
  refine {| sf := fun r => app (code A) (code B) (sf sf' r) (sf sa r);
            sv := fun r v => app_valid (code A) (code B) (sf sf' r) (sv sf' r v) (sf sa r) (sv sa r v) |}.
  intros r v. cbn.
  rewrite (app_std (code A) (code B) (sf sf' r) (sv sf' r v) (sf sa r) (sv sa r v)).
  change (aunl (code A) (code B) (sf sf' r) (sv sf' r v)) with (cunl (C := code (tarr A B)) (sf sf' r) (sv sf' r v)).
  rewrite (sc sf' r v), (sc sa r v). reflexivity.
Defined.

Fixpoint sem {G A} (t : tm G A) : Sem t :=
  match t with
  | tvar m => Build_Sem _ _ (tvar m) (look m) (lookV m) (look_std m)
  | tlam t => sem_lam t (sem t)
  | tapp f a => sem_app f a (sem f) (sem a)
  | tcst p v => Build_Sem _ _ (tcst p v) (fun _ => p) (fun _ _ => v) (fun _ _ => eq_refl)
  end.

(** The fundamental lemma and coherence, for closed terms: the shape
    reading is valid, and its standard value is the ordinary reading. *)
Theorem readback_coherent {A} (t : tm nil A) :
  cunl (sf (sem t) tt) (sv (sem t) tt stt) = oint t tt.
Proof. exact (sc (sem t) tt stt). Qed.

(** Respect for an opaque crisp constant at a syntactic argument, the
    E61 case, is an instance. *)
Example opaque_respect {A B} (u : cP (code (tarr A B))) (vu : cV u)
    (b : tm nil A) :
  cunl (sf (sem (tapp (tcst u vu) b)) tt) (sv (sem (tapp (tcst u vu) b)) tt stt)
  = cunl (C := code (tarr A B)) u vu (oint b tt).
Proof. exact (sc (sem (tapp (tcst u vu) b)) tt stt). Qed.

End Mini.
