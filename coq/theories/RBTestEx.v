(** * Readback experiment: unions

    Tests for [∃] ([notes/two-step.md] E47.3, E51). The union over a
    family whose index occurs in a proposition is read *observationally*,
    by pushing the index into the propositions (§28.4 of
    [conservative-model.md]):
    [∃(i : I). (P i → Bool)  ↦  (Π i. P i) → Bool], with
    [pack(a, x) := λall. x (all a)].

    - [funext_chain]: SepTT + funext proves
      [pack(b, λ_.true) = pack(b, λ_.false)] when some fibre is empty: a
      funext path in [P a → Bool], then [∃-Irr]. Shape readings refute
      this (E47.3). The observational reading reads the [J] at the
      expected type, judgementally.
    - [unpack_q]: a structure-constant body [x (q i)], with
      [q : Π i. P i], factors through [pack] judgementally. *)

From IGTT Require Import RBSyn RBRel RBMod RBTest.

Section Unions.

Variable I : tm.
Variable SI : Type@{u0}.
Variable PS : ParamSI SI.
Variable PO : ParamObs PS.
(** The index type reads as [SI] in every context. *)
Hypothesis RI : forall C, RMTy I SI PS PO C I (fun _ => SI).

Notation RMTm := (RMTm I SI PS PO).
Notation RMTy := (RMTy I SI PS PO).

(** ** The context [P : I → Prop, a b : I, fp : Id(P a → Bool, λ_.true, λ_.false)] *)

Definition K0 : MCtx := mext C0 (fun _ => SI -> SProp).
Definition K1 : MCtx := mext K0 (fun _ => SI).
Definition K2 : MCtx := mext K1 (fun _ => SI).

Definition Pv (e : ME K2) : SI -> SProp := projT2 (projT1 (projT1 e)).
Definition av (e : ME K2) : SI := projT2 (projT1 e).
Definition bv (e : ME K2) : SI := projT2 e.

Definition K3 : MCtx :=
  mext K2 (fun e => (fun _ : Bx (Pv e (av e)) => true) = (fun _ => false)).

Definition k2 (e : ME K3) : ME K2 := projT1 e.

(** The union reading and its packing. *)
Definition U (e : ME K2) : Type@{ut} := (forall i, Bx (Pv e i)) -> bool.
Definition pk (e : ME K2) (i : SI) (x : Bx (Pv e i) -> bool) : U e := fun all => x (all i).

(** The fibre family [i ↦ (P i → Bool)], over a context extended by [i]. *)
Definition STf {C : MCtx} (Pe : ME C -> SI -> SProp) (e : ME (mext C (fun _ => SI))) : Type@{ut} :=
  Bx (Pe (projT1 e) (projT2 e)) -> bool.

Lemma rd_P_app (C : MCtx) (Pe : ME C -> SI -> SProp) (ie : ME C -> SI) nP ni :
  RMTm C (var nP) (fun _ => SI -> SProp) Pe -> RMTm C (var ni) (fun _ => SI) ie ->
  RMTy C (app (var nP) (var ni)) (fun e => Bx (Pe e (ie e))).
Proof.
  intros HP Hi.
  refine (RMTy_elP _ _ _ _ C _ _ _).
  exact (RMTm_app _ _ _ _ C (var nP) (var ni) (fun _ => SI) (fun _ => SProp) Pe ie HP Hi).
Defined.

(** ** The funext chain

    Term, in [K3] (indices: [fp]=0, [b]=1, [a]=2, [P]=3):
    [J(P a → Bool, λ_.true, f p. Id(∃i. P i → Bool, pack(a, f), pack(b, λ_.true)),
       refl(pack(b, λ_.true)), λ_.false, fp)].
    Its SepTT type is [Id(∃, pack(a, λ_.false), pack(b, λ_.true))], which
    is [Id(∃, pack(b, λ_.false), pack(b, λ_.true))] by [∃-Irr]. *)

Definition SAJ (e : ME K3) : Type@{ut} := Bx (Pv (k2 e) (av (k2 e))) -> bool.
Definition vaJ (e : ME K3) : SAJ e := fun _ => true.

Definition MC1 : MCtx := mext K3 SAJ.
Definition MC : MCtx := mext MC1 (fun e' => vaJ (projT1 e') = projT2 e').
Definition kk (e : ME MC) : ME K2 := k2 (projT1 (projT1 e)).
Definition fv (e : ME MC) : Bx (Pv (kk e) (av (kk e))) -> bool := projT2 (projT1 e).

Definition STm (e : ME (mext MC (fun _ => SI))) : Type@{ut} :=
  Bx (Pv (kk (projT1 e)) (projT2 e)) -> bool.

Definition Ex_t : tm := texists I (pi (app (var 6) (var 0)) tbool).
Definition Mt : tm :=
  tid Ex_t (tpack (var 4) (var 1)) (tpack (var 3) (lam (app (var 5) (var 3)) ttrue)).

Definition SCm (e : ME MC) : Type@{ut} :=
  pk (kk e) (av (kk e)) (fv e) = pk (kk e) (bv (kk e)) (fun _ => true).

Definition MCi : MCtx := mext MC (fun _ => SI).

Lemma rd_Ex : RMTy MC Ex_t (fun e => U (kk e)).
Proof.
  refine (RMTy_exists _ _ _ _ MC I _ (fun _ => SI) STm _ (RI _) _).
  refine (RMTy_pi _ _ _ _ MCi _ _ (fun e => Bx (Pv (kk (projT1 e)) (projT2 e)))
            (fun _ => bool) _ (RMTy_bool _ _ _ _ _)).
  apply (rd_P_app MCi (fun e => Pv (kk (projT1 e))) (fun e => projT2 e) 6 0);
    apply RMTm_var; reflexivity.
Defined.

Lemma rd_M : RMTy MC Mt SCm.
Proof.
  refine (RMTy_id _ _ _ _ MC Ex_t _ _ (fun e => U (kk e))
            (fun e => pk (kk e) (av (kk e)) (fv e))
            (fun e => pk (kk e) (bv (kk e)) (fun _ => true)) rd_Ex _ _).
  - refine (RMTm_pack _ _ _ _ MC (var 4) (var 1) (fun _ => SI) STm (fun e => U (kk e))
              (fun e i x => pk (kk e) i x) (fun e => av (kk e)) fv _ _);
      apply RMTm_var; reflexivity.
  - refine (RMTm_pack _ _ _ _ MC (var 3) (lam (app (var 5) (var 3)) ttrue)
              (fun _ => SI) STm (fun e => U (kk e))
              (fun e i x => pk (kk e) i x) (fun e => bv (kk e)) (fun e _ => true) _ _).
    + apply RMTm_var. reflexivity.
    + refine (RMTm_lam _ _ _ _ MC _ _ (fun e => Bx (Pv (kk e) (bv (kk e)))) (fun _ => bool)
                (fun _ => true) _ (RMTm_true _ _ _ _ _)).
      apply (rd_P_app MC (fun e => Pv (kk e)) (fun e => bv (kk e)) 5 3);
        apply RMTm_var; reflexivity.
Defined.

Definition Jt : tm :=
  tJ (pi (app (var 3) (var 2)) tbool) (lam (app (var 3) (var 2)) ttrue) Mt
     (rfl (tpack (var 1) (lam (app (var 3) (var 1)) ttrue)))
     (lam (app (var 3) (var 2)) tfalse) (var 0).

Definition fpv (e : ME K3) : vaJ e = (fun _ => false) := projT2 e.

(** The readback of the chain, at the reading of its type *after*
    [∃-Irr]: [pack(b, λ_.false) = pack(b, λ_.true)]. Shape readings make
    this type empty when [a] and [b] have different shapes (E47.3). *)
Lemma funext_chain :
  { v : forall e : ME K3,
          pk (k2 e) (bv (k2 e)) (fun _ => false) = pk (k2 e) (bv (k2 e)) (fun _ => true) &
    RMTm K3 Jt _ v }.
Proof.
  eexists.
  refine (RMTm_J _ _ _ _ K3 _ _ Mt _ _ (var 0) SAJ vaJ SCm _ (fun _ _ => false) fpv
            _ _ rd_M _ _ _).
  - refine (RMTy_pi _ _ _ _ K3 _ _ (fun e => Bx (Pv (k2 e) (av (k2 e)))) (fun _ => bool)
              _ (RMTy_bool _ _ _ _ _)).
    apply (rd_P_app K3 (fun e => Pv (k2 e)) (fun e => av (k2 e)) 3 2);
      apply RMTm_var; reflexivity.
  - refine (RMTm_lam _ _ _ _ K3 _ _ (fun e => Bx (Pv (k2 e) (av (k2 e)))) (fun _ => bool)
              (fun _ => true) _ (RMTm_true _ _ _ _ _)).
    apply (rd_P_app K3 (fun e => Pv (k2 e)) (fun e => av (k2 e)) 3 2);
      apply RMTm_var; reflexivity.
  - (* the base: [refl] at [pack(b, λ_.true)]; its reading is the motive's
       at [f := λ_.true], judgementally *)
    refine (RMTm_rfl _ _ _ _ K3 _ (fun e => U (k2 e))
              (fun e => pk (k2 e) (bv (k2 e)) (fun _ => true)) _).
    refine (RMTm_pack _ _ _ _ K3 (var 1) (lam (app (var 3) (var 1)) ttrue) (fun _ => SI)
              (STf (fun e => Pv (k2 e))) (fun e => U (k2 e))
              (fun e i x => pk (k2 e) i x) (fun e => bv (k2 e)) (fun e _ => true) _ _).
    + apply RMTm_var. reflexivity.
    + refine (RMTm_lam _ _ _ _ K3 _ _ (fun e => Bx (Pv (k2 e) (bv (k2 e)))) (fun _ => bool)
                (fun _ => true) _ (RMTm_true _ _ _ _ _)).
      apply (rd_P_app K3 (fun e => Pv (k2 e)) (fun e => bv (k2 e)) 3 1);
        apply RMTm_var; reflexivity.
  - refine (RMTm_lam _ _ _ _ K3 _ _ (fun e => Bx (Pv (k2 e) (av (k2 e)))) (fun _ => bool)
              (fun _ => false) _ (RMTm_false _ _ _ _ _)).
    apply (rd_P_app K3 (fun e => Pv (k2 e)) (fun e => av (k2 e)) 3 2);
      apply RMTm_var; reflexivity.
  - apply RMTm_var. reflexivity.
Defined.

(** ** [unpack] with a structure-constant body

    Context [P : I → Prop, q : Π i. P i, z : ∃i. (P i → Bool)]
    (indices 2, 1, 0). Term: [unpack z as (i, x) in x (q i) : Bool]. The
    body [x (q i)] uses [i] only in a proof, and factors through
    [pack] as [φ ↦ φ q], judgementally. *)

Definition Q1 : MCtx := mext K0 (fun e => forall i, Bx (projT2 e i)).
Definition Pq (e : ME Q1) : SI -> SProp := projT2 (projT1 e).
Definition qq (e : ME Q1) : forall i, Bx (Pq e i) := projT2 e.
Definition Uq (e : ME Q1) : Type@{ut} := (forall i, Bx (Pq e i)) -> bool.
Definition Q2 : MCtx := mext Q1 Uq.
Definition q1 (e : ME Q2) : ME Q1 := projT1 e.
Definition Q3 : MCtx := mext Q2 (fun _ => SI).
Definition STq (e : ME Q3) : Type@{ut} := Bx (Pq (q1 (projT1 e)) (projT2 e)) -> bool.
Definition Q4 : MCtx := mext Q3 STq.

Definition iq (e : ME Q4) : SI := projT2 (projT1 e).
Definition eq1 (e : ME Q4) : ME Q1 := q1 (projT1 (projT1 e)).

Lemma unpack_q :
  { v : forall e : ME Q2, bool &
    RMTm Q2 (tunpack (var 0) tbool (app (var 0) (app (var 3) (var 1)))) (fun _ => bool) v }.
Proof.
  eexists.
  refine (RMTm_unpack _ _ _ _ Q2 (var 0) tbool (app (var 0) (app (var 3) (var 1)))
            (fun _ => SI) STq (fun e => Uq (q1 e)) (fun _ => bool)
            (fun e i x => fun all => x (all i)) (fun e => projT2 e)
            (fun e' => projT2 e' (qq (eq1 e') (iq e')))
            (fun e phi => phi (qq (q1 e)))
            (fun e i x => eq_refl) (RMTy_bool _ _ _ _ _) _ _).
  - apply RMTm_var. reflexivity.
  - refine (RMTm_app _ _ _ _ Q4 (var 0) (app (var 3) (var 1))
              (fun e => Bx (Pq (eq1 e) (iq e))) (fun _ => bool)
              (fun e => projT2 e) (fun e => qq (eq1 e) (iq e)) _ _).
    + apply RMTm_var. reflexivity.
    + refine (RMTm_app _ _ _ _ Q4 (var 3) (var 1) (fun _ => SI)
                (fun e => Bx (Pq (eq1 (projT1 e)) (projT2 e)))
                (fun e => qq (eq1 e)) iq _ _);
        apply RMTm_var; reflexivity.
Defined.

End Unions.

(** ** Unions over a [Param] variable, and [coe]

    Context [V : Param I, a b : I, e : Id(I, a, b), v : El(V·a)]
    (indices 4, 3, 2, 1, 0). SepTT proves, by [refl],
    [Id(∃i. El(V·i), pack(a, v), pack(b, coe^{k. V·k}_e v))]: under [¶]
    the [coe] is [v] (Coe-Irr) and the packs agree (∃-Irr), and
    Eq-Contracted brings the equation out. So an ordinary stand-in for
    [Param(I)] must carry, for each value, a union, a packing, and a
    transport that sees its path only through [Sq], with
    [pack_b ∘ tr_{a,b} = pack_a] (E47.1, E51). *)

Section CoeUnion.

Variable I : tm.
Variable SI : Type@{u0}.
Variable PS : ParamSI SI.
Variable PO : ParamObs PS.
Hypothesis RI : forall C, RMTy I SI PS PO C I (fun _ => SI).

Notation RMTm := (RMTm I SI PS PO).
Notation RMTy := (RMTy I SI PS PO).

(** The union data of the stand-in. *)
Variable ptr : forall (V : pR PS) a b, Sq (a = b) -> pRapp PS V a -> pRapp PS V b.
Variable pU : pR PS -> Type@{u0}.
Variable ppack : forall V a, pRapp PS V a -> pU V.
Hypothesis ppack_tr : forall V a b q x, ppack V b (ptr V a b q x) = ppack V a x.

Definition G0 : MCtx := mext C0 (fun _ => pR PS).
Definition G1 : MCtx := mext G0 (fun _ => SI).
Definition G2 : MCtx := mext G1 (fun _ => SI).
Definition Vl2 (e : ME G2) : pR PS := projT2 (projT1 (projT1 e)).
Definition al2 (e : ME G2) : SI := projT2 (projT1 e).
Definition bl2 (e : ME G2) : SI := projT2 e.
Definition G3 : MCtx := mext G2 (fun e => al2 e = bl2 e).
Definition G4 : MCtx := mext G3 (fun e => El L0 (pRapp PS (Vl2 (projT1 e)) (al2 (projT1 e)))).

Definition l2 (e : ME G4) : ME G2 := projT1 (projT1 e).
Definition Vv (e : ME G4) := Vl2 (l2 e).
Definition av4 (e : ME G4) := al2 (l2 e).
Definition bv4 (e : ME G4) := bl2 (l2 e).
Definition ev (e : ME G4) : av4 e = bv4 e := projT2 (projT1 e).
Definition vv (e : ME G4) : pRapp PS (Vv e) (av4 e) := projT2 e.

Definition G4i : MCtx := mext G4 (fun _ => SI).

(** [El(V·i)] under the binder [i]. *)
Lemma rd_fam : RMTy G4i (tpapp (var 5) (var 0))
                    (fun e => El L0 (pRapp PS (Vv (projT1 e)) (projT2 e))).
Proof.
  refine (RMTy_el _ _ _ _ G4i L0 _ _ _).
  refine (RMTm_papp _ _ _ _ G4i (var 5) (var 0) (fun e => Vv (projT1 e)) (fun e => projT2 e) _ _);
    apply RMTm_var; reflexivity.
Defined.

Definition Exs : tm := texists I (tpapp (var 5) (var 0)).
Definition pka : tm := tpack (var 3) (var 0).
Definition pkb : tm := tpack (var 2) (tcoe (tpapp (var 5) (var 0)) (var 1) (var 0)).

Definition trv (e : ME G4) : pRapp PS (Vv e) (bv4 e) :=
  ptr (Vv e) (av4 e) (bv4 e) (sq (ev e)) (vv e).

Lemma rd_pka : RMTm G4 pka (fun e => pU (Vv e)) (fun e => ppack (Vv e) (av4 e) (vv e)).
Proof.
  refine (RMTm_pack _ _ _ _ G4 (var 3) (var 0) (fun _ => SI)
            (fun e => El L0 (pRapp PS (Vv (projT1 e)) (projT2 e))) (fun e => pU (Vv e))
            (fun e i x => ppack (Vv e) i x) av4 vv _ _);
    apply RMTm_var; reflexivity.
Defined.

Lemma rd_pkb : RMTm G4 pkb (fun e => pU (Vv e)) (fun e => ppack (Vv e) (bv4 e) (trv e)).
Proof.
  refine (RMTm_pack _ _ _ _ G4 (var 2) _ (fun _ => SI)
            (fun e => El L0 (pRapp PS (Vv (projT1 e)) (projT2 e))) (fun e => pU (Vv e))
            (fun e i x => ppack (Vv e) i x) bv4 trv _ _).
  - apply RMTm_var. reflexivity.
  - refine (RMTm_coe _ _ _ _ G4 I _ _ _ (fun _ => SI)
              (fun e => El L0 (pRapp PS (Vv (projT1 e)) (projT2 e))) av4 bv4 ev vv
              (fun e a b q x => ptr (Vv e) a b q x) (RI _) rd_fam _ _);
      apply RMTm_var; reflexivity.
Defined.

(** The type reads as the equation between the two packs. *)
Lemma rd_coe_ty :
  RMTy G4 (tid Exs pka pkb)
       (fun e => ppack (Vv e) (av4 e) (vv e) = ppack (Vv e) (bv4 e) (trv e)).
Proof.
  refine (RMTy_id _ _ _ _ G4 Exs pka pkb (fun e => pU (Vv e)) _ _ _ rd_pka rd_pkb).
  exact (RMTy_exists _ _ _ _ G4 I _ (fun _ => SI) _ (fun e => pU (Vv e)) (RI _) rd_fam).
Defined.

(** [refl] reads at that type, by the stand-in's law. *)
Lemma coe_pack_readback :
  { w : forall e : ME G4, ppack (Vv e) (av4 e) (vv e) = ppack (Vv e) (bv4 e) (trv e) &
    RMTm G4 (rfl pka) _ w }.
Proof.
  eexists.
  refine (RMTm_conv _ _ _ _ G4 (rfl pka)
            (fun e => ppack (Vv e) (av4 e) (vv e) = ppack (Vv e) (av4 e) (vv e)) _ _
            (fun e => f_equal (B := Type@{ut}) (fun y => ppack (Vv e) (av4 e) (vv e) = y)
                              (eq_sym (ppack_tr (Vv e) (av4 e) (bv4 e) (sq (ev e)) (vv e))))
            _).
  exact (RMTm_rfl _ _ _ _ G4 pka (fun e => pU (Vv e)) _ rd_pka).
Defined.

End CoeUnion.

(** ** Intersections, read by polarity

    [∀i. (P i → Bool)  ↦  (∃i. P i) → Bool], with [∃] in [SProp] and
    [g@a := λp. g ⟨a, p⟩].

    - [inst_coe_readback]: SepTT proves [g@b ≡ coe_e (g@a)]: under [¶]
      both are [g@a] (∀-Irr, Coe-Irr), and Eq-Contracted brings the
      equation out. In the reading the two sides are convertible, so
      [refl] reads back at the type with no conversion.
    - [gen_readback]: [Λi. λ(p : P i). true] reads as [λ_. true], with
      its factorization by [eq_refl]. *)

Section Inter.

Variable I : tm.
Variable SI : Type@{u0}.
Variable PS : ParamSI SI.
Variable PO : ParamObs PS.
Hypothesis RI : forall C, RMTy I SI PS PO C I (fun _ => SI).

Notation RMTm := (RMTm I SI PS PO).
Notation RMTy := (RMTy I SI PS PO).

Inductive sEx (P : SI -> SProp) : SProp := sexi (i : SI) (p : P i).
Arguments sexi {P} i p.

Definition ssym {P : SI -> SProp} {a b : SI} (q : Sq (a = b)) (pb : P b) : P a :=
  match q with sq e => match e in _ = y return P y -> P a with eq_refl => fun p => p end pb end.

(** The context [P : I → Prop, a b : I, e : Id(I, a, b), g : ∀i. (P i → Bool)]
    (indices 4, 3, 2, 1, 0). *)
Definition N0 : MCtx := mext C0 (fun _ => SI -> SProp).
Definition N1 : MCtx := mext N0 (fun _ => SI).
Definition N2 : MCtx := mext N1 (fun _ => SI).
Definition Pn (e : ME N2) : SI -> SProp := projT2 (projT1 (projT1 e)).
Definition an (e : ME N2) : SI := projT2 (projT1 e).
Definition bn (e : ME N2) : SI := projT2 e.
Definition N3 : MCtx := mext N2 (fun e => an e = bn e).
Definition Wn (e : ME N2) : Type@{ut} := Bx (sEx (Pn e)) -> bool.
Definition N4 : MCtx := mext N3 (fun e => Wn (projT1 e)).

Definition n2 (e : ME N4) : ME N2 := projT1 (projT1 e).
Definition gn (e : ME N4) : Wn (n2 e) := projT2 e.
Definition en (e : ME N4) : an (n2 e) = bn (n2 e) := projT2 (projT1 e).

(** Instantiation. *)
Definition insn (e : ME N2) (i : SI) (w : Wn e) : Bx (Pn e i) -> bool :=
  fun p => w (bx (sexi i (unbx p))).

(** The fibre [P i → Bool] under a binder [i]. *)
Definition N4i : MCtx := mext N4 (fun _ => SI).
Definition STn (e : ME N4i) : Type@{ut} := Bx (Pn (n2 (projT1 e)) (projT2 e)) -> bool.

Lemma rd_fib : RMTy N4i (pi (app (var 5) (var 0)) tbool) STn.
Proof.
  refine (RMTy_pi _ _ _ _ N4i _ _ (fun e => Bx (Pn (n2 (projT1 e)) (projT2 e))) (fun _ => bool)
            _ (RMTy_bool _ _ _ _ _)).
  refine (RMTy_elP _ _ _ _ N4i _ _ _).
  refine (RMTm_app _ _ _ _ N4i (var 5) (var 0) (fun _ => SI) (fun _ => SProp)
            (fun e => Pn (n2 (projT1 e))) (fun e => projT2 e) _ _);
    apply RMTm_var; reflexivity.
Defined.

Definition gat (n : nat) : tm := tinst (var 0) (var n).

Lemma rd_gat (n : nat) (vi : forall e : ME N4, SI) :
  RMTm N4 (var n) (fun _ => SI) vi ->
  RMTm N4 (gat n) (fun e => Bx (Pn (n2 e) (vi e)) -> bool) (fun e => insn (n2 e) (vi e) (gn e)).
Proof.
  intros Hi.
  refine (RMTm_inst _ _ _ _ N4 (var 0) (var n) (fun _ => SI) STn (fun e => Wn (n2 e))
            (fun e i w => insn (n2 e) i w) gn vi _ Hi).
  apply RMTm_var. reflexivity.
Defined.

(** [coe^{k. P k → Bool}_e (g@a)], read with the squashed transport. *)
Definition trn (e : ME N4) (a b : SI) (q : Sq (a = b))
    (x : Bx (Pn (n2 e) a) -> bool) : Bx (Pn (n2 e) b) -> bool :=
  fun pb => x (bx (ssym q (unbx pb))).

Definition coe_ga : tm := tcoe (pi (app (var 5) (var 0)) tbool) (var 1) (gat 3).

Lemma rd_coe_ga :
  RMTm N4 coe_ga (fun e => Bx (Pn (n2 e) (bn (n2 e))) -> bool)
       (fun e => trn e (an (n2 e)) (bn (n2 e)) (sq (en e)) (insn (n2 e) (an (n2 e)) (gn e))).
Proof.
  refine (RMTm_coe _ _ _ _ N4 I _ (var 1) (gat 3) (fun _ => SI) STn
            (fun e => an (n2 e)) (fun e => bn (n2 e)) en _ trn (RI _) rd_fib _ _).
  - apply RMTm_var. reflexivity.
  - apply rd_gat. apply RMTm_var. reflexivity.
Defined.

Lemma inst_coe_readback :
  { w : forall e : ME N4,
          insn (n2 e) (bn (n2 e)) (gn e) =
          trn e (an (n2 e)) (bn (n2 e)) (sq (en e)) (insn (n2 e) (an (n2 e)) (gn e)) &
    RMTm N4 (rfl (gat 2)) _ w }.
Proof.
  eexists.
  (* the two sides are convertible: the index sits inside [sEx] in [SProp] *)
  refine (RMTm_rfl _ _ _ _ N4 (gat 2) (fun e => Bx (Pn (n2 e) (bn (n2 e))) -> bool) _
            (rd_gat 2 (fun e => bn (n2 e)) _)).
  apply RMTm_var. reflexivity.
Defined.

(** [Λi. λ(p : P i). true : ∀i. (P i → Bool)], in the context [P] alone. *)
Definition N0i : MCtx := mext N0 (fun _ => SI).
Definition W0 (e : ME N0) : Type@{ut} := Bx (sEx (projT2 e)) -> bool.

Lemma gen_readback :
  RMTm N0 (tgen I (lam (app (var 1) (var 0)) ttrue)) W0 (fun _ _ => true).
Proof.
  refine (RMTm_gen _ _ _ _ N0 I _ (fun _ => SI)
            (fun e => Bx (projT2 (projT1 e) (projT2 e)) -> bool) W0
            (fun e i w => fun p => w (bx (sexi i (unbx p))))
            (fun _ _ => true) (fun _ _ => true) (fun e i => eq_refl) (RI _) _).
  refine (RMTm_lam _ _ _ _ N0i _ _ (fun e => Bx (projT2 (projT1 e) (projT2 e))) (fun _ => bool)
            (fun _ => true) _ (RMTm_true _ _ _ _ _)).
  refine (RMTy_elP _ _ _ _ N0i _ _ _).
  refine (RMTm_app _ _ _ _ N0i (var 1) (var 0) (fun _ => SI) (fun _ => SProp)
            (fun e => projT2 (projT1 e)) (fun e => projT2 e) _ _);
    apply RMTm_var; reflexivity.
Defined.

End Inter.

(** ** Junk indices: [unpack] in shape mode

    Under [¶], erasure reads [unpack z as (i, x) in λ(y : El(F·i)). y]
    with [i] at the error index [ε]. With [Param] shapes indexed by
    partial indices, the domain's glue is [F]'s fibre at [ε]: defined,
    with no standard index behind it. *)

Section Junk.

Variable I : tm.
Variable SI : Type@{u0}.
Variable PS : ParamSI SI.
Variable PO : ParamObs PS.

Notation RS := (RS I SI PS PO).

(** Context: [F :: Param(I)] and [z :: ○T], both crisp; [z]'s glue is
    [F]'s fibre at [ε] (the union read at its fibre's glue). *)
Definition J0 : MCtx := mextc C0 (fun _ => pG PS).
Definition sF0 (e : ME J0) : PShape SI := ppt (projT2 e).
Definition Gz (e : ME J0) : GCode@{u1} := up (pGapp (sF0 e) lperr).
Definition J1 : MCtx := mextc J0 Gz.
Definition sF1 (e : ME J1) : PShape SI := sF0 (projT1 e).

Definition Gfib (e : ME J1) (i : gP (up (idxG SI))) : GCode@{u1} := up (pGapp (sF1 e) i).
Definition GC (e : ME J1) (i : gP (up (idxG SI))) : GCode@{u1} :=
  piG (Gfib e i) (upLft _ (onLft (projT2 (sF1 e) i))) (fun _ => Gfib e i).

Definition Jb : MCtx :=
  mexts (mexts J1 (fun _ => up (idxG SI))) (fun e' => Gz (projT1 (projT1 e'))).

Lemma junk_unpack :
  { g : forall e : ME J1, gP (GC e lperr) &
    RS J1 (tunpack (var 0) tbool (lam (tpapp (var 3) (var 1)) (var 0)))
       (fun e => GC e lperr) g }.
Proof.
  eexists.
  refine (RS_unpack _ _ _ _ J1 (var 0) tbool _ (fun _ => up (idxG SI)) (fun _ => lperr)
            (fun e => Gz (projT1 e)) GC (fun e => ppt (projT2 e)) _ _ _).
  - apply RS_var. reflexivity.
  - refine (RS_lam _ _ _ _ Jb _ _
              (fun e => Gfib (projT1 (projT1 e)) (projT2 (projT1 e)))
              (fun e => upLft _ (onLft (projT2 (sF1 (projT1 (projT1 e))) (projT2 (projT1 e)))))
              (fun e _ => Gfib (projT1 (projT1 e)) (projT2 (projT1 e))) _ _ _).
    + refine (RSTy_el _ _ _ _ _ _ _ _).
      refine (RS_papp _ _ _ _ _ (var 3) (var 1) _ _ _ _); apply RS_var; reflexivity.
    + apply RS_var. reflexivity.
Defined.

End Junk.

(** ** [♯]

    [(b♯)_♮] for a crisp [b :: Bool] reads, through the glue of [♯Bool]
    ([sharpG]), as the standard value of [b]'s pack: exactly [b]'s own
    reading, so ♯-β holds judgementally. An ordinary element of [♯A]
    reads as [tt]. *)

Section Sharp.

Variable I : tm.
Variable SI : Type@{u0}.
Variable PS : ParamSI SI.
Variable PO : ParamObs PS.

Notation RMTm := (RMTm I SI PS PO).
Notation RS := (RS I SI PS PO).

Definition GB : GCode@{u1} := up (trivG bool).
Definition S0 : MCtx := mextc C0 (fun _ => GB).
Definition gbS (e : ME S0) : gP GB := ppt (projT2 e).
Definition bS (e : ME S0) : bool := gstd GB (gbS e) (ppv (projT2 e)).

Lemma sharp_beta :
  { v : forall e : ME S0, bool & RMTm S0 (tsel (tsin (var 0))) (fun _ => bool) v } .
Proof.
  eexists.
  refine (RMTm_sel _ _ _ _ S0 (tsin (var 0)) (fun _ => GB) gbS (fun e => ppv (projT2 e)) _).
  refine (RS_sin _ _ _ _ S0 (var 0) (fun _ => GB) gbS _).
  apply RS_var. reflexivity.
Defined.

(** The two readings agree judgementally. *)
Lemma sharp_beta_agrees :
  projT1 sharp_beta = (fun e => bS e).
Proof. reflexivity. Qed.

Lemma b_readback : RMTm S0 (var 0) (fun _ => bool) bS.
Proof. apply RMTm_var. reflexivity. Defined.

(** Junk: [exfalso_{U₀}(⋆)] in shape mode is the error point of the
    universe's glue, the error code [codeLat sFalse _]. Its standard
    type, [∀(f : ⊥). …], has a canonical element. *)
Definition errCode : GCode@{u0} := codeLat sFalse (fun f => match f with end).

Lemma junk_exfalso :
  RS S0 (texfalso (tU L0) (var 0)) (fun _ => GU0) (fun _ => errCode).
Proof. exact (RS_exfalso _ _ _ _ S0 (tU L0) (var 0) (fun _ => GU0) (RSTy_U0 _ _ _ _ _)). Defined.

Definition errCode_elt : gS errCode := fun f => match f with end.

End Sharp.

(** ** Identity types in shape mode

    A crisp path [refl b], for a crisp [b : Bool], read in shape mode at
    the identity glue code and then used ordinarily: its reading is
    [eq_refl] at the ordinary identity type, judgementally. *)
Section CrispId.

Variable I : tm.
Variable SI : Type@{u0}.
Variable PS : ParamSI SI.
Variable PO : ParamObs PS.

Notation RMTm := (RMTm I SI PS PO).
Notation RS := (RS I SI PS PO).

Lemma crisp_refl :
  RS S0 (rfl (var 0)) (fun e => idG GB (gbS e) (gbS e)) (fun e => ids_refl eq_refl).
Proof.
  apply RS_refl. apply RS_var. reflexivity.
Defined.

Lemma crisp_refl_ordinary :
  RMTm S0 (rfl (var 0)) (fun e => bS e = bS e) (fun e => eq_refl).
Proof.
  exact (RMTm_crisp_id _ _ _ _ S0 (rfl (var 0)) (fun _ => GB) gbS gbS
           (fun e => ids_refl eq_refl) (fun _ => stt) (fun e => ppv (projT2 e))
           (fun e => ppv (projT2 e)) crisp_refl).
Defined.

(** A crisp [if] on the crisp boolean, in shape mode: it waits for the
    scrutinee's shape. Used ordinarily, its reading is the ordinary
    [if] on the standard value, judgementally. *)
Definition kif (e : ME S0) (d : lpD (gbS e)) : gP GB :=
  if lpval (gbS e) d then lpnow false else lpnow true.

Lemma crisp_if :
  RS S0 (tif tbool (var 0) tfalse ttrue) (fun _ => GB)
     (fun e => glat GB (lpD (gbS e)) (kif e)).
Proof.
  apply RS_if.
  - apply RS_var. reflexivity.
  - exact (RS_lift _ _ _ _ S0 tfalse (fun _ => GB) (fun _ => upLft _ (trivLft bool)) _ (RMTm_false _ _ _ _ _)).
  - exact (RS_lift _ _ _ _ S0 ttrue (fun _ => GB) (fun _ => upLft _ (trivLft bool)) _ (RMTm_true _ _ _ _ _)).
Defined.

Definition kif_v (e : ME S0) : gV GB (glat GB (lpD (gbS e)) (kif e)) :=
  gVlat GB _ (kif e) (ppv (projT2 e))
    (match lpval (gbS e) (ppv (projT2 e)) as b
           return lpD (if b then lpnow false else lpnow true) with
     | true => stt | false => stt end).

Lemma crisp_if_ordinary :
  RMTm S0 (tif tbool (var 0) tfalse ttrue) (fun _ => bool)
       (fun e => gstd GB _ (kif_v e)).
Proof.
  exact (RMTm_crisp _ _ _ _ S0 _ (fun _ => GB) _ kif_v crisp_if).
Defined.

(** It agrees with the ordinary [if] up to a path, by cases: a commuting
    conversion of [if] with [lpval]. This is the kind of semantic
    equation the coherence lemma supplies. *)
Lemma crisp_if_agrees e :
  gstd GB _ (kif_v e) = (if bS e then false else true).
Proof.
  cbn. unfold kif, bS. cbn.
  destruct (lpval (gbS e) (ppv (projT2 e))); reflexivity.
Qed.
(** Crisp [J] on crisp [refl]: [J]-β in shape mode, judgementally. *)
Lemma crisp_J_beta :
  RS S0 (tJ tbool (var 0) tbool (var 0) (var 0) (rfl (var 0))) (fun _ => GB) gbS.
Proof.
  refine (RS_J _ _ _ _ S0 tbool (var 0) tbool (var 0) (var 0) (rfl (var 0))
            (fun _ => GB) gbS gbS (fun _ _ _ => GB) gbS (fun e => ids_refl eq_refl)
            (fun _ _ g => g) _ _ _ _ _).
  - apply RSTy_bool.
  - apply RS_var. reflexivity.
  - apply RS_var. reflexivity.
  - apply RS_var. reflexivity.
  - exact crisp_refl.
Defined.

(** [♭] in shape mode: [let u♭ := b♭ in u♯_♮]-style round trip keeps the
    shape, and the crisp ordinary reading of [b♭] is [b]'s pack. *)
Lemma crisp_flet :
  RS S0 (tflet tbool tbool (tfint (var 0)) (tsel (tsin (var 0)))) (fun _ => GB) gbS.
Proof.
  refine (RS_flet _ _ _ _ S0 tbool tbool (tfint (var 0)) (tsel (tsin (var 0)))
            (fun _ => GB) (fun _ _ => GB) gbS (fun e' => projT2 e') _ _).
  - apply RS_fint. apply RS_var. reflexivity.
  - apply RS_sel. apply RS_sin. apply RS_var. reflexivity.
Defined.

Lemma crisp_fint_ordinary :
  RMTm S0 (tfint (var 0)) (fun _ => Pk GB) (fun e => mkPk (gbS e) (ppv (projT2 e))).
Proof.
  exact (RMTm_crisp _ _ _ _ S0 (tfint (var 0)) (fun _ => flatG GB) gbS (fun e => ppv (projT2 e))
           (RS_fint _ _ _ _ S0 (var 0) (fun _ => GB) gbS
              (RS_var _ _ _ _ S0 0 (fun _ => GB) gbS eq_refl))).
Defined.

(** Crisp [H] on crisp [refl] in [○Bool]: [H]-β in shape mode,
    judgementally. *)
Lemma crisp_H_beta :
  RS S0 (tH tbool tbool (var 0) (var 0) (var 0) (rfl (tbox (var 0)))) (fun _ => GB) gbS.
Proof.
  refine (RS_H _ _ _ _ S0 tbool tbool (var 0) (var 0) (var 0) (rfl (tbox (var 0)))
            (fun _ => GB) gbS gbS (fun _ _ _ => GB) gbS (fun e => iop_refl eq_refl)
            _ _ _ _ _ _).
  - apply RSTy_bool.
  - apply RS_var. reflexivity.
  - apply RS_var. reflexivity.
  - apply RSTy_bool.
  - apply RS_var. reflexivity.
  - apply RS_reflop. apply RS_box. apply RS_var. reflexivity.
Defined.

(** Erasure in shape mode: [coe] and instances keep their argument's
    shape. *)
Lemma crisp_coe_inst (P q a : tm) :
  RS S0 (tinst (tcoe P q (var 0)) a) (fun _ => GB) gbS.
Proof. apply RS_inst, RS_coe, RS_var. reflexivity. Defined.
End CrispId.
