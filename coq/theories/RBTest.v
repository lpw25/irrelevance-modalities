(** * Readback experiment: test cases

    Derivations of the relation of [RBMod.v] for the configurations of
    [notes/two-step.md] E46–E48. Each is a readback of a concrete normal
    form, at the expected reading of its type. *)

From IGTT Require Import RBSyn RBRel RBMod.

Section Tests.

Variable I : tm.
Variable SI : Type@{u0}.
Variable PS : ParamSI SI.
Variable PO : ParamObs PS.

Notation RMTm := (RMTm I SI PS PO).
Notation RMTy := (RMTy I SI PS PO).
Notation RS := (RS I SI PS PO).
Notation RSTy := (RSTy I SI PS PO).

Definition C0 : MCtx := {| ME := unit; MV := fun _ => None; MVc := fun _ => None |}.

(** ** E46: H between crisp functions out of [Param(I)], motive [El(y V₀)]

    Context:
    - [V₀ : Param(I)], ordinary (index 4 below);
    - [u, u′ :: Param(I) → U₀], crisp (indices 3 and 2);
    - [q : Id(♭○(Param(I) → U₀), (box u)♭, (box u′)♭)] (index 1);
    - [d : El(u V₀)] (index 0).

    Term: [H(y p. El(y V₀), d, u, u′, q) : El(u′ V₀)].

    E46 found no reading of this term with a standard reading of
    [Param(I)] that forgets shapes: [y V₀] needs a total action of every
    pack on [⟦Param(I)⟧]. With the observational reading (E48(b)), [y V₀]
    is [V₀]'s observation of [y]'s shape function, a function of the
    pack, and [J] over packs transports it. *)

Definition FG : GCode@{u1} := funGobs PS PO.
Definition AF : tm := pi (tparam I) (tU L0).

Definition C1 : MCtx := mext C0 (fun _ => pR PS).
Definition C2 : MCtx := mextc C1 (fun _ => FG).
Definition C3 : MCtx := mextc C2 (fun _ => FG).

Definition gu (e : ME C3) : gP FG := ppt (projT2 (projT1 e)).
Definition gu' (e : ME C3) : gP FG := ppt (projT2 e).
Definition V0 (e : ME C3) : pR PS := projT2 (projT1 (projT1 e)).

Definition C4 : MCtx :=
  mext C3 (fun e => mkPk (V := U1) (gu e) stt = mkPk (V := U1) (gu' e) stt).
Definition C5 : MCtx :=
  mext C4 (fun e => gS (pobs PO (V0 (projT1 e)) (gu (projT1 e)))).

Definition e3 (e : ME C5) : ME C3 := projT1 (projT1 e).

(** The motive, read in the motive context of [H]. *)
Definition HC : MCtx := Hctx C5 (fun _ => FG) (fun e => gu (e3 e)).

Definition motiveT (e : ME HC) : Type@{ut} :=
  El L0 (gS (pobs PO (V0 (e3 (projT1 (projT1 e)))) (ppt (projT2 (projT1 e))))).

Lemma motive_rd : RMTy HC (app (var 1) (var 6)) motiveT.
Proof.
  unfold motiveT.
  refine (RMTy_el _ _ _ _ HC L0 _ _ _).
  refine (RMTm_oapp _ _ _ _ HC (var 1) (var 6)
            (fun e => ppt (projT2 (projT1 e)))
            (fun e => V0 (e3 (projT1 (projT1 e)))) _ _).
  - apply RS_var. reflexivity.
  - apply RMTm_var. reflexivity.
Defined.

Definition Hterm : tm := tH AF (app (var 1) (var 6)) (var 0) (var 3) (var 2) (var 1).

Lemma E46_readback :
  RMTm C5 Hterm
       (fun e => gS (pobs PO (V0 (e3 e)) (gu' (e3 e))))
       (fun e => Hsem (V := gV FG) (gu (e3 e)) (ppv (projT2 (projT1 (e3 e))))
                      (fun y q => motiveT (existT _ (existT _ e y) q))
                      (projT2 e) (gu' (e3 e)) (ppv (projT2 (e3 e))) (projT2 (projT1 e))).
Proof.
  refine (RMTm_H _ _ _ _ C5 AF (app (var 1) (var 6)) (var 0) (var 3) (var 2) (var 1)
            (fun _ => FG) (fun e => gu (e3 e)) (fun e => gu' (e3 e))
            (fun e => ppv (projT2 (projT1 (e3 e)))) (fun e => ppv (projT2 (e3 e)))
            motiveT (fun e => projT2 e) (fun e => projT2 (projT1 e)) _ _ _ _ _ _).
  - apply RSTy_paramU.
  - apply RS_var. reflexivity.
  - apply RS_var. reflexivity.
  - exact motive_rd.
  - apply RMTm_var. reflexivity.
  - apply RMTm_var. reflexivity.
Defined.

End Tests.

Section Joint.

Variable I : tm.
(** The index type is closed. *)
Hypothesis I_closed : forall s, subst s I = I.
Variable SI : Type@{u0}.
Variable PS : ParamSI SI.
Variable PO : ParamObs PS.

Notation RMTm := (RMTm I SI PS PO).
Notation RS := (RS I SI PS PO).

(** ** E48(c): a joint observation

    Context: [V, W : Param(I)] ordinary (indices 2 and 1), and
    [u :: Param(I) → U₀] crisp (index 0). Term:
    [u (plam i. V·i → W·i) : U₀].

    Shape points of [Param(I)] are shape-constant (one common shape type),
    so the family [i ↦ V·i → W·i] needs a common shape. That comes from
    the shape points of [V] and [W]. Both values are observed *outside*
    the family ([RS_obs] at the top, nested), so inside it both are
    shape variables, and the compound family is built from their common
    shapes ([arrowOn]). Observations return glue codes, so they nest. *)

Definition D0 : MCtx := mext (mext C0 (fun _ => pR PS)) (fun _ => pR PS).
Definition D1 : MCtx := mextc D0 (fun _ => funGobs PS PO).

Definition joint : tm :=
  app (var 0) (tplam I (pi (tpapp (var 3) (var 0)) (tpapp (var 3) (var 1)))).

(** [joint] with [V] abstracted to a shape variable. *)
Definition t0 : tm :=
  app (var 1) (tplam I (pi (tpapp (var 1) (var 0)) (tpapp (var 4) (var 1)))).
(** ... and then [W]. *)
Definition t00 : tm :=
  app (var 2) (tplam I (pi (tpapp (var 2) (var 0)) (tpapp (var 2) (var 1)))).

Lemma joint_eq : inst1 t0 (var 2) = joint.
Proof. unfold inst1, t0, joint. cbn [subst]. rewrite I_closed. reflexivity. Qed.

Lemma t0_eq : inst1 t00 (var 2) = t0.
Proof. unfold inst1, t00, t0. cbn [subst]. rewrite I_closed. reflexivity. Qed.

Definition D3 : MCtx := mexts (mexts D1 (fun _ => pG PS)) (fun _ => pG PS).
Definition sW (e : ME D3) : PShape SI := projT2 e.
Definition sV (e : ME D3) : PShape SI := projT2 (projT1 e).
Definition gu3 (e : ME D3) : PShape SI -> GCode@{u0} := ppt (projT2 (projT1 (projT1 e))).

Lemma t00_readback :
  RS D3 t00 (fun _ => GU0)
     (fun e => gu3 e (existT (fun P0 : Type@{u0} => SI -> GOn P0)
                             (projT1 (sV e) -> projT1 (sW e))
                             (fun i => arrowOn (projT2 (sV e) i) (projT2 (sW e) i)))).
Proof.
  refine (RS_oapp _ _ _ _ D3 (var 2) _ _ _ _ _).
  - apply RS_var. reflexivity.
  - refine (RS_plam _ _ _ _ D3 _ (fun e => projT1 (sV e) -> projT1 (sW e))
              (fun e i => arrowOn (projT2 (sV e) i) (projT2 (sW e) i)) _).
    pose (D4 := mextsv D3 (fun _ => up (trivG SI)) (fun _ _ => stt)).
    refine (RS_picode _ _ _ _ D4 _ _ (fun e : ME D4 => pGapp (sV (projT1 e)) (projT2 e))
              (fun e : ME D4 => onLft (projT2 (sV (projT1 e)) (projT2 e)))
              (fun e : ME (mexts D4 (fun e => up (pGapp (sV (projT1 e)) (projT2 e)))) =>
                 pGapp (sW (projT1 (projT1 e))) (projT2 (projT1 e))) _ _).
    + refine (RS_papp _ _ _ _ _ (var 2) (var 0) _ _ _ _).
      * apply RS_var. reflexivity.
      * apply RMTm_var. reflexivity.
    + refine (RS_papp _ _ _ _ _ (var 2) (var 1) _ _ _ _).
      * apply RS_var. reflexivity.
      * apply RMTm_var. reflexivity.
Defined.

Lemma joint_readback :
  { g : forall e : ME D1, gP GU0 & RS D1 joint (fun _ => GU0) g }.
Proof.
  rewrite <- joint_eq.
  eexists.
  refine (RS_obs _ _ _ _ D1 t0 (var 2) _ _ _ _); [| apply RMTm_var; reflexivity].
  rewrite <- t0_eq.
  refine (RS_obs _ _ _ _ _ t00 (var 2) _ _ _ _); [| apply RMTm_var; reflexivity].
  exact t00_readback.
Defined.

End Joint.

Section JH.

Variable I : tm.
Variable SI : Type@{u0}.
Variable PS : ParamSI SI.
Variable PO : ParamObs PS.

Notation RMTm := (RMTm I SI PS PO).
Notation RMTy := (RMTy I SI PS PO).
Notation RS := (RS I SI PS PO).

(** ** E47.4 / E48(a): J along a hypothesis path in U₀, base read crisply

    Context:
    - [q : Π(X : U₁). X → U₀], a hypothesis (index 5);
    - [X :: U₀], crisp, with an arbitrary glue code (index 4);
    - [F′ :: U₀ → Param(I)], crisp (index 3);
    - [B : U₀] and [p : Id(U₀, X, B)], for instance from a hypothesis
      (indices 2 and 1);
    - [d : El(q ⌜Param I⌝ (F′ X))] (index 0), whose type reads [F′ X]
      *crisply*, at [X]'s own glue code. That is how an [H] at the crisp
      endpoint [F′ X] would type it.

    Term: [J(U₀, X, Y p. El(q ⌜Param I⌝ (F′ Y)), d, B, p)].

    With [Y] lifted canonically, the motive at [X] reads [F′ X] at
    [trivG (std X)], not at [X]'s glue code, and the base does not fit.
    E48(a): read the motive's [Y] as [X]'s glue code transported along
    the motive's path ([relabel], through [RS_code]). At [refl] that is
    [X]'s glue code itself, so the base fits judgementally. *)

Definition relabel (G : GCode@{u0}) (Y : Type@{u0}) (h : gS G = Y) :
    {G' : GCode@{u0} & gS G' = Y} :=
  match h in _ = Y return {G' : GCode@{u0} & gS G' = Y} with
  | eq_refl => existT _ G eq_refl
  end.

Definition FGl : GCode@{u1} := piG GU0 LftU0 (fun _ => pG PS).

Definition E0 : MCtx := mext C0 (fun _ => forall X : Type@{u1}, X -> Type@{u0}).
Definition E1 : MCtx := mextc E0 (fun _ => GU0).
Definition E2 : MCtx := mextc E1 (fun _ => FGl).
Definition E3 : MCtx := mext E2 (fun _ => Type@{u0}).

Definition qv (e : ME E3) : forall X : Type@{u1}, X -> Type@{u0} :=
  projT2 (projT1 (projT1 (projT1 e))).
Definition gX (e : ME E3) : GCode@{u0} := ppt (projT2 (projT1 (projT1 e))).
Definition gF (e : ME E3) : GCode@{u0} -> PShape SI := ppt (projT2 (projT1 e)).
Definition vB (e : ME E3) : Type@{u0} := projT2 e.
(** [F′]'s pack is valid, so its value at any code is a valid shape. *)
Definition vgF (e : ME E3) (X : GCode@{u0}) : pV PS (gF e X) :=
  ppv (projT2 (projT1 e)) X stt.

Definition E4 : MCtx := mext E3 (fun e => gS (gX e) = vB e).
Definition E5 : MCtx :=
  mext E4 (fun e => qv (projT1 e) (pR PS) (pstd PS (gF (projT1 e) (gX (projT1 e))) (vgF (projT1 e) (gX (projT1 e))))).

Definition e3' (e : ME E5) : ME E3 := projT1 (projT1 e).

(** The motive context: [Y : U₀] and [p′ : Id(U₀, X, Y)]. *)
Definition MC : MCtx :=
  mext (mext E5 (fun _ => Ulv L0)) (fun e' => gS (gX (e3' (projT1 e'))) = projT2 e').

Definition eM (e : ME MC) : ME E3 := e3' (projT1 (projT1 e)).
Definition ΛM (e : ME MC) : {G' : GCode@{u0} & gS G' = projT2 (projT1 e)} :=
  relabel (gX (eM e)) (projT2 (projT1 e)) (projT2 e).

Definition SCJ (e : ME MC) : Type@{ut} :=
  El L0 (qv (eM e) (pR PS) (pstd PS (gF (eM e) (projT1 (ΛM e))) (vgF (eM e) (projT1 (ΛM e))))).

Definition Mterm : tm := app (app (var 7) (tparam I)) (app (var 5) (var 1)).

Lemma motive_JH : RMTy MC Mterm SCJ.
Proof.
  unfold SCJ, Mterm.
  refine (RMTy_el _ _ _ _ MC L0 _ _ _).
  refine (RMTm_app _ _ _ _ MC (app (var 7) (tparam I)) (app (var 5) (var 1))
            (fun _ => pR PS) (fun e' => Type@{u0})
            (fun e => qv (eM e) (pR PS))
            (fun e => pstd PS (gF (eM e) (projT1 (ΛM e))) (vgF (eM e) (projT1 (ΛM e)))) _ _).
  - refine (RMTm_app _ _ _ _ MC (var 7) (tparam I)
              (fun _ => Type@{u1}) (fun e' => projT2 e' -> Type@{u0})
              (fun e => qv (eM e)) (fun _ => pR PS) _ _).
    + apply RMTm_var. reflexivity.
    + apply RMTm_paramcode.
  - refine (RMTm_crisp _ _ _ _ MC (app (var 5) (var 1)) (fun _ => pG PS)
              (fun e => gF (eM e) (projT1 (ΛM e))) (fun e => vgF (eM e) (projT1 (ΛM e))) _).
    refine (RS_app _ _ _ _ MC (var 5) (var 1) (fun _ => GU0) (fun _ => LftU0)
              (fun _ _ => pG PS) (fun e => gF (eM e)) (fun e => projT1 (ΛM e)) _ _).
    + apply RS_var. reflexivity.
    + refine (RS_code _ _ _ _ MC (var 1) (fun e => projT2 (projT1 e))
                (fun e => projT1 (ΛM e)) (fun e => projT2 (ΛM e)) _).
      apply RMTm_var. reflexivity.
Defined.

Definition Jterm : tm := tJ (tU L0) (var 4) Mterm (var 0) (var 2) (var 1).

Lemma JH_readback :
  { v : forall e : ME E5,
          El L0 (qv (e3' e) (pR PS)
                   (pstd PS (gF (e3' e) (projT1 (relabel (gX (e3' e)) (vB (e3' e))
                                                         (projT2 (projT1 e)))))
                         (vgF (e3' e) _))) &
    RMTm E5 Jterm _ v }.
Proof.
  eexists.
  refine (RMTm_J _ _ _ _ E5 (tU L0) (var 4) Mterm (var 0) (var 2) (var 1)
            (fun _ => Ulv L0) (fun e => gS (gX (e3' e))) SCJ
            (fun e => projT2 e) (fun e => vB (e3' e)) (fun e => projT2 (projT1 e))
            _ _ motive_JH _ _ _).
  - apply RMTy_U.
  - apply RMTm_var. reflexivity.
  - (* the base: its crisp reading of [F′ X] is the motive at [refl] *)
    apply RMTm_var. reflexivity.
  - apply RMTm_var. reflexivity.
  - apply RMTm_var. reflexivity.
Defined.

End JH.

Section MultiSource.

Variable I : tm.
Variable SI : Type@{u0}.

Notation PS := (contSI SI).
Notation PO := (contObs SI).
Notation RMTm := (RMTm I SI PS PO).
Notation RMTy := (RMTy I SI PS PO).
Notation RS := (RS I SI PS PO).

(** ** E49: J along paths in [Param(I)], with the continuation stand-in

    Context:
    - [F :: Param(I) → U₀], crisp (index 4);
    - [V :: Param(I)], crisp (index 3);
    - [W : Param(I)], ordinary (index 2);
    - [p : Id(Param(I), V, W)] (index 1);
    - [d : El(F V)] (index 0), typed with the *crisp* reading of [F V].

    Term: [J(Param(I), V, Y p. El(F Y), d, W, p)].

    The motive reads [F Y] by observation, [Y]'s continuation applied to
    [F]'s shape function. At [Y := V] the continuation is evaluation at
    [V]'s shape point, so the motive at [refl] *is* the crisp reading,
    judgementally. No relabelling is needed. A second [J] into [W] from
    another crisp source reads [F W] the same way, so several sources
    do not conflict. *)

Definition G0 : MCtx := mextc C0 (fun _ => funGobs PS PO).
Definition G1 : MCtx := mextc G0 (fun _ => pG PS).
Definition G2 : MCtx := mext G1 (fun _ => pR PS).

Definition fF (e : ME G2) : PShape SI -> GCode@{u0} := ppt (projT2 (projT1 (projT1 e))).
Definition sVm (e : ME G2) : PShape SI := ppt (projT2 (projT1 e)).
Definition vW (e : ME G2) : pR PS := projT2 e.

Definition G3 : MCtx := mext G2 (fun e => pstd PS (sVm e) stt = vW e).
Definition G4 : MCtx := mext G3 (fun e => gS (fF (projT1 e) (sVm (projT1 e)))).

Definition g2 (e : ME G4) : ME G2 := projT1 (projT1 e).

Definition MCP : MCtx :=
  mext (mext G4 (fun _ => pR PS)) (fun e' => pstd PS (sVm (g2 (projT1 e'))) stt = projT2 e').

Definition SCP (e : ME MCP) : Type@{ut} :=
  El L0 (gS (pobs PO (projT2 (projT1 e)) (fF (g2 (projT1 (projT1 e)))))).

Lemma motive_P : RMTy MCP (app (var 6) (var 1)) SCP.
Proof.
  refine (RMTy_el _ _ _ _ MCP L0 _ _ _).
  refine (RMTm_oapp _ _ _ _ MCP (var 6) (var 1)
            (fun e => fF (g2 (projT1 (projT1 e)))) (fun e => projT2 (projT1 e)) _ _).
  - apply RS_var. reflexivity.
  - apply RMTm_var. reflexivity.
Defined.

Lemma JP_readback :
  { v : forall e : ME G4, El L0 (gS (pobs PO (vW (g2 e)) (fF (g2 e)))) &
    RMTm G4 (tJ (tparam I) (var 3) (app (var 6) (var 1)) (var 0) (var 2) (var 1)) _ v }.
Proof.
  eexists.
  refine (RMTm_J _ _ _ _ G4 (tparam I) (var 3) (app (var 6) (var 1)) (var 0) (var 2) (var 1)
            (fun _ => pR PS) (fun e => pstd PS (sVm (g2 e)) stt) SCP
            (fun e => projT2 e) (fun e => vW (g2 e)) (fun e => projT2 (projT1 e))
            _ _ motive_P _ _ _).
  - apply RMTy_param.
  - (* the crisp [V], used ordinarily *)
    refine (RMTm_crisp _ _ _ _ G4 (var 3) (fun _ => pG PS) (fun e => sVm (g2 e)) (fun _ => stt) _).
    apply RS_var. reflexivity.
  - (* the base: its crisp reading is the motive at [refl] *)
    apply RMTm_var. reflexivity.
  - apply RMTm_var. reflexivity.
  - apply RMTm_var. reflexivity.
Defined.

End MultiSource.
