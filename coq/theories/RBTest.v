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

Definition C1 : MCtx := mext C0 (fun _ => pR SI PS).
Definition C2 : MCtx := mextc C1 (fun _ => FG).
Definition C3 : MCtx := mextc C2 (fun _ => FG).

Definition gu (e : ME C3) : gP FG := ppt (projT2 (projT1 e)).
Definition gu' (e : ME C3) : gP FG := ppt (projT2 e).
Definition V0 (e : ME C3) : pR SI PS := projT2 (projT1 (projT1 e)).

Definition C4 : MCtx :=
  mext C3 (fun e => mkPk (V := U1) (gu e) stt = mkPk (V := U1) (gu' e) stt).
Definition C5 : MCtx :=
  mext C4 (fun e => gS (pobs PS PO (V0 (projT1 e)) (gu (projT1 e)))).

Definition e3 (e : ME C5) : ME C3 := projT1 (projT1 e).

(** The motive, read in the motive context of [H]. *)
Definition HC : MCtx := Hctx C5 (fun _ => FG) (fun e => gu (e3 e)).

Definition motiveT (e : ME HC) : Type@{ut} :=
  El L0 (gS (pobs PS PO (V0 (e3 (projT1 (projT1 e)))) (ppt (projT2 (projT1 e))))).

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
       (fun e => gS (pobs PS PO (V0 (e3 e)) (gu' (e3 e))))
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
