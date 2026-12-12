(** * Reedy funext [Λ^k], generated uniformly in [k]

    [notes/tower.md] §14.4 (the construction of §11.3, simplified). For a
    family [B : A → Type] and [Fn := Π a. B a], with every face given by
    the standard face of its dimension:
    - [EvQ^d] ([evqT], [evqB]): for a boundary [c] of a [d]-cube in [Fn],
      a quasi-inverse between [d]-cells in [Fn] over [c] and pointwise
      [d]-cells [Π a. Fill_(B a)(Ev c a)]. Here [Ev_t c a] is the forward
      map of [EvQ] at the face [t]. It is built by [J] on the vertical tube
      ([go2]), then [ap] of [EvQ^(d-1)] composed with funext:
      [EvQ^d := J-tube (comp_qinv (ap_qinv EvQ^(d-1) c_bot c_top) happly_qinv)].
    - [Λ^d] ([lamT], [lamB]): pointwise cells [H_t] for all faces [t]
      (functions at vertices) give
      [Λ^d H := bwd EvQ^d (λa. Tr^d (B a) (H a, Ev Λ a, η a; H_s a))].
      The input is transported along the tube whose bottom is [H a], whose
      top is [Ev(Λ) a], and whose vertical cells are the [η] of the faces.
      Its boundary is *judgementally* [Λ] of the faces, by construction.
    - [η^d] ([etaT], [etaB]): the vertical cell of that tube at the top
      face, [η^d H a := (happ (sec EvQ^d K) a)^-1]. Its type is the Reedy
      [(d+1)]-cell from [H_s a] to [Ev(Λ^d H) a] over the [η] of the faces.

    Only [J], funext, and the three generic lemmas of [TowerQinv.v] are
    used. [Λ^1] is [functional_extensionality_dep_good] up to [η]-conversion. *)

From Coq Require Import List Arith String.
Import ListNotations.
From IGTT Require Import RDNamed TowerFill TowerFund.
Open Scope string_scope.

Definition FnN : nm := Pi "a" (V "A") (App (V "B") (V "a")).
Definition BaN : nm := App (V "B") (V "a").

Definition evqNm (d : nat) : nm := V ("EvQ" ++ dstr d).
Definition lamNm (d : nat) : nm := V ("Lam" ++ dstr d).
Definition etaNm (d : nat) : nm := V ("Eta" ++ dstr d).

(** The proper faces of the standard [d]-cube, in generation order. *)
Definition properFaces (d : nat) : list face := removelast (faces d).

(** [Ev_t c a]: pointwise evaluation of the cell at face [t]. *)
Definition evc (c : face -> nm) (a : nm) (t : face) : nm :=
  match dimf t with
  | 0 => App (c t) a
  | j => apps (V "fwd") [apps (evqNm j) (map (fun s => c (embed t s)) (properFaces j)); c t; a]
  end.

(** ** [EvQ^d] *)

Definition evqGoal (d : nat) : nm :=
  apps (V "qinv") [fillTy FnN cV (stars d); Pi "a" (V "A") (fillTy BaN (evc cV (V "a")) (stars d))].

Definition evqTyp (x : string) : nm := fillTy FnN cV (faceOf x).

Definition evqT (d : nat) : nm := pisS evqTyp (map cN (properFaces d)) (evqGoal d).

Definition evqFinal (d : nat) : nm :=
  match d with
  | 0 | 1 => apps (V "happly_qinv") [cV [Some false]; cV [Some true]]
  | S d' => apps (V "comp_qinv")
              [apps (V "ap_qinv") [apps (evqNm d') (map (fun s => cV (app s [Some false])) (properFaces d'));
                                   cV (cbot d); cV (ctop d)];
               apps (V "happly_qinv") [V "_"; V "_"]]
  end.

Definition evqR (d : nat) : list string := map cN (app (tele d) [ctop d]).

Definition evqB (d : nat) : nm :=
  lamsS (map cN (properFaces d))
    (go2 evqTyp (fun x => isVertS (faceOf x)) jEndp (evqGoal d) (evqFinal d)
         (S (List.length (evqR d))) [] (evqR d)).

(** ** [Λ^d] and [η^d] *)

Definition hN (t : face) : string := "h" ++ fstr t.

Definition hTyp (x : string) : nm :=
  Pi "a" (V "A") (fillTy BaN (fun t => App (V (hN t)) (V "a")) (faceOf x)).

Definition lamCell (t : face) : nm :=
  match dimf t with
  | 0 => V (hN t)
  | j => apps (lamNm j) (map (fun s => V (hN (embed t s))) (faces j))
  end.

Definition etaCell (t : face) (a : nm) : nm :=
  match dimf t with
  | 0 => Refl
  | j => App (apps (etaNm j) (map (fun s => V (hN (embed t s))) (faces j))) a
  end.

(** The tube cube over the [(d+1)]-cube [(t, ε)]: [H a] at the bottom,
    [Ev(Λ) a] at the top, [η a] vertically. *)
Definition tubeCell (u : face) : nm :=
  match lastc u with
  | Some false => App (V (hN (initF u))) (V "a")
  | Some true => evc lamCell (V "a") (initF u)
  | None => etaCell (initF u) (V "a")
  end.

Definition evqApp (d : nat) : nm := apps (evqNm d) (map lamCell (properFaces d)).

Definition Kterm (d : nat) : nm := Lam "a" (apps (trNm d) (BaN :: map tubeCell (trArgs (S d)))).

Definition lamT (d : nat) : nm := pisS hTyp (map hN (faces d)) (fillTy FnN lamCell (stars d)).
Definition lamB (d : nat) : nm := lamsS (map hN (faces d)) (apps (V "bwd") [evqApp d; Kterm d]).

Definition etaT (d : nat) : nm :=
  pisS hTyp (map hN (faces d)) (Pi "a" (V "A") (fillTy BaN tubeCell (app (stars d) [None]))).
Definition etaB (d : nat) : nm :=
  lamsS (map hN (faces d))
    (Lam "a" (App (V "eq_sym") (apps (V "happ") [apps (V "sec") [evqApp d; Kterm d]; V "a"]))).

(** ** The generated file *)

Definition lam_file (kmax : nat) : list string :=
  [ "Set Universe Polymorphism."; NL;
    "From Coq Require Import FunctionalExtensionality."; NL;
    "From IGTT Require Import TowerQinv."; NL; NL;
    "Section Lam."; NL; "Variable A : Type. Variable B : A -> Type."; NL; NL ]
  ++ fold_right (fun d acc =>
       defn ("Tr" ++ dstr d) (trT 0 trName d) (trB trName d)
      (defn ("EvQ" ++ dstr d) (evqT d) (evqB d)
      (defn ("Lam" ++ dstr d) (lamT d) (lamB d)
      (defn ("Eta" ++ dstr d) (etaT d) (etaB d) acc))))
     [ "(** [Λ^1] is funext. *)"; NL;
       "Definition Lam1_fe (h0 h1 : forall a, B a) (hx : forall a, h0 a = h1 a) :"; NL;
       "  Lam1 h0 h1 hx = functional_extensionality_dep_good h0 h1 hx := eq_refl."; NL; NL;
       "End Lam."; NL ]
     (seq 1 kmax).
