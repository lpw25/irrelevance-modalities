(** * The fundamental lemma of the tower, generated over a fragment

    [notes/tower.md] §12. This file extends the generator of
    [TowerFill.v] (next steps 1 and 5 of §10).

    **Generic combinators** (§12.1). Each is one meta-level program,
    uniform in the dimension, producing named [N]-syntax.
    - [fillTy B c f] is the cell type at face [f] of a cube in a fixed
      type [B].
    - [fillO u c f] is the cell type at face [f] of a cube of terms lying
      over a cube [u] of [U]-cells (the transport presentation).
    - [TrO^d] transports a term cell along a vertical tube of [U]-cells
      and term cells.
    - [COE^m] is the switch transfer: it carries an [m]-cube of terms
      over the bottom face of an [(m+1)]-cube in [U] to its top face.
      The faces of the output are [COE] of lower dimension (Reedy).
    - Since §14.1 both are instances of [CP^(d+1)] at [B := U]: contract
      the whole [U]-cube, then apply [Tr^d] at [u_{0…0}] (for [TrO]) or
      project (for [COE]). So the only contraction primitives are [CP]
      and [Tr].
    - [JR] is the relational [J]. It contracts the free [(y,q)]-tube of a
      [J] whose corners may have *different* domain annotations and
      motives, and the motive's relation is a structural family on all
      corners.
    All are built by the single contraction routine [go2]: [J] on the
    J-cells, in telescope order.

    **The fundamental lemma** [fund] (§12.2) is a meta-level function
    from a cube of normal forms (corner → term) and a face to the cell
    at that face. [relTy] is the relation type at a face, given the cells
    of the face's proper faces. The fragment has:
    - [U] and [El] of neutral codes, where a neutral code is a variable
      or a code-valued [J];
    - [Π] with a prop domain;
    - [Σ] with a prop second component;
    - [Id], [refl] and [J] (with domain annotation);
    - prop codes: [⊤], prop variables, and the prop former [SSq];
    - switches.
    The context is degenerate in every direction, as in the readback:
    all corners live in one context. So context variables have [refl]
    as their higher cells. Binders (the [y], [q] of [J], and proof
    binders) get free cells.

    The generated instances are checked shallowly ([TowerFundGen.v]).
    They include the reviewer's example ([notes/cone-coherence.md] §6):
    corners whose [J] domain annotations [Σk:X. El P_ε] differ in props.
    The switch example [E3] needs identity extension as data
    ([notes/tower.md] §12.3): the relational [J] on a cube degenerate in
    one direction is not judgementally degenerate. [ieCell] generates
    [IdExt] by [J] on the root path variable of the code's principal
    chain, generalizing its endpoint (any term), with base case [IdExt]
    of the [J]-[β]-reduced code (§14.2). [zCell] carries the context
    variable [z]'s degenerate cube along it with [COE]. [E3] and [E4]
    (non-variable endpoint) are accepted at [k ≤ 1], and at [k = 2] with
    [TrO^3] (§14). [e3_1D_file] records the failed alternative, case (D)
    for code-valued [J]s.

    Context variables of [Id]-type are degenerate in directions that are
    not last (the [e]-direction of [⟦Id⟧] is appended), so their
    degenerate cells are [J] on the variable, not [refl] ([degIdC]).

    [sigmaBound]/[sigmaRefl] (§14.3) state the substitution cells [σ^k]
    as equations, checked by [eq_refl]. *)

From Coq Require Import List Arith Lia String Ascii Bool.
Import ListNotations.
From IGTT Require Import TSyntax RDNamed TowerFill.
Open Scope string_scope.

(** ** Generic contraction over named cells *)

(** [let x := a in b], as a β-redex whose binder is tagged; printed as a
    Coq [let] (§12.5, sharing of substituted sources). *)
Definition LetN (x : string) (a b : nm) : nm := App (Lam ("let:" ++ x) b) a.

Section Go2.
Variable typ : string -> nm.
Variable isJ : string -> bool.
Variable endp : string -> string.
Variable goal final : nm.

Fixpoint split_s (g : string) (l : list string) : list string * list string :=
  match l with
  | [] => ([], [])
  | h :: l => if String.eqb h g then ([], l) else let (a, b) := split_s g l in (h :: a, b)
  end.

Definition pis2 (s : list (string * nm)) (l : list string) (body : nm) : nm :=
  fold_right (fun x b => Pi x (substs s (typ x)) b) body l.

(** In the d-branch the source of the J-cell is bound once by a [let]
    and referenced by name. The J-cell itself becomes [refl] at its source, printed
    with its type ([@eq_refl _ a]): a bare [refl] could not be the
    scrutinee of a [match] in the printed Coq. *)
Fixpoint go2 (n : nat) (s : list (string * nm)) (R : list string) : nm :=
  match n with 0 => final | S n =>
  match find isJ R with
  | None => final
  | Some f =>
      let g := endp f in
      let (pre, rest) := split_s g R in
      let (mid, post) := split_s f rest in
      let a := srcOf (substs s (typ f)) in
      let gen := app mid post in
      let sv := "s_" ++ g in
      apps (J g f (pis2 s gen (substs s goal))
              (fold_right Lam (LetN sv a (go2 n (app s [(g, V sv); (f, App (V "@eq_refl _") (V sv))]) (app pre gen))) gen)
              (V f))
           (map V gen)
  end end.
End Go2.

(** Ascription, printed as [(t : T)]; the same shape as [RDACheck.Asc]. *)
Definition AscN (T t : nm) : nm := App (App (Lam "T" (Lam "x" (V "x"))) T) t.

Definition lamsS (l : list string) (b : nm) : nm := fold_right Lam b l.
Definition pisS (typ : string -> nm) (l : list string) (b : nm) : nm := fold_right (fun x b => Pi x (typ x) b) b l.

(** ** Reedy cell types *)

Definition dimS (f : face) : nat := dimf f.
Definition initF (f : face) : face := removelast f.

(** [coe u x], with [refl] computed away at generation time (a literal
    [refl] cannot be a [match] scrutinee in the printed Coq). *)
Definition coeN (u x : nm) : nm :=
  match u with Refl => x | _ => J "Ycoe" "qcoe" (V "Ycoe") x u end.

Definition trNm (d : nat) : nm := V ("Tr" ++ dstr d).
Definition trONm (d : nat) : nm := V ("TrO" ++ dstr d).
Definition coeNm (d : nat) : nm := V ("COE" ++ dstr d).

Section Fills.
Variable B : nm.
Variable u c : face -> nm.

Fixpoint fillTy_ (n : nat) (f : face) : nm :=
  match n with 0 => B | S n =>
  match lastStar f with
  | None => B
  | Some j =>
      let top := setAt f j (Some true) in
      let bot := setAt f j (Some false) in
      match dimf f with
      | 1 => Id (fillTy_ n top) (c bot) (c top)
      | m => Id (fillTy_ n top) (apps (trNm (m - 1) @@ B) (map (fun s => c (embed f s)) (trArgs m))) (c top)
      end
  end end.
Definition fillTy (f : face) : nm := fillTy_ (S (List.length f)) f.

Fixpoint fillO_ (n : nat) (f : face) : nm :=
  match n with 0 => u f | S n =>
  match lastStar f with
  | None => u f
  | Some j =>
      let top := setAt f j (Some true) in
      let bot := setAt f j (Some false) in
      match dimf f with
      | 1 => Id (fillO_ n top) (coeN (u f) (c bot)) (c top)
      | m => Id (fillO_ n top)
               (apps (trONm (m - 1)) (app (map (fun s => u (embed f s)) (faces m))
                                          (map (fun s => c (embed f s)) (trArgs m))))
               (c top)
      end
  end end.
Definition fillO (f : face) : nm := fillO_ (S (List.length f)) f.
End Fills.

Definition TypeNm : nm := Srt (TU 0).
Definition uN (s : face) : string := "u" ++ fstr s.
Definition cN (s : face) : string := "c" ++ fstr s.
Definition uV (s : face) : nm := V (uN s).
Definition cV (s : face) : nm := V (cN s).

Definition isVertS (s : face) : bool := match lastc s with None => true | _ => false end.
Definition prefixb (p x : string) : bool := String.prefix p x.

(** Parse a cell name back into its face. *)
Definition chr2o (a : ascii) : option bool :=
  if Ascii.eqb a "0"%char then Some false else if Ascii.eqb a "1"%char then Some true else None.
Fixpoint str2f (s : string) : face :=
  match s with EmptyString => [] | String a s => chr2o a :: str2f s end.
Definition faceOf (x : string) : face := str2f (substring 1 (String.length x - 1) x).

(** ** [TrO^d]: transport over [U] along a vertical tube *)

Definition trOArgs (m : nat) : list string := app (map uN (faces m)) (map cN (trArgs m)).

Definition trOtypU (x : string) : nm :=
  let s := faceOf x in
  if prefixb "u" x then fillTy TypeNm uV s else fillO uV cV s.

Definition trOT (d : nat) : nm := let m := S d in pisS trOtypU (trOArgs m) (fillO uV cV (ctop m)).

Definition trOR (m : nat) : list string :=
  app (map uN (filter (fun s => match lastc s with Some false => false | _ => true end) (faces m)))
      (map cN (tele m)).

Definition jEndp (x : string) : string :=
  let s := faceOf x in
  substring 0 1 x ++ fstr (setAt s (List.length s - 1) (Some true)).

(** The round-4 body: [J] on the vertical [U]-cells and vertical term
    cells. Its conversion problems involve [TrO] of lower dimension on a
    non-degenerate bottom, which made [TrO^3] infeasible. Kept for
    comparison only; not emitted. *)
Definition trOBv (d : nat) : nm :=
  let m := S d in
  lamsS (trOArgs m)
    (go2 trOtypU (fun x => isVertS (faceOf x)) jEndp (fillO uV cV (ctop m)) (cV (cbot m))
         (S (List.length (trOR m))) [] (trOR m)).

(** [TrO^d] factored (§14.1): contract the *whole* [U]-cube with [CP] at
    [B := U], then the cube is degenerate at [u_{0…0}] and [TrO^d] is
    plain [Tr^d] at [u_{0…0}]:
    [TrO^d u c := CP^(d+1)_U u_{0…0} (λu. Π c. fillO u c top) (λc. Tr^d u_{0…0} c) u c].
    On a degenerate [U]-cube, [TrO^d] is [Tr^d u_{0…0}] by [CP]-[β], so
    [fillO] over a degenerate [U]-cube is convertible to [fillTy u_{0…0}]
    (by induction on the face dimension). *)
Definition cpNm (k : nat) : nm := V ("CP" ++ dstr k).

Definition trOP (m : nat) (goal : nm) (cargs : list string) : nm :=
  lamsS (map uN (cpCells m)) (pisS trOtypU cargs goal).

Definition trOB (d : nat) : nm :=
  let m := S d in
  let cargs := map cN (trArgs m) in
  lamsS (trOArgs m)
    (apps (cpNm m) (app [TypeNm; uV (base m); trOP m (fillO uV cV (ctop m)) cargs;
                         lamsS cargs (apps (trNm d) (uV (base m) :: map V cargs))]
                        (app (map uV (cpCells m)) (map V cargs)))).

(** ** [COE^m]: the switch transfer in the last direction *)

(** The cell at a top face [t = (h,1)] of the output: [COE] of lower
    dimension, on the restriction to [h]. *)
Definition coeCell (u c : face -> nm) (t : face) : nm :=
  let h := initF t in
  match dimf h with
  | 0 => coeN (u (app h [None])) (c (app h [Some false]))
  | d => apps (coeNm d) (app (map (fun s => u (embed (app h [None]) s)) (faces (S d)))
                             (map (fun s => c (embed (app h [Some false]) s)) (map (fun s => app s [Some false]) (faces d))))
  end.

Definition coeArgs (m : nat) : list string :=
  app (map uN (faces (S m))) (map (fun s => cN (app s [Some false])) (faces m)).

Definition coeOutCell (u c : face -> nm) (t : face) : nm :=
  match lastc t with Some true => coeCell u c t | _ => c t end.

Definition coeT (m : nat) : nm :=
  pisS trOtypU (coeArgs m) (fillO uV (coeOutCell uV cV) (ctop (S m))).

Definition coeR (m : nat) : list string :=
  map uN (filter (fun s => match lastc s with Some false => false | _ => true end) (faces (S m))).

(** The round-4 body ([J] on the vertical [U]-cells); not emitted. *)
Definition coeBv (m : nat) : nm :=
  lamsS (coeArgs m)
    (go2 trOtypU (fun x => isVertS (faceOf x)) jEndp (fillO uV (coeOutCell uV cV) (ctop (S m)))
         (cV (cbot (S m))) (S (List.length (coeR m))) [] (coeR m)).

(** [COE^m] factored (§14.1): [CP^(m+1)] on the [U]-cube; on a degenerate
    [U]-cube the output cells are the input cells, so the body there is
    the projection [c_{*…*0}]. *)
Definition coeB (m : nat) : nm :=
  let cargs := map (fun s => cN (app s [Some false])) (faces m) in
  lamsS (coeArgs m)
    (apps (cpNm (S m)) (app [TypeNm; uV (base (S m)); trOP (S m) (fillO uV (coeOutCell uV cV) (ctop (S m))) cargs;
                             lamsS cargs (cV (cbot (S m)))]
                            (app (map uV (cpCells (S m))) (map V cargs)))).

(** ** The fragment *)

Inductive stm : Type :=
| SVar (x : string)                 (* context variable: degenerate cells *)
| SBVar (x : string)                (* variable bound by a [J]: free cells *)
| SPf (p : string)                  (* proof in the context *)
| SPfB (p : string)                 (* proof bound by a [λ] *)
| SU                                (* the universe of codes, [Type] *)
| SEl (n : stm)                     (* El of a code (Russell) *)
| SElP (P : stm)                    (* El of a prop code: a strict proposition *)
| STop | SSq (A : stm)              (* prop codes: [⊤] and the prop former [‖A‖] *)
| SId (A a b : stm)
| SSigP (A P : stm)                 (* [Σ (k : A). El P], [P] a prop code *)
| SPair (a p : stm) | SFst (s : stm)
| SPiP (P B : stm)                  (* [Π (_ : El P). B], prop domain *)
| SLamP (p : string) (t : stm)
| SAppP (t pr : stm)
| SRefl (a : stm)
| SJ (A : stm) (y q : string) (B d a b e : stm)   (* domain annotation [A], motive [B] over [y q] *)
| SSw (T A n : stm).                (* switch: [n ⇒ T] used at [A] *)

Definition cube := list bool -> stm.

Fixpoint corners (g : face) : list (list bool) :=
  match g with
  | [] => [[]]
  | Some b :: g => map (cons b) (corners g)
  | None :: g => app (map (cons false) (corners g)) (map (cons true) (corners g))
  end.

Fixpoint vtx0 (g : face) : list bool := match g with [] => [] | Some b :: g => b :: vtx0 g | None :: g => false :: vtx0 g end.
Definition f2v (g : face) : list bool := vtx0 g.
Definition v2f (v : list bool) : face := map Some v.

Fixpoint setAtB (v : list bool) (j : nat) (b : bool) : list bool :=
  match v, j with [], _ => [] | _ :: v, 0 => b :: v | c :: v, S j => c :: setAtB v j b end.

Definition bvName (x : string) (g : face) : string := x ++ "_" ++ fstr g.

(** Child cubes. *)
Definition sub (C : cube) (h : stm -> stm) : cube := fun v => h (C v).
Definition chA (t : stm) : stm := match t with SJ A _ _ _ _ _ _ _ => A | SId A _ _ => A | SSigP A _ => A | SEl n => n | SElP P => P | SSq A => A | _ => SU end.

(** The [(k+1)]-cube of a switch's codes: [T]-face at [0], [A]-face at [1]. *)
Definition codeOf (t : stm) : stm := match t with SEl n => n | t => t end.
Definition zcube (C : cube) : cube :=
  fun v => match C (removelast v) with
           | SSw T A _ => codeOf (if last v false then A else T)
           | t => t
           end.

Fixpoint subv (g : face) : list face :=
  match g with
  | [] => [[]]
  | Some b :: g => map (cons (Some b)) (subv g)
  | None :: g => flat_map (fun o => map (cons o) (subv g)) [Some false; Some true; None]
  end.
Definition subfaces (g : face) : list face := bydim (List.length g) (subv g).

Definition faceAfter (p x : string) : face :=
  str2f (substring (String.length p + 1) (String.length x) x).

Definition isZero (g : face) : bool := Nat.eqb (dimf g) 0.

(** Projections to child cubes. *)
Definition pJ (i : nat) (t : stm) : stm :=
  match t with
  | SJ A _ _ B d a b e => nth i [A; B; d; a; b; e] SU
  | _ => t
  end.
Definition p1 (t : stm) : stm :=
  match t with
  | SEl n | SElP n | SSq n | SFst n | SRefl n => n
  | SId A _ _ | SSigP A _ | SPair A _ => A
  | SPiP P _ => P | SLamP _ b => b | SAppP f _ => f
  | SSw _ _ m => m
  | t => t
  end.
Definition p2 (t : stm) : stm :=
  match t with
  | SId _ a _ => a | SSigP _ P => P | SPair _ p => p | SPiP _ B => B | SAppP _ pr => pr
  | t => t
  end.
Definition p3 (t : stm) : stm := match t with SId _ _ b => b | t => t end.

Definition sigC (c : face -> nm) (h : face) : nm := if isZero h then App (V "pr1") (c h) else c h.
Definition sigE (c : face -> nm) (h : face) : nm :=
  if isZero h then App (V "(@f_equal _ _ pr1 _ _)") (c h) else c h.

(** Reading of a type at a corner, from the reading [rd] of its parts. *)
Fixpoint rdTy (rd : stm -> nm) (t : stm) : nm :=
  match t with
  | SU => TypeNm
  | SEl n => rd n
  | SElP P => rd P
  | SId A a b => Id (rdTy rd A) (rd a) (rd b)
  | SSigP A P => apps (V "SigP") [rdTy rd A; rd P]
  | SPiP P B => Pi "_" (rd P) (rdTy rd B)
  | t => rd t
  end.

(** Syntactic equality of terms, via printing. *)
Fixpoint stmS (t : stm) : string :=
  match t with
  | SVar x => "V" ++ x | SBVar x => "B" ++ x | SPf p => "P" ++ p | SPfB p => "Q" ++ p
  | SU => "U" | SEl n => "E(" ++ stmS n ++ ")" | SElP n => "F(" ++ stmS n ++ ")"
  | STop => "T" | SSq A => "S(" ++ stmS A ++ ")"
  | SId A a b => "I(" ++ stmS A ++ "," ++ stmS a ++ "," ++ stmS b ++ ")"
  | SSigP A P => "G(" ++ stmS A ++ "," ++ stmS P ++ ")"
  | SPair a p => "R(" ++ stmS a ++ "," ++ stmS p ++ ")" | SFst s => "1(" ++ stmS s ++ ")"
  | SPiP P B => "Π(" ++ stmS P ++ "," ++ stmS B ++ ")" | SLamP p b => "L" ++ p ++ "(" ++ stmS b ++ ")"
  | SAppP f a => "A(" ++ stmS f ++ "," ++ stmS a ++ ")" | SRefl a => "r(" ++ stmS a ++ ")"
  | SJ A y q B d a b e => "J" ++ y ++ q ++ "(" ++ stmS A ++ "," ++ stmS B ++ "," ++ stmS d ++ ","
                          ++ stmS a ++ "," ++ stmS b ++ "," ++ stmS e ++ ")"
  | SSw T A n => "W(" ++ stmS T ++ "," ++ stmS A ++ "," ++ stmS n ++ ")"
  end.

(** The codes of the switch example, with binder names as parameters
    (the context's [c₀] gets its own names, so its relational [J]s do not
    clash with those of the corners). *)
Definition eTermN (ye qe : string) (P p : stm) : stm :=
  SJ (SEl (SVar "X")) ye qe (SId (SSigP (SEl (SVar "X")) P) (SPair (SVar "x0") p) (SPair (SBVar ye) p))
     (SRefl (SPair (SVar "x0") p)) (SVar "x0") (SVar "w") (SVar "f").
Definition cTermN (yc qc ye qe : string) (P p : stm) : stm :=
  SJ (SSigP (SEl (SVar "X")) P) yc qc SU (SVar "X") (SPair (SVar "x0") p) (SPair (SVar "w") p) (eTermN ye qe P p).
Definition c0 : stm := cTermN "yz" "qz" "yez" "qez" (SVar "P1") (SPf "p1").

(** The codes of the second switch example [E4] (§14.2): the root path
    [g : x0 = pr1 v] has a non-variable endpoint. *)
Definition eTermG (ye qe : string) (P p : stm) : stm :=
  SJ (SEl (SVar "X")) ye qe (SId (SSigP (SEl (SVar "X")) P) (SPair (SVar "x0") p) (SPair (SBVar ye) p))
     (SRefl (SPair (SVar "x0") p)) (SVar "x0") (SFst (SVar "v")) (SVar "g").
Definition cTermG (yc qc ye qe : string) (P p : stm) : stm :=
  SJ (SSigP (SEl (SVar "X")) P) yc qc SU (SVar "X") (SPair (SVar "x0") p) (SPair (SFst (SVar "v")) p)
     (eTermG ye qe P p).
Definition c4 : stm := cTermG "yz4" "qz4" "yez4" "qez4" (SVar "P1") (SPf "p1").

(** Types of the context variables that matter for degeneracies. *)
Definition ctxTy (x : string) : stm :=
  if String.eqb x "f" then SId (SEl (SVar "X")) (SVar "x0") (SVar "w")
  else if String.eqb x "g" then SId (SEl (SVar "X")) (SVar "x0") (SFst (SVar "v"))
  else if String.eqb x "l" then SId (SEl (SVar "X")) (SVar "x0") (SVar "x0")
  else if String.eqb x "v" then SSigP (SEl (SVar "X")) (SVar "P1")
  else if String.eqb x "z" then SEl c0
  else if String.eqb x "z4" then SEl c4 else SU.

(** ** Identity extension: the root of a principal chain, and [J]-[β] at
    the root (§14.2) *)

(** The principal chain of a [J]-headed code ends in a context path
    variable [f : Id_A(a, b)]; [rootPath] returns [(f, A, a, b)]. *)
Fixpoint rootPath (n : nat) (t : stm) : option (string * stm * stm * stm) :=
  match n with 0 => None | S n =>
  match t with
  | SJ _ _ _ _ _ _ _ e => rootPath n e
  | SVar f => match ctxTy f with SId A a b => Some (f, A, a, b) | _ => None end
  | _ => None
  end end.

(** Replace every occurrence of the term [a] by [u]. *)
Fixpoint stmRepl (a u t : stm) : stm :=
  if String.eqb (stmS t) (stmS a) then u else
  match t with
  | SEl n => SEl (stmRepl a u n) | SElP n => SElP (stmRepl a u n) | SSq A => SSq (stmRepl a u A)
  | SId A b c => SId (stmRepl a u A) (stmRepl a u b) (stmRepl a u c)
  | SSigP A P => SSigP (stmRepl a u A) (stmRepl a u P)
  | SPair b p => SPair (stmRepl a u b) (stmRepl a u p) | SFst s => SFst (stmRepl a u s)
  | SPiP P B => SPiP (stmRepl a u P) (stmRepl a u B) | SLamP p b => SLamP p (stmRepl a u b)
  | SAppP f pr => SAppP (stmRepl a u f) (stmRepl a u pr) | SRefl b => SRefl (stmRepl a u b)
  | SJ A y q B d b c e => SJ (stmRepl a u A) y q (stmRepl a u B) (stmRepl a u d) (stmRepl a u b)
                             (stmRepl a u c) (stmRepl a u e)
  | SSw T A m => SSw (stmRepl a u T) (stmRepl a u A) (stmRepl a u m)
  | t => t
  end.

(** [J]-[β] along the principal chain. *)
Fixpoint chainRed (t : stm) : stm :=
  match t with
  | SJ A y q B d a b e => match chainRed e with SRefl _ => d | e' => SJ A y q B d a b e' end
  | t => t
  end.

(** The code at [f := refl a], [b := a], [β]-reduced at the root. *)
Definition betaRoot (f : string) (a b c : stm) : stm :=
  chainRed (stmRepl (SVar f) (SRefl a) (stmRepl b a c)).

(** Syntactic equality and replacement on named terms (for abstracting
    the reading of a non-variable endpoint). *)
Fixpoint nm_eqb (s t : nm) : bool :=
  match s, t with
  | V x, V y => String.eqb x y
  | Srt _, Srt _ => true
  | App f a, App g b => nm_eqb f g && nm_eqb a b
  | Lam x b, Lam y c => String.eqb x y && nm_eqb b c
  | Pi x A B, Pi y C D => String.eqb x y && nm_eqb A C && nm_eqb B D
  | Id A a b, Id B c d => nm_eqb A B && nm_eqb a c && nm_eqb b d
  | Refl, Refl => true
  | J y q P d e, J y' q' P' d' e' =>
      String.eqb y y' && String.eqb q q' && nm_eqb P P' && nm_eqb d d' && nm_eqb e e'
  | _, _ => false
  end.

Fixpoint nmRepl (a u t : nm) : nm :=
  if nm_eqb t a then u else
  match t with
  | Pi x A B => Pi x (nmRepl a u A) (nmRepl a u B)
  | Lam x b => Lam x (nmRepl a u b)
  | App f b => App (nmRepl a u f) (nmRepl a u b)
  | Id A b c => Id (nmRepl a u A) (nmRepl a u b) (nmRepl a u c)
  | J y q P d e => J y q (nmRepl a u P) (nmRepl a u d) (nmRepl a u e)
  | t => t
  end.

(** The binder names of a [J]-cube, taken from its corner [0…0], so that
    all faces use the same names even when corners name them
    differently. *)
Definition jyq (C : cube) (g : face) : string * string :=
  match C (map (fun _ => false) g) with SJ _ y q _ _ _ _ _ => (y, q) | _ => ("y", "q") end.

Definition jrIds (C : cube) (g : face) : list string :=
  let (y, q) := jyq C g in
  flat_map (fun dd => app (map (bvName y) (filter (fun h => Nat.eqb (dimf h) dd) (subfaces g)))
                          (map (bvName q) (filter (fun h => Nat.eqb (dimf h) dd) (subfaces g))))
           (seq 0 (S (dimf g))).

(** The cube is degenerate in the last direction of [g]. *)
Definition degLast (C : cube) (g : face) : bool :=
  match lastStar g with
  | None => false
  | Some j => forallb (fun v => String.eqb (stmS (C v)) (stmS (C (setAtB v j true))))
                      (filter (fun v => negb (nth j v true)) (corners g))
  end.

Section Px.
(** [px]: when non-empty, relational [J]s are referenced by global names
    [px ++ y ++ "_" ++ face] instead of being inlined (sharing). *)
Variable px : string.
Variable jrKind : nat.
(** [dApply]: apply case (D) to code-valued [J]-cubes (an experiment, §12.3). *)
Variable dApply : bool.
Definition jrName (y : string) (g : face) : string := px ++ y ++ "_" ++ fstr g.

(** [fund n C g]: the cell at face [g] of the cube [C].
    [jrComb n C g]: the relational [J] at face [g], a combinator over the
    free [(y,q)]-cells.
    [relTy n T g c]: the relation type at face [g] of the type cube [T],
    given the cells [c] of the term cube at the faces of [g].
    [relId n A g a b e]: the relation of [Id_A(a,b)] at [g], as the face
    [g×{e}] of the cube extended in the [e]-direction. *)
Fixpoint fund (n : nat) (C : cube) (g : face) {struct n} : nm :=
  match n with 0 => V "FUEL" | S n =>
  let t := C (vtx0 g) in
  let rdc := fun t' => fund n (fun _ => t') g in
  if isZero g then
    match t with
    | SVar x => V x
    | SBVar x => V (bvName x g)
    | SPf p => V p
    | SPfB p => V (bvName p g)
    | STop => V "STop"
    | SSq A => App (V "SSq") (rdTy rdc A)
    | SU | SEl _ | SElP _ | SId _ _ _ | SSigP _ _ | SPiP _ _ => rdTy rdc t
    | SRefl a => App (V "@eq_refl _") (rdc a)   (* annotated: it may be a [match] scrutinee *)
    | SPair a p => apps (V "pairP") [rdc a; rdc p]
    | SFst s => App (V "pr1") (rdc s)
    | SLamP p b => Lam (bvName p g) (rdc b)
    | SAppP f pr => App (rdc f) (rdc pr)
    | SJ A y q B d a b e => J (bvName y g) (bvName q g) (rdTy rdc B) (rdc d) (rdc e)
    | SSw _ _ m => coeN (fund n (zcube C) (app g [None])) (rdc m)
    end
  else
    match t with
    | SVar x =>
        (* Degenerate context cell. At [El]/[U] it is [refl]; at an [Id]-type
           the [e]-direction is appended last, so the cube's (old) directions
           are not last: the degenerate cell is [J] on the variable. *)
        match ctxTy x with
        | SEl c => zCell n x c g
        | SId A a _ => degIdC n x A a (V x) g
        | _ => Refl
        end
    | SRefl _ | SU | SEl _ | SElP _ | SId _ _ _ | SSigP _ _ | SPiP _ _ | STop | SSq _ => Refl
    | SBVar x => V (bvName x g)
    | SPf p => V p
    | SPfB p => V (bvName p g)
    | SPair _ _ | SFst _ => fund n (sub C p1) g
    | SLamP p _ => fold_right (fun v b => Lam (bvName p (v2f v)) b) (fund n (sub C p1) g) (corners g)
    | SAppP _ _ => apps (fund n (sub C p1) g) (map (fun v => fund n (sub C p2) (v2f v)) (corners g))
    | SJ _ _ _ SU _ _ _ _ =>
        if dApply && degLast C g then Refl else
        let (y, q) := jyq C g in
        apps (if String.eqb px "" then jrComb n C g else V (jrName y g))
          (map (fun x => if prefixb (y ++ "_") x then fund n (sub C (pJ 4)) (faceAfter y x)
                         else fund n (sub C (pJ 5)) (faceAfter q x))
               (jrIds C g))
    | SJ _ _ _ _ _ _ _ _ =>
        let (y, q) := jyq C g in
        apps (if String.eqb px "" then jrComb n C g else V (jrName y g))
          (map (fun x => if prefixb (y ++ "_") x then fund n (sub C (pJ 4)) (faceAfter y x)
                         else fund n (sub C (pJ 5)) (faceAfter q x))
               (jrIds C g))
    | SSw _ _ _ =>
        let Z := zcube C in
        let dd := dimf g in
        apps (coeNm dd) (app (map (fun s => fund n Z (embed (app g [None]) s)) (faces (S dd)))
                             (map (fun s => fund n (sub C p1) (embed g s)) (faces dd)))
    end
  end

(** The degenerate cell at face [g] (of dimension [≥ 1]) of a path [pv]
    in [Id_A(a, b)], [A] constant: [J] on [pv], generalizing the endpoint.
    The motive is [relId] with the endpoint cells given explicitly (the
    generalized point [y] at vertices, [refl] above), and the cells of the
    path at lower faces built the same way on the bound [q]. No
    substitution is involved, so loops ([a = b]) and non-variable
    endpoints are covered (§14.2). It assumes the constant cube of [A]
    has degenerate (refl) higher cells. *)
with degIdC (n : nat) (x : string) (A a : stm) (pv : nm) (g : face) {struct n} : nm :=
  match n with 0 => V "FUEL" | S n =>
  let yv := "yd_" ++ x ++ "_" ++ fstr g in
  let qv := "qd_" ++ x ++ "_" ++ fstr g in
  let T := relId n (fun _ => A) g (fund n (fun _ => a))
                 (fun h => if isZero h then V yv else Refl)
                 (fun h => if isZero h then V qv else degIdC n x A a (V qv) h) in
  J yv qv T Refl pv
  end

(** [IdExt] for the constant cube of a code [c] at face [h]: an
    [(dim h + 1)]-cell in [U] from the degenerate cube (bottom) to
    [fund] of the constant cube (top), whose vertical sides are [IdExt]
    of the faces (§12.4, §14.2). For a [J]-headed code it is [J] on the
    root path variable [f : Id_A(a, b)] of the principal chain,
    generalizing the endpoint [b] (abstracted by its reading, so [b] may
    be any term other than [a]: loops are not covered). The base case is
    [IdExt] of [betaRoot c], the code at
    [f := refl], [b := a], [J]-[β]-reduced: its type is convertible to the
    motive at [refl] by [J]-/[CP]-[β]. A code variable has [IdExt = refl]. *)
with ieCell (n : nat) (c : stm) (h : face) {struct n} : nm :=
  match n with 0 => V "FUEL" | S n =>
  if isZero h then Refl else
  match rootPath n c with
  | None => match c with SVar _ => Refl | _ => V "UNSUPPORTED_IE" end
  | Some (f, _, a, b) =>
      (* a loop [f : a = a] cannot be generalized by abstracting [b] *)
      if String.eqb (stmS a) (stmS b) then V "UNSUPPORTED_LOOP" else
      let yv := "yIE" ++ f ++ "_" ++ fstr h in
      let qv := "qIE" ++ f ++ "_" ++ fstr h in
      let cells := fun t => match lastc t with
                            | Some false => if isZero (initF t) then fund n (fun _ => c) (initF t) else Refl
                            | Some true => fund n (fun _ => c) (initF t)
                            | None => ieCell n c (initF t)
                            end in
      J yv qv (nmRepl (fund n (fun _ => b) []) (V yv) (subst1 f (V qv) (fillTy TypeNm cells (app h [None]))))
        (ieCell n (betaRoot f a b c) h) (V f)
  end end

(** The cell of a context variable [x : El c] at a face [g] of dimension
    [≥ 1]: its degenerate cube, carried by [COE] along [IdExt] onto
    [fund] of the constant cube of [c]. *)
with zCell (n : nat) (x : string) (c : stm) (g : face) {struct n} : nm :=
  match n with 0 => V "FUEL" | S n =>
  let m := dimf g in
  let cells := fun t => match lastc t with
                        | Some false => if isZero (initF t) then fund n (fun _ => c) (initF t) else Refl
                        | Some true => fund n (fun _ => c) (initF t)
                        | None => ieCell n c (initF t)
                        end in
  apps (coeNm m) (app (map (fun s => cells (embed (app g [None]) s)) (faces (S m)))
                      (map (fun s => if isZero (embed g s) then V x else Refl) (faces m)))
  end

with jrComb (n : nat) (C : cube) (g : face) {struct n} : nm :=
  match n with 0 => V "FUEL" | S n =>
  let (y, q) := jyq C g in
  let ids := jrIds C g in
  let CA := sub C (pJ 0) in let CB := sub C (pJ 1) in
  let Cd := sub C (pJ 2) in let Ca := sub C (pJ 3) in
  let ycell := fun h => V (bvName y h) in
  let qcell := fun h => V (bvName q h) in
  let typ := fun x =>
    if prefixb (y ++ "_") x then relTy n CA (faceAfter y x) ycell
    else let h := faceAfter q x in
         if isZero h then Id (relTy n CA h ycell) (fund n Ca h) (ycell h)
         else relId n CA h (fund n Ca) ycell qcell in
  let cellsJ := fun h =>
    if isZero h
    then J (bvName y h) (bvName q h) (rdTy (fun t' => fund n (fun _ => t') h) (CB (vtx0 h)))
           (fund n Cd h) (qcell h)
    else apps (if String.eqb px "" then jrComb n C h else V (jrName y h)) (map V (jrIds C h)) in
  let goal := relTy n CB g cellsJ in
  let T := pisS typ ids goal in
  let b := lamsS ids (go2 typ (prefixb (q ++ "_")) (fun x => bvName y (faceAfter q x))
                          goal (fund n Cd g) (S (List.length ids)) [] ids) in
  (* [jrKind]: 0 = ascribed term, 1 = its type, 2 = its body *)
  match jrKind with 1 => T | 2 => b | _ => AscN T b end
  end

with relTy (n : nat) (T : cube) (g : face) (cl : face -> nm) {struct n} : nm :=
  match n with 0 => V "FUEL" | S n =>
  if isZero g then rdTy (fun t' => fund n (fun _ => t') g) (T (vtx0 g)) else
  match T (vtx0 g) with
  | SEl _ => fillO (fund n (sub T p1)) cl g
  | SU => fillTy TypeNm cl g
  | SElP _ => V "True"
  | SId _ _ _ => relId n (sub T p1) g (fund n (sub T p2)) (fund n (sub T p3)) cl
  | SSigP _ _ => relTy n (sub T p1) g (sigC cl)
  | SPiP _ _ =>
      fold_right (fun v b => Pi (bvName "pp" (v2f v)) (fund n (sub T p1) (v2f v)) b)
        (relTy n (sub T p2) g (fun h => apps (cl h) (map (fun v => V (bvName "pp" (v2f v))) (corners h))))
        (corners g)
  | _ => V "UNSUPPORTED"
  end end

with relId (n : nat) (A : cube) (g : face) (aC bC eC : face -> nm) {struct n} : nm :=
  match n with 0 => V "FUEL" | S n =>
  let cc := fun t => match lastc t with
                     | Some false => aC (initF t) | Some true => bC (initF t) | None => eC (initF t) end in
  match A (vtx0 g) with
  | SEl _ => fillO (fun t => match lastc t with None => Refl | _ => fund n (sub A p1) (initF t) end)
                   cc (app g [None])
  | SSigP _ _ => relId n (sub A p1) g (sigC aC) (sigC bC) (sigE eC)
  | SU => fillTy TypeNm cc (app g [None])
  | _ => V "UNSUPPORTED"
  end end.

End Px.

(** ** The examples

    The context is [X : U], [x0 w : X], [f : x0 = w], props [P1], [P2],
    proofs [p1], [p2], [ps : ‖X‖], and (for the switch) [z : El c₀].
    Corner [ε] uses the prop [P_ε] chosen by [propOf], among [P1], [P2],
    [⊤] and [‖X‖]. *)

Definition X_ := SEl (SVar "X").

Definition propOf (v : list bool) : stm * stm :=
  match v with
  | [] => (SVar "P1", SPf "p1")
  | b :: v' => match v' with
               | [] => if b then (SVar "P2", SPf "p2") else (SVar "P1", SPf "p1")
               | c :: _ => match b, c with
                           | false, false => (SVar "P1", SPf "p1")
                           | true, false => (SVar "P2", SPf "p2")
                           | false, true => (STop, SPf "stt")
                           | true, true => (SSq X_, SPf "ps")
                           end
               end
  end.

(** The reviewer's example. [e_ε] is a [J] over [X] whose motive is an
    identity type of [Σk:X. El P_ε]; [m_ε] is a [J] whose *domain
    annotation* is [Σk:X. El P_ε], with principal argument [e_ε]. *)
Definition eTerm (P p : stm) : stm :=
  SJ X_ "ye" "qe" (SId (SSigP X_ P) (SPair (SVar "x0") p) (SPair (SBVar "ye") p))
     (SRefl (SPair (SVar "x0") p)) (SVar "x0") (SVar "w") (SVar "f").
Definition mTerm (P p : stm) : stm :=
  SJ (SSigP X_ P) "ym" "qm" (SId X_ (SVar "x0") (SFst (SBVar "ym")))
     (SRefl (SVar "x0")) (SPair (SVar "x0") p) (SPair (SVar "w") p) (eTerm P p).
Definition E1 : cube := fun v => let (P, p) := propOf v in mTerm P p.

(** [Π] with a prop domain, in the motive. *)
Definition E2 : cube := fun v =>
  let (P, p) := propOf v in
  SAppP (SJ X_ "y2" "q2" (SPiP P (SId X_ (SVar "x0") (SBVar "y2")))
            (SLamP "pl" (SRefl (SVar "x0"))) (SVar "x0") (SVar "w") (SVar "f")) p.

Definition TId : cube := fun _ => SId X_ (SVar "x0") (SVar "w").

(** A switch: [z : El c₀] used at [El c_ε]. The codes [c_ε] are
    code-valued [J]s with domain annotation [Σk:X. El P_ε]. *)
Definition cTerm (P p : stm) : stm := cTermN "yc" "qc" "ye" "qe" P p.
(** The switch's inferred type is [El c₀], written with the corners'
    binder names, so that all corners of each [J]-cube share names. The
    context's [c₀] (type of [z]) uses its own names; the two are
    α-equivalent. *)
Definition E3 : cube := fun v =>
  let (P, p) := propOf v in SSw (SEl (cTerm (SVar "P1") (SPf "p1"))) (SEl (cTerm P p)) (SVar "z").
Definition T3 : cube := fun v => let (P, p) := propOf v in SEl (cTerm P p).

(** The switch example with a non-variable endpoint (§14.2): [z4 : El c₄]
    used at [El c_ε], where the root path of [c_ε] is
    [g : x0 = pr1 v]. Its [IdExt] abstracts the endpoint [pr1 v], and its
    [degIdC] cells generalize it. *)
Definition E4 : cube := fun v =>
  let (P, p) := propOf v in
  SSw (SEl (cTermG "yg" "qg" "yeg" "qeg" (SVar "P1") (SPf "p1"))) (SEl (cTermG "yg" "qg" "yeg" "qeg" P p)) (SVar "z4").
Definition T4 : cube := fun v => let (P, p) := propOf v in SEl (cTermG "yg" "qg" "yeg" "qeg" P p).

(** The reviewer's example over a loop [l : x0 = x0] (§14.2): the
    degenerate cells of [l] ([degIdC]) generalize its endpoint by explicit
    cells, which a substitution of the endpoint could not do. *)
Definition E5 : cube := fun v => stmRepl (SVar "f") (SVar "l") (stmRepl (SVar "w") (SVar "x0") (E1 v)).
Definition T5 : cube := fun _ => SId X_ (SVar "x0") (SVar "x0").

(** ** Sharing: the relational [J]s of an example, emitted as global
    definitions *)

(** The [J]-nodes outside binders, with their cubes and dimensions. *)
Fixpoint collect (n k : nat) (C : cube) : list (string * nat * cube) :=
  match n with 0 => [] | S n =>
  match C (repeat false k) with
  | SJ _ y _ _ _ _ _ _ =>
      (y, k, C) :: flat_map (fun i => collect n k (sub C (pJ i))) [2; 3; 4; 5]
  | SSw _ _ _ => app (collect n (S k) (zcube C)) (collect n k (sub C p1))
  | SPair _ _ | SFst _ | SRefl _ | SEl _ => collect n k (sub C p1)
  | SAppP _ _ => app (collect n k (sub C p1)) (collect n k (sub C p2))
  | SId _ _ _ => app (collect n k (sub C p2)) (collect n k (sub C (fun t => match t with SId _ _ b => b | t => t end)))
  | _ => []
  end end.

Fixpoint dedup (l : list (string * nat * cube)) : list (string * nat * cube) :=
  match l with
  | [] => []
  | (y, k, C) :: l => (y, k, C) :: filter (fun e => match e with (y', k', _) => negb (String.eqb y y' && Nat.eqb k k') end) (dedup l)
  end.

(** Definitions [px_y_h] for every face [h] of dimension [≥ 1]: the
    relational [J] combinator, typed. *)
Definition jrDefs (px : string) (l : list (string * nat * cube)) (acc : list string) : list string :=
  fold_right (fun e acc =>
    match e with (y, k, C) =>
      fold_right (fun h acc =>
          defn (jrName px y h) (jrComb px 1 false 40 C h) (jrComb px 2 false 40 C h) acc)
        acc (filter (fun h => negb (Nat.eqb (dimf h) 0)) (faces k))
    end) acc l.

(** ** Printing *)

Definition FUEL : nat := 40.

Definition exDefX (extra : list cube) (dA : bool) (name : string) (C T : cube) (k : nat) (acc : list string) : list string :=
  let top := repeat None k in
  let px := name ++ "_" in
  jrDefs px (dedup (app (flat_map (collect FUEL k) extra) (app (collect FUEL k C) (collect FUEL k T))))
    (defn name (relTy px 0 dA FUEL T top (fund px 0 dA FUEL C)) (fund px 0 dA FUEL C top) acc).
Definition exDefD := exDefX [].
Definition exDef := exDefD false.
(** [E3] also needs the relational [J]s of the context's [c₀] (the type of [z]). *)
Definition exDefZ := exDefX [fun _ => c0] false.
Definition exDefZ4 := exDefX [fun _ => c4] false.

(** ** Substitution cells [σ^k] (§14.3)

    [σ] for a bound variable [y : Ty] and a substitute cube [S]: [fund]
    of [C] as a function of the free cells of [y] (ascribed with the
    relation types), applied to the cells [fund S], is [fund] of
    [C[y := S]], and its type is the relation of [T[y := S]]. Stated as an
    equation proved by [eq_refl]: [σ^k] is judgemental here. *)
Definition cubeRepl (a : stm) (S C : cube) : cube := fun v => stmRepl a (S v) (C v).

Definition sigmaBound (px y : string) (Ty C T S : cube) (k : nat) : nm :=
  let top := repeat None k in
  let fs := faces k in
  let ycell := fun h => V (bvName y h) in
  let F := fund px 0 false FUEL in
  let R := relTy px 0 false FUEL in
  let CS := cubeRepl (SBVar y) S C in
  let lhsF := AscN (fold_right (fun h b => Pi (bvName y h) (R Ty h ycell) b) (R T top (F C)) fs)
                   (fold_right (fun h b => Lam (bvName y h) b) (F C top) fs) in
  Id (R (cubeRepl (SBVar y) S T) top (F CS)) (apps lhsF (map (F S) fs)) (F CS top).

(** [σ] for the context substitution [f := refl x0], [w := x0], against the
    [J]-[β]-reduced code: this is the convertibility that the base case of
    [IdExt] relies on ([betaRoot]). *)
Definition sigmaRefl (px : string) (C T : cube) (k : nat) : nm :=
  let top := repeat None k in
  let F := fund px 0 false FUEL in
  let R := relTy px 0 false FUEL in
  let red := fun D : cube => fun v => chainRed (betaRoot "f" (SVar "x0") (SVar "w") (D v)) in
  Id (R (red T) top (F (red C)))
     (subst1 "w" (V "x0") (subst1 "f" (V "(@eq_refl _ x0)") (F C top)))
     (F (red C) top).

(** The example: [E1] with its principal argument [e] abstracted as a
    bound variable [pe], whose type varies with the corner. *)
Definition mTermB (P p : stm) : stm :=
  SJ (SSigP X_ P) "ym" "qm" (SId X_ (SVar "x0") (SFst (SBVar "ym")))
     (SRefl (SVar "x0")) (SPair (SVar "x0") p) (SPair (SVar "w") p) (SBVar "pe").
Definition E1B : cube := fun v => let (P, p) := propOf v in mTermB P p.
Definition TyPe : cube := fun v => let (P, p) := propOf v in SId (SSigP X_ P) (SPair (SVar "x0") p) (SPair (SVar "w") p).
Definition Se : cube := fun v => let (P, p) := propOf v in eTerm P p.

Definition sigDefs (name : string) (k : nat) (acc : list string) : list string :=
  let px := name ++ "_" in
  jrDefs px (dedup (collect FUEL k E1))
    (defn (name ++ "b") (sigmaBound px "pe" TyPe E1B TId Se k) Refl
    (defn (name ++ "r") (sigmaRefl px E1 TId k) Refl acc)).

Definition preamble : list string :=
  [ "Set Universe Polymorphism."; NL;
    "Record SigP (A : Type) (P : SProp) : Type := pairP { pr1 : A; pr2 : P }."; NL;
    "Arguments pairP {A P} _ _."; NL; "Arguments pr1 {A P} _."; NL;
    "Inductive STop : SProp := stt."; NL;
    "Inductive SSq (A : Type) : SProp := ssq : A -> SSq A."; NL; NL ].

(** [Tr^d], [CP^(d+1)], then [TrO^d] and [COE^d] (both instances of
    [CP^(d+1)] at [B := U]). *)
Definition combinators (dmax : nat) (acc : list string) : list string :=
  fold_right (fun d acc =>
      defn ("Tr" ++ dstr d) (trT 0 trName d) (trB trName d)
     (defn ("CP" ++ dstr (S d)) (cpT 0 trName (S d)) (cpB trName (S d))
     (defn ("TrO" ++ dstr d) (trOT d) (trOB d)
     (if Nat.leb d 2 then defn ("COE" ++ dstr d) (coeT d) (coeB d) acc else acc)))) acc (seq 1 dmax).

(** [E3_k] needs [TrO^(k+1)] (its switch cube has dimension [k+1]), so it
    is emitted only for [k < dmax]. *)
Definition examples (dmax kmax : nat) (acc : list string) : list string :=
  "Section Examples." :: NL ::
  "Variable X : Type. Variables x0 w : X. Variable f : x0 = w." :: NL ::
  "Variables P1 P2 : SProp. Variable p1 : P1. Variable p2 : P2. Variable ps : SSq X." :: NL ::
  "Variable z : " :: ppa (rdTy (fun t => fund "" 0 false FUEL (fun _ => t) []) (SEl c0)) ("." :: NL ::
  "Variable v : SigP X P1. Variable g : x0 = pr1 v. Variable l : x0 = x0." :: NL ::
  "Variable z4 : " :: ppa (rdTy (fun t => fund "" 0 false FUEL (fun _ => t) []) (SEl c4)) ("." :: NL :: NL ::
  (fold_right (fun k acc =>
      exDef ("E1_" ++ dstr k) E1 TId k
     (exDef ("E2_" ++ dstr k) E2 TId k
     (exDef ("E5_" ++ dstr k) E5 T5 k
     (sigDefs ("Sg_" ++ dstr k) k
     (if Nat.ltb k dmax then exDefZ ("E3_" ++ dstr k) E3 T3 k
                             (exDefZ4 ("E4_" ++ dstr k) E4 T4 k acc) else acc)))))
    ("End Examples." :: NL :: acc) (seq 0 (S kmax))))).

(** [E3] at [k = 1] alone (accepted since [IdExt], §13). *)
Definition e3_1_file : list string :=
  app preamble (combinators 2 ("Section Examples." :: NL ::
  "Variable X : Type. Variables x0 w : X. Variable f : x0 = w." :: NL ::
  "Variables P1 P2 : SProp. Variable p1 : P1. Variable p2 : P2. Variable ps : SSq X." :: NL ::
  "Variable z : " :: ppa (rdTy (fun t => fund "" 0 false FUEL (fun _ => t) []) (SEl c0)) ("." :: NL :: NL ::
  exDefZ "E3_1" E3 T3 1 ("End Examples." :: NL :: [])))).

(** The experiment of §12.3: case (D) for code-valued [J]s instead of
    [IdExt]. Rejected. *)
Definition e3_1D_file : list string :=
  app preamble (combinators 2 ("Section Examples." :: NL ::
  "Variable X : Type. Variables x0 w : X. Variable f : x0 = w." :: NL ::
  "Variables P1 P2 : SProp. Variable p1 : P1. Variable p2 : P2. Variable ps : SSq X." :: NL ::
  "Variable z : " :: ppa (rdTy (fun t => fund "" 0 false FUEL (fun _ => t) []) (SEl c0)) ("." :: NL :: NL ::
  exDefD true "E3_1" E3 T3 1 ("End Examples." :: NL :: [])))).

Definition fund_file (dmax kmax : nat) : list string :=
  app preamble (combinators dmax (examples dmax kmax [])).
