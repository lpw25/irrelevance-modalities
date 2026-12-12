(** * A generator for the Reedy cells of the tower, uniform in [k]

    [notes/tower.md] §2, §10 (next steps 1–2). This file is the
    *external* construction of `tower.md`, run inside Coq. One meta-level
    program, by recursion on the dimension, produces named [N]-syntax
    ([RDNamed.nm]) for each [k]:
    - [fillT f]: the type of the cell at a face [f] of a [k]-cube in a
      type [B]. The last star of [f] is the identity direction, and the
      other faces enter through the transport combinator [Tr^(m-1)].
    - [trT d] / [trB d]: the type and body of [Tr^d]. It transports a
      [d]-cell along the vertical tube of a [(d+1)]-cube, by [J] on the
      vertical cells in order of dimension.
    - [cpT k] / [cpB k]: the type and body of the contraction principle
      [CP^k]. A property of a free [k]-cube follows from the property of
      the degenerate one, by [J] on the J-cells (§2.4).
    - The [β]-laws ([cpbetaT], [trdegT]): both combinators compute on
      degenerate input.

    Faces are [{0,1,*}]-vectors ([option bool], with [None] for [*]).
    Cells are named after their faces. Faces of faces are meta-level data,
    so all boundaries agree syntactically.

    The generated terms need [J]-β in their types, so they are checked
    *shallowly*. [print_file] renders them as Coq definitions; the
    printed file [TowerFillGen.v] is then type-checked by Coq, whose
    conversion includes [J]-β. A printed [U i] becomes [Type]. *)

From Coq Require Import List Arith Lia String Ascii Bool.
Import ListNotations.
From IGTT Require Import TSyntax RDNamed.
Open Scope string_scope.

(** ** Faces *)

Definition face := list (option bool).

Fixpoint dimf (f : face) : nat :=
  match f with [] => 0 | None :: f => S (dimf f) | Some _ :: f => dimf f end.

Definition cchar (o : option bool) : string :=
  match o with Some false => "0" | Some true => "1" | None => "x" end.

Fixpoint fstr (f : face) : string :=
  match f with [] => "" | o :: f => cchar o ++ fstr f end.

Definition cname (f : face) : string := "c" ++ fstr f.

(** All faces of the [k]-cube, in generation order ([0 < 1 < *]
    coordinatewise, lexicographic), and then stably by dimension. *)
Fixpoint allv (k : nat) : list face :=
  match k with
  | 0 => [[]]
  | S k => flat_map (fun o => map (cons o) (allv k)) [Some false; Some true; None]
  end.

Definition bydim (k : nat) (l : list face) : list face :=
  flat_map (fun d => filter (fun f => Nat.eqb (dimf f) d) l) (seq 0 (S k)).

Definition faces (k : nat) : list face := bydim k (allv k).

(** Position of the last star (0-based), if any. *)
Fixpoint lastStar (f : face) : option nat :=
  match f with
  | [] => None
  | o :: f => match lastStar f with
              | Some j => Some (S j)
              | None => match o with None => Some 0 | Some _ => None end
              end
  end.

Fixpoint setAt (f : face) (j : nat) (v : option bool) : face :=
  match f, j with
  | [], _ => []
  | _ :: f, 0 => v :: f
  | o :: f, S j => o :: setAt f j v
  end.

(** [embed f s]: the standard face [s] (of the [dim f]-cube) placed in
    the stars of [f]. *)
Fixpoint embed (f : face) (s : face) : face :=
  match f with
  | [] => []
  | Some b :: f => Some b :: embed f s
  | None :: f => match s with o :: s => o :: embed f s | [] => None :: embed f [] end
  end.

Definition stars (m : nat) : face := repeat None m.

Definition face_eqb (f g : face) : bool := String.eqb (fstr f) (fstr g).

(** ** The standard argument order of [Tr^d], on the [(d+1)]-cube [m]

    The arguments are: the bottom cells other than the bottom face, then
    the tube telescope (the proper top cells and the vertical cells,
    sorted by dimension), then the bottom face cell [c_bot]. *)
Definition lastc (s : face) : option bool := last s (Some false).

Definition botProper (m : nat) : list face :=
  filter (fun s => match lastc s with Some false => negb (face_eqb s (app (stars (m-1)) [Some false])) | _ => false end)
    (faces m).

Definition tele (m : nat) : list face :=
  filter (fun s => match lastc s with
                   | Some false => false
                   | _ => negb (face_eqb s (app (stars (m-1)) [Some true])) && negb (face_eqb s (stars m))
                   end) (faces m).

Definition cbot (m : nat) : face := app (stars (m-1)) [Some false].
Definition ctop (m : nat) : face := app (stars (m-1)) [Some true].

Definition trArgs (m : nat) : list face := app (botProper m) (app (tele m) [cbot m]).

Notation "f @@ a" := (App f a) (at level 40, left associativity).

Definition apps (h : nm) (l : list nm) : nm := fold_left App l h.

(** ** Cell types, by recursion on the dimension of the face

    [tref d] is the [Tr^d] combinator: a global name when printing
    shallowly, or the inlined term. *)
Section Fill.
Variable tref : nat -> nm.
Variable B : nm.

Fixpoint fillT_ (n : nat) (f : face) : nm :=
  match n with 0 => B | S n =>
  match lastStar f with
  | None => B
  | Some j =>
      let top := setAt f j (Some true) in
      let bot := setAt f j (Some false) in
      match dimf f with
      | 1 => Id (fillT_ n top) (V (cname bot)) (V (cname top))
      | m => Id (fillT_ n top)
               (apps (tref (m - 1) @@ B) (map (fun s => V (cname (embed f s))) (trArgs m)))
               (V (cname top))
      end
  end end.

Definition fillT (f : face) : nm := fillT_ (S (List.length f)) f.
End Fill.

(** ** Substitution on named terms (names are globally distinct, so no
    capture arises) *)

Fixpoint lookup (s : list (string * nm)) (x : string) : option nm :=
  match s with [] => None | (y, t) :: s => if String.eqb x y then Some t else lookup s x end.

Fixpoint del (s : list (string * nm)) (x : string) : list (string * nm) :=
  match s with [] => [] | (y, t) :: s => if String.eqb x y then del s x else (y, t) :: del s x end.

Fixpoint subst1 (x : string) (u : nm) (t : nm) : nm :=
  match t with
  | V y => if String.eqb x y then u else V y
  | Srt s => Srt s
  | Pi y A B => Pi y (subst1 x u A) (if String.eqb x y then B else subst1 x u B)
  | Lam y b => Lam y (if String.eqb x y then b else subst1 x u b)
  | App f a => App (subst1 x u f) (subst1 x u a)
  | Id A a b => Id (subst1 x u A) (subst1 x u a) (subst1 x u b)
  | Refl => Refl
  | J y q P d e => J y q (if String.eqb x y || String.eqb x q then P else subst1 x u P)
                     (subst1 x u d) (subst1 x u e)
  | t => t   (* other formers do not occur in generated terms *)
  end.

(** Sequential application, in the order the pairs were added. *)
Definition substs (s : list (string * nm)) (t : nm) : nm :=
  fold_left (fun t p => subst1 (fst p) (snd p) t) s t.

(** ** Contraction: [J] on J-cells in telescope order *)

Section Contract.
Variable typ : face -> nm.          (* cell types, unsubstituted *)
Variable isJ : face -> bool.
Variable endp : face -> face.
Variable goal : nm.                 (* unsubstituted *)
Variable final : nm.

Fixpoint split_at (g : face) (l : list face) : list face * list face :=
  match l with
  | [] => ([], [])
  | h :: l => if face_eqb h g then ([], l)
              else let (a, b) := split_at g l in (h :: a, b)
  end.

Definition srcOf (t : nm) : nm := match t with Id _ a _ => a | _ => Refl end.

Definition pis (s : list (string * nm)) (l : list face) (body : nm) : nm :=
  fold_right (fun f b => Pi (cname f) (substs s (typ f)) b) body l.

Definition lams (l : list face) (body : nm) : nm := fold_right (fun f b => Lam (cname f) b) body l.

Fixpoint go (n : nat) (s : list (string * nm)) (R : list face) : nm :=
  match n with 0 => final | S n =>
  match find isJ R with
  | None => final
  | Some f =>
      let g := endp f in
      let (pre, rest) := split_at g R in
      let (mid, post) := split_at f rest in
      let a := srcOf (substs s (typ f)) in
      let gen := app mid post in
      let motive := pis s gen (substs s goal) in
      let s' := app s [(cname g, a); (cname f, Refl)] in
      apps (J (cname g) (cname f) motive (lams gen (go n s' (app pre gen))) (V (cname f)))
           (map (fun h => V (cname h)) gen)
  end end.
End Contract.

(** ** [Tr^d] *)

Section Gen.
Variable i : nat.
Variable tref : nat -> nm.

Definition fl (f : face) : nm := fillT tref (V "B") f.

Definition piF (l : list face) (body : nm) : nm := fold_right (fun f b => Pi (cname f) (fl f) b) body l.
Definition lamF (l : list face) (body : nm) : nm := fold_right (fun f b => Lam (cname f) b) body l.

Definition vertical (s : face) : bool := match lastc s with None => true | _ => false end.

Definition trT (d : nat) : nm :=
  let m := S d in Pi "B" (U i) (piF (trArgs m) (fl (ctop m))).

Definition trB (d : nat) : nm :=
  let m := S d in
  Lam "B" (lamF (trArgs m)
    (go fl vertical (fun s => setAt s d (Some true)) (fl (ctop m)) (V (cname (cbot m)))
        (S (List.length (tele m))) [] (tele m))).

(** ** [CP^k] *)

(** J-cells: dimension ≥ 1, and only [0]s after the last star. *)
Fixpoint zerosAfter (f : face) : bool :=
  match f with [] => true | o :: f => match o with Some false => zerosAfter f | _ => false end end.

Fixpoint isJcell (f : face) : bool :=
  match f with
  | [] => false
  | None :: f => if isJcell f then true else zerosAfter f
  | Some _ :: f => isJcell f
  end.

Definition endpoint (f : face) : face :=
  match lastStar f with Some j => setAt f j (Some true) | None => f end.

Definition base (k : nat) : face := repeat (Some false) k.

Definition cpCells (k : nat) : list face := tl (faces k).

(** The degenerate cube: vertices are the base point, cells are [refl]. *)
Definition degArg (k : nat) (f : face) : nm :=
  if Nat.eqb (dimf f) 0 then V (cname (base k)) else Refl.

Definition Pty (k : nat) : nm := piF (cpCells k) (U i).

Definition cpGoal (k : nat) : nm := apps (V "P") (map (fun f => V (cname f)) (cpCells k)).

Definition cpT (k : nat) : nm :=
  Pi "B" (U i) (Pi (cname (base k)) (V "B") (Pi "P" (Pty k)
    (Pi "p0" (apps (V "P") (map (degArg k) (cpCells k)))
      (piF (cpCells k) (cpGoal k))))).

Definition cpB (k : nat) : nm :=
  Lam "B" (Lam (cname (base k)) (Lam "P" (Lam "p0" (lamF (cpCells k)
    (go fl isJcell endpoint (cpGoal k) (V "p0") (S (List.length (cpCells k))) [] (cpCells k)))))).

(** [β]-laws, as statements to be proved by [eq_refl]. *)
Definition cpbetaT (cp : nm) (k : nat) : nm :=
  Pi "B" (U i) (Pi (cname (base k)) (V "B") (Pi "P" (Pty k)
    (Pi "p0" (apps (V "P") (map (degArg k) (cpCells k)))
      (Id (apps (V "P") (map (degArg k) (cpCells k)))
          (apps (cp @@ V "B" @@ V (cname (base k)) @@ V "P" @@ V "p0") (map (degArg k) (cpCells k)))
          (V "p0"))))).

(** [Tr^d] along the degenerate tube: top cells are the bottom cells,
    vertical cells are [refl]. *)
Definition degTop (d : nat) (s : face) : nm :=
  if vertical s then Refl else V (cname (setAt s d (Some false))).

Definition trdegT (tr : nat -> nm) (d : nat) : nm :=
  let m := S d in
  Pi "B" (U i) (piF (botProper m) (Pi (cname (cbot m)) (fl (cbot m))
    (Id (fl (cbot m))
        (apps (tr d @@ V "B") (app (map (fun s => V (cname s)) (botProper m))
                                 (app (map (degTop d) (tele m)) [V (cname (cbot m))])))
        (V (cname (cbot m)))))).
End Gen.

(** ** Combinatorics, checked for [k ≤ 5]: J-cells are in bijection with
    the non-base faces that are not J-cells, via [endpoint]; every
    endpoint precedes its J-cell; and the tube of [Tr^d] consists of
    J-cells for its vertical direction. *)
Definition pairing_ok (k : nat) : bool :=
  let F := cpCells k in
  let Js := filter isJcell F in
  let Es := filter (fun f => negb (isJcell f)) F in
  Nat.eqb (List.length Js) (List.length Es)
  && forallb (fun f => existsb (face_eqb (endpoint f)) Es) Js
  && forallb (fun e => Nat.eqb (List.length (filter (fun f => face_eqb (endpoint f) e) Js)) 1) Es
  && forallb (fun f => Nat.ltb (dimf (endpoint f)) (dimf f)) Js.

Lemma pairing_ok_small : forallb pairing_ok [1; 2; 3; 4; 5] = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Shallow printing to Coq syntax *)

(** Printing goes through token lists (an accumulator), since appending
    long strings overflows the stack of [vm_compute]. The driver joins
    the tokens; ["NL"] is a line break. *)
Definition NL : string := "NL".

Fixpoint ppa (t : nm) (acc : list string) : list string :=
  match t with
  | V x => x :: acc
  | Srt _ => "Type" :: acc
  | Pi x A B => "(forall (" :: x :: " : " :: ppa A ("), " :: ppa B (")" :: acc))
  | Lam x b => "(fun " :: x :: " => " :: ppa b (")" :: acc)
  | App (Lam x b) a =>
      if String.prefix "let:" x
      then "(let " :: substring 4 (String.length x - 4) x :: " := " :: ppa a (" in " :: ppa b (")" :: acc))
      else "(" :: "(fun " :: x :: " => " :: ppa b (")" :: " " :: ppa a (")" :: acc))
  | App (App (Lam a1 (Lam a2 (V a3))) T as F) t =>
      if String.eqb a1 "T" && String.eqb a2 "x" && String.eqb a3 "x"
      then "(" :: ppa t (" : " :: ppa T (")" :: acc))     (* ascription [Asc T t] *)
      else "(" :: ppa F (" " :: ppa t (")" :: acc))
  | App f a => "(" :: ppa f (" " :: ppa a (")" :: acc))
  | Id A a b => "(@eq " :: ppa A (" " :: ppa a (" " :: ppa b (")" :: acc)))
  | Refl => "eq_refl" :: acc
  | J y q P d e => "(match " :: ppa e (" as " :: q :: " in (_ = " :: y :: ") return "
                   :: ppa P (" with eq_refl => " :: ppa d (" end)" :: acc)))
  | _ => "ERROR" :: acc
  end.

Definition dstr (d : nat) : string :=
  match d with 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4" | _ => "N" end.

Definition trName (d : nat) : nm := V ("Tr" ++ dstr d).
Definition cpName (k : nat) : nm := V ("CP" ++ dstr k).

Definition defn (name : string) (T t : nm) (acc : list string) : list string :=
  "Definition " :: name :: " : " :: ppa T (" :=" :: NL :: "  " :: ppa t ("." :: NL :: NL :: acc)).

(** The generated file: [Tr^1 … Tr^dmax], [CP^1 … CP^kmax] and their
    [β]-laws. *)
Definition print_file (dmax kmax : nat) : list string :=
  fold_right (fun d acc =>
      defn ("Tr" ++ dstr d) (trT 0 trName d) (trB trName d)
     (defn ("Tr" ++ dstr d ++ "_deg") (trdegT 0 trName trName d)
        (Lam "B" (lamF (app (botProper (S d)) [cbot (S d)]) Refl)) acc))
    (fold_right (fun k acc =>
      defn ("CP" ++ dstr k) (cpT 0 trName k) (cpB trName k)
     (defn ("CP" ++ dstr k ++ "_beta") (cpbetaT 0 trName (cpName k) k)
        (Lam "B" (Lam (cname (base k)) (Lam "P" (Lam "p0" Refl)))) acc)) [] (seq 1 kmax))
    (seq 1 dmax).

(** ** Deep mode: the same terms with [Tr] inlined, as closed [N]-syntax *)
Fixpoint trDeep (n d : nat) : nm :=
  match n with 0 => Refl | S n => trB (fun d' => trDeep n d') d end.

Definition cpDeep (k : nat) : nm := cpB (trDeep (S k)) k.
Definition cpDeepT (k : nat) : nm := cpT 0 (trDeep (S k)) k.

Lemma cpDeep_closed : forallb (fun k => clb 0 (db [] (cpDeep k)) && clb 0 (db [] (cpDeepT k))) [1; 2; 3] = true.
Proof. vm_compute. reflexivity. Qed.
