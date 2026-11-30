(** * Codes for all type formers.

    For each type former there is a code in the appropriate universe. Its
    decoding is *definitionally* the semantic type former, checked by
    [reflexivity]. Together with "types are erased" (Universes.v), this
    gives [Decode-Erased] and [Decode-Eq-Erased] for every type former. *)

From IGTT Require Import Prelude Base Pi Universes Forall Rules Id Ext Closed.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Section Codes.
  Context {G : Ctx}.

  (** ** Dependent products, by domain and codomain sort *)

  Definition piRG (A : TmR G (UT G)) (B : TmR (extR G (ElT A)) (UG _)) : TmR G (UG G) :=
    @Build_TmR G (UG G)
      (fun g => {| gcC := forall a (c : tcC (te A g) a), gcC (te B (pair g a));
                   gcc0 := fun a c => gcc0 (te B (pair g a)) |})
      (fun g h f => forall a c, tc A g h a c -> tc B (pair g a) (pair h c) (f a c))
      (fun _ _ _ => sI).
  Lemma El_piRG A B : ElG (piRG A B) = PiRG (ElT A) (ElG B). Proof. reflexivity. Qed.

  Definition piRP (A : TmR G (UT G)) (B : TmG (extR G (ElT A)) (UP _)) : TmG G (UP G) :=
    @Build_TmG G (UP G)
      (fun g h => forall a c, tc A g h a c -> uc B (pair g a) (pair h c)) (fun _ _ _ => sI).
  Lemma El_piRP A B : ElP (piRP A B) = PiRP (ElT A) (ElP B). Proof. reflexivity. Qed.

  Definition piGG (A : TmR G (UG G)) (B : TmR (extG G (ElG A)) (UG _)) : TmR G (UG G) :=
    @Build_TmR G (UG G)
      (fun g => {| gcC := forall c : gcC (te A g), gcC (te B g); gcc0 := fun c => gcc0 (te B g) |})
      (fun g h f => forall c, tc A g h c -> tc B g (pair h c) (f c))
      (fun _ _ _ => sI).
  Lemma El_piGG A B : ElG (piGG A B) = PiGG (ElG A) (ElG B). Proof. reflexivity. Qed.

  Definition piGP (A : TmR G (UG G)) (B : TmG (extG G (ElG A)) (UP _)) : TmG G (UP G) :=
    @Build_TmG G (UP G) (fun g h => forall c, tc A g h c -> uc B g (pair h c)) (fun _ _ _ => sI).
  Lemma El_piGP A B : ElP (piGP A B) = PiGP (ElG A) (ElP B). Proof. reflexivity. Qed.

  Definition piPR (A : TmG G (UP G)) (B : TmR (extP G (ElP A)) (UT _)) : TmR G (UT G) :=
    @Build_TmR G (UT G) (fun g => te B g) (fun g h f k => uc A g h -> tc B g h f k) (fun _ _ _ => sI).
  Lemma El_piPR A B : ElT (piPR A B) = PiPR (ElP A) (ElT B). Proof. reflexivity. Qed.

  Definition piPG (A : TmG G (UP G)) (B : TmR (extP G (ElP A)) (UG _)) : TmR G (UG G) :=
    @Build_TmR G (UG G) (fun g => te B g) (fun g h f => uc A g h -> tc B g h f) (fun _ _ _ => sI).
  Lemma El_piPG A B : ElG (piPG A B) = PiPG (ElP A) (ElG B). Proof. reflexivity. Qed.

  Definition piPP (A : TmG G (UP G)) (B : TmG (extP G (ElP A)) (UP _)) : TmG G (UP G) :=
    @Build_TmG G (UP G) (fun g h => uc A g h -> uc B g h) (fun _ _ _ => sI).
  Lemma El_piPP A B : ElP (piPP A B) = PiPP (ElP A) (ElP B). Proof. reflexivity. Qed.

  (** ** Irrelevant functions into ghost types *)

  Definition forallGG (A : TmR G (UG G)) (B : TmR (extG G (ElG A)) (UG _)) : TmR G (UG G) :=
    @Build_TmR G (UG G) (fun g => te B g)
      (fun g h f => forall c, tc A g h c -> tc B g (pair h c) f) (fun _ _ _ => sI).
  Lemma El_forallGG A B : ElG (forallGG A B) = ForallG (ElG A) (ElG B). Proof. reflexivity. Qed.

  (** ** Identity types *)

  Definition idT (A : TmR G (UT G)) (a b : TmR G (ElT A)) : TmR G (UT G) :=
    @Build_TmR G (UT G)
      (fun g => {| tcE := EId (te a g) (te b g); tce0 := iderr;
                   tcC := fun _ => unit; tcc0 := fun _ => tt |})
      (fun g h p _ => IdV (tcC (te A g)) (tc a g h) (tc b g h) p)
      (fun _ _ _ => sI).
  Lemma El_idT A a b : ElT (idT A a b) = IdR (ElT A) a b. Proof. reflexivity. Qed.

  Definition idGT (A : TmR G (UG G)) (a b : TmG G (ElG A)) : TmR G (UT G) :=
    @Build_TmR G (UT G)
      (fun g => {| tcE := @EId unit tt tt; tce0 := iderr;
                   tcC := fun _ => unit; tcc0 := fun _ => tt |})
      (fun g h p _ => IdV (fun _ => gcC (te A g)) (uc a g h) (uc b g h) p)
      (fun _ _ _ => sI).
  Lemma El_idGT A a b : ElT (idGT A a b) = IdG (ElG A) a b. Proof. reflexivity. Qed.

  (** ** Modalities. A code formed under a restriction is given by its
      components in the remaining layers. *)

  Definition openCT (A : TmRC (toC G) (toRC (UT G))) : TmR G (UT G) :=
    @Build_TmR G (UT G) (ke A) (fun _ _ _ _ => sTrue) (fun _ _ _ => sI).
  Lemma El_openCT A : ElT (openCT A) = OpenC (ElTC (toC G) (ke A)). Proof. reflexivity. Qed.

  Definition openET (ae : forall g : ce G, TCode) : TmR G (UT G) :=
    @Build_TmR G (UT G)
      (fun g => {| tcE := tcE (ae g); tce0 := tce0 (ae g); tcC := fun _ => unit; tcc0 := fun _ => tt |})
      (fun _ _ _ _ => sTrue) (fun _ _ _ => sI).
  Lemma El_openET ae :
    ElT (openET ae) = OpenE (@Build_TyE G (fun g => tcE (ae g)) (fun g => tce0 (ae g))).
  Proof. reflexivity. Qed.

  Definition closedCT (A : TmR G (UT G)) : TmG G (UP G) :=
    @Build_TmG G (UP G)
      (fun g h => sEx (Sg (tcE (te A g)) (tcC (te A g))) (fun p => tc A g h (fst p) (snd p)))
      (fun _ _ _ => sI).
  Lemma El_closedCT A : ElP (closedCT A) = ClosedC (ElT A). Proof. reflexivity. Qed.

  Definition closedET (A : TmR G (UT G)) : TmR G (UG G) :=
    @Build_TmR G (UG G)
      (fun g => {| gcC := Sg (tcE (te A g)) (tcC (te A g));
                   gcc0 := pair (tce0 (te A g)) (tcc0 (te A g) (tce0 (te A g))) |})
      (fun g h p => tc A g h (fst p) (snd p)) (fun _ _ _ => sI).
  Lemma El_closedET A : ElG (closedET A) = ClosedE (ElT A). Proof. reflexivity. Qed.

  (** ** Extension types *)

  Definition extCT (A : TmR G (UT G)) (a : TmRC (toC G) (toRC (ElT A))) : TmG G (UP G) :=
    @Build_TmG G (UP G) (fun g h => tc A g h (ke a g) (kc a g h)) (fun _ _ _ => sI).
  Lemma El_extCT A a : ElP (extCT A a) = ExtC (ElT A) a. Proof. reflexivity. Qed.

  Definition extET (A : TmR G (UT G)) (ae : forall g, tcE (te A g)) : TmR G (UG G) :=
    @Build_TmR G (UG G)
      (fun g => {| gcC := tcC (te A g) (ae g); gcc0 := tcc0 (te A g) (ae g) |})
      (fun g h c => tc A g h (ae g) c) (fun _ _ _ => sI).
  Lemma El_extET A ae : ElG (extET A ae) = ExtE (ElT A) ae. Proof. reflexivity. Qed.

  (** ** Unit and empty *)
  Lemma El_one : ElP (@one G) = @Build_TyP G (fun _ _ => sTrue). Proof. reflexivity. Qed.
End Codes.

(** ** [Decode-Eq-Erased] in action

    [{A | ¶_e ↪ a}] for two boundaries with the same erased component are
    equal types under [¶_c], even when the codes differ. *)
Lemma ext_codes_same_type_in_c {G} (A : TmR G (UT G)) (a1 a2 : TmR G (ElT A)) :
  te a1 = te a2 -> toGC (ElG (extET A (te a1))) = toGC (ElG (extET A (te a2))).
Proof. intros H. now rewrite H. Qed.
