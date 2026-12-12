(** * The phase-0 Kripke relation for the MLTT fragment, proofs exempt (milestone 2).

    Worlds are contexts without [¶]; Kripke morphisms are well-typed
    renamings into such contexts ([Wr]). A pack [LR l rec Δ N k P] says
    that [N] (of sort [k]) is a reducible type at level [l], with
    elements [P]. [rec m] is the relation at a lower level [m], used by
    universes. Each clause takes the predicate [P] up to extensional
    equality ([PE]), so that inversion is direct and levels can be
    changed.

    Indices are "head-normal" types ([HN]): normal codes, except that the
    endpoints of identity types are arbitrary (the context of a [J]
    motive has [Id(A, x, y)] for variables [x], [y], which are not normal
    at a [Π]-type). Propositions are trivial packs: their elements are
    typed MLTT terms ([Pprop]); this is where (P3) is used. The relation
    is on MLTT terms only; typings and equalities of elements are within
    the class of the sort ([TypC], [TmC]).

    Elements:
    - universes: codes equal to a code [N'] normal at every larger
      universe ([NTup]) with a pack at the level of its universe;
    - [Π], [Σ]: Kripke families; the codomain at an argument is a
      normal type [NB] (it becomes the inferred type of a neutral);
    - sums, identity types, neutral types: canonical elements or a
      neutral normal form whose inferred type is head-normal and equal in
      the class ([NeS]);
    - the relevant unit: everything. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CTy RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen RDNfLGen2.

Definition W (D : ctx) : Prop := wf D /\ ~ haspred D.
Definition Wr (D : ctx) (r : nat -> nat) (G : ctx) : Prop := wren D r G /\ ~ haspred D.

Definition TypC (D : ctx) (t A : tm) (k : kind) : Prop := exists k0, samecls k0 k /\ typ D t A k0.
Definition TmC (D : ctx) (t u A : tm) (k : kind) : Prop := exists k0, samecls k0 k /\ tmeq D t u A k0.

Definition NT (D : ctx) (N : tm) (k : kind) : Prop := nfLx True D N (tsort k) (usort k) /\ mlttS N.

(** Normal at every larger universe. *)
Definition NTup (D : ctx) (N : tm) (k : kind) : Prop :=
  mlttS N /\ forall j kN, kle k j -> kle (usort j) kN -> nfLx True D N (tsort j) kN.

(** ** Head-normal types *)
Inductive HN : ctx -> tm -> kind -> Prop :=
| HNprop D T : isty D T kP -> HN D T kP
| HNsort D k' k : notP k -> HN D (tsort k') k
| HNunitT D k : notP k -> HN D tunitT k
| HNpi D kA kB F B k : notP k -> isty D F kA -> HN D F kA -> HN (evar F kA :: D) B kB -> HN D (tpi kA kB F B) k
| HNsig D kA kB F B k : notP k -> isty D F kA -> HN D F kA -> HN (evar F kA :: D) B kB -> HN D (tsig kA kB F B) k
| HNsum D k0 A1 A2 k : notP k -> HN D A1 k0 -> HN D A2 k0 -> HN D (tsum k0 A1 A2) k
| HNid D kA A0 a b k : notP k -> HN D A0 kA -> HN D (tid kA A0 a b) k
| HNne D N T kn k : notP k -> neLx True D N T kn -> notP kn -> HN D N k.

(** A neutral with a normal form, inferring a head-normal type equal to [N]. *)
Definition NeS (D : ctx) (t N : tm) (k : kind) : Prop :=
  exists n T kn, neLx True D n T kn /\ samecls kn k /\ HN D T kn /\ mlttS T /\ tyeqk D T N kn /\
    mlttS n /\ TmC D t n N k.

(** ** The packs *)
Section LR.
Variable l : nat.
Variable rec : nat -> ctx -> tm -> kind -> (tm -> Prop) -> Prop.

Definition Pprop (D : ctx) (N : tm) : tm -> Prop := fun t => typ D t N kP /\ mlttS t.

Definition PU (D : ctx) (k' k : kind) : tm -> Prop := fun X =>
  TypC D X (tsort k') k /\ mlttS X /\
  exists N' k'' P', kle k'' k' /\ NTup D N' k'' /\ TmC D X N' (tsort k') k /\ rec (rank k'') D N' k'' P'.

Definition Pne (D : ctx) (N : tm) (k : kind) : tm -> Prop := fun t => TypC D t N k /\ mlttS t /\ NeS D t N k.

Definition PunitT (D : ctx) (k : kind) : tm -> Prop := fun t => TypC D t tunitT k /\ mlttS t.

Definition Ppi (D : ctx) (N : tm) (k kB : kind) (PF : ctx -> (nat -> nat) -> tm -> Prop)
  (PG : ctx -> (nat -> nat) -> tm -> tm -> Prop) : tm -> Prop := fun t =>
  TypC D t N k /\ mlttS t /\ forall D' r a, Wr D' r D -> PF D' r a -> PG D' r a (tapp kB (ren r t) a).

Definition Psig (D : ctx) (N : tm) (k kA kB : kind) (PF : ctx -> (nat -> nat) -> tm -> Prop)
  (PG : ctx -> (nat -> nat) -> tm -> tm -> Prop) : tm -> Prop := fun t =>
  TypC D t N k /\ mlttS t /\ forall D' r, Wr D' r D ->
  PF D' r (tfst kA kB (ren r t)) /\ PG D' r (tfst kA kB (ren r t)) (tsnd kA kB (ren r t)).

Definition Psum (D : ctx) (N : tm) (k k0 : kind) (P1 P2 : tm -> Prop) : tm -> Prop := fun t =>
  TypC D t N k /\ mlttS t /\
  ((exists a, P1 a /\ TmC D t (tinl k0 a) N k) \/ (exists b, P2 b /\ TmC D t (tinr k0 b) N k) \/ NeS D t N k).

Definition Pid (D : ctx) (N : tm) (k kA : kind) (PA : tm -> Prop) : tm -> Prop := fun p =>
  TypC D p N k /\ mlttS p /\ ((exists x, PA x /\ TmC D p (trefl kA x) N k) \/ NeS D p N k).

Inductive LR : ctx -> tm -> kind -> (tm -> Prop) -> Prop :=
| LRprop D N P : W D -> isty D N kP -> (forall t, P t <-> Pprop D N t) -> LR D N kP P
| LRU D k' k P : W D -> rank k' < l -> kle (usort k') k -> (forall t, P t <-> PU D k' k t) -> LR D (tsort k') k P
| LRne D N k T kn P : W D -> notP k -> isty D N k -> neLx True D N T kn -> notP kn -> mlttS N ->
    (forall t, P t <-> Pne D N k t) -> LR D N k P
| LRunitT D k P : W D -> kle (kT 0) k -> (forall t, P t <-> PunitT D k t) -> LR D tunitT k P
| LRpi D k kA kB F B PF PG P : W D -> notP k -> kle (kpi kA kB) k -> isty D (tpi kA kB F B) k ->
    HN D (tpi kA kB F B) k -> mlttS F -> mlttS B ->
    (forall D' r, Wr D' r D -> LR D' (ren r F) kA (PF D' r)) ->
    (forall D' r a, Wr D' r D -> PF D' r a -> exists NB, NT D' NB kB /\
       tyeqk D' (inst1 (ren (upr r) B) a) NB kB /\ LR D' NB kB (PG D' r a)) ->
    (forall t, P t <-> Ppi D (tpi kA kB F B) k kB PF PG t) -> LR D (tpi kA kB F B) k P
| LRsig D k kA kB F B PF PG P : W D -> notP k -> kle (ksig kA kB) k -> isty D (tsig kA kB F B) k ->
    HN D (tsig kA kB F B) k -> mlttS F -> mlttS B ->
    (forall D' r, Wr D' r D -> LR D' (ren r F) kA (PF D' r)) ->
    (forall D' r a, Wr D' r D -> PF D' r a -> exists NB, NT D' NB kB /\
       tyeqk D' (inst1 (ren (upr r) B) a) NB kB /\ LR D' NB kB (PG D' r a)) ->
    (forall t, P t <-> Psig D (tsig kA kB F B) k kA kB PF PG t) -> LR D (tsig kA kB F B) k P
| LRsum D k k0 A1 A2 P1 P2 P : W D -> notP k -> sumsort k0 -> kle k0 k -> isty D (tsum k0 A1 A2) k ->
    HN D (tsum k0 A1 A2) k -> mlttS A1 -> mlttS A2 -> LR D A1 k0 P1 -> LR D A2 k0 P2 ->
    (forall t, P t <-> Psum D (tsum k0 A1 A2) k k0 P1 P2 t) -> LR D (tsum k0 A1 A2) k P
| LRid D k kA A0 a b PA P : W D -> notP k -> kle (kT (lvl kA)) k -> isty D (tid kA A0 a b) k ->
    HN D (tid kA A0 a b) k -> mlttS A0 -> mlttS a -> mlttS b -> LR D A0 kA PA -> PA a -> PA b ->
    (forall t, P t <-> Pid D (tid kA A0 a b) k kA PA t) -> LR D (tid kA A0 a b) k P.
End LR.

(** ** Induction with hypotheses for the codomain packs (nested in [∃]) *)
Section LRind.
Variable l : nat.
Variable rec : nat -> ctx -> tm -> kind -> (tm -> Prop) -> Prop.
Variable Q : ctx -> tm -> kind -> (tm -> Prop) -> Prop.

Hypothesis Hprop : forall D N P, W D -> isty D N kP -> (forall t, P t <-> Pprop D N t) -> Q D N kP P.
Hypothesis HU : forall D k' k P, W D -> rank k' < l -> kle (usort k') k ->
  (forall t, P t <-> PU rec D k' k t) -> Q D (tsort k') k P.
Hypothesis Hne : forall D N k T kn P, W D -> notP k -> isty D N k -> neLx True D N T kn -> notP kn -> mlttS N ->
  (forall t, P t <-> Pne D N k t) -> Q D N k P.
Hypothesis HunitT : forall D k P, W D -> kle (kT 0) k -> (forall t, P t <-> PunitT D k t) -> Q D tunitT k P.
Hypothesis Hpi : forall D k kA kB F B PF PG P, W D -> notP k -> kle (kpi kA kB) k -> isty D (tpi kA kB F B) k ->
  HN D (tpi kA kB F B) k -> mlttS F -> mlttS B ->
  (forall D' r, Wr D' r D -> LR l rec D' (ren r F) kA (PF D' r) /\ Q D' (ren r F) kA (PF D' r)) ->
  (forall D' r a, Wr D' r D -> PF D' r a -> exists NB, NT D' NB kB /\ tyeqk D' (inst1 (ren (upr r) B) a) NB kB /\ LR l rec D' NB kB (PG D' r a) /\ Q D' NB kB (PG D' r a)) ->
  (forall t, P t <-> Ppi D (tpi kA kB F B) k kB PF PG t) -> Q D (tpi kA kB F B) k P.
Hypothesis Hsig : forall D k kA kB F B PF PG P, W D -> notP k -> kle (ksig kA kB) k -> isty D (tsig kA kB F B) k ->
  HN D (tsig kA kB F B) k -> mlttS F -> mlttS B ->
  (forall D' r, Wr D' r D -> LR l rec D' (ren r F) kA (PF D' r) /\ Q D' (ren r F) kA (PF D' r)) ->
  (forall D' r a, Wr D' r D -> PF D' r a -> exists NB, NT D' NB kB /\ tyeqk D' (inst1 (ren (upr r) B) a) NB kB /\ LR l rec D' NB kB (PG D' r a) /\ Q D' NB kB (PG D' r a)) ->
  (forall t, P t <-> Psig D (tsig kA kB F B) k kA kB PF PG t) -> Q D (tsig kA kB F B) k P.
Hypothesis Hsum : forall D k k0 A1 A2 P1 P2 P, W D -> notP k -> sumsort k0 -> kle k0 k -> isty D (tsum k0 A1 A2) k ->
  HN D (tsum k0 A1 A2) k -> mlttS A1 -> mlttS A2 -> LR l rec D A1 k0 P1 -> Q D A1 k0 P1 ->
  LR l rec D A2 k0 P2 -> Q D A2 k0 P2 ->
  (forall t, P t <-> Psum D (tsum k0 A1 A2) k k0 P1 P2 t) -> Q D (tsum k0 A1 A2) k P.
Hypothesis Hid : forall D k kA A0 a b PA P, W D -> notP k -> kle (kT (lvl kA)) k -> isty D (tid kA A0 a b) k ->
  HN D (tid kA A0 a b) k -> mlttS A0 -> mlttS a -> mlttS b -> LR l rec D A0 kA PA -> Q D A0 kA PA -> PA a -> PA b ->
  (forall t, P t <-> Pid D (tid kA A0 a b) k kA PA t) -> Q D (tid kA A0 a b) k P.

Fixpoint LR_ind' D N k P (H : LR l rec D N k P) {struct H} : Q D N k P :=
  match H with
  | LRprop _ _ D N P w i pe => Hprop D N P w i pe
  | LRU _ _ D k' k P w r0 kl pe => HU D k' k P w r0 kl pe
  | LRne _ _ D N k T kn P w n i ne n0 m pe => Hne D N k T kn P w n i ne n0 m pe
  | LRunitT _ _ D k P w kl pe => HunitT D k P w kl pe
  | LRpi _ _ D k kA kB F B PF PG P w n kl i hn mF mB HF HG pe =>
      Hpi D k kA kB F B PF PG P w n kl i hn mF mB
        (fun D' r wr => conj (HF D' r wr) (LR_ind' _ _ _ _ (HF D' r wr)))
        (fun D' r a wr h => match HG D' r a wr h with
                            | ex_intro _ NB (conj n1 (conj e1 L1)) =>
                                ex_intro _ NB (conj n1 (conj e1 (conj L1 (LR_ind' _ _ _ _ L1)))) end)
        pe
  | LRsig _ _ D k kA kB F B PF PG P w n kl i hn mF mB HF HG pe =>
      Hsig D k kA kB F B PF PG P w n kl i hn mF mB
        (fun D' r wr => conj (HF D' r wr) (LR_ind' _ _ _ _ (HF D' r wr)))
        (fun D' r a wr h => match HG D' r a wr h with
                            | ex_intro _ NB (conj n1 (conj e1 L1)) =>
                                ex_intro _ NB (conj n1 (conj e1 (conj L1 (LR_ind' _ _ _ _ L1)))) end)
        pe
  | LRsum _ _ D k k0 A1 A2 P1 P2 P w n s kl i hn m1 m2 L1 L2 pe =>
      Hsum D k k0 A1 A2 P1 P2 P w n s kl i hn m1 m2 L1 (LR_ind' _ _ _ _ L1) L2 (LR_ind' _ _ _ _ L2) pe
  | LRid _ _ D k kA A0 a b PA P w n kl i hn m0 ma mb L0 pa pb pe =>
      Hid D k kA A0 a b PA P w n kl i hn m0 ma mb L0 (LR_ind' _ _ _ _ L0) pa pb pe
  end.
End LRind.

(** ** Levels *)
Fixpoint Rb (l : nat) : nat -> ctx -> tm -> kind -> (tm -> Prop) -> Prop :=
  match l with
  | 0 => fun _ _ _ _ _ => False
  | S l' => fun m D N k P => if Nat.eqb m l' then LR l' (Rb l') D N k P else Rb l' m D N k P
  end.

Definition R (l : nat) : ctx -> tm -> kind -> (tm -> Prop) -> Prop := LR l (Rb l).

Lemma Rb_spec l : forall m, m < l -> forall D N k P, Rb l m D N k P <-> R m D N k P.
Proof.
  induction l as [|l IH]; intros m Hm D N k P; [lia |]. cbn.
  destruct (Nat.eqb m l) eqn:E.
  - apply Nat.eqb_eq in E. subst m. reflexivity.
  - apply Nat.eqb_neq in E. apply IH. lia.
Qed.

(** ** Sorts *)
Lemma kle_refl0 k : kle k k.
Proof. destruct k; cbn; auto. Qed.

Lemma kle_trans0 k1 k2 k3 : kle k1 k2 -> kle k2 k3 -> kle k1 k3.
Proof. destruct k1, k2, k3; cbn; intros; try contradiction; auto; lia. Qed.

Lemma kle_samecls k k' : kle k k' -> samecls k k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma kle_rank k k' : kle k k' -> rank k <= rank k'.
Proof. destruct k, k'; cbn; intros; try contradiction; lia. Qed.

Lemma kle_kleq k k' : kle k k' -> kleq k k'.
Proof. destruct k, k'; cbn; auto. Qed.

Lemma notP_usort k : notP (usort k).
Proof. destruct k; exact Logic.I. Qed.

Lemma kle_notP' k k' : kle k k' -> notP k -> notP k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma samecls_notP k k' : samecls k k' -> notP k -> notP k'.
Proof. destruct k, k'; cbn; tauto. Qed.

Lemma samecls_P k : samecls k kP -> k = kP.
Proof. destruct k; cbn; tauto. Qed.

(** ** Monotonicity in the level *)

Lemma PU_rec_iff (rec rec' : nat -> ctx -> tm -> kind -> (tm -> Prop) -> Prop) D k' k :
  (forall m, m <= rank k' -> forall D N k P, rec m D N k P <-> rec' m D N k P) ->
  forall X, PU rec D k' k X <-> PU rec' D k' k X.
Proof.
  intros H X. unfold PU. split; intros (h1 & h2 & N' & k'' & P' & h3 & h4 & h5 & h6);
    (split; [exact h1 | split; [exact h2 | exists N', k'', P'; split; [exact h3 | split; [exact h4 | split; [exact h5 |]]]]]);
    apply H; try assumption; apply kle_rank; assumption.
Qed.

Lemma R_mono l l' D N k P : R l D N k P -> l <= l' -> R l' D N k P.
Proof.
  intros H Hl. unfold R in *. revert D N k P H.
  apply (LR_ind' l (Rb l) (fun D N k P => LR l' (Rb l') D N k P)); intros.
  - eapply LRprop; eassumption.
  - eapply LRU; [eassumption | lia | eassumption |].
    intros t. rewrite H2. apply PU_rec_iff. intros m Hm D' N' k0 P'.
    rewrite (Rb_spec l m ltac:(lia)), (Rb_spec l' m ltac:(lia)). reflexivity.
  - eapply LRne; eassumption.
  - eapply LRunitT; eassumption.
  - eapply LRpi; eauto.
    + intros D' r w. exact (proj2 (H6 D' r w)).
    + intros D' r a w h. destruct (H7 D' r a w h) as (NB & ? & ? & ? & ?). eauto.
  - eapply LRsig; eauto.
    + intros D' r w. exact (proj2 (H6 D' r w)).
    + intros D' r a w h. destruct (H7 D' r a w h) as (NB & ? & ? & ? & ?). eauto.
  - eapply LRsum; eauto.
  - eapply LRid; eauto.
Qed.

(** ** Basic properties *)

Lemma LR_W l rec D N k P : LR l rec D N k P -> W D.
Proof. destruct 1; assumption. Qed.

Lemma LR_isty l rec D N k P : LR l rec D N k P -> isty D N k.
Proof.
  destruct 1; try assumption.
  - destruct H as [Hw _]. eapply isty_kleq; [apply kle_kleq; eassumption |].
    apply decode. apply ty_sort_sort. exact Hw.
  - destruct H as [Hw _]. eapply isty_kleq; [apply kle_kleq; eassumption |].
    apply decode, ty_unitTform, Hw.
Qed.

Lemma LR_el l rec D N k P t : LR l rec D N k P -> P t -> TypC D t N k /\ mlttS t.
Proof.
  destruct 1; intros Ht;
    match goal with E : forall t, _ <-> _ |- _ => apply E in Ht end;
    cbn [Pprop PU Pne PunitT Ppi Psig Psum Pid] in Ht;
    first [ destruct Ht as [h1 [h2 _]]; split; assumption
          | destruct Ht as [h1 h2]; split; [exists kP; split; [exact Logic.I | exact h1] | exact h2]
          | destruct Ht as [h1 h2]; split; assumption ].
Qed.

Lemma LR_HN l rec D N k P : LR l rec D N k P -> HN D N k.
Proof.
  destruct 1; try assumption.
  - apply HNprop; assumption.
  - apply HNsort. eapply kle_notP'; [eassumption | apply notP_usort].
  - eapply HNne; eassumption.
  - apply HNunitT. eapply kle_notP'; [eassumption | exact Logic.I].
Qed.

(** ** Head-normal types: renaming and head *)

Lemma HN_ren D T k : HN D T k -> forall D' r, wren D' r D -> HN D' (ren r T) k.
Proof.
  induction 1; intros D' r w; cbn [ren].
  - apply HNprop. eapply ren_isty; eassumption.
  - apply HNsort; assumption.
  - apply HNunitT; assumption.
  - apply HNpi; [assumption | eapply ren_isty; eassumption | eauto |].
    apply IHHN2. apply wren_up_isty; [eapply ren_isty; eassumption | exact w].
  - apply HNsig; [assumption | eapply ren_isty; eassumption | eauto |].
    apply IHHN2. apply wren_up_isty; [eapply ren_isty; eassumption | exact w].
  - apply HNsum; eauto.
  - apply HNid; eauto.
  - eapply HNne; [assumption | exact (proj2 (nfLx_ren True) _ _ _ _ H0 _ _ w) | assumption].
Qed.

Lemma HN_head D T k : HN D T k -> notP k ->
  (whnf phc T /\ canonical T /\ chead T <> 0) \/ (exists T' kn, neLx True D T T' kn /\ notP kn).
Proof.
  destruct 1; intros Hk; try (left; cbn; repeat split; discriminate || exact Logic.I).
  - destruct Hk.
  - right. eauto.
Qed.

Theorem HN_same_head G N1 N2 k1 k2 k : ~ haspred G -> HN G N1 k1 -> HN G N2 k2 -> notP k1 -> notP k2 ->
  tyeq G N1 N2 k -> chead N1 = chead N2.
Proof.
  intros Hn H1 H2 P1 P2 E.
  destruct (HN_head _ _ _ H1 P1) as [(w1 & c1 & h1) | (T1 & kn1 & M1 & Q1)];
  destruct (HN_head _ _ _ H2 P2) as [(w2 & c2 & h2) | (T2 & kn2 & M2 & Q2)].
  - exact (noconf0 _ _ _ _ Hn E w1 c1 w2 c2).
  - exfalso. exact (neLx_not_canonical _ _ _ _ _ _ _ Hn M2 Q2 (tyeq_sym _ _ _ _ E) w1 c1 h1).
  - exfalso. exact (neLx_not_canonical _ _ _ _ _ _ _ Hn M1 Q1 E w2 c2 h2).
  - rewrite (neLx_chead _ _ _ _ _ M1), (neLx_chead _ _ _ _ _ M2). reflexivity.
Qed.

(** Normal codes are head-normal. *)
Lemma code_prop G v k1 : kle (usort kP) k1 -> typ G v (tsort kP) k1 -> isty G v kP.
Proof.
  intros Hk H. apply decode. eapply typ_lower; [apply kle_kleq; exact Hk | | exact H].
  apply decode, ty_sort_sort, (typ_wf _ _ _ _ H).
Qed.

Lemma notP_kle0 k : notP k -> kle (usort kP) k.
Proof. destruct k; cbn; tauto || lia. Qed.

Ltac hn_ih := match goal with
  | IH : forall k, tsort ?u = tsort k -> notP _ -> HN ?G ?v k |- HN ?G ?v ?u => apply IH; [reflexivity | apply notP_usort]
  end.

Lemma NT_HN_gen :
  forall G v A k1, nfLx True G v A k1 -> forall k, A = tsort k -> notP k1 -> HN G v k.
Proof.
  intros G v A k1 H. revert H.
  apply (nfLx_mut True (fun G v A k1 _ => forall k, A = tsort k -> notP k1 -> HN G v k) (fun _ _ _ _ _ => True));
    intros; try exact Logic.I; try discriminate;
    repeat match goal with H : tsort _ = tsort _ |- _ => injection H as <- end;
    repeat match goal with H : ?A = tsort _ |- _ => subst A end;
    try contradiction;
    idtac.
  all: match goal with |- HN _ _ ?u => destruct u as [iu|] end;
    try (match goal with Ht : typ _ _ (tsort kP) ?kk |- _ =>
           apply HNprop; apply (code_prop _ _ kk); [first [assumption | apply notP_kle0; assumption] | exact Ht] end);
    try (exfalso; match goal with H : kle _ _ |- _ => cbn in H; exact H end).
  all: first [ apply HNsort; exact Logic.I
             | apply HNunitT; exact Logic.I
             | apply HNpi; [exact Logic.I | apply decode; eapply nfLx_typ; eassumption | hn_ih | hn_ih]
             | apply HNsig; [exact Logic.I | apply decode; eapply nfLx_typ; eassumption | hn_ih | hn_ih]
             | apply HNsum; [exact Logic.I | hn_ih | hn_ih]
             | apply HNid; [exact Logic.I | hn_ih]
             | (match goal with C : cumL _ _ _ _ _ |- _ => destruct C as [Cs _] end;
                eapply HNne; [exact Logic.I | eassumption | eapply samecls_notP; [apply samecls_sym; exact Cs | assumption]])
             | idtac ].
Qed.

Lemma NT_HN D N k : NT D N k -> HN D N k.
Proof. intros [H _]. exact (NT_HN_gen _ _ _ _ H _ eq_refl (notP_usort _)). Qed.

Lemma NTup_NT D N k : NTup D N k -> NT D N k.
Proof. intros [M H]. split; [apply H; [apply kle_refl0 | apply kle_refl0] | exact M]. Qed.

Print Assumptions R_mono.
