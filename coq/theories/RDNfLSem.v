(** * Semantic substitutions and evaluation (milestone 4a).

    - [Sem D t T k]: [t] is an element of a pack at a type equal to [T]
      at phase 0, at a sort of the class of [k].
    - [SS D s G]: [s] is a well-typed MLTT substitution whose values are
      semantic at the substituted types.
    - [Clo n D t T k]: [t] is equal to a closure: an introduction form
      [u] (of size at most [n]) under a semantic substitution.
    - [Eval n D t T k := Sem D t T k \/ Clo n D t T k].

    Inversion lemmas for the packs at each head, cumulativity of universe
    elements, and the extraction of normal codes ([Sem_code]). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRenC NSubstTyp NLift Presup NRed NLRe
  CNf CNfDet CNfAux CNfSound CTy Functionality NFund1 RDN0Inj RDExist RDNfL RDNfLx RDNfLNoconf RDNfLGen RDNfLRen
  RDNfLGen2 RDNfLRel RDNfLRel2 RDNfLIrr RDNfLClos RDNfLUp RDNfLReflect.

(** ** Size of MLTT terms *)

Fixpoint msz (t : tm) : nat :=
  match t with
  | tpi _ _ A B | tsig _ _ A B => S (msz A + msz B)
  | tlam _ A b => S (msz A + msz b)
  | tapp _ f a => S (msz f + msz a)
  | texfalso _ B a => S (msz B + msz a)
  | tid _ A a b => S (msz A + msz a + msz b)
  | trefl _ a => S (msz a)
  | tJ _ _ A B d a b e => S (msz A + msz B + msz d + msz a + msz b + msz e)
  | tpair _ _ a b => S (msz a + msz b)
  | tfst _ _ p | tsnd _ _ p => S (msz p)
  | tsum _ A B => S (msz A + msz B)
  | tinl _ a | tinr _ a => S (msz a)
  | tcase _ _ A B C l r s => S (msz A + msz B + msz C + msz l + msz r + msz s)
  | tclosed _ A => S (msz A)
  | tcbox a => S (msz a)
  | tletbox _ _ A B a b => S (msz A + msz B + msz a + msz b)
  | _ => 1
  end.

(** ** Semantic elements *)

Definition Sem (D : ctx) (t T : tm) (k : kind) : Prop :=
  exists l N k' P, samecls k' k /\ R l D N k' P /\ tyeqk D T N k' /\ P t.

Lemma Sem_of l D N k P t T k0 : R l D N k P -> P t -> tyeqk D T N k -> samecls k k0 -> Sem D t T k0.
Proof. intros H h E s. exists l, N, k, P. auto. Qed.

Lemma Sem_in l D N k P t T k0 : R l D N k P -> Sem D t T k0 -> samecls k k0 -> tyeqk D T N k -> P t.
Proof.
  intros H (l' & N' & k' & P' & s' & H' & E' & h) s E.
  apply (R_irr _ _ _ _ _ H' _ _ _ _ H).
  - eapply samecls_trans; [exact s' | apply samecls_sym, s].
  - eapply tyeqk_trans; [apply tyeqk_sym; exact E' |]. apply (tyeqk_samecls _ _ _ k); [| exact E].
    eapply samecls_trans; [exact s | apply samecls_sym, s'].
  - exact h.
Qed.

Lemma Sem_conv D t T T' k : Sem D t T k -> tyeqk D T T' k -> Sem D t T' k.
Proof.
  intros (l & N & k' & P & s & H & E & h) E'. exists l, N, k', P. split; [exact s | split; [exact H | split; [| exact h]]].
  eapply tyeqk_trans; [apply tyeqk_sym; apply (tyeqk_samecls _ _ _ k); [apply samecls_sym, s | exact E'] | exact E].
Qed.

Lemma Sem_cls D t T k k' : samecls k k' -> Sem D t T k -> Sem D t T k'.
Proof.
  intros s (l & N & k0 & P & s0 & H & E & h). exists l, N, k0, P. split; [eapply samecls_trans; eassumption | auto].
Qed.

Lemma Sem_el D t T k : Sem D t T k -> mlttS t /\ exists k0, samecls k0 k /\ TypC D t T k0.
Proof.
  intros (l & N & k' & P & s & H & E & h). destruct (LR_el _ _ _ _ _ _ _ H h) as [T1 M]. split; [exact M |].
  destruct E as [j E]. exists (kcls k' j). split; [eapply samecls_trans; [apply samecls_sym, samecls_kcls | exact s] |].
  apply (TypC_conv _ _ N). { apply (TypC_cls _ _ _ k'); [apply samecls_kcls | exact T1]. }
  - apply (tyeqk_of _ _ _ (kcls k' j)); [apply samecls_refl | apply tyeq_sym, E].
  - exact (tyeq_isty_l _ _ _ _ E).
Qed.

Lemma Sem_wk D t T k D' r : Sem D t T k -> Wr D' r D -> Sem D' (ren r t) (ren r T) k.
Proof.
  intros (l & N & k' & P & s & H & E & h) w. destruct (R_wk _ _ _ _ _ H _ _ w) as (Q & HQ & M).
  exists l, (ren r N), k', Q. split; [exact s | split; [exact HQ | split; [exact (tyeqk_wren _ _ _ _ _ _ E w) | exact (M _ h)]]].
Qed.

Lemma Sem_prop D t T : W D -> typ D t T kP -> mlttS t -> Sem D t T kP.
Proof.
  intros w H m. exists 0, T, kP, (Pprop D T). split; [exact Logic.I |].
  split; [eapply LRprop; [exact w | exact (typ_isty _ _ _ _ H) | intros; reflexivity] |].
  split; [exact (tyeqk_refl _ _ _ (typ_isty _ _ _ _ H)) | split; assumption].
Qed.

Lemma Sem_clos D t t' T k : Sem D t T k -> TmC D t t' T k -> mlttS t' -> Sem D t' T k.
Proof.
  intros (l & N & k' & P & s & H & E & h) Et m. exists l, N, k', P. split; [exact s | split; [exact H | split; [exact E |]]].
  apply (R_clos _ _ _ _ _ H _ _ h); [| exact m].
  apply (TmC_conv' _ _ _ T _ k); [exact Et | exact (samecls_sym _ _ s) | | exact (LR_isty _ _ _ _ _ _ H)].
  apply (tyeqk_samecls _ _ _ k'); [exact s | exact E].
Qed.

(** ** Semantic substitutions *)

Definition SS (D : ctx) (s : nat -> tm) (G : ctx) : Prop :=
  W D /\ wsub D s G /\ (forall x, mlttS (s x)) /\
  (forall x A k, lookup G x A k -> Sem D (s x) (subst s A) k).

Lemma wsub_wk D s G D' r : wsub D s G -> wren D' r D -> wsub D' (fun x => ren r (s x)) G.
Proof.
  intros (Hwf & Hl & Hp & Hc) w. pose proof w as (Hwf' & Hl' & Hp' & Hc').
  split; [exact Hwf' | split; [| split]].
  - intros n A k L. rewrite <- ren_subst. exact (ren_typ _ _ _ _ _ _ (Hl _ _ _ L) w).
  - intros h. exact (Hp' (Hp h)).
  - intros n A k L. rewrite <- ren_subst. exact (ren_typ _ _ _ _ _ _ (Hc _ _ _ L) (wren_lock _ _ _ _ w)).
Qed.

Lemma SS_wk D s G D' r : SS D s G -> Wr D' r D -> SS D' (fun x => ren r (s x)) G.
Proof.
  intros (w & ws & m & h) wr. split; [exact (Wr_W _ _ _ wr) | split; [exact (wsub_wk _ _ _ _ _ ws (proj1 wr)) | split]].
  - intros x. apply mlttS_ren, m.
  - intros x A k L. rewrite <- ren_subst. exact (Sem_wk _ _ _ _ _ _ (h _ _ _ L) wr).
Qed.

Lemma subst_scons_wk a s A : subst (scons a s) (wk A) = subst s A.
Proof. unfold wk. rewrite subst_ren. apply subst_ext. intros n; reflexivity. Qed.

Lemma SS_cons D s G A k a : SS D s G -> typ D a (subst s A) k -> Sem D a (subst s A) k -> mlttS a ->
  SS D (scons a s) (evar A k :: G).
Proof.
  intros (w & ws & m & h) Ta Sa ma. split; [exact w | split; [exact (wsub_scons _ _ _ _ _ _ ws Ta) | split]].
  - intros [|x]; [exact ma | apply m].
  - intros x B kB L. inversion L; subst.
    + rewrite subst_scons_wk. exact Sa.
    + rewrite subst_scons_wk. cbn. apply h. assumption.
Qed.

(** ** Closures and evaluation *)

Definition intro (u : tm) : Prop :=
  match u with tlam _ _ _ | tpair _ _ _ _ | tinl _ _ | tinr _ _ | trefl _ _ => True | _ => False end.

Definition Clo (n : nat) (D : ctx) (t T : tm) (k : kind) : Prop :=
  exists G u U kU s, msz u <= n /\ intro u /\ typ G u U kU /\ samecls kU k /\ notP kU /\ mlttS u /\
    ~ haspred G /\ SS D s G /\ mlttS t /\ TmC D t (subst s u) T k /\ tyeqk D (subst s U) T kU.

Definition Eval (n : nat) (D : ctx) (t T : tm) (k : kind) : Prop := Sem D t T k \/ Clo n D t T k.

Lemma Clo_mono n m D t T k : Clo n D t T k -> n <= m -> Clo m D t T k.
Proof. intros (G & u & U & kU & s & h & rest) L. exists G, u, U, kU, s. split; [lia | exact rest]. Qed.

Lemma Eval_mono n m D t T k : Eval n D t T k -> n <= m -> Eval m D t T k.
Proof. intros [H | H] L; [left; exact H | right; eapply Clo_mono; eassumption]. Qed.

Lemma Clo_conv n D t T T' k : Clo n D t T k -> tyeqk D T T' k -> isty D T' k -> Clo n D t T' k.
Proof.
  intros (G & u & U & kU & s & h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11) E i.
  exists G, u, U, kU, s. do 9 (split; [assumption |]). split.
  - apply (TmC_conv _ _ _ T); [exact h10 | exact E | exact i].
  - eapply tyeqk_trans; [exact h11 |]. apply (tyeqk_samecls _ _ _ k); [apply samecls_sym, h4 | exact E].
Qed.

(** ** Inversion of packs at canonical heads *)

Lemma neLx_canon_false irrP D X T k : neLx irrP D X T k -> chead X <> 0 -> False.
Proof. intros H Hc. apply Hc. exact (neLx_chead _ _ _ _ _ H). Qed.

Ltac inv_tac H :=
  inversion H; subst;
  try match goal with Hn : neLx _ _ _ _ _ |- _ => exfalso; exact (neLx_canon_false _ _ _ _ _ Hn ltac:(cbn; discriminate)) end;
  try (cbn in *; contradiction).

Lemma R_sort_inv l D k' k P : R l D (tsort k') k P -> notP k ->
  rank k' < l /\ kle (usort k') k /\ forall t, P t <-> PU (Rb l) D k' k t.
Proof. intros H nk. inv_tac H. auto. Qed.

Lemma R_pi_inv l D kA kB F B k P : R l D (tpi kA kB F B) k P -> notP k ->
  exists PF PG, kle (kpi kA kB) k /\ isty D (tpi kA kB F B) k /\ HN D (tpi kA kB F B) k /\ mlttS F /\ mlttS B /\
    (forall D' r, Wr D' r D -> R l D' (ren r F) kA (PF D' r)) /\
    (forall D' r a, Wr D' r D -> PF D' r a -> exists NB, NT D' NB kB /\
       tyeqk D' (inst1 (ren (upr r) B) a) NB kB /\ R l D' NB kB (PG D' r a)) /\
    (forall t, P t <-> Ppi D (tpi kA kB F B) k kB PF PG t).
Proof. intros H nk. inv_tac H. exists PF, PG. repeat (split; [assumption |]). assumption. Qed.

Lemma R_sig_inv l D kA kB F B k P : R l D (tsig kA kB F B) k P -> notP k ->
  exists PF PG, kle (ksig kA kB) k /\ isty D (tsig kA kB F B) k /\ HN D (tsig kA kB F B) k /\ mlttS F /\ mlttS B /\
    (forall D' r, Wr D' r D -> R l D' (ren r F) kA (PF D' r)) /\
    (forall D' r a, Wr D' r D -> PF D' r a -> exists NB, NT D' NB kB /\
       tyeqk D' (inst1 (ren (upr r) B) a) NB kB /\ R l D' NB kB (PG D' r a)) /\
    (forall t, P t <-> Psig D (tsig kA kB F B) k kA kB PF PG t).
Proof. intros H nk. inv_tac H. exists PF, PG. repeat (split; [assumption |]). assumption. Qed.

Lemma R_sum_inv l D k0 A1 A2 k P : R l D (tsum k0 A1 A2) k P -> notP k ->
  exists P1 P2, sumsort k0 /\ kle k0 k /\ isty D (tsum k0 A1 A2) k /\ HN D (tsum k0 A1 A2) k /\
    mlttS A1 /\ mlttS A2 /\ R l D A1 k0 P1 /\ R l D A2 k0 P2 /\
    (forall t, P t <-> Psum D (tsum k0 A1 A2) k k0 P1 P2 t).
Proof. intros H nk. inv_tac H. exists P1, P2. repeat (split; [assumption |]). assumption. Qed.

Lemma R_id_inv l D kA A0 a b k P : R l D (tid kA A0 a b) k P -> notP k ->
  exists PA, kle (kT (lvl kA)) k /\ isty D (tid kA A0 a b) k /\ HN D (tid kA A0 a b) k /\
    mlttS A0 /\ mlttS a /\ mlttS b /\ R l D A0 kA PA /\ PA a /\ PA b /\
    (forall t, P t <-> Pid D (tid kA A0 a b) k kA PA t).
Proof. intros H nk. inv_tac H. exists PA. repeat (split; [assumption |]). assumption. Qed.

Lemma R_unitT_inv l D k P : R l D tunitT k P -> notP k -> kle (kT 0) k /\ forall t, P t <-> PunitT D k t.
Proof. intros H nk. inv_tac H. auto. Qed.

(** The index of a pack equal to a canonical type has its head. *)
Lemma R_head l D N k P X kX : R l D N k P -> notP k -> HN D X kX -> notP kX -> tyeqk D X N k -> chead X = chead N.
Proof.
  intros H nk hX nX E. pose proof (proj2 (LR_W _ _ _ _ _ _ H)) as Hn.
  destruct (tyeqk_tyeq _ _ _ _ E) as [k0 E0].
  exact (HN_same_head _ _ _ _ _ _ Hn hX (LR_HN _ _ _ _ _ _ H) nX nk E0).
Qed.

(** ** Universe elements *)

Lemma PU_cum rec D i j k k2 X : i <= j -> samecls k k2 -> ~ haspred D -> isty D (tsort (kT j)) k2 ->
  PU rec D (kT i) k X -> PU rec D (kT j) k2 X.
Proof.
  intros L s Hn iU (h1 & h2 & N' & k'' & P' & h3 & h4 & h5 & h6).
  assert (Lk : kle (kT i) (kT j)) by (cbn; exact L).
  destruct h1 as [k0 [s0 T0]].
  pose proof (typ_code_move _ _ _ _ _ _ Hn T0 Lk (kle_refl0 _)) as T1.
  split; [| split; [exact h2 | exists N', k'', P'; split; [eapply kle_trans0; eassumption | split; [exact h4 | split; [| exact h6]]]]].
  - apply (TypC_cls _ _ _ (usort (kT j))); [| apply TypC_of, T1]. destruct k2; cbn in s, s0 |- *; destruct k; cbn in *; tauto.
  - destruct h5 as [k1 [s1 E1]].
    pose proof (isty_sort_kle _ _ _ Hn (typ_isty _ _ _ _ (tmeq_typ_l _ _ _ _ _ E1))) as L1.
    pose proof (tmeq_lower _ _ _ _ _ _ (kle_kleq _ _ L1) (isty_sort _ _ (tmeq_wf _ _ _ _ _ E1)) E1) as E2.
    exists (usort (kT j)). split; [destruct k2; cbn in s, s1 |- *; destruct k; cbn in *; tauto |].
    exact (code_up _ _ _ _ _ Lk E2).
Qed.

(** ** Elements of universes: normal codes with packs *)

Lemma Sem_code D X k kU : Sem D X (tsort k) kU ->
  mlttS X /\ exists N k'' P, kle k'' k /\ NTup D N k'' /\ TmC D X N (tsort k) kU /\ R (rank k'') D N k'' P.
Proof.
  intros (l & N & k' & P & s & H & E & h).
  pose proof (LR_W _ _ _ _ _ _ H) as w. pose proof (proj2 w) as Hn.
  assert (nk' : notP k').
  { destruct E as [j Ej]. pose proof (isty_sort_kle _ _ _ Hn (tyeq_isty_l _ _ _ _ Ej)) as L.
    apply (samecls_notP (kcls k' j)); [apply samecls_sym, samecls_kcls |].
    eapply kle_notP'; [exact L | apply notP_usort]. }
  pose proof (R_head _ _ _ _ _ _ _ H nk' (HNsort D k k' nk') nk' E) as Hh.
  destruct (HN_sort_inv _ _ _ k (LR_HN _ _ _ _ _ _ H) nk' Hh) as [k2 ->].
  assert (k2 = k) as ->.
  { destruct (tyeqk_tyeq _ _ _ _ E) as [kx Ex]. symmetry. exact (inj0_sort _ Hn _ _ _ Ex). }
  destruct (R_sort_inv _ _ _ _ _ H nk') as (rk & kl & pe).
  apply pe in h as (h1 & h2 & N' & k'' & P' & h3 & h4 & h5 & h6).
  split; [exact h2 |]. exists N', k'', P'. split; [exact h3 | split; [exact h4 | split]].
  - exact (TmC_cls _ _ _ _ _ _ s h5).
  - apply (proj1 (Rb_spec l _ ltac:(pose proof (kle_rank _ _ h3); lia) _ _ _ _)). exact h6.
Qed.

(** A code with a normal form and a pack at its own sort. *)
Lemma Sem_code' D X k kU : Sem D X (tsort k) kU ->
  mlttS X /\ exists N P, NT D N k /\ TmC D X N (tsort k) kU /\ R (rank k) D N k P.
Proof.
  intros H. destruct (Sem_code _ _ _ _ H) as (m & N & k'' & P & L & nt & E & HR). split; [exact m |].
  exists N, P. split; [| split; [exact E |]].
  - split; [exact (proj2 nt _ _ L (kle_refl0 _)) | exact (proj1 nt)].
  - apply (R_low _ _ _ _ _ (LR_up _ _ _ _ _ _ _ HR L)). apply le_n.
Qed.

Print Assumptions Sem_code'.
