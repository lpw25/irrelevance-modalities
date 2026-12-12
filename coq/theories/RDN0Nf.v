(** * PROPOSED MODIFICATION of the phase-0 normal forms ([RDNf.nf0]).

    This file is NOT the official definition. It is a locally modified copy
    of [RDNf.nf0]/[RDNf.nfne0], named [nf0x]/[nfne0x], making precise the
    two changes proposed in the report, after the obstructions of
    [RDN0Obstr]:

    (P1) Types are analysed up to judgemental equality, not by phase-0
         reduction: every [redTy0 Γ A W k] premise becomes
         [tyTo0 Γ A W k := Γ ⊢ W type ∧ Γ ⊢ A ≅ W] (and [isU] likewise).
         Under the original definition, [nf0] is not closed under
         conversion of the type ([RDN0Obstr.nf0_not_conv]), and the
         elimination of a variable whose type is a stuck [unpack]/[coe]
         equal to a [Π] is no normal form ([RDN0Obstr.fstar_not_nf0]); its
         normal form needs a cast through that [unpack]
         ([RDN0Obstr.fcast_nf0]).
    (P2) [coe] is also a neutral head ([ne0x_coe]), so that eliminations of
         a [coe] (which are [ph0]-weak-head normal, since [coe] never
         computes at phase 0) are neutral normal forms, instead of needing
         [coe] to be floated outwards. [nf0x_coe] is kept.

    Every original normal form is one here ([nf0_nf0x]); the examples of
    [RDN0Obstr] are normal forms here directly ([star_T2_nf0x],
    [fstar_nfne0x]). The normalisation statement for these normal forms is
    [Normalisation0x]; it follows from [RDNf.Normalisation0]
    ([Normalisation0_x]). *)

From Coq Require Import List.
Import ListNotations.
From IGTT Require Import Syntax Typing NRed NLRe CNf Presup RDNf RDN0Obstr.

(** (P1): equality to a type former, without reduction. *)
Definition tyTo0 (G : ctx) (A W : tm) (k : kind) : Prop := isty G W k /\ tyeq G A W k.

Definition isUx (G : ctx) (A : tm) (k k' : kind) : Prop := tyTo0 G A (tsort k') k.

Inductive nf0x : ctx -> tm -> tm -> kind -> Prop :=
(* neutrals, at any type *)
| nf0x_ne G n A k T kn : nfne0x G n T kn -> samecls kn k -> tyeqk G T A kn -> typ G n A k ->
    nf0x G n A k
(* codes *)
| nf0x_sort G A k k' k0 : isUx G A k k' -> kle (usort k0) k' -> typ G (tsort k0) A k -> nf0x G (tsort k0) A k
| nf0x_cpi G A k k' kA kB F B : isUx G A k k' -> kle (kpi kA kB) k' ->
    nf0x G F (tsort kA) (usort kA) -> nf0x (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tpi kA kB F B) A k -> nf0x G (tpi kA kB F B) A k
| nf0x_csig G A k k' kA kB F B : isUx G A k k' -> kle (ksig kA kB) k' ->
    nf0x G F (tsort kA) (usort kA) -> nf0x (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tsig kA kB F B) A k -> nf0x G (tsig kA kB F B) A k
| nf0x_csum G A k k' k0 A1 A2 : isUx G A k k' -> sumsort k0 -> kle k0 k' ->
    nf0x G A1 (tsort k0) (usort k0) -> nf0x G A2 (tsort k0) (usort k0) ->
    typ G (tsum k0 A1 A2) A k -> nf0x G (tsum k0 A1 A2) A k
| nf0x_cid G A k k' kA A0 a b : isUx G A k k' -> kle (kT (lvl kA)) k' ->
    nf0x G A0 (tsort kA) (usort kA) -> nf0x G a A0 kA -> nf0x G b A0 kA ->
    typ G (tid kA A0 a b) A k -> nf0x G (tid kA A0 a b) A k
| nf0x_cunit G A k k' : isUx G A k k' -> kle kP k' -> typ G tunit A k -> nf0x G tunit A k
| nf0x_cempty G A k k' : isUx G A k k' -> kle kP k' -> typ G tempty A k -> nf0x G tempty A k
| nf0x_cunitT G A k k' : isUx G A k k' -> kle (kT 0) k' -> typ G tunitT A k -> nf0x G tunitT A k
| nf0x_cflat G A k k' k0 A0 : isUx G A k k' -> kle k0 k' ->
    nf0x (elock Mflat :: G) A0 (tsort k0) (usort k0) ->
    typ G (tflat k0 A0) A k -> nf0x G (tflat k0 A0) A k
| nf0x_csharp G A k k' k0 A0 : isUx G A k k' -> kle k0 k' ->
    nf0x G A0 (tsort k0) (usort k0) ->
    typ G (tsharp k0 A0) A k -> nf0x G (tsharp k0 A0) A k
| nf0x_copen G A k k' k0 A0 : isUx G A k k' -> kle k0 k' ->
    typ G (topen k0 A0) A k -> nf0x G (topen k0 A0) A k
| nf0x_cclosed G A k k' k0 A0 : isUx G A k k' -> kle kP k' ->
    nf0x G A0 (tsort k0) (usort k0) ->
    typ G (tclosed k0 A0) A k -> nf0x G (tclosed k0 A0) A k
| nf0x_cfall G A k k' kA kB F B : isUx G A k k' -> kle (kpi kA kB) k' ->
    nf0x G F (tsort kA) (usort kA) -> nf0x (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tfall kA kB F B) A k -> nf0x G (tfall kA kB F B) A k
| nf0x_cexists G A k k' kA kB F B : isUx G A k k' -> kle (kpi kA kB) k' ->
    nf0x G F (tsort kA) (usort kA) -> nf0x (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (texists kA kB F B) A k -> nf0x G (texists kA kB F B) A k
| nf0x_cparam G A k k' kI k0 I : isUx G A k k' -> kle (kpi kI (usort k0)) k' ->
    nf0x G I (tsort kI) (usort kI) ->
    typ G (tparam kI k0 I) A k -> nf0x G (tparam kI k0 I) A k
(* introductions *)
| nf0x_lam G A k kA kB F B X b : tyTo0 G A (tpi kA kB F B) k ->
    nf0x (evar F kA :: G) b B kB -> typ G (tlam kB X b) A k -> nf0x G (tlam kB X b) A k
| nf0x_pair G A k kA kB F B a b : tyTo0 G A (tsig kA kB F B) k ->
    nf0x G a F kA -> nf0x G b (inst1 B a) kB ->
    typ G (tpair kA kB a b) A k -> nf0x G (tpair kA kB a b) A k
| nf0x_star G A k : tyTo0 G A tunit k -> typ G tstar A k -> nf0x G tstar A k
| nf0x_starT G A k : tyTo0 G A tunitT k -> typ G tstarT A k -> nf0x G tstarT A k
| nf0x_inl G A k k0 A1 A2 a : tyTo0 G A (tsum k0 A1 A2) k ->
    nf0x G a A1 k0 -> typ G (tinl k0 a) A k -> nf0x G (tinl k0 a) A k
| nf0x_inr G A k k0 A1 A2 b : tyTo0 G A (tsum k0 A1 A2) k ->
    nf0x G b A2 k0 -> typ G (tinr k0 b) A k -> nf0x G (tinr k0 b) A k
| nf0x_refl G A k kA A0 a b x : tyTo0 G A (tid kA A0 a b) k ->
    nf0x G x A0 kA -> (exists k', tyeq G (tid kA A0 x x) A k') -> typ G (trefl kA x) A k -> nf0x G (trefl kA x) A k
| nf0x_fint G A k k0 A0 a : tyTo0 G A (tflat k0 A0) k ->
    nf0x (elock Mflat :: G) a A0 k0 -> typ G (tfint a) A k -> nf0x G (tfint a) A k
| nf0x_sint G A k k0 A0 a : tyTo0 G A (tsharp k0 A0) k ->
    nf0x (elock Msharp :: G) a A0 k0 -> typ G (tsint a) A k -> nf0x G (tsint a) A k
| nf0x_box G A k k0 A0 m : tyTo0 G A (topen k0 A0) k ->
    typ G (tbox m) A k -> nf0x G (tbox m) A k
| nf0x_cbox G A k k0 A0 a : tyTo0 G A (tclosed k0 A0) k ->
    nf0x G a A0 k0 -> typ G (tcbox a) A k -> nf0x G (tcbox a) A k
| nf0x_Lam G A k kA kB F B X b : tyTo0 G A (tfall kA kB F B) k ->
    nf0x (evar F kA :: G) b B kB -> typ G (tLam kA kB X b) A k -> nf0x G (tLam kA kB X b) A k
| nf0x_pack G A k kA kB F B a t : tyTo0 G A (texists kA kB F B) k ->
    nf0x G a F kA -> nf0x G t (inst1 B a) kB ->
    typ G (tpack kA kB a t) A k -> nf0x G (tpack kA kB a t) A k
| nf0x_plam G A k kI k0 I0 X T : tyTo0 G A (tparam kI k0 I0) k ->
    nf0x (evar I0 kI :: G) T (tsort k0) (usort k0) ->
    typ G (tplam kI k0 X T) A k -> nf0x G (tplam kI k0 X T) A k
(* transport of validity: never computes at phase 0 *)
| nf0x_coe G A k kA k0 A0 P x y e v :
    nf0x G A0 (tsort kA) (usort kA) -> nf0x (evar A0 kA :: G) P (tsort k0) (usort k0) ->
    nf0x G x A0 kA -> nf0x G y A0 kA -> nf0x G e (tid kA A0 x y) (kT (lvl kA)) ->
    nf0x G v (inst1 P x) k0 ->
    typ G (tcoe kA k0 A0 P x y e v) A k -> nf0x G (tcoe kA k0 A0 P x y e v) A k

with nfne0x : ctx -> tm -> tm -> kind -> Prop :=
| ne0x_var G x T k : wf G -> lookup G x T k -> nfne0x G (tvar x) T k
| ne0x_app G kB n a T kn kA F B : nfne0x G n T kn -> tyTo0 G T (tpi kA kB F B) kn ->
    nf0x G a F kA -> typ G (tapp kB n a) (inst1 B a) kB ->
    nfne0x G (tapp kB n a) (inst1 B a) kB
| ne0x_fst G kA kB n T kn F B : nfne0x G n T kn -> tyTo0 G T (tsig kA kB F B) kn ->
    typ G (tfst kA kB n) F kA -> nfne0x G (tfst kA kB n) F kA
| ne0x_snd G kA kB n T kn F B : nfne0x G n T kn -> tyTo0 G T (tsig kA kB F B) kn ->
    typ G (tsnd kA kB n) (inst1 B (tfst kA kB n)) kB ->
    nfne0x G (tsnd kA kB n) (inst1 B (tfst kA kB n)) kB
| ne0x_case G k kC A B C l r n T kn : nfne0x G n T kn -> tyeqk G T (tsum k A B) kn ->
    nf0x G A (tsort k) (usort k) -> nf0x G B (tsort k) (usort k) ->
    nf0x (evar (tsum k A B) k :: G) C (tsort kC) (usort kC) ->
    nf0x (evar A k :: G) l (subst (sinlI k) C) kC -> nf0x (evar B k :: G) r (subst (sinrI k) C) kC ->
    typ G (tcase k kC A B C l r n) (inst1 C n) kC ->
    nfne0x G (tcase k kC A B C l r n) (inst1 C n) kC
| ne0x_J G kA kB A B d a b e T kn : nfne0x G e T kn -> tyeqk G T (tid kA A a b) kn ->
    nf0x G A (tsort kA) (usort kA) -> nf0x G a A kA -> nf0x G b A kA ->
    nf0x (Jctx G A kA) B (tsort kB) (usort kB) -> nf0x (evar A kA :: G) d (reflinst kA B) kB ->
    typ G (tJ kA kB A B d a b e) (inst3 B a b e) kB ->
    nfne0x G (tJ kA kB A B d a b e) (inst3 B a b e) kB
| ne0x_H G k kC A C d a b e T kn : nfne0x G e T kn -> tyeqk G T (Hid k A a b) kn ->
    nf0x (elock Mflat :: G) A (tsort k) (usort k) ->
    nf0x (elock Mflat :: G) a A k -> nf0x (elock Mflat :: G) b A k ->
    nf0x (Hctx G A k a) C (tsort kC) (usort kC) ->
    nf0x G d (inst2 C a (trefl k (tfint (tbox a)))) kC ->
    typ G (tH k kC A C d a b e) (inst2 C b e) kC ->
    nfne0x G (tH k kC A C d a b e) (inst2 C b e) kC
| ne0x_exfalso G k B a : nf0x G a tempty kP -> nf0x G B (tsort k) (usort k) ->
    typ G (texfalso k B a) B k -> nfne0x G (texfalso k B a) B k
| ne0x_letbox G kA kC A B a b T kn : nfne0x G a T kn -> tyeqk G T (tclosed kA A) kn ->
    nf0x G A (tsort kA) (usort kA) ->
    nf0x (evar (tclosed kA A) kP :: G) B (tsort kC) (usort kC) ->
    nf0x (evar A kA :: G) b (boxinst B) kC ->
    typ G (tletbox kA kC A B a b) (inst1 B a) kC ->
    nfne0x G (tletbox kA kC A B a b) (inst1 B a) kC
| ne0x_flet G kC k A C M N T kn : nfne0x G M T kn -> tyeqk G T (tflat k A) kn ->
    nf0x (elock Mflat :: G) A (tsort k) (usort k) ->
    nf0x (evar (tflat k A) k :: G) C (tsort kC) (usort kC) ->
    nf0x (ecrisp A k :: G) N (flatinst C) kC ->
    typ G (tflet kC k A C M N) (inst1 C M) kC ->
    nfne0x G (tflet kC k A C M N) (inst1 C M) kC
| ne0x_sel G M T kn k A : nfne0x (elock Mflat :: G) M T kn ->
    tyTo0 (elock Mflat :: G) T (tsharp k A) kn ->
    typ G (tsel M) A k -> nfne0x G (tsel M) A k
| ne0x_inst G k n a T kn kA F B : nfne0x G n T kn -> tyTo0 G T (tfall kA k F B) kn ->
    nf0x G a F kA -> typ G (tinst k n a) (inst1 B a) k ->
    nfne0x G (tinst k n a) (inst1 B a) k
| ne0x_unpack G kA k kC A B C c s T kn : nfne0x G s T kn -> tyeqk G T (texists kA k A B) kn ->
    nf0x G A (tsort kA) (usort kA) -> nf0x (evar A kA :: G) B (tsort k) (usort k) ->
    nf0x (evar (texists kA k A B) (kpi kA k) :: G) C (tsort kC) (usort kC) ->
    nf0x (evar B k :: evar A kA :: G) c (subst (packI kA k) C) kC ->
    typ G (tunpack kA k kC A B C c s) (inst1 C s) kC ->
    nfne0x G (tunpack kA k kC A B C c s) (inst1 C s) kC
| ne0x_papp G kI k F a T kn I0 : nfne0x G F T kn -> tyTo0 G T (tparam kI k I0) kn ->
    nf0x G a I0 kI -> typ G (tpapp kI k F a) (tsort k) (usort k) ->
    nfne0x G (tpapp kI k F a) (tsort k) (usort k)
(* PROPOSED: [coe] is also a neutral head (it never computes at phase 0) *)
| ne0x_coe G kA k0 A0 P x y e v :
    nf0x G A0 (tsort kA) (usort kA) -> nf0x (evar A0 kA :: G) P (tsort k0) (usort k0) ->
    nf0x G x A0 kA -> nf0x G y A0 kA -> nf0x G e (tid kA A0 x y) (kT (lvl kA)) ->
    nf0x G v (inst1 P x) k0 ->
    typ G (tcoe kA k0 A0 P x y e v) (inst1 P y) k0 -> nfne0x G (tcoe kA k0 A0 P x y e v) (inst1 P y) k0.


Scheme nf0x_mut := Induction for nf0x Sort Prop
  with nfne0x_mut := Induction for nfne0x Sort Prop.
Combined Scheme nf0x_ind2 from nf0x_mut, nfne0x_mut.

Lemma nf0x_typ G v A k : nf0x G v A k -> typ G v A k.
Proof. destruct 1; assumption. Qed.

Lemma nfne0x_typ G n T k : nfne0x G n T k -> typ G n T k.
Proof. destruct 1; try assumption. apply ty_var; assumption. Qed.

Definition Normalisation0x : Prop :=
  forall G t A k, ~ haspred G -> typ G t A k -> exists v, nf0x G v A k /\ tmeq G t v A k.

(** ** The original normal forms are normal forms here *)

Lemma redTy0_tyTo0 G A W k : redTy0 G A W k -> tyTo0 G A W k.
Proof. intros (_ & H1 & H2). split; assumption. Qed.

Hint Constructors nf0x nfne0x : nf0x.
Hint Unfold isUx : nf0x.

Theorem nf0_nf0x :
  (forall G v A k, nf0 G v A k -> nf0x G v A k) /\ (forall G n T k, nfne0 G n T k -> nfne0x G n T k).
Proof.
  apply nf0_ind2; intros;
    repeat match goal with H : redTy0 _ _ _ _ |- _ => apply redTy0_tyTo0 in H end;
    unfold isU in *;
    repeat match goal with H : redTy0 _ _ _ _ |- _ => apply redTy0_tyTo0 in H end;
    eauto 3 with nf0x.
Qed.

Corollary Normalisation0_x : Normalisation0 -> Normalisation0x.
Proof.
  intros N G t A k Hn Ht. destruct (N G t A k Hn Ht) as (v & Hv & E). exists v.
  split; [exact (proj1 nf0_nf0x _ _ _ _ Hv) | exact E].
Qed.

(** ** The examples of [RDN0Obstr] are normal forms here directly *)

Lemma star_T2_nf0x G : wf G -> nf0x G tstarT T2 (kT 0).
Proof.
  intros Hw. apply nf0x_starT.
  - split; [exact (isty_unitT _ Hw) | exact (T2_eq _ Hw)].
  - exact (star_T2 _ Hw).
Qed.

Lemma fstar_nfne0x : nfne0x G1 fstar (tvar 2) (kT 0).
Proof.
  change (tvar 2) with (inst1 (tvar 3) tstarT).
  apply (ne0x_app _ _ _ _ (wk T) (kT 0) (kT 0) tunitT).
  - apply ne0x_var; [exact wf_G1 | apply look_here].
  - split; [exact (tyeq_isty_r _ _ _ _ T_eq1) | exact T_eq1].
  - apply nf0x_starT; [split; [apply isty_unitT, wf_G1 | apply tyeq_refl, isty_unitT, wf_G1] | apply ty_starT, wf_G1].
  - exact ty_fstar.
Qed.
