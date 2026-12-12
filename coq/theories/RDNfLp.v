(** * Presupposition-complete η-long phase-0 normal forms (obstruction O4).

    [nfLp]/[neLp]/[ctyLp]/[nctxLp] are [RDNfLx.nfLx]/[neLx]/[nctxLx] (same
    [irrP] parameter, same clauses) made *presupposition complete*, in
    [Type], so that derivations have a size ([sz_nf], [sz_ne], [sz_cty],
    [sz_ctx]) and "strictly inside" is a statement about sizes. The
    changes:

    - (Q1) the switch [nfLp_ne] also carries a derivation of its expected
      type, [nfLp Γ A (tsort k) (usort k)];
    - (Q2) every neutral carries a derivation of its inferred type:
      - [neLp_var] carries a derivation of the (weakened) type of the
        variable, a [ctyLp] (see Q3). It is obtained from the context
        derivation by weakening ([RDNfLpConv.nctxLp_lookup]); it is *not*
        enough to leave it in the context derivation (see
        [notes/measure.md], counterexample (A));
      - [neLp_fst] carries the derivation of the first component's type;
      - the other neutrals already carry their instance types as premises
        ([TB], [TC], [TR], [B]);
    - (Q3) [ctyLp Γ T k], "a derivation of the type [T]", is a normal type
      derivation ([cty_nf]), or the type [Id_X(x, y)] of the path variable
      of a [J] motive context ([cty_Jid]), where [x], [y] are variables of
      type [X]. In [Jctx Γ A k] the last entry [Id(A, x, y)] is not η-long
      when [A] is not a base type (the variables [x], [y] at a [Π] type are
      not normal forms), so it has no [nfLp] derivation; [cty_Jid] records
      the derivation of [X] instead, and the variables are leaves;
    - (Q4) context derivations [nctxLp]: one normal type derivation per
      entry, and one derivation of [A] for a whole [J] motive context
      [Jctx Γ A k].

    Sizes: one plus the sizes of the premises that are derivations
    ([Prop] premises count zero); [sz_cty] adds nothing for [cty_nf];
    [sz_ctx] is the sum of the entries' sizes (no extra node). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing NSubst NRen NDecl NRed NLRe CNf RDExist RDNfL RDNfLx
  RDNfLRen.

Section NfLp.
Variable irrP : Prop.

Inductive nfLp : ctx -> tm -> tm -> kind -> Type :=
(* codes *)
| nfLp_sort G k0 k' k : kle (usort k0) k' -> kle (usort k') k -> typ G (tsort k0) (tsort k') k ->
    nfLp G (tsort k0) (tsort k') k
| nfLp_cpi G k' k kA kB F B : kle (kpi kA kB) k' -> kle (usort k') k ->
    nfLp G F (tsort kA) (usort kA) -> nfLp (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tpi kA kB F B) (tsort k') k -> nfLp G (tpi kA kB F B) (tsort k') k
| nfLp_csig G k' k kA kB F B : kle (ksig kA kB) k' -> kle (usort k') k ->
    nfLp G F (tsort kA) (usort kA) -> nfLp (evar F kA :: G) B (tsort kB) (usort kB) ->
    typ G (tsig kA kB F B) (tsort k') k -> nfLp G (tsig kA kB F B) (tsort k') k
| nfLp_csum G k' k k0 A1 A2 : sumsort k0 -> kle k0 k' -> kle (usort k') k ->
    nfLp G A1 (tsort k0) (usort k0) -> nfLp G A2 (tsort k0) (usort k0) ->
    typ G (tsum k0 A1 A2) (tsort k') k -> nfLp G (tsum k0 A1 A2) (tsort k') k
| nfLp_cid G k' k kA A0 a b : kle (kT (lvl kA)) k' -> kle (usort k') k ->
    nfLp G A0 (tsort kA) (usort kA) -> nfLp G a A0 kA -> nfLp G b A0 kA ->
    typ G (tid kA A0 a b) (tsort k') k -> nfLp G (tid kA A0 a b) (tsort k') k
| nfLp_cunit G k' k : kle kP k' -> kle (usort k') k -> typ G tunit (tsort k') k -> nfLp G tunit (tsort k') k
| nfLp_cempty G k' k : kle kP k' -> kle (usort k') k -> typ G tempty (tsort k') k -> nfLp G tempty (tsort k') k
| nfLp_cunitT G k' k : kle (kT 0) k' -> kle (usort k') k -> typ G tunitT (tsort k') k -> nfLp G tunitT (tsort k') k
| nfLp_cclosed G k' k k0 A0 : kle kP k' -> kle (usort k') k -> nfLp G A0 (tsort k0) (usort k0) ->
    typ G (tclosed k0 A0) (tsort k') k -> nfLp G (tclosed k0 A0) (tsort k') k
(* η-long introductions *)
| nfLp_lam G k kA kB F B X b : nfLp (evar F kA :: G) b B kB ->
    typ G (tlam kB X b) (tpi kA kB F B) k -> nfLp G (tlam kB X b) (tpi kA kB F B) k
| nfLp_pair G k kA kB F B a b TB : nfLp G a F kA -> nfLp G TB (tsort kB) (usort kB) -> tyeq G (inst1 B a) TB kB ->
    nfLp G b TB kB -> typ G (tpair kA kB a b) (tsig kA kB F B) k -> nfLp G (tpair kA kB a b) (tsig kA kB F B) k
| nfLp_starT G k : typ G tstarT tunitT k -> nfLp G tstarT tunitT k
| nfLp_star G k : typ G tstar tunit k -> nfLp G tstar tunit k
(* positive introductions *)
| nfLp_inl G k k0 A1 A2 a : nfLp G a A1 k0 -> typ G (tinl k0 a) (tsum k0 A1 A2) k -> nfLp G (tinl k0 a) (tsum k0 A1 A2) k
| nfLp_inr G k k0 A1 A2 b : nfLp G b A2 k0 -> typ G (tinr k0 b) (tsum k0 A1 A2) k -> nfLp G (tinr k0 b) (tsum k0 A1 A2) k
| nfLp_refl G k kA A0 a b x : nfLp G x A0 kA ->
    typ G (trefl kA x) (tid kA A0 a b) k -> nfLp G (trefl kA x) (tid kA A0 a b) k
| nfLp_cbox G k k0 A0 a : nfLp G a A0 k0 -> typ G (tcbox a) (tclosed k0 A0) k -> nfLp G (tcbox a) (tclosed k0 A0) k
(* the switch, carrying the derivation of the expected type (Q1) *)
| nfLp_ne G n T kn A k : neLp G n T kn -> nfLp G A (tsort k) (usort k) -> baseL A -> cumL G T A kn k ->
    typ G n A k -> nfLp G n A k
(* (P3) proofs are exempt, when [irrP] *)
| nfLp_prf G t A : irrP -> typ G t A kP -> nfLp G t A kP

with neLp : ctx -> tm -> tm -> kind -> Type :=
| neLp_var G x T k : wf G -> lookup G x T k -> ctyLp G T k -> neLp G (tvar x) T k
| neLp_app G kn kA kB n a F B TB : neLp G n (tpi kA kB F B) kn -> nfLp G a F kA ->
    nfLp G TB (tsort kB) (usort kB) -> tyeq G (inst1 B a) TB kB ->
    typ G (tapp kB n a) TB kB -> neLp G (tapp kB n a) TB kB
| neLp_fst G kn kA kB n F B : neLp G n (tsig kA kB F B) kn -> nfLp G F (tsort kA) (usort kA) ->
    typ G (tfst kA kB n) F kA -> neLp G (tfst kA kB n) F kA
| neLp_snd G kn kA kB n F B TB : neLp G n (tsig kA kB F B) kn ->
    nfLp G TB (tsort kB) (usort kB) -> tyeq G (inst1 B (tfst kA kB n)) TB kB ->
    typ G (tsnd kA kB n) TB kB -> neLp G (tsnd kA kB n) TB kB
| neLp_case G kn k kC A B C l r n TL TR TC : neLp G n (tsum k A B) kn ->
    nfLp (evar (tsum k A B) k :: G) C (tsort kC) (usort kC) ->
    nfLp (evar A k :: G) TL (tsort kC) (usort kC) -> tyeq (evar A k :: G) (subst (sinlI k) C) TL kC ->
    nfLp (evar A k :: G) l TL kC ->
    nfLp (evar B k :: G) TR (tsort kC) (usort kC) -> tyeq (evar B k :: G) (subst (sinrI k) C) TR kC ->
    nfLp (evar B k :: G) r TR kC ->
    nfLp G TC (tsort kC) (usort kC) -> tyeq G (inst1 C n) TC kC ->
    typ G (tcase k kC A B C l r n) TC kC -> neLp G (tcase k kC A B C l r n) TC kC
| neLp_J G kn kA kB A B d a b e TD TR : neLp G e (tid kA A a b) kn ->
    nfLp (Jctx G A kA) B (tsort kB) (usort kB) ->
    nfLp (evar A kA :: G) TD (tsort kB) (usort kB) -> tyeq (evar A kA :: G) (reflinst kA B) TD kB ->
    nfLp (evar A kA :: G) d TD kB ->
    nfLp G TR (tsort kB) (usort kB) -> tyeq G (inst3 B a b e) TR kB ->
    typ G (tJ kA kB A B d a b e) TR kB -> neLp G (tJ kA kB A B d a b e) TR kB
| neLp_exfalso G k B a : nfLp G a tempty kP -> nfLp G B (tsort k) (usort k) ->
    typ G (texfalso k B a) B k -> neLp G (texfalso k B a) B k
| neLp_letbox G kn kA A B a b TB TR : neLp G a (tclosed kA A) kn ->
    nfLp (evar (tclosed kA A) kP :: G) B (tsort kP) (usort kP) ->
    nfLp (evar A kA :: G) TB (tsort kP) (usort kP) -> tyeq (evar A kA :: G) (boxinst B) TB kP ->
    nfLp (evar A kA :: G) b TB kP ->
    nfLp G TR (tsort kP) (usort kP) -> tyeq G (inst1 B a) TR kP ->
    typ G (tletbox kA kP A B a b) TR kP -> neLp G (tletbox kA kP A B a b) TR kP

with ctyLp : ctx -> tm -> kind -> Type :=
| cty_nf G T k : nfLp G T (tsort k) (usort k) -> ctyLp G T k
| cty_Jid G kA X i j : nfLp G X (tsort kA) (usort kA) -> lookup G i X kA -> lookup G j X kA ->
    ctyLp G (tid kA X (tvar i) (tvar j)) (kT (lvl kA)).

Inductive nctxLp : ctx -> Type :=
| nctxLp_nil : nctxLp []
| nctxLp_var G A k : nctxLp G -> nfLp G A (tsort k) (usort k) -> nctxLp (evar A k :: G)
| nctxLp_J G A k : nctxLp G -> nfLp G A (tsort k) (usort k) -> wf (Jctx G A k) -> nctxLp (Jctx G A k).

Scheme nfLp_rectm := Induction for nfLp Sort Type
  with neLp_rectm := Induction for neLp Sort Type
  with ctyLp_rectm := Induction for ctyLp Sort Type.

End NfLp.

(** ** Sizes *)

Fixpoint sz_nf {irrP : Prop} {G v A k} (d : nfLp irrP G v A k) {struct d} : nat :=
  match d with
  | nfLp_sort _ _ _ _ _ _ _ _ => 1
  | nfLp_cpi _ _ _ _ _ _ _ _ _ _ d1 d2 _ => S (sz_nf d1 + sz_nf d2)
  | nfLp_csig _ _ _ _ _ _ _ _ _ _ d1 d2 _ => S (sz_nf d1 + sz_nf d2)
  | nfLp_csum _ _ _ _ _ _ _ _ _ _ d1 d2 _ => S (sz_nf d1 + sz_nf d2)
  | nfLp_cid _ _ _ _ _ _ _ _ _ _ d0 d1 d2 _ => S (sz_nf d0 + sz_nf d1 + sz_nf d2)
  | nfLp_cunit _ _ _ _ _ _ _ => 1
  | nfLp_cempty _ _ _ _ _ _ _ => 1
  | nfLp_cunitT _ _ _ _ _ _ _ => 1
  | nfLp_cclosed _ _ _ _ _ _ _ _ d0 _ => S (sz_nf d0)
  | nfLp_lam _ _ _ _ _ _ _ _ _ d0 _ => S (sz_nf d0)
  | nfLp_pair _ _ _ _ _ _ _ _ _ _ d1 d2 _ d3 _ => S (sz_nf d1 + sz_nf d2 + sz_nf d3)
  | nfLp_starT _ _ _ _ => 1
  | nfLp_star _ _ _ _ => 1
  | nfLp_inl _ _ _ _ _ _ _ d0 _ => S (sz_nf d0)
  | nfLp_inr _ _ _ _ _ _ _ d0 _ => S (sz_nf d0)
  | nfLp_refl _ _ _ _ _ _ _ _ d0 _ => S (sz_nf d0)
  | nfLp_cbox _ _ _ _ _ _ d0 _ => S (sz_nf d0)
  | nfLp_ne _ _ _ _ _ _ _ dn dA _ _ _ => S (sz_ne dn + sz_nf dA)
  | nfLp_prf _ _ _ _ _ _ => 1
  end
with sz_ne {irrP : Prop} {G n T k} (d : neLp irrP G n T k) {struct d} : nat :=
  match d with
  | neLp_var _ _ _ _ _ _ _ dT => S (sz_cty dT)
  | neLp_app _ _ _ _ _ _ _ _ _ _ dn da dT _ _ => S (sz_ne dn + sz_nf da + sz_nf dT)
  | neLp_fst _ _ _ _ _ _ _ _ dn dF _ => S (sz_ne dn + sz_nf dF)
  | neLp_snd _ _ _ _ _ _ _ _ _ dn dT _ _ => S (sz_ne dn + sz_nf dT)
  | neLp_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ dn dC dTL _ dl dTR _ dr dTC _ _ =>
      S (sz_ne dn + sz_nf dC + sz_nf dTL + sz_nf dl + sz_nf dTR + sz_nf dr + sz_nf dTC)
  | neLp_J _ _ _ _ _ _ _ _ _ _ _ _ _ de dB dTD _ dd dTR _ _ =>
      S (sz_ne de + sz_nf dB + sz_nf dTD + sz_nf dd + sz_nf dTR)
  | neLp_exfalso _ _ _ _ _ da dB _ => S (sz_nf da + sz_nf dB)
  | neLp_letbox _ _ _ _ _ _ _ _ _ _ da dB dTB _ db dTR _ _ =>
      S (sz_ne da + sz_nf dB + sz_nf dTB + sz_nf db + sz_nf dTR)
  end
with sz_cty {irrP : Prop} {G T k} (d : ctyLp irrP G T k) {struct d} : nat :=
  match d with
  | cty_nf _ _ _ _ dT => sz_nf dT
  | cty_Jid _ _ _ _ _ _ dX _ _ => S (sz_nf dX)
  end.

Fixpoint sz_ctx {irrP : Prop} {G} (d : nctxLp irrP G) : nat :=
  match d with
  | nctxLp_nil _ => 0
  | nctxLp_var _ _ _ _ dG dA => sz_ctx dG + sz_nf dA
  | nctxLp_J _ _ _ _ dG dA _ => sz_ctx dG + sz_nf dA
  end.

Section NfLp2.
Variable irrP : Prop.
Local Notation nfLp := (RDNfLp.nfLp irrP).
Local Notation neLp := (RDNfLp.neLp irrP).
Local Notation ctyLp := (RDNfLp.ctyLp irrP).
Local Notation nctxLp := (RDNfLp.nctxLp irrP).

Lemma sz_nf_pos G v A k (d : nfLp G v A k) : 1 <= sz_nf d.
Proof. destruct d; cbn; lia. Qed.

Lemma sz_ne_pos G n T k (d : neLp G n T k) : 1 <= sz_ne d.
Proof. destruct d; cbn; lia. Qed.

(** ** The inferred type of a neutral, a premise of it *)

Definition neLp_ty {G n T k} (d : neLp G n T k) : ctyLp G T k :=
  match d with
  | neLp_var _ _ _ _ _ _ _ dT => dT
  | neLp_app _ _ _ _ _ _ _ _ _ _ _ _ dT _ _ => cty_nf _ _ _ _ dT
  | neLp_fst _ _ _ _ _ _ _ _ _ dF _ => cty_nf _ _ _ _ dF
  | neLp_snd _ _ _ _ _ _ _ _ _ _ dT _ _ => cty_nf _ _ _ _ dT
  | neLp_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dTC _ _ => cty_nf _ _ _ _ dTC
  | neLp_J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dTR _ _ => cty_nf _ _ _ _ dTR
  | neLp_exfalso _ _ _ _ _ _ dB _ => cty_nf _ _ _ _ dB
  | neLp_letbox _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dTR _ _ => cty_nf _ _ _ _ dTR
  end.

Lemma neLp_ty_lt G n T k (d : neLp G n T k) : sz_cty (neLp_ty d) < sz_ne d.
Proof. destruct d; cbn; lia. Qed.

(** ** Erasure to [Prop] facts *)

Lemma nfLp_typ G v A k : nfLp G v A k -> typ G v A k.
Proof. destruct 1; assumption. Qed.

Lemma neLp_typ G n T k : neLp G n T k -> typ G n T k.
Proof. destruct 1; try assumption. apply ty_var; assumption. Qed.

Lemma nfLp_wf G v A k : nfLp G v A k -> wf G.
Proof. intros d. exact (typ_wf _ _ _ _ (nfLp_typ _ _ _ _ d)). Qed.

Lemma nctxLp_wf G : nctxLp G -> wf G.
Proof.
  induction 1; [exact wf_nil | | assumption].
  apply wf_var; [assumption | apply decode, (nfLp_typ _ _ _ _ n)].
Qed.

Definition isneu (t : tm) : Prop :=
  match t with
  | tvar _ | tapp _ _ _ | tfst _ _ _ | tsnd _ _ _ | tcase _ _ _ _ _ _ _ _ | tJ _ _ _ _ _ _ _ _
  | texfalso _ _ _ | tletbox _ _ _ _ _ _ => True
  | _ => False
  end.

Lemma neLp_isneu G n T k : neLp G n T k -> isneu n.
Proof. destruct 1; exact Logic.I. Qed.

(** ** Canonical derivations of sorts and of [𝟎] *)

Lemma typ_sort_usort G k : wf G -> typ G (tsort k) (tsort (usort k)) (usort (usort k)).
Proof. intros w. destruct k; [apply ty_typeform, w | apply ty_propform, w]. Qed.

Definition sortd G k (w : wf G) : nfLp G (tsort k) (tsort (usort k)) (usort (usort k)) :=
  nfLp_sort irrP G k (usort k) (usort (usort k)) (kle_refl' _) (kle_refl' _) (typ_sort_usort G k w).

Lemma sortd_sz G k w : sz_nf (sortd G k w) = 1.
Proof. reflexivity. Qed.

Definition emptyd G (w : wf G) : nfLp G tempty (tsort kP) (usort kP) :=
  nfLp_cempty irrP G kP (usort kP) Logic.I (kle_refl' _) (ty_emptyform G w).

(** Every derivation whose subject is a sort is [nfLp_sort] (when the
    recorded sort is not [ℙ]), so it has size [1]. *)
Lemma sz_sort G k0 A k (d : nfLp G (tsort k0) A k) : notP k -> sz_nf d = 1.
Proof.
  intros nk. remember (tsort k0) as X eqn:E. destruct d; try discriminate; try reflexivity.
  all: try (subst; exfalso; match goal with h : neLp _ _ _ _ |- _ => exact (neLp_isneu _ _ _ _ h) end).
  all: destruct nk.
Qed.

(** ** Inversion of type derivations, with sizes *)

Definition inv_pi_g : forall G X Y K (d : nfLp G X Y K) kA kB F B k,
  X = tpi kA kB F B -> Y = tsort k -> K = usort k ->
  { p : nfLp G F (tsort kA) (usort kA) * nfLp (evar F kA :: G) B (tsort kB) (usort kB)
  & sz_nf (fst p) + sz_nf (snd p) < sz_nf d }.
Proof.
  intros G X Y K d; destruct d; intros; try discriminate.
  - injection H; intros; subst. exists (d1, d2). cbn. lia.
  - subst. exfalso. match goal with h : neLp _ _ _ _ |- _ => exact (neLp_isneu _ _ _ _ h) end.
  - subst. destruct k; discriminate.
Defined.

Definition inv_pi {G kA kB F B k} (d : nfLp G (tpi kA kB F B) (tsort k) (usort k)) :=
  inv_pi_g G _ _ _ d kA kB F B k eq_refl eq_refl eq_refl.

Definition inv_sig_g : forall G X Y K (d : nfLp G X Y K) kA kB F B k,
  X = tsig kA kB F B -> Y = tsort k -> K = usort k ->
  { p : nfLp G F (tsort kA) (usort kA) * nfLp (evar F kA :: G) B (tsort kB) (usort kB)
  & sz_nf (fst p) + sz_nf (snd p) < sz_nf d }.
Proof.
  intros G X Y K d; destruct d; intros; try discriminate.
  - injection H; intros; subst. exists (d1, d2). cbn. lia.
  - subst. exfalso. match goal with h : neLp _ _ _ _ |- _ => exact (neLp_isneu _ _ _ _ h) end.
  - subst. destruct k; discriminate.
Defined.

Definition inv_sig {G kA kB F B k} (d : nfLp G (tsig kA kB F B) (tsort k) (usort k)) :=
  inv_sig_g G _ _ _ d kA kB F B k eq_refl eq_refl eq_refl.

Definition inv_sum_g : forall G X Y K (d : nfLp G X Y K) k0 A1 A2 k,
  X = tsum k0 A1 A2 -> Y = tsort k -> K = usort k ->
  { p : nfLp G A1 (tsort k0) (usort k0) * nfLp G A2 (tsort k0) (usort k0)
  & ((sz_nf (fst p) + sz_nf (snd p) < sz_nf d) * sumsort k0)%type }.
Proof.
  intros G X Y K d; destruct d; intros; try discriminate.
  - injection H; intros; subst. exists (d1, d2). split; [cbn; lia | assumption].
  - subst. exfalso. match goal with h : neLp _ _ _ _ |- _ => exact (neLp_isneu _ _ _ _ h) end.
  - subst. destruct k; discriminate.
Defined.

Definition inv_sum {G k0 A1 A2 k} (d : nfLp G (tsum k0 A1 A2) (tsort k) (usort k)) :=
  inv_sum_g G _ _ _ d k0 A1 A2 k eq_refl eq_refl eq_refl.

Definition inv_id_g : forall G X Y K (d : nfLp G X Y K) kA A0 a b k,
  X = tid kA A0 a b -> Y = tsort k -> K = usort k ->
  { p : nfLp G A0 (tsort kA) (usort kA) * nfLp G a A0 kA * nfLp G b A0 kA
  & sz_nf (fst (fst p)) + sz_nf (snd (fst p)) + sz_nf (snd p) < sz_nf d }.
Proof.
  intros G X Y K d; destruct d; intros; try discriminate.
  - injection H; intros; subst. exists (d1, d2, d3). cbn. lia.
  - subst. exfalso. match goal with h : neLp _ _ _ _ |- _ => exact (neLp_isneu _ _ _ _ h) end.
  - subst. destruct k; discriminate.
Defined.

Definition inv_id {G kA A0 a b k} (d : nfLp G (tid kA A0 a b) (tsort k) (usort k)) :=
  inv_id_g G _ _ _ d kA A0 a b k eq_refl eq_refl eq_refl.

Definition inv_closed_g : forall G X Y K (d : nfLp G X Y K) k0 A0 k,
  X = tclosed k0 A0 -> Y = tsort k -> K = usort k ->
  { p : nfLp G A0 (tsort k0) (usort k0) & sz_nf p < sz_nf d }.
Proof.
  intros G X Y K d; destruct d; intros; try discriminate.
  - injection H; intros; subst. exists d. cbn. lia.
  - subst. exfalso. match goal with h : neLp _ _ _ _ |- _ => exact (neLp_isneu _ _ _ _ h) end.
  - subst. destruct k; discriminate.
Defined.

Definition inv_closed {G k0 A0 k} (d : nfLp G (tclosed k0 A0) (tsort k) (usort k)) :=
  inv_closed_g G _ _ _ d k0 A0 k eq_refl eq_refl eq_refl.

(** Inversion of [ctyLp] derivations of the types of neutrals. *)

Definition cinv_pi {G kA kB F B k} (d : ctyLp G (tpi kA kB F B) k) :
  { p : nfLp G F (tsort kA) (usort kA) * nfLp (evar F kA :: G) B (tsort kB) (usort kB)
  & sz_nf (fst p) + sz_nf (snd p) < sz_cty d }.
Proof.
  remember (tpi kA kB F B) as X eqn:E. destruct d.
  - subst. exact (inv_pi n).
  - discriminate.
Defined.

Definition cinv_sig {G kA kB F B k} (d : ctyLp G (tsig kA kB F B) k) :
  { p : nfLp G F (tsort kA) (usort kA) * nfLp (evar F kA :: G) B (tsort kB) (usort kB)
  & sz_nf (fst p) + sz_nf (snd p) < sz_cty d }.
Proof.
  remember (tsig kA kB F B) as X eqn:E. destruct d.
  - subst. exact (inv_sig n).
  - discriminate.
Defined.

Definition cinv_sum {G k0 A1 A2 k} (d : ctyLp G (tsum k0 A1 A2) k) :
  { p : nfLp G A1 (tsort k0) (usort k0) * nfLp G A2 (tsort k0) (usort k0)
  & ((sz_nf (fst p) + sz_nf (snd p) < sz_cty d) * sumsort k0)%type }.
Proof.
  remember (tsum k0 A1 A2) as X eqn:E. destruct d.
  - subst. exact (inv_sum n).
  - discriminate.
Defined.

Definition cinv_closed {G k0 A0 k} (d : ctyLp G (tclosed k0 A0) k) :
  { p : nfLp G A0 (tsort k0) (usort k0) & sz_nf p < sz_cty d }.
Proof.
  remember (tclosed k0 A0) as X eqn:E. destruct d.
  - subst. exact (inv_closed n).
  - discriminate.
Defined.

(** The type of an identity: a normal [Id] code, or the path variable of a
    [J] motive. Either way the derivation of the base type is inside. *)
Definition cinv_id {G kA A0 a b k} (d : ctyLp G (tid kA A0 a b) k) :
  { p : nfLp G A0 (tsort kA) (usort kA) & sz_nf p < sz_cty d }.
Proof.
  remember (tid kA A0 a b) as X eqn:E. destruct d.
  - subst. destruct (inv_id n) as [[[dA da] db] L]. exists dA. cbn in *. lia.
  - injection E; intros; subst. exists n. cbn. lia.
Defined.

(** Rebuilding the type of a scrutinee at the sort recorded in the context
    (the context entry of a [case] motive, of a [letbox] motive). *)
Definition resum {G k A B kn} (d : ctyLp G (tsum k A B) kn) (w : wf (evar (tsum k A B) k :: G)) :
  { p : nfLp G (tsum k A B) (tsort k) (usort k) & sz_nf p <= sz_cty d }.
Proof.
  destruct (cinv_sum d) as [[d1 d2] [L s]].
  exists (nfLp_csum irrP G k (usort k) k A B s (kle_refl' _) (kle_refl' _) d1 d2
            (isty_code _ _ _ (proj2 (wf_inv_var _ _ _ w)))).
  cbn in *. lia.
Defined.

Definition reclosed {G kA A kn} (d : ctyLp G (tclosed kA A) kn) (w : wf (evar (tclosed kA A) kP :: G)) :
  { p : nfLp G (tclosed kA A) (tsort kP) (usort kP) & sz_nf p <= sz_cty d }.
Proof.
  destruct (cinv_closed d) as [d0 L].
  exists (nfLp_cclosed irrP G kP (usort kP) kA A Logic.I (kle_refl' _) d0
            (isty_code _ _ _ (proj2 (wf_inv_var _ _ _ w)))).
  cbn in *. lia.
Defined.

End NfLp2.

Arguments neLp_ty {irrP G n T k} d.
Arguments inv_pi {irrP G kA kB F B k} d.
Arguments inv_sig {irrP G kA kB F B k} d.
Arguments inv_sum {irrP G k0 A1 A2 k} d.
Arguments inv_id {irrP G kA A0 a b k} d.
Arguments inv_closed {irrP G k0 A0 k} d.
Arguments cinv_pi {irrP G kA kB F B k} d.
Arguments cinv_sig {irrP G kA kB F B k} d.
Arguments cinv_sum {irrP G k0 A1 A2 k} d.
Arguments cinv_id {irrP G kA A0 a b k} d.
Arguments cinv_closed {irrP G k0 A0 k} d.
Arguments resum {irrP G k A B kn} d w.
Arguments reclosed {irrP G kA A kn} d w.
