(** * Soundness: shape transparency.

    The translation is the structural model, where [○], [♭], [♯], [∀] and
    [∃] change validity only:
    - the erased code of [○A], [♭A] and [♯A] is that of [A], and the
      erased code of [∀(i:I).T] and [∃(i:I).T] is that of [T] at the error
      point of [I], which the constancy premise makes equal to that of
      [T[a/i]]. So the code-level rules under [¶ₑ] (which check the erased
      layer only) hold;
    - [unbox r], [M♮], [g • a], [a♭] and [pack a t] translate to [r], [M],
      [g], [a] and [t] in the erased and contracted layers. So the
      term-level rules under [🔒♯, ¶] (which check those two layers) hold
      by reflexivity of the left-hand side. *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundCumul SoundSubst SoundFall SoundExists SoundFlat.

(** ** Code-level rules under [¶ₑ]: only the erased layer *)

Lemma s_st_code G X Y k : haspred G Pe ->
  Ptyp G X (Syntax.tsort k) (usort k) -> Ptyp G Y (Syntax.tsort k) (usort k) ->
  (forall q, q <= ph G -> Pwfq q G -> teq (ctxE G) (E X) (E Y) (codeTy k)) ->
  Ptmeq G X Y (Syntax.tsort k) (usort k).
Proof.
  intros Hp HX HY Heq q Hq HW. pose proof (ph_bound _ _ Hp) as Hph. cbn in Hph.
  destruct (HX q Hq HW) as (HV & H1 & _). destruct (HY q Hq HW) as (_ & H2 & _).
  pose proof HW as (HwE & _).
  split; [exact HV |]. split; [split; [exact H1 | split; [exact H2 |]] | intros; lia].
  eapply E_conv; [exact (Heq q Hq HW) | apply E_sym, eq_Ele_sort; exact HwE].
Qed.

Lemma s_st_refl G X Y k : haspred G Pe -> E X = E Y ->
  Ptyp G X (Syntax.tsort k) (usort k) -> Ptyp G Y (Syntax.tsort k) (usort k) ->
  Ptmeq G X Y (Syntax.tsort k) (usort k).
Proof.
  intros Hp e HX HY. apply s_st_code; [exact Hp | exact HX | exact HY |].
  intros q Hq HW. rewrite e. destruct (HY q Hq HW) as (_ & H2 & _). pose proof HW as (HwE & _).
  apply E_refl. eapply T_conv; [exact H2 | apply eq_Ele_sort; exact HwE].
Qed.

Lemma s_st_open G A k : haspred G Pe -> Ptyp G A (Syntax.tsort k) (usort k) ->
  Ptmeq G (topen Pc k A) A (Syntax.tsort k) (usort k).
Proof.
  intros Hp IH. apply s_st_refl; [exact Hp | reflexivity | | exact IH].
  apply s_openform. apply s_wkr. exact IH.
Qed.

Lemma s_st_flat G A k : haspred G Pe -> Ptyp G A (Syntax.tsort k) (usort k) ->
  Ptmeq G (tflat k A) A (Syntax.tsort k) (usort k).
Proof.
  intros Hp IH. apply s_st_refl; [exact Hp | reflexivity | | exact IH].
  apply s_flatform. intros q Hq HW. exact (IH q Hq (proj1 (Pwfq_lock q Mflat G) HW)).
Qed.

Lemma s_st_sharp G A k : haspred G Pe -> Ptyp G A (Syntax.tsort k) (usort k) ->
  Ptmeq G (tsharp k A) A (Syntax.tsort k) (usort k).
Proof.
  intros Hp IH. apply s_st_refl; [exact Hp | reflexivity | | exact IH]. apply s_sharpform. exact IH.
Qed.

(** Lifting a code along the order of sorts. *)
Lemma s_cumul_T G A i j : i <= j -> Ptyp G A (Syntax.tsort (kT i)) (usort (kT i)) ->
  Ptyp G A (Syntax.tsort (kT j)) (usort (kT j)).
Proof. induction 1 as [|m Hm IH]; intros HA; [exact HA | exact (s_cumul G A (kT m) (IH HA))]. Qed.

Lemma s_cumul_G G A i j : i <= j -> Ptyp G A (Syntax.tsort (kG i)) (usort (kG i)) ->
  Ptyp G A (Syntax.tsort (kG j)) (usort (kG j)).
Proof. induction 1 as [|m Hm IH]; intros HA; [exact HA | exact (s_cumul G A (kG m) (IH HA))]. Qed.

Lemma s_cumul_kpi G X kA k : Ptyp G X (Syntax.tsort k) (usort k) ->
  Ptyp G X (Syntax.tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  destruct k as [j|j|]; cbn [kpi]; intros H; [apply (s_cumul_T _ _ j) | apply (s_cumul_G _ _ j) | exact H];
    first [lia | exact H].
Qed.

(** [∀] and [∃]: the erased code at the error point equals that at [a]. *)
Lemma s_st_binder G A B a kA k X : haspred G Pe -> E X = fallE kA (E A) (E B) ->
  Ptyp G X (Syntax.tsort (kpi kA k)) (usort (kpi kA k)) ->
  Ptyp G A (Syntax.tsort kA) (usort kA) -> Ptyp (evar A kA :: G) B (Syntax.tsort k) (usort k) ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k -> Ptyp G a A kA ->
  Ptmeq G X (inst1 B a) (Syntax.tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros Hp eX HX IHA IHB IHc IHa. apply s_st_code; [exact Hp | exact HX | |].
  - apply s_cumul_kpi. exact (sr_ty_subst _ _ _ _ _ _ _ IHB IHa).
  - intros q Hq HW. destruct (IHA q Hq HW) as (_ & HA1 & HA2 & _).
    assert (VA : Vty q G A kA) by (apply Vty_code; auto; intros; apply HA2; lia).
    destruct (IHa q Hq HW) as (_ & Ea & _).
    pose proof (inst_code q G A B kA k a HW VA IHc Ea) as R. pose proof HW as (HwE & _).
    rewrite eX. eapply E_sub; [exact (E_sym _ _ _ _ R) | apply sub_codeTy_kpi, HwE].
Qed.

Lemma s_st_fall G A B a kA k : haspred G Pe ->
  Ptyp G A (Syntax.tsort kA) (usort kA) -> Ptyp (evar A kA :: G) B (Syntax.tsort k) (usort k) ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k -> Ptyp G a A kA ->
  Ptmeq G (tfall kA k A B) (inst1 B a) (Syntax.tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros Hp IHA IHB IHc IHa. eapply s_st_binder; [exact Hp | reflexivity | | eassumption ..].
  exact (s_fallform _ _ _ _ _ IHA IHB IHc).
Qed.

Lemma s_st_exists G A B a kA k : haspred G Pe ->
  Ptyp G A (Syntax.tsort kA) (usort kA) -> Ptyp (evar A kA :: G) B (Syntax.tsort k) (usort k) ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k -> Ptyp G a A kA ->
  Ptmeq G (texists kA k A B) (inst1 B a) (Syntax.tsort (kpi kA k)) (usort (kpi kA k)).
Proof.
  intros Hp IHA IHB IHc IHa. eapply s_st_binder; [exact Hp | reflexivity | | eassumption ..].
  exact (s_existsform _ _ _ _ _ IHA IHB IHc).
Qed.

(** ** Term-level rules under [🔒♯, ¶]: the erased and contracted layers *)

Lemma s_st_tm G a b A k : E a = E b -> C a = C b -> Ptyp G a A k -> Ptmeq G a b A k.
Proof.
  intros e c H. apply (Ptmeq_tr G a a a b A A k eq_refl eq_refl e c eq_refl eq_refl). exact (s_eq_refl _ _ _ _ H).
Qed.

Lemma s_st_unbox G A r k : Pisty G A k -> Ptyp G r (topen Pc k A) k -> haspred G Pc ->
  Ptmeq G (tunbox Pc r) r A k.
Proof. intros IHA IHr Hp. apply s_st_tm; [reflexivity | reflexivity | exact (s_unbox _ _ _ _ _ IHr Hp IHA)]. Qed.

Lemma s_st_sel G A M k : Pisty (elock Mflat :: G) A k -> Ptyp (elock Mflat :: G) M (tsharp k A) k ->
  Ptmeq G (tsel M) M A k.
Proof. intros IHA IHM. apply s_st_tm; [reflexivity | reflexivity | exact (s_sel _ _ _ _ IHA IHM)]. Qed.

Lemma s_st_inst G A B g a kA k : Ptyp G g (tfall kA k A B) (kpi kA k) -> Ptyp G a A kA ->
  Pisty (evar A kA :: G) B k -> Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k ->
  Ptmeq G (Syntax.tinst k g a) g (inst1 B a) k.
Proof. intros IHg IHa IHB IHc. apply s_st_tm; [reflexivity | reflexivity | exact (s_inst _ _ _ _ _ _ _ IHg IHa IHB IHc)]. Qed.

Lemma s_st_fint G A a k : Pisty (elock Mflat :: G) A k -> Ptyp (elock Mflat :: G) a A k ->
  Ptmeq G (tfint a) a (tflat k A) k.
Proof. intros IHA IHa. apply s_st_tm; [reflexivity | reflexivity | exact (s_fint _ _ _ _ IHA IHa)]. Qed.

Lemma s_st_pack G A B a t kA k : Pisty G A kA -> Pisty (evar A kA :: G) B k ->
  Ptyeq (fctx G A kA) (Syntax.wk B) (ren (Syntax.upr S) B) k -> Ptyp G a A kA -> Ptyp G t (inst1 B a) k ->
  Ptmeq G (tpack kA k a t) t (texists kA k A B) (kpi kA k).
Proof. intros H1 H2 H3 H4 H5. apply s_st_tm; [reflexivity | reflexivity | exact (s_pack _ _ _ _ _ _ _ H1 H2 H3 H4 H5)]. Qed.
