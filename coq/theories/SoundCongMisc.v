(** * Soundness of the remaining structural and congruence rules. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul.

Lemma sr_isty_wk G A k B k' : Pisty G A k -> Pisty G B k' -> Pisty (evar B k' :: G) (Syntax.wk A) k.
Admitted.

Lemma sr_isty_discharge G P A k : haspred G P -> Pisty (erestr P :: G) A k -> Pisty G A k.
Admitted.

Lemma sr_tyeq_wk G A B k C k' : Ptyeq G A B k -> Pisty G C k' -> Ptyeq (evar C k' :: G) (Syntax.wk A) (Syntax.wk B) k.
Admitted.

Lemma sr_cong_lam G A A' b b' B kA kB : Ptyeq G A A' kA -> Ptmeq (evar A kA :: G) b b' B kB ->
  Ptmeq G (tlam kB A b) (tlam kB A' b') (tpi kA kB A B) (kpi kA kB).
Admitted.

Lemma sr_cong_exfalso G B B' a a' k : Ptyeq G B B' k -> Ptmeq G a a' tempty kP ->
  Ptmeq G (texfalso k B a) (texfalso k B' a') B k.
Admitted.

Lemma sr_cong_refl G A a a' k : Pisty G A k -> Ptmeq G a a' A k -> Ptmeq G (trefl k a) (trefl k a') (tid k A a a) (kT (lvl k)).
Admitted.

Lemma sr_cong_Hc G A a b e e' k : Ptyp G a A k -> Ptyp G b A k ->
  Ptmeq G e e' (tid k (topen Pc k A) (tbox Pc a) (tbox Pc b)) (kT (lvl k)) ->
  Ptmeq G (tH Pc e) (tH Pc e') (tid k A a b) (kT (lvl k)).
Admitted.

Lemma sr_cong_He G A a b e e' k : haspred G Pc -> Ptyp G a A k -> Ptyp G b A k ->
  Ptmeq G e e' (tid k (topen Pe k A) (tbox Pe a) (tbox Pe b)) (kT (lvl k)) ->
  Ptmeq G (tH Pe e) (tH Pe e') (tid k A a b) (kT (lvl k)).
Admitted.

Lemma sr_cong_open G P A A' k : Ptmeq (erestr P :: G) A A' (tsort k) (usort k) ->
  Ptmeq G (topen P k A) (topen P k A') (tsort k) (usort k).
Admitted.

Lemma sr_cong_box G P a a' A k : Ptmeq (erestr P :: G) a a' A k -> Ptmeq G (tbox P a) (tbox P a') (topen P k A) k.
Admitted.

Lemma sr_cong_unbox G P a a' A k : Ptmeq G a a' (topen P k A) k -> haspred G P -> Pisty G A k ->
  Ptmeq G (tunbox P a) (tunbox P a') A k.
Admitted.

Lemma sr_cong_closed G P A A' k : Ptmeq G A A' (tsort k) (usort k) ->
  Ptmeq G (tclosed P k A) (tclosed P k A') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Admitted.

Lemma sr_cong_cbox G P a a' A k : Ptmeq G a a' A k -> Ptmeq G (tcbox P a) (tcbox P a') (tclosed P k A) (kpred P (lvl k)).
Admitted.

Lemma sr_cong_letbox G P A B B' a a' b b' k i : Pisty G A k ->
  Ptyeq (evar (tclosed P k A) (kpred P (lvl k)) :: G) B B' (kpred P i) ->
  Ptmeq G a a' (tclosed P k A) (kpred P (lvl k)) ->
  Ptmeq (evar A k :: G) b b' (boxinst P B) (kpred P i) ->
  Ptmeq G (tletbox P B a b) (tletbox P B' a' b') (inst1 B a) (kpred P i).
Admitted.

Lemma sr_cong_ext G P A A' a a' k : Ptmeq G A A' (tsort k) (usort k) -> Ptmeq (erestr P :: G) a a' A k ->
  Ptmeq G (text P k A a) (text P k A' a') (tsort (kpred P (lvl k))) (usort (kpred P (lvl k))).
Admitted.

Lemma sr_cong_inS G P A a a' b k : Ptmeq G a a' A k -> Ptmeq (erestr P :: G) a b A k ->
  Ptmeq G (tinS P a) (tinS P a') (text P k A b) (kpred P (lvl k)).
Admitted.

Lemma sr_cong_dummy G B B' i : haspred G Pe -> Ptyeq G B B' (kG i) -> Ptmeq G (tdummy B) (tdummy B') B (kG i).
Admitted.

Lemma sr_cong_Lam G A A' b b' B i k : Ptyeq G A A' (kG i) -> Ptmeq (evar A (kG i) :: G) b b' B k ->
  Ptmeq (erestr Pc :: evar (Syntax.wk A) (kG i) :: evar A (kG i) :: G) (Syntax.wk b) (ren (upr S) b) (Syntax.wk B) k ->
  Ptmeq (erestr Pc :: evar (Syntax.wk A) (kG i) :: evar A (kG i) :: G) (Syntax.wk b') (ren (upr S) b') (Syntax.wk B) k ->
  Ptmeq G (Syntax.tLam k A b) (Syntax.tLam k A' b') (tfall k A B) (kpi (kG i) k).
Admitted.

Lemma sr_cong_inst G f f' a a' A B i k : Ptmeq G f f' (tfall k A B) (kpi (kG i) k) -> Ptmeq G a a' A (kG i) ->
  Pisty (evar A (kG i) :: G) B k -> Ptmeq G (Syntax.tinst k f a) (Syntax.tinst k f' a') (inst1 B a) k.
Admitted.
