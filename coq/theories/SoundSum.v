(** * Soundness of sums. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongMisc.

Lemma sr_sumform G A B k : sumsort k -> Ptyp G A (tsort k) (usort k) -> Ptyp G B (tsort k) (usort k) ->
  Ptyp G (tsum k A B) (tsort k) (usort k).
Admitted.

Lemma sr_inl G A B a k : sumsort k -> Pisty G B k -> Ptyp G a A k -> Ptyp G (tinl k a) (tsum k A B) k.
Admitted.

Lemma sr_inr G A B b k : sumsort k -> Pisty G A k -> Ptyp G b B k -> Ptyp G (tinr k b) (tsum k A B) k.
Admitted.

Lemma sr_case G A B C' l r s k kC : sumsort k -> elimok k kC -> Pisty G A k -> Pisty G B k ->
  Pisty (evar (tsum k A B) k :: G) C' kC ->
  Ptyp (evar A k :: G) l (subst (sinlI k) C') kC -> Ptyp (evar B k :: G) r (subst (sinrI k) C') kC ->
  Ptyp G s (tsum k A B) k -> Ptyp G (tcase k kC A B C' l r s) (inst1 C' s) kC.
Admitted.

Lemma sr_sum_beta_inl G A B C' l r a k kC : sumsort k -> elimok k kC -> Pisty G A k -> Pisty G B k ->
  Pisty (evar (tsum k A B) k :: G) C' kC ->
  Ptyp (evar A k :: G) l (subst (sinlI k) C') kC -> Ptyp (evar B k :: G) r (subst (sinrI k) C') kC -> Ptyp G a A k ->
  Ptmeq G (tcase k kC A B C' l r (tinl k a)) (inst1 l a) (inst1 C' (tinl k a)) kC.
Admitted.

Lemma sr_sum_beta_inr G A B C' l r b k kC : sumsort k -> elimok k kC -> Pisty G A k -> Pisty G B k ->
  Pisty (evar (tsum k A B) k :: G) C' kC ->
  Ptyp (evar A k :: G) l (subst (sinlI k) C') kC -> Ptyp (evar B k :: G) r (subst (sinrI k) C') kC -> Ptyp G b B k ->
  Ptmeq G (tcase k kC A B C' l r (tinr k b)) (inst1 r b) (inst1 C' (tinr k b)) kC.
Admitted.

Lemma sr_cong_sum G A A' B B' k : sumsort k -> Ptmeq G A A' (tsort k) (usort k) -> Ptmeq G B B' (tsort k) (usort k) ->
  Ptmeq G (tsum k A B) (tsum k A' B') (tsort k) (usort k).
Admitted.

Lemma sr_cong_inl G A B a a' k : sumsort k -> Pisty G B k -> Ptmeq G a a' A k -> Ptmeq G (tinl k a) (tinl k a') (tsum k A B) k.
Admitted.

Lemma sr_cong_inr G A B b b' k : sumsort k -> Pisty G A k -> Ptmeq G b b' B k -> Ptmeq G (tinr k b) (tinr k b') (tsum k A B) k.
Admitted.

Lemma sr_cong_case G A A' B B' C' C'' l l' r r' s s' k kC : sumsort k -> elimok k kC -> Ptyeq G A A' k -> Ptyeq G B B' k ->
  Ptyeq (evar (tsum k A B) k :: G) C' C'' kC ->
  Ptmeq (evar A k :: G) l l' (subst (sinlI k) C') kC -> Ptmeq (evar B k :: G) r r' (subst (sinrI k) C') kC ->
  Ptmeq G s s' (tsum k A B) k ->
  Ptmeq G (tcase k kC A B C' l r s) (tcase k kC A' B' C'' l' r' s') (inst1 C' s) kC.
Admitted.
