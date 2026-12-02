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

Lemma sr_cong_sum G A A' B B' k : sumsort k -> Ptmeq G A A' (tsort k) (usort k) -> Ptmeq G B B' (tsort k) (usort k) ->
  Ptmeq G (tsum k A B) (tsum k A' B') (tsort k) (usort k).
Admitted.

Lemma sr_cong_inl G A B a a' k : sumsort k -> Pisty G B k -> Ptmeq G a a' A k -> Ptmeq G (tinl k a) (tinl k a') (tsum k A B) k.
Admitted.

Lemma sr_cong_inr G A B b b' k : sumsort k -> Pisty G A k -> Ptmeq G b b' B k -> Ptmeq G (tinr k b) (tinr k b') (tsum k A B) k.
Admitted.

