(** * Soundness of the congruence rule for [∀]-codes. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul.

Lemma sr_cong_fall G A A' B B' i k :
  Ptmeq G A A' (tsort (kG i)) (usort (kG i)) -> Ptmeq (evar A (kG i) :: G) B B' (tsort k) (usort k) ->
  Ptmeq G (tfall k A B) (tfall k A' B') (tsort (kpi (kG i) k)) (usort (kpi (kG i) k)).
Admitted.
