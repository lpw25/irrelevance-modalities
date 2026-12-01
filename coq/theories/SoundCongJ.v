(** * Soundness of the congruence rule for [J]. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul.

Lemma sr_cong_J G A A' B B' d d' a a' b b' e e' kA kB :
  Ptyeq G A A' kA -> Ptyeq (Jctx G A kA) B B' kB -> Ptmeq (evar A kA :: G) d d' (reflinst kA B) kB ->
  Ptmeq G a a' A kA -> Ptmeq G b b' A kA -> Ptmeq G e e' (tid kA A a b) (kT (lvl kA)) ->
  Ptmeq G (Syntax.tJ kA kB A B d a b e) (Syntax.tJ kA kB A' B' d' a' b' e') (inst3 B a b e) kB.
Admitted.
