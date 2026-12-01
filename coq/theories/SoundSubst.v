(** * Soundness of single substitution. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul.

Lemma sr_isty_subst G A k B k' a : Pisty (evar A k :: G) B k' -> Ptyp G a A k -> Pisty G (inst1 B a) k'.
Admitted.

Lemma sr_ty_subst G A k t B k' a : Ptyp (evar A k :: G) t B k' -> Ptyp G a A k -> Ptyp G (inst1 t a) (inst1 B a) k'.
Admitted.

Lemma sr_tyeq_subst G A k B B' k' a : Ptyeq (evar A k :: G) B B' k' -> Ptyp G a A k -> Ptyeq G (inst1 B a) (inst1 B' a) k'.
Admitted.

Lemma sr_eq_subst G A k t u B k' a : Ptmeq (evar A k :: G) t u B k' -> Ptyp G a A k ->
  Ptmeq G (inst1 t a) (inst1 u a) (inst1 B a) k'.
Admitted.
