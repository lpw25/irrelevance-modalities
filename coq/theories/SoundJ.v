(** * Soundness: [J] and its β-rule.

    Each layer of [J] is an instance of a generic term (see
    [Translation]). Here we type the generic terms once, in closed
    contexts of variables, and instantiate. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundMod SoundId SoundCong SoundCongPi.

#[local] Hint Extern 1 (twf _) => tw : core.

