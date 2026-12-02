(** * Soundness of dependent pairs. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongMisc.

Lemma sr_sigform G A B kA kB :
  Ptyp G A (tsort kA) (usort kA) -> Ptyp (evar A kA :: G) B (tsort kB) (usort kB) ->
  Ptyp G (tsig kA kB A B) (tsort (ksig kA kB)) (usort (ksig kA kB)).
Admitted.

Lemma sr_pair G A B a b kA kB : Pisty G A kA -> Pisty (evar A kA :: G) B kB -> Ptyp G a A kA -> Ptyp G b (inst1 B a) kB ->
  Ptyp G (tpair kA kB a b) (tsig kA kB A B) (ksig kA kB).
Admitted.

Lemma sr_fst G A B p kA kB : Ptyp G p (tsig kA kB A B) (ksig kA kB) -> Pisty G A kA -> Pisty (evar A kA :: G) B kB ->
  Ptyp G (tfst kA kB p) A kA.
Admitted.

Lemma sr_snd G A B p kA kB : Ptyp G p (tsig kA kB A B) (ksig kA kB) -> Pisty G A kA -> Pisty (evar A kA :: G) B kB ->
  Ptyp G (tsnd kA kB p) (inst1 B (tfst kA kB p)) kB.
Admitted.

Lemma sr_sig_beta1 G A B a b kA kB : Pisty G A kA -> Pisty (evar A kA :: G) B kB -> Ptyp G a A kA -> Ptyp G b (inst1 B a) kB ->
  Ptmeq G (tfst kA kB (tpair kA kB a b)) a A kA.
Admitted.

Lemma sr_sig_beta2 G A B a b kA kB : Pisty G A kA -> Pisty (evar A kA :: G) B kB -> Ptyp G a A kA -> Ptyp G b (inst1 B a) kB ->
  Ptmeq G (tsnd kA kB (tpair kA kB a b)) b (inst1 B a) kB.
Admitted.

Lemma sr_sig_eta G A B p kA kB : Ptyp G p (tsig kA kB A B) (ksig kA kB) -> Pisty G A kA -> Pisty (evar A kA :: G) B kB ->
  Ptmeq G p (tpair kA kB (tfst kA kB p) (tsnd kA kB p)) (tsig kA kB A B) (ksig kA kB).
Admitted.

Lemma sr_cong_sig G A A' B B' kA kB :
  Ptmeq G A A' (tsort kA) (usort kA) -> Ptmeq (evar A kA :: G) B B' (tsort kB) (usort kB) ->
  Ptmeq G (tsig kA kB A B) (tsig kA kB A' B') (tsort (ksig kA kB)) (usort (ksig kA kB)).
Admitted.

Lemma sr_cong_pair G A B a a' b b' kA kB : Pisty G A kA -> Pisty (evar A kA :: G) B kB ->
  Ptmeq G a a' A kA -> Ptmeq G b b' (inst1 B a) kB ->
  Ptmeq G (tpair kA kB a b) (tpair kA kB a' b') (tsig kA kB A B) (ksig kA kB).
Admitted.

Lemma sr_cong_fst G A B p p' kA kB : Ptmeq G p p' (tsig kA kB A B) (ksig kA kB) -> Pisty G A kA ->
  Pisty (evar A kA :: G) B kB -> Ptmeq G (tfst kA kB p) (tfst kA kB p') A kA.
Admitted.

Lemma sr_cong_snd G A B p p' kA kB : Ptmeq G p p' (tsig kA kB A B) (ksig kA kB) -> Pisty G A kA ->
  Pisty (evar A kA :: G) B kB -> Ptmeq G (tsnd kA kB p) (tsnd kA kB p') (inst1 B (tfst kA kB p)) kB.
Admitted.
