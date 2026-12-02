(** * Soundness of case analysis on sums. *)

From Coq Require Import List Arith Lia Bool.
Import ListNotations.
From IGTT Require Import Syntax SyntaxLemmas Typing TSyntax TTyping TMeta TFunc TLemmas Translation TransSubst SoundBase SoundCodes
  Sound SoundPi SoundFall SoundMod SoundId SoundLet SoundCong SoundCongPi SoundJ SoundCumul SoundSubst SoundCongMisc.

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

Lemma sr_cong_case G A A' B B' C' C'' l l' r r' s s' k kC : sumsort k -> elimok k kC -> Ptyeq G A A' k -> Ptyeq G B B' k ->
  Ptyeq (evar (tsum k A B) k :: G) C' C'' kC ->
  Ptmeq (evar A k :: G) l l' (subst (sinlI k) C') kC -> Ptmeq (evar B k :: G) r r' (subst (sinrI k) C') kC ->
  Ptmeq G s s' (tsum k A B) k ->
  Ptmeq G (tcase k kC A B C' l r s) (tcase k kC A' B' C'' l' r' s') (inst1 C' s) kC.
Admitted.
