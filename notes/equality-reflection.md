# Equality reflection is inconsistent with SepTT

Status: settled (6 Dec 2026). Not a flaw: it is what "judgemental
equality is structural" means.

Equality reflection (`Γ ⊢ p : Id(A,a,b)` ⟹ `Γ ⊢ a ≡ b`), even outside
♯-locks and without funext, gives ⊥:

1. In `⚿♭, ¶`, Prop-Collapse gives `⋆ : 𝟎`, so `exfalso ⋆ : Id(Bool, tt, ff)`.
2. Reflection: `⚿♭, ¶ ⊢ tt ≡ ff`.
3. Box congruence (premise under ¶): `⚿♭ ⊢ box tt ≡ box ff : ○Bool`.
4. ♭-Intro congruence: `refl : Id(♭○Bool, (box tt)♭, (box ff)♭)`.
5. H, then the counit: `Id(Bool, tt, ff)`, hence ⊥.

The reason is the assumption that judgemental equality is structural:

    (S)   Γ ⊢ a ≡ b : A   ⟹   Γ, ⚿♯ ⊢ a ≡ b : A

It lives in two places:
- **Judgemental: (S) itself.** Lock weakening for equations; admissible
  because every rule is stable under adding ⚿♯. Reflection is not (Id
  stays semantic under the lock), so adding it destroys (S); with
  reflection under ⚿♯ too, Eq-Contracted♯ gives ⊥ at once.
- **Propositional: ♭-Intro congruence.** `⚿♭Γ ⊢ a ≡ b` gives
  `refl : Id(♭A, a♭, b♭)`, i.e. (S) for crisp terms, as a primitive rule.
  This is the step reflection feeds in the derivation above.

Eq-Structural is the converse of (S) and is not involved. The consumers
are Eq-Contracted♯ / H (and the congruences with premises under ¶), which
carry structure out of the phase. Correspondence: lock weakening ↔
♭-Intro congruence, Eq-Contracted♯ ↔ H, Eq-Structural ↔ counit.

Consequence for models: no model reads judgemental equality as the
semantic equality; only Id can be extensional (setoid-style model,
paper §4.6). `glued-cohesive-model.md` §6 reads unlocked ≡ as ≈; that
reading is unsound for ♭-Intro congruence.
