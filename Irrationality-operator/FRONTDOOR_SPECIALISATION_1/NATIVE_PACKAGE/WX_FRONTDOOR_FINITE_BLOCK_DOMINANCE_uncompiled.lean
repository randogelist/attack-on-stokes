import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_PRIME_COVARIANCE_MOMENT_RANK_uncompiled

/-! WX06: the finite-block dominance / Schwartz-Zippel / Fubini bound.
The growing alphabets and the elementary Archimedean bound are included
as explicit technical inputs until they are proved in this folder.
No scalar-nullity or algebraic-independence conclusion is assumed. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace NumberTheory.FrontdoorSpecialisation1

open NumberTheory.Frontdoor

def gridBound (P : PrimeFamily) (T : ScalarTest P) (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((T.1 : ℝ) * (polyDegree T.2.2.2.1 : ℝ) / (m : ℝ))

structure WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE (P : PrimeFamily)
    (ν : PrimeIndex P → Measure ℝ) : Prop where
  alphabet_growth : ∀ (b : ℕ), 2 ≤ b → ∀ s : ℝ, 0 < s → s < 1 →
    ∀ m : ℕ, ∃ n : ℕ, ∀ j ≥ n, m ≤ alphabet b s j
  grid_small : ∀ (T : ScalarTest P) (ε : ℝ≥0∞), 0 < ε →
    ∃ m : ℕ, 0 < m ∧ gridBound P T m < ε
  probability_bound : ∀ (b : ℕ) (hb : 2 ≤ b) (s : ℝ), 0 < s → s < 1 →
    ∀ (T : ScalarTest P) (n : ℕ) (J : Fin T.1 → ℕ),
      RankBlock P ν b hb s T.2.1.1 T.2.2.1.1 n J →
      ∀ m : ℕ, 0 < m → (∀ i, m ≤ alphabet b s (J i)) →
      codeLaw b hb s (scalarBad P ν b s T) ≤ gridBound P T m

/-- The probability-zero statement follows from the actual late-block
hypothesis and the quantitative bound. -/
theorem scalar_bad_null (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (W5 : WX_PRIME_COVARIANCE_MOMENT_RANK P ν)
    (W6 : WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE P ν)
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1)
    (T : ScalarTest P) : codeLaw b hb s (scalarBad P ν b s T) = 0 := by
  by_contra hn
  have hp : 0 < codeLaw b hb s (scalarBad P ν b s T) :=
    bot_lt_iff_ne_bot.mpr hn
  obtain ⟨m, hm, hsmall⟩ :=
    W6.grid_small T (codeLaw b hb s (scalarBad P ν b s T)) hp
  obtain ⟨n, hnlarge⟩ := W6.alphabet_growth b hb s hs ht m
  obtain ⟨J, hJ⟩ := W5 b hb s hs ht T.1 T.2.1.1 T.2.1.2
    T.2.2.1.1 T.2.2.1.2 n
  have hbound := W6.probability_bound b hb s hs ht T n J hJ m hm
    (fun i => hnlarge (J i) (hJ.2.1 i))
  exact (not_lt_of_ge hbound) hsmall

end NumberTheory.FrontdoorSpecialisation1
