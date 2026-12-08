import FRONTDOOR_SPECIALISATION_1.NATIVE_PACKAGE.WX_PRIME_LOCAL_SPECTRAL_LIMIT_uncompiled

/-! WX05: fixed-block covariance rank for the actual limiting measure family.
The block is selected before the complementary digits are sampled.
This is the principal open prime-separation hypothesis. -/
noncomputable section
open MeasureTheory
namespace NumberTheory.FrontdoorSpecialisation1

open NumberTheory.Frontdoor

def RankBlock (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) {d : ℕ}
    (v : Fin d → PrimeIndex P) (x : ℚ) (n : ℕ) (J : Fin d → ℕ) : Prop :=
  Function.Injective J ∧ (∀ i, n ≤ J i) ∧
    (∀ᵐ c ∂(codeLaw b hb s), ∃ u : Fin d → ℝ,
      InDigitBox b s J u ∧
      (∀ i, 0 < mass (ν (v i)) (replaceBlock (digitCoefficients b s c) J u)) ∧
      Matrix.det (covarianceMatrix P ν v
        (replaceBlock (digitCoefficients b s c) J u) (x : ℝ) J) ≠ 0)

def WX_PRIME_COVARIANCE_MOMENT_RANK (P : PrimeFamily)
    (ν : PrimeIndex P → Measure ℝ) : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (s : ℝ), 0 < s → s < 1 →
    ∀ (d : ℕ) (v : Fin d → PrimeIndex P), Function.Injective v →
    ∀ (x : ℚ), 1 < x → ∀ n : ℕ,
      ∃ J : Fin d → ℕ, RankBlock P ν b hb s v x n J

end NumberTheory.FrontdoorSpecialisation1
