import MasterPackage.AffineLocalLogMargin_uncompiled
import MasterPackage.AffineProportionalWindows_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.AffinePrefixJumpObstruction_uncompiled

open ChallengerDefinitions
open AffinePrimePowerStrippingV31
open AffineFiniteWindowError_uncompiled
open AffineProportionalWindows_uncompiled
open RelativePrimePatternGaps_uncompiled

/-! UNCOMPILED. A global prefix-error rate cannot ignore the individual
jumps at genuine simultaneous-prime positions. This gives a necessary
lower envelope on two adjacent prefix errors and is independent of any
Weil readout. -/

theorem affineCorrelation_succ
    (S : FiniteAffineSystem) (X : ℕ) :
    S.weightedCorrelation (X + 1) =
      S.weightedCorrelation X + S.mangoldtProduct (X + 1) := by
  have hs := weightedCorrelation_window_split S X (X + 1) (Nat.le_succ X)
  simpa [affineTailWeightedMass] using hs

theorem AFFINE_PREFIX_ERROR_JUMP_LOWER
    (S : FiniteAffineSystem) (σ : ℝ) (X : ℕ) :
    S.mangoldtProduct (X + 1) ≤ σ +
      affinePrefixError S σ X + affinePrefixError S σ (X + 1) := by
  have h0 := neg_le_abs (S.weightedCorrelation X - σ * (X : ℝ))
  have h1 := le_abs_self
    (S.weightedCorrelation (X + 1) - σ * ((X + 1 : ℕ) : ℝ))
  have hs := affineCorrelation_succ S X
  unfold affinePrefixError
  push_cast at h1 ⊢
  linarith only [h0, h1, hs]

/-- Every actual pattern jump is at least (log X)^k. -/
theorem PRIME_PATTERN_FORCES_PREFIX_ERROR
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (σ : ℝ) (X : ℕ) (hX : 1 ≤ X)
    (hp : S.PrimePatternAt (X + 1)) :
    (Real.log (X : ℝ)) ^ S.forms.card - σ ≤
      affinePrefixError S σ X + affinePrefixError S σ (X + 1) := by
  have hl : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hX)
  have hm : Real.log (X : ℝ) ^ S.forms.card ≤ S.mangoldtProduct (X + 1) := by
    unfold FiniteAffineSystem.mangoldtProduct
    calc
      _ = ∏ _L ∈ S.forms, Real.log (X : ℝ) := by rw [Finset.prod_const]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hl)
        (fun L hL => prime_factor_ge_log_start S hSlopes X (X + 1)
          hX (Nat.lt_succ_self X) hp L hL)
  have hj := AFFINE_PREFIX_ERROR_JUMP_LOWER S σ X
  linarith only [hm, hj]

/-- Cofinal patterns force this lower envelope arbitrarily late. -/
theorem COFINAL_PATTERNS_FORCE_COFINAL_PREFIX_ERROR
    (S : FiniteAffineSystem) (hSlopes : S.PositiveSlopes)
    (σ : ℝ) (h : CofinalHits S.PrimePatternAt) :
    ∀ R : ℕ, ∃ X : ℕ, R ≤ X ∧ 1 ≤ X ∧
      (Real.log (X : ℝ)) ^ S.forms.card - σ ≤
        affinePrefixError S σ X + affinePrefixError S σ (X + 1) := by
  intro R
  obtain ⟨n, hn, hp⟩ := h (max R 1 + 1)
  let X := n - 1
  have hXeq : X + 1 = n := by dsimp [X]; omega
  have hR : R ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hPrime : S.PrimePatternAt (X + 1) := by rwa [hXeq]
  exact ⟨X, hR, hX1, PRIME_PATTERN_FORCES_PREFIX_ERROR S hSlopes σ X hX1 hPrime⟩

end MasterPackage.AffinePrefixJumpObstruction_uncompiled
