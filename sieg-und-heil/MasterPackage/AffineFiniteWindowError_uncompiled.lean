import MasterPackage.AffineDyadicAbundance_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.AffineFiniteWindowError_uncompiled

open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineTailSectorGPRib
open AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32
open AffineDyadicAbundance_uncompiled

/-! UNCOMPILED. Exact finite-cutoff certificates with a one-sided
contamination subtraction. No asymptotic law is assumed in this module.
A rate or bound on the literal correlation error is a separate input. -/

def affinePrefixError (S : FiniteAffineSystem) (σ : ℝ) (X : ℕ) : ℝ :=
  |S.weightedCorrelation X - σ * (X : ℝ)|

def affineEnvelope (S : FiniteAffineSystem) (X : ℕ) : ℕ :=
  affineEnvelopeCoefficient S * (X + 1)

def contaminationEnvelope (S : FiniteAffineSystem) (C : ℝ) (X : ℕ) : ℝ :=
  (Real.log (affineEnvelope S X : ℝ)) ^ (S.forms.card - 1) *
    ((S.forms.card : ℝ) * (C * Real.sqrt (affineEnvelope S X : ℝ)))

theorem affinePrefixError_nonneg (S : FiniteAffineSystem) (σ : ℝ) (X : ℕ) :
    0 ≤ affinePrefixError S σ X :=
  abs_nonneg _

theorem affineEnvelope_pos (S : FiniteAffineSystem) (X : ℕ) :
    0 < affineEnvelope S X :=
  Nat.mul_pos (affineEnvelopeCoefficient_pos S) (Nat.succ_pos X)

theorem weightedCorrelation_window_split
    (S : FiniteAffineSystem) (X Y : ℕ) (hXY : X ≤ Y) :
    S.weightedCorrelation Y =
      S.weightedCorrelation X + affineTailWeightedMass S (X + 1) Y := by
  unfold FiniteAffineSystem.weightedCorrelation affineTailWeightedMass
  exact sum_Icc_one_split S.mangoldtProduct X Y hXY

/-- Only the upper endpoint's contamination is needed in a lower bound. -/
theorem contamination_window_le_prefix
    (S : FiniteAffineSystem) (X Y : ℕ) :
    affinePrimePowerContamination S (X + 1) Y ≤
      affinePrimePowerContamination S 1 Y := by
  classical
  unfold affinePrimePowerContamination
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, hu⟩
  · intro n _hn _hnot
    split_ifs
    · exact le_rfl
    · exact mangoldtProduct_nonneg S n

/-- Literal finite window mass lower bound. In particular there is no
factor two multiplying the contamination error. -/
theorem FINITE_PRIME_WINDOW_MASS_LOWER
    (S : FiniteAffineSystem) (σ : ℝ) (X Y : ℕ) (hXY : X ≤ Y) :
    σ * ((Y : ℝ) - (X : ℝ)) -
      affinePrefixError S σ X - affinePrefixError S σ Y -
      affinePrimePowerContamination S 1 Y ≤
      affinePrimePatternMass S (X + 1) Y := by
  have hx : S.weightedCorrelation X - σ * (X : ℝ) ≤
      affinePrefixError S σ X := le_abs_self _
  have hy : -(S.weightedCorrelation Y - σ * (Y : ℝ)) ≤
      affinePrefixError S σ Y := neg_le_abs _
  have hsplit := weightedCorrelation_window_split S X Y hXY
  have hdecomp := affineTailWeightedMass_decomposition S (X + 1) Y
  have hc := contamination_window_le_prefix S X Y
  linarith only [hx, hy, hsplit, hdecomp, hc]

/-- An upper bound uses the lower endpoint's contamination if desired.
This version uses no contamination at all, by nonnegativity. -/
theorem FINITE_PRIME_WINDOW_MASS_UPPER
    (S : FiniteAffineSystem) (σ : ℝ) (X Y : ℕ) (hXY : X ≤ Y) :
    affinePrimePatternMass S (X + 1) Y ≤
      σ * ((Y : ℝ) - (X : ℝ)) +
        affinePrefixError S σ X + affinePrefixError S σ Y := by
  have hx : -(S.weightedCorrelation X - σ * (X : ℝ)) ≤
      affinePrefixError S σ X := neg_le_abs _
  have hy : S.weightedCorrelation Y - σ * (Y : ℝ) ≤
      affinePrefixError S σ Y := le_abs_self _
  have hsplit := weightedCorrelation_window_split S X Y hXY
  have hdecomp := affineTailWeightedMass_decomposition S (X + 1) Y
  have hc := affinePrimePowerContamination_nonneg S (X + 1) Y
  linarith only [hx, hy, hsplit, hdecomp, hc]

theorem FINITE_WINDOW_HIT_OF_ERROR_BUDGET
    (S : FiniteAffineSystem) (σ : ℝ) (X Y : ℕ) (hXY : X ≤ Y)
    (hMargin : affinePrefixError S σ X + affinePrefixError S σ Y +
        affinePrimePowerContamination S 1 Y <
          σ * ((Y : ℝ) - (X : ℝ))) :
    ∃ n : ℕ, X < n ∧ n ≤ Y ∧ S.PrimePatternAt n := by
  have hMass := FINITE_PRIME_WINDOW_MASS_LOWER S σ X Y hXY
  have hp : 0 < affinePrimePatternMass S (X + 1) Y := by linarith
  have hd := affineTailWeightedMass_decomposition S (X + 1) Y
  have hdom : affinePrimePowerContamination S (X + 1) Y <
      affineTailWeightedMass S (X + 1) Y := by linarith
  obtain ⟨n, hn, hnY, hPrime⟩ :=
    PRIME_POWER_DOMINATION_TO_PATTERN_IN_WINDOW S (X + 1) Y hdom
  exact ⟨n, lt_of_lt_of_le (Nat.lt_succ_self X) hn, hnY, hPrime⟩

/-- Reuse the V32 native bound at the explicit affine linear envelope. -/
theorem EXISTS_NATIVE_CONTAMINATION_ENVELOPE :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : FiniteAffineSystem) (X : ℕ),
      S.PositiveSlopes →
      affinePrimePowerContamination S 1 X ≤ contaminationEnvelope S C X := by
  obtain ⟨C, hC, hBound⟩ := NATIVE_AFFINE_CONTAMINATION_FINITE_BOUND
  refine ⟨C, hC, ?_⟩
  intro S X hSlopes
  exact hBound S X (affineEnvelope S X) hSlopes (affineEnvelope_pos S X)
    (fun L hL n hn =>
      affine_eval_le_envelope S L hL n X (Finset.mem_Icc.mp hn).2)

theorem FINITE_WINDOW_HIT_OF_EXPLICIT_ENVELOPE
    (S : FiniteAffineSystem) (σ C : ℝ) (X Y : ℕ) (hXY : X ≤ Y)
    (hCont : affinePrimePowerContamination S 1 Y ≤ contaminationEnvelope S C Y)
    (hMargin : affinePrefixError S σ X + affinePrefixError S σ Y +
      contaminationEnvelope S C Y < σ * ((Y : ℝ) - (X : ℝ))) :
    ∃ n : ℕ, X < n ∧ n ≤ Y ∧ S.PrimePatternAt n := by
  apply FINITE_WINDOW_HIT_OF_ERROR_BUDGET S σ X Y hXY
  linarith

/-- The same finite margin gives a lower bound on the literal count, not
just existence. The log envelope is valid beyond the stated cutoff. -/
theorem FINITE_WINDOW_COUNT_OF_ERROR_BUDGET
    (S : FiniteAffineSystem) (σ : ℝ) (X Y : ℕ)
    (hXY : X ≤ Y) (hY2 : 2 ≤ Y) (hYA : 3 * affineEnvelopeCoefficient S ≤ Y) :
    (σ * ((Y : ℝ) - (X : ℝ)) -
      affinePrefixError S σ X - affinePrefixError S σ Y -
      affinePrimePowerContamination S 1 Y) /
        ((2 * Real.log (Y : ℝ)) ^ S.forms.card) ≤
      (affineTailPrimePatternCount S (X + 1) Y : ℝ) := by
  have hlog : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hB : 0 < 2 * Real.log (Y : ℝ) := by positivity
  have hCount := primePatternMass_le_count_mul_pow S (X + 1) Y
    (2 * Real.log (Y : ℝ)) hB.le (by
      intro n hn hp L hL
      exact dyadic_prime_factor_le_two_log S Y n hYA hY2
        ((Finset.mem_Icc.mp hn).2.trans (by omega)) hp L hL)
  exact (div_le_iff₀ (pow_pos hB _)).mpr
    ((FINITE_PRIME_WINDOW_MASS_LOWER S σ X Y hXY).trans hCount)

end MasterPackage.AffineFiniteWindowError_uncompiled
