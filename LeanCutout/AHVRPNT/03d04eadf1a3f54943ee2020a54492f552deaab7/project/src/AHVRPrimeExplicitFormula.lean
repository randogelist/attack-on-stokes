import AHVRPrimitiveGRH
import AHVRPrimeBoundary
import AHVRPrimeZeroBounds

/-! The classical truncated explicit formula and a reciprocal-zero count
give the raw twisted prime-number estimate under textbook Dirichlet GRH.
The zero sums use the analytic orders of the actual Dirichlet L-function. -/

noncomputable section

open Set
open scoped BigOperators

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

/-- A sharp explicit formula at some height between x and 2x, with a
log-squared remainder. Constants may depend on the fixed character. -/
def TruncatedCharacterExplicitFormula (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, 2 ≤ x → ∃ T ∈ Icc x (2 * x), ∃ Z : Finset ℂ,
    IsTruncatedLZeroSet χ T Z ∧
    ‖psiError χ x + truncatedLZeroSum χ Z x‖ ≤ R * (1 + Real.log x) ^ 2

theorem norm_truncatedLZeroSum_le
    (hGRH : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis)
    (χ : DirichletCharacter ℂ q) {T x : ℝ} {Z : Finset ℂ}
    (hZ : IsTruncatedLZeroSet χ T Z) (hx : 0 < x) :
    ‖truncatedLZeroSum χ Z x‖ ≤ x ^ (1 / 2 : ℝ) *
      ∑ ρ ∈ Z, (analyticOrderNatAt χ.LFunction ρ : ℝ) / ‖ρ‖ :=
  norm_truncatedLZeroSum_le_of_re χ (fun ρ hρ => hGRH q χ ρ ((hZ ρ).mp hρ).1) hx

theorem rawCharacterEstimate_of_criticalLine_and_formula
    (χ : DirichletCharacter ℂ q) (hline : CayleyGRHClosure.DirichletRiemannHypothesis χ)
    (hFormula : TruncatedCharacterExplicitFormula χ)
    (hMass : CharacterReciprocalZeroBound χ) : RawCharacterEstimate χ := by
  obtain ⟨R, hR, hF⟩ := hFormula
  obtain ⟨M, hM, hCount⟩ := hMass
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  apply rawCharacterEstimate_of_large χ (L := 1 + Real.log 2) (C := R + M) (by linarith)
  intro x hx2
  have hx : 1 < x := by linarith
  have hx0 := zero_lt_one.trans hx
  let U := 1 + Real.log 2 + Real.log x
  let H := x ^ (1 / 2 : ℝ)
  change ‖psiError χ x‖ ≤ (R + M) * U ^ 2 * H
  have hlx := Real.log_nonneg hx.le
  have hH : 1 ≤ H := Real.one_le_rpow hx.le (by norm_num)
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  obtain ⟨T, hT, Z, hZ, hrem⟩ := hF x hx2
  have hT0 : 0 < T := hx0.trans_le hT.1
  have hlogT : Real.log T ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    exact Real.log_le_log hT0 hT.2
  have hT1 : 1 ≤ T := hx.le.trans hT.1
  have hT2 : (1 + Real.log T) ^ 2 ≤ U ^ 2 := by
    exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hT1] : 0 ≤ 1 + Real.log T)
      (show 1 + Real.log T ≤ U by dsimp [U]; linarith) 2
  have hxSq : (1 + Real.log x) ^ 2 ≤ U ^ 2 := by
    exact pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log x)
      (show 1 + Real.log x ≤ U by dsimp [U]; linarith) 2
  have hsum := (norm_truncatedLZeroSum_le_of_re χ (fun ρ hρ => hline ρ ((hZ ρ).mp hρ).1) hx0).trans
    (mul_le_mul_of_nonneg_left
      ((hCount T (hx2.trans hT.1) Z hZ).trans (mul_le_mul_of_nonneg_left hT2 hM)) hH0)
  have herr : ‖psiError χ x + truncatedLZeroSum χ Z x‖ ≤ R * U^2 * H :=
    (hrem.trans (mul_le_mul_of_nonneg_left hxSq hR)).trans
      (le_mul_of_one_le_right (mul_nonneg hR (sq_nonneg U)) hH)
  calc
    ‖psiError χ x‖ = ‖(psiError χ x + truncatedLZeroSum χ Z x) - truncatedLZeroSum χ Z x‖ := by
      rw [add_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ R * U^2 * H + H * (M * U^2) := add_le_add herr hsum
    _ = (R + M) * U^2 * H := by ring

/-- Textbook GRH places every zero in the finite formula on the critical
line. The remaining inputs are the explicit-formula remainder and the
reciprocal-zero count, each with constants for the single character. -/
theorem rawCharacterEstimate_of_truncatedExplicitFormula
    (hGRH : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis)
    (χ : DirichletCharacter ℂ q) (hFormula : TruncatedCharacterExplicitFormula χ)
    (hMass : CharacterReciprocalZeroBound χ) : RawCharacterEstimate χ :=
  rawCharacterEstimate_of_criticalLine_and_formula χ (hGRH q χ) hFormula hMass

end AHVR.PrimeReconstruction

namespace AHVR

open Filter PrimeReconstruction
open scoped Topology CompactlySupported

/-- A primitive character's sharp-cutoff statistic recovers the zero divisor
from AHVR, a truncated explicit formula, and multiplicity-weighted zero counts. -/
theorem zeroCountingMeasure_from_primePowers_of_explicitFormula_and_zeroCounts
    (hAHVR : ArithmeticHilbertVectorResolvent) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (hFormula : TruncatedCharacterExplicitFormula χ) (hCounts : CharacterDyadicZeroCount χ)
    (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => primeStatistic χ X f) atTop (𝓝 (zeroStatistic χ f)) := by
  obtain ⟨ι, γ, w⟩ := hAHVR q χ hp
  have hline := primitiveGRH_of_arithmeticHilbertVectorResolvent hAHVR q χ hp
  exact zeroCountingMeasure_from_primePowers_of_characterPNT χ hp w
    (rawCharacterEstimate_of_criticalLine_and_formula χ hline hFormula
      (reciprocalZeroBound_of_criticalLine χ hline hCounts)) f

end AHVR
