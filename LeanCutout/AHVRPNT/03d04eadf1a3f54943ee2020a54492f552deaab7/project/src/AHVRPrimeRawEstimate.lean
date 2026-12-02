import AHVRPrimeCoefficients
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The centered prime-power counting function and its square-root error bound. -/

noncomputable section

open Set

namespace AHVR.PrimeReconstruction

def principalIndicator (q : ℕ) : ℂ := if q = 1 then 1 else 0

def psiError {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  psiSum χ t - principalIndicator q * (t : ℂ)

/-- The square-root/log-squared PNT for the centered twisted von Mangoldt
count. Writing log q and the small-cutoff constant inside L allows every
fixed conductor, including conductor one. -/
def RawCharacterEstimate {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t ∈ Ioi (1 : ℝ),
    ‖psiError χ t‖ ≤ C * (L + Real.log t)^2 * t^(1/2 : ℝ)

private theorem psiError_le_two_of_lt_two (χ : DirichletCharacter ℂ q) {x : ℝ}
    (hx : 1 < x) (hx2 : x < 2) : ‖psiError χ x‖ ≤ 2 := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hfloor : ⌊x⌋₊ = 1 := (Nat.floor_eq_iff hx0.le).mpr (by
    simpa only [Nat.cast_one, one_add_one_eq_two] using And.intro hx.le hx2)
  have hsum : psiSum χ x = 0 := by
    simp [psiSum, hfloor, show Finset.Icc 0 1 = {0, 1} by decide,
      twistCoeff, ArithmeticFunction.vonMangoldt_apply_one]
  by_cases hq : q = 1
  · simpa [psiError, hsum, principalIndicator, hq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hx0] using hx2.le
  · simp [psiError, hsum, principalIndicator, hq]

/-- A bound above cutoff two extends to every cutoff greater than one. -/
theorem rawCharacterEstimate_of_large {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {L C : ℝ} (hL : 1 ≤ L) (hlarge : ∀ x : ℝ, 2 ≤ x →
      ‖psiError χ x‖ ≤ C * (L + Real.log x)^2 * x^(1/2 : ℝ)) : RawCharacterEstimate χ := by
  refine ⟨L, max C 2, by linarith, by positivity, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := (show 1 < x from hx).le
  have hlog := Real.log_nonneg hx1
  have hr := Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  by_cases hx2 : 2 ≤ x
  · exact (hlarge x hx2).trans (by gcongr; exact le_max_left _ _)
  · calc
      _ ≤ 2 := psiError_le_two_of_lt_two χ hx (lt_of_not_ge hx2)
      _ = 2 * 1^2 * 1 := by norm_num
      _ ≤ max C 2 * (L + Real.log x)^2 * x^(1/2 : ℝ) := by
        gcongr
        · exact le_max_right _ _
        · linarith

end AHVR.PrimeReconstruction
