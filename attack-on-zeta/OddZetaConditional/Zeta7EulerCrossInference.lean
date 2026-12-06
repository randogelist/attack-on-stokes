import OddZetaConditional.Zeta7EulerStructuralClosure
import OddZetaConditional.Zeta3Native.AHVRLiteralBridge
import OddZetaConditional.Zeta3Native.LCMArithmetic

/-!
# Elementary Euler--Hankel bounds and the seventh-power LCM interface

PREPARED_SOURCE: static preparation only; no native result is recorded here.
Source interfaces inspected at attack-on-stokes
5b66e4542e9c6ff1ad0c04978f87272c9640ccec, Lean 4.33.0 / Mathlib
db584cd6d46c92f209a44c0f1c829460d327499d.

The last-coordinate trial uses the constructed Euler moment and variational
providers. It supplies a positive root-error bound without a Chebyshev trial
argument. The optional irrationality receiver retains its entire cofinal
integer budget as an ordinary hypothesis; no arithmetic admission is proved.

The LCM statements reuse the generic native zeta-three arithmetic interface
at power seven. Every arithmetic estimate is an explicit theorem argument.
No research axiom is declared or selected by this module. The existing
AdjacentAdmission and the other Euler arithmetic admissions remain open.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped BigOperators

namespace AttackOnZeta.Zeta7EulerCrossInference

open Zeta7EulerHankel Zeta7EulerVariationalConstruction

/-- The monomial `y^m`, expressed in the existing coefficient convention. -/
def lastCoordinate (m : ℕ) : Fin (m + 1) → ℝ :=
  fun i => if i = Fin.last m then 1 else 0

theorem lastCoordinate_normalized (m : ℕ) :
    Normalized m (lastCoordinate m) := by
  classical
  simp [Normalized, lastCoordinate]

/-- The coordinate trial reads one actual Euler moment, with no new measure. -/
theorem gramEnergy_lastCoordinate (J m : ℕ) :
    gramEnergy J m (lastCoordinate m) = eulerError (J + 2 * m) := by
  classical
  simp [gramEnergy, lastCoordinate, errorGram, ite_mul, mul_ite,
    two_mul, Nat.add_assoc]

/-- The actual Hankel minimum is at most its last-coordinate energy. -/
theorem rootError_le_shifted_eulerError (J m : ℕ) :
    rootError J m ≤ eulerError (J + 2 * m) := by
  calc
    rootError J m ≤ gramEnergy J m (lastCoordinate m) :=
      ZETA7_EULER_HANKEL_VARIATIONAL.lower_bound J m
        (lastCoordinate m) (lastCoordinate_normalized m)
    _ = eulerError (J + 2 * m) := gramEnergy_lastCoordinate J m

/-- A rational envelope obtained from the established finite Euler bound. -/
def coordinateEnvelope (J m : ℕ) : ℝ :=
  64 / (63 * (2 : ℝ) ^ (J + 2 * m))

theorem coordinateEnvelope_pos (J m : ℕ) :
    0 < coordinateEnvelope J m := by
  unfold coordinateEnvelope
  positivity

theorem rootError_le_coordinateEnvelope (J m : ℕ) :
    rootError J m ≤ coordinateEnvelope J m := by
  have h := (rootError_le_shifted_eulerError J m).trans
    (eulerError_upper (J + 2 * m))
  simpa only [coordinateEnvelope, div_div] using h

/-- Positive approximation to the actual zeta value, with no trial input. -/
theorem rootError_positive_and_le_coordinateEnvelope (J m : ℕ) :
    0 < rootError J m ∧ rootError J m ≤ coordinateEnvelope J m :=
  ⟨ZETA7_EULER_HANKEL_VARIATIONAL.error_pos J m,
    rootError_le_coordinateEnvelope J m⟩

/-- The root improves the Euler lower endpoint at the last matrix index. -/
theorem eulerLower_le_hankelRoot (J m : ℕ) :
    eulerLower (J + 2 * m) ≤ hankelRoot J m := by
  have h := rootError_le_shifted_eulerError J m
  have hreal : (eulerLower (J + 2 * m) : ℝ) ≤ (hankelRoot J m : ℝ) := by
    dsimp only [rootError, eulerError] at h
    linarith only [h]
  exact_mod_cast hreal

/-- Exact finite arithmetic test for the last-coordinate error envelope. -/
def CoordinateCheck (B J m : ℕ) : Prop :=
  64 * B * (hankelRoot J m).den < 63 * 2 ^ (J + 2 * m)

theorem coordinateCheck_iff_real (B J m : ℕ) :
    CoordinateCheck B J m ↔
      (B : ℝ) * ((hankelRoot J m).den : ℝ) *
        coordinateEnvelope J m < 1 := by
  have h := PositiveRationalApproximation.envelope_budget_iff_integer
    B (hankelRoot J m).den (J + 2 * m) 1 (by decide)
  simpa [CoordinateCheck, coordinateEnvelope] using h.symm

/-- Each successful finite coordinate test excludes the stated denominators. -/
theorem coordinateCheck_excludes_bounded_denominators
    (B J m : ℕ) (hc : CoordinateCheck B J m) :
    ∀ q : ℚ, q.den ≤ B → oddZeta 3 ≠ (q : ℝ) := by
  intro q hq
  have hqR : (q.den : ℝ) ≤ (B : ℝ) := by exact_mod_cast hq
  have hfactor :
      (q.den : ℝ) * ((hankelRoot J m).den : ℝ) ≤
        (B : ℝ) * ((hankelRoot J m).den : ℝ) :=
    mul_le_mul_of_nonneg_right hqR (by positivity)
  have hsmall :=
    (mul_le_mul_of_nonneg_right hfactor
      (coordinateEnvelope_pos J m).le).trans_lt
      ((coordinateCheck_iff_real B J m).1 hc)
  exact PositiveRationalApproximation.ne_rational_of_positive_gap_budget
    (oddZeta 3) q (hankelRoot J m) (coordinateEnvelope J m)
    (ZETA7_EULER_HANKEL_VARIATIONAL.error_pos J m)
    (rootError_le_coordinateEnvelope J m) hsmall

/-- Conditional receiver; cofinal success of the integer tests is an input. -/
theorem irrational_of_coordinate_budget
    (hbudget : ∀ B : ℕ, 1 ≤ B → ∃ J m : ℕ, CoordinateCheck B J m) :
    Irrational (oddZeta 3) := by
  apply PositiveRationalApproximation.irrational_of_positive_rational_approximations
    (oddZeta 3) hankelRoot coordinateEnvelope
  · intro J m
    exact ZETA7_EULER_HANKEL_VARIATIONAL.error_pos J m
  · intro J m
    exact rootError_le_coordinateEnvelope J m
  · intro B hB
    obtain ⟨J, m, hc⟩ := hbudget B hB
    exact ⟨J, m, (coordinateCheck_iff_real B J m).1 hc⟩

/-- Cubic numerator for a normalized quadratic trial. The statements below
are pointwise algebra; the polynomial-vector and integral transfer is separate. -/
def cubicNumerator (y : ℝ) : ℝ :=
  12544 * y ^ 3 - 8736 * y ^ 2 + 1353 * y

def quadraticTrial (y : ℝ) : ℝ :=
  (12544 * y ^ 2 - 8736 * y + 1353) / 5161

theorem quadraticTrial_one : quadraticTrial 1 = 1 := by
  norm_num [quadraticTrial]

theorem cubicNumerator_upper_identity (y : ℝ) :
    121 - 2 * cubicNumerator y = (1 - 2 * y) * (112 * y - 11) ^ 2 := by
  unfold cubicNumerator
  ring

theorem cubicNumerator_lower_identity (y : ℝ) :
    14 * (121 + 2 * cubicNumerator y) =
      13 + (28 * y + 1) * (112 * y - 41) ^ 2 := by
  unfold cubicNumerator
  ring

theorem cubicNumerator_abs_le
    (y : ℝ) (hy0 : 0 ≤ y) (hyhalf : y ≤ 1 / 2) :
    |cubicNumerator y| ≤ 121 / 2 := by
  have hupper : 0 ≤ 121 - 2 * cubicNumerator y := by
    rw [cubicNumerator_upper_identity]
    exact mul_nonneg (by linarith only [hyhalf]) (sq_nonneg _)
  have hlower : 0 ≤ 14 * (121 + 2 * cubicNumerator y) := by
    rw [cubicNumerator_lower_identity]
    exact add_nonneg (by norm_num)
      (mul_nonneg (by linarith only [hy0]) (sq_nonneg _))
  apply abs_le.mpr
  constructor <;> linarith only [hupper, hlower]

theorem weighted_quadraticTrial_eq (y : ℝ) :
    y * quadraticTrial y = cubicNumerator y / 5161 := by
  unfold quadraticTrial cubicNumerator
  ring

/-- Exact uniform support bound for the weighted quadratic trial. -/
theorem abs_weighted_quadraticTrial_le
    (y : ℝ) (hy0 : 0 ≤ y) (hyhalf : y ≤ 1 / 2) :
    |y * quadraticTrial y| ≤ 121 / 10322 := by
  have h := cubicNumerator_abs_le y hy0 hyhalf
  calc
    |y * quadraticTrial y| = |cubicNumerator y| / 5161 := by
      rw [weighted_quadraticTrial_eq, abs_div]
      norm_num
    _ ≤ (121 / 2 : ℝ) / 5161 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = 121 / 10322 := by norm_num

theorem weighted_quadraticTrial_sq_le
    (y : ℝ) (hy0 : 0 ≤ y) (hyhalf : y ≤ 1 / 2) :
    (y * quadraticTrial y) ^ 2 ≤ (121 / 10322 : ℝ) ^ 2 := by
  have h := abs_le.mp (abs_weighted_quadraticTrial_le y hy0 hyhalf)
  have hproduct :
      0 ≤ ((121 / 10322 : ℝ) - y * quadraticTrial y) *
        ((121 / 10322 : ℝ) + y * quadraticTrial y) :=
    mul_nonneg (sub_nonneg.mpr h.2) (by linarith only [h.1])
  nlinarith only [hproduct]

/-- Specialize the existing natural-power LCM bridge at exponent seven. -/
theorem lcmUpto_seventh_le_pow_of_psi_budget
    (n : ℕ) {a c : ℝ} (ha : 0 < a)
    (hbudget : 7 * c ≤ Real.log a)
    (hpsi : Chebyshev.psi (n : ℝ) ≤ c * (n : ℝ)) :
    (Nat.lcmUpto n : ℝ) ^ 7 ≤ a ^ n := by
  exact Zeta3Native.lcmUpto_pow_le_pow_of_psi_budget n 7 ha
    (by simpa only [Nat.cast_ofNat] using hbudget) hpsi

/-- The centered logarithmic denominator error is exactly seven psi errors. -/
theorem log_lcmUpto_seventh_sub_eq (n : ℕ) :
    Real.log ((Nat.lcmUpto n : ℝ) ^ 7) - 7 * (n : ℝ) =
      7 * (Chebyshev.psi (n : ℝ) - (n : ℝ)) := by
  rw [Real.log_pow, Zeta3Native.log_lcmUpto_eq_psi]
  ring

theorem abs_log_lcmUpto_seventh_sub_eq (n : ℕ) :
    |Real.log ((Nat.lcmUpto n : ℝ) ^ 7) - 7 * (n : ℝ)| =
      7 * |Chebyshev.psi (n : ℝ) - (n : ℝ)| := by
  rw [log_lcmUpto_seventh_sub_eq, abs_mul]
  norm_num

/-- Finite error transport; no eventual threshold or arithmetic axiom is used. -/
theorem abs_log_lcmUpto_seventh_sub_le
    (n : ℕ) (E : ℝ)
    (hpsi : |Chebyshev.psi (n : ℝ) - (n : ℝ)| ≤ E) :
    |Real.log ((Nat.lcmUpto n : ℝ) ^ 7) - 7 * (n : ℝ)| ≤ 7 * E := by
  rw [abs_log_lcmUpto_seventh_sub_eq]
  exact mul_le_mul_of_nonneg_left hpsi (by norm_num)

/-- Every exponential base strictly above the natural seventh-power rate
eventually bounds the actual LCM, given the literal principal estimate. -/
theorem eventually_lcmUpto_seventh_le_pow_of_principalSquareRootBound
    (hAHVR : Zeta3Native.PrincipalSquareRootBound)
    {a : ℝ} (ha : 0 < a) (hlog : 7 < Real.log a) :
    ∀ᶠ n : ℕ in atTop, (Nat.lcmUpto n : ℝ) ^ 7 ≤ a ^ n := by
  let ε : ℝ := Real.log a / 7 - 1
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith only [hlog]
  have hreal :=
    Zeta3Native.eventually_psi_le_linear_of_principalSquareRootBound
      hAHVR ε hε
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hnat : ∀ᶠ n : ℕ in atTop,
      Chebyshev.psi (n : ℝ) ≤ (1 + ε) * (n : ℝ) :=
    hcast.eventually hreal
  filter_upwards [hnat] with n hn
  refine lcmUpto_seventh_le_pow_of_psi_budget n ha ?_ hn
  calc
    (7 : ℝ) * (1 + ε) = Real.log a := by
      dsimp only [ε]
      ring
    _ ≤ Real.log a := le_rfl

/-- Literal principal-character adapter. The raw estimate stays an argument;
the imported standing project axiom is not selected. -/
theorem eventually_lcmUpto_seventh_le_pow_of_rawCharacterEstimate
    (hRaw : AttackOnZeta.Zeta3Framework.NativeArithmetic.RawCharacterEstimate
      (1 : DirichletCharacter ℂ 1))
    {a : ℝ} (ha : 0 < a) (hlog : 7 < Real.log a) :
    ∀ᶠ n : ℕ in atTop, (Nat.lcmUpto n : ℝ) ^ 7 ≤ a ^ n :=
  eventually_lcmUpto_seventh_le_pow_of_principalSquareRootBound
    (Zeta3Native.principalSquareRootBound_of_rawCharacterEstimate hRaw) ha hlog

end AttackOnZeta.Zeta7EulerCrossInference
