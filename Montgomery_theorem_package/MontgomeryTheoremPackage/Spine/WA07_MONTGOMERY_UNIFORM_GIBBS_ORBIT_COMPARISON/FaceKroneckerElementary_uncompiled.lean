import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceKroneckerContracts_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreScale_uncompiled
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false
noncomputable section

open Filter

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- The small-divisor exponent is strictly below the available critical-time exponent. -/
theorem faceSmallDivisorExponent_lt_timeExponent (slack : ℕ) :
    1 + faceELIEpsilon slack < faceTimeExponent slack := by
  unfold faceELIEpsilon faceTimeExponent
  have ha : 0 < (slack : ℝ) + 1 := by positivity
  have hb : 0 < (slack : ℝ) + 2 := by positivity
  field_simp [ha.ne', hb.ne']
  nlinarith

/-- The phase tolerance needed by the quadratic defect estimate is elementary. -/
theorem faceToleranceChoice :
    FaceToleranceChoice := by
  intro C ε hC hε
  let q : ℝ :=
    ε / (2 * Real.pi ^ 2 * (C + 1))
  have hden : 0 < 2 * Real.pi ^ 2 * (C + 1) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos hε hden
  let η : ℝ := min (1 / 4 : ℝ) (Real.sqrt q)
  have heta : 0 < η := by
    dsimp [η]
    exact lt_min (by norm_num) (Real.sqrt_pos.2 hq)
  have heta_half : η < (1 / 2 : ℝ) := by
    have hle : η ≤ (1 / 4 : ℝ) := by
      dsimp [η]
      exact min_le_left _ _
    linarith
  have heta_sqrt : η ≤ Real.sqrt q := by
    dsimp [η]
    exact min_le_right _ _
  have hsqrt : (Real.sqrt q) ^ 2 = q := by
    exact (Real.sq_sqrt hq.le)
  have heta_sq : η ^ 2 ≤ q := by
    exact (pow_le_pow_left₀ heta.le heta_sqrt 2).trans_eq hsqrt
  refine ⟨η, heta, heta_half, ?_⟩
  have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg _
  have hmul :
      2 * Real.pi ^ 2 * η ^ 2 * C ≤
        2 * Real.pi ^ 2 * q * C := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left heta_sq (by positivity))
      hC
  have hqeq :
      2 * Real.pi ^ 2 * q * C =
        ε * C / (C + 1) := by
    dsimp [q]
    field_simp [show (C + 1) ≠ 0 by linarith]
    ring
  have hfrac : ε * C / (C + 1) ≤ ε := by
    have hCp : 0 < C + 1 := by linarith
    rw [div_le_iff₀ hCp]
    nlinarith
  calc
    ((2 * Real.pi * η) ^ 2 / 2) * C
      = 2 * Real.pi ^ 2 * η ^ 2 * C := by ring
    _ ≤ 2 * Real.pi ^ 2 * q * C := hmul
    _ = ε * C / (C + 1) := hqeq
    _ ≤ ε := hfrac

/--
The quantitative-Kronecker interval cost is eventually shorter than the
literal critical WA07 face block.
-/
theorem kroneckerGapFitsFaceBlock :
    KroneckerGapFitsFaceBlock := by
  intro slack C hC
  let a : ℝ := faceTimeExponent slack
  let b : ℝ := 1 + faceELIEpsilon slack
  let d : ℝ := a - b
  have hb : 0 < b := by
    dsimp [b]
    linarith [faceELIEpsilon_pos slack]
  have hd : 0 < d := by
    dsimp [d, a, b]
    linarith [faceSmallDivisorExponent_lt_timeExponent slack]
  let K : ℝ := 8 * Real.pi / C
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hTd :
      Tendsto (fun H : ℕ => Real.rpow (faceHeight H) d) atTop atTop :=
    (Real.tendsto_rpow_atTop hd).comp faceHeight_tendsto_atTop
  have hTb :
      Tendsto (fun H : ℕ => Real.rpow (faceHeight H) b) atTop atTop :=
    (Real.tendsto_rpow_atTop hb).comp faceHeight_tendsto_atTop
  have evd :
      ∀ᶠ H : ℕ in atTop, 2 < Real.rpow (faceHeight H) d :=
    hTd.eventually (eventually_gt_atTop 2)
  have evb :
      ∀ᶠ H : ℕ in atTop,
        Real.log K + 1 < Real.rpow (faceHeight H) b :=
    hTb.eventually (eventually_gt_atTop (Real.log K + 1))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (evd.and evb)
  refine ⟨N, ?_⟩
  intro H hH
  obtain ⟨hTd2, hTbK⟩ := hN H hH
  let T := faceHeight H
  have hT : 0 < T := faceHeight_pos H
  have hT1 : 1 ≤ T := (faceHeight_ge_one H)
  have hpowadd :
      Real.rpow T a =
        Real.rpow T b * Real.rpow T d := by
    have had : b + d = a := by
      dsimp [d]
      ring
    rw [← had, Real.rpow_add hT.le]
  have hdiff :
      Real.log K + Real.rpow T b <
        Real.rpow T a := by
    rw [hpowadd]
    have hTbpos : 0 < Real.rpow T b :=
      Real.rpow_pos_of_pos hT _
    have hfactor :
        1 < Real.rpow T d - 1 := by linarith
    have hprod :
        Real.rpow T b <
          Real.rpow T b * (Real.rpow T d - 1) := by
      exact (lt_mul_iff_one_lt_right hTbpos).2 hfactor
    have hlog :
        Real.log K < Real.rpow T b := by linarith
    nlinarith
  have hexp :
      K * Real.exp (Real.rpow T b) <
        Real.exp (Real.rpow T a) := by
    rw [← Real.exp_log hK]
    rw [← Real.exp_add]
    exact Real.exp_lt_exp.mpr hdiff
  have hleft :
      8 * Real.pi /
          (C * Real.exp (-(Real.rpow T b))) =
        K * Real.exp (Real.rpow T b) := by
    dsimp [K]
    rw [Real.exp_neg]
    field_simp [hC.ne', Real.exp_ne_zero]
    ring
  rw [hleft]
  have hblock :
      faceBlockY slack H =
        Real.exp (Real.rpow T a) := by
    rfl
  rw [hblock]
  linarith

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
