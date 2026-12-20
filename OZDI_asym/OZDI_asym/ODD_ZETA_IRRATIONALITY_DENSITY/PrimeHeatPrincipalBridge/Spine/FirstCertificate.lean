import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Certificates

/-! A normalization check for the finite arithmetic of the certificates.
Only the initial tolerance, equal to one, is established here. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

theorem basePrefix_one : basePrefix 1 = 1 := by
  simp [basePrefix, Finset.sum_range_one, baseCoeff_zero]

theorem upperMass_one_ge : 1 ≤ upperMass 1 := by
  have hs : 1 ≤ scalarValue 2 := by
    unfold scalarValue
    rw [← scalar_integral 2 (by decide)]
    apply le_add_of_nonneg_right
    exact intervalIntegral.integral_nonneg (by norm_num)
      (fun x _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
  exact hs.trans (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / ((1+1:ℕ):ℝ)))

def firstCostScale : ℝ := upperMass 1 + ‖baseCoeff 1‖^2 + ‖baseCoeff 2‖^2

theorem firstCostScale_pos : 0 < firstCostScale := by
  unfold firstCostScale
  linarith only [upperMass_one_ge, sq_nonneg ‖baseCoeff 1‖, sq_nonneg ‖baseCoeff 2‖]

theorem first_movingCost (x : ℝ) :
    movingCost (fun _ : Fin 1 => x) 1 = 1 - 2*x + firstCostScale * x^2 := by
  let q : Fin 1 → ℝ := fun _ => x
  have h0 : trialCoeff q 0 = ((1-x : ℝ) : ℂ) := by
    simp [trialCoeff, Fin.sum_univ_one, shiftCoeff, q, baseCoeff_zero]
  have hs (n : ℕ) : trialCoeff q (n+1) = -((x:ℂ) * baseCoeff (n+1)) := by
    simp [trialCoeff, Fin.sum_univ_one, shiftCoeff, q]
  have hm : coeffMass q = x^2 := by simp [coeffMass, Fin.sum_univ_one, q]
  change finiteCost (upperMass 1) q 1 = _
  rw [finiteCost, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h0, hs 0, hs 1, hm, basePrefix_one]
  simp only [firstCostScale, Nat.cast_one, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem certificate_zero : CertificateAt 0 := by
  have hp := firstCostScale_pos
  have ht : movingCost (fun _ : Fin 1 => firstCostScale⁻¹) 1 < tolerance 0 := by
    rw [first_movingCost, show tolerance 0 = 1 by norm_num [tolerance]]
    rw [pow_two, ← mul_assoc firstCostScale, mul_inv_cancel₀ hp.ne', one_mul]
    linarith only [inv_pos.mpr hp]
  obtain ⟨q, hq⟩ := exists_rat_trial ht
  refine ⟨1, 1, q, Nat.zero_le _, le_rfl, ?_, hq⟩
  rw [basePrefix_one]
  exact upperMass_one_ge.trans_lt (lt_add_of_pos_right _ (tolerance_pos 1))

end PrimeRadialHeatIsometry.PrincipalBridge

end
