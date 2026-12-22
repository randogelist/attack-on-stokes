import CX_CUT_UNCONDITIONAL.Spine.Geometry

/-! The filter is the factor s(s−1) in the Cauchy coefficient. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicMoment Metric

def czKernel (L : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (L : ℂ) * (czS z * (czS z - 1)) * czExp L z / z^(k+1)

def czValue (L : ℝ) (k : ℕ) : ℝ :=
  42 * L * (169/42 - 13 * L / k) * lag k (13*L)

private theorem cz_shift (L : ℝ) (k : ℕ) (hk : k ≠ 0) (z : ℂ) (hz : z ≠ 0)
    (hn : 1-z ≠ 0) :
    HasDerivAt (fun w : ℂ => (-42 * (L : ℂ) / k) * (czExp L w / w^k))
      (czKernel L k z -
        (42 * (L : ℂ) * (169/42 - 13 * (L : ℂ) / k)) * czBase L k z) z := by
  have hc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hd : HasDerivAt (fun w : ℂ => w^k) ((k : ℂ) * z^(k-1)) z := by
    simpa using! (hasDerivAt_id' z).pow k
  have d := ((czExp_deriv L z hn).fun_div hd (pow_ne_zero _ hz)).const_mul
    (-42 * (L : ℂ) / k)
  convert! d using 1
  have hpow : z^(k-1) = z^k / z := by
    apply (eq_div_iff hz).mpr
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]
  simp only [czKernel, czS, czBase, hpow, pow_succ z k]
  field_simp <;> ring

theorem kernel_coefficient (L : ℝ) (k : ℕ) (hk : k ≠ 0) :
    (∮ z in C(0, rad7), czKernel L k z) = fullTurn * (czValue L k : ℂ) := by
  let c : ℂ := 42 * (L : ℂ) * (169/42 - 13 * (L : ℂ) / k)
  have he : (∮ z in C(0, rad7), czKernel L k z - c * czBase L k z) = 0 := by
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt
      (f := fun z : ℂ => (-42 * (L : ℂ) / k) * (czExp L z / z^k)) (by norm_num [rad7])
    intro z hz
    exact (cz_shift L k hk z (radial_nonzero z hz)
      (radial_denom z (sphere_subset_closedBall hz))).hasDerivWithinAt
  have hf : CircleIntegrable (czKernel L k) 0 rad7 := by
    apply contour_integrable
    intro z hz hn
    have hg := (czExp_deriv L z hn).continuousAt
    unfold czKernel czS
    fun_prop (disch := first | assumption | positivity)
  have hb : CircleIntegrable (fun z => c * czBase L k z) 0 rad7 := by
    apply contour_integrable
    intro z hz hn
    have hg := (czExp_deriv L z hn).continuousAt
    unfold czBase
    fun_prop (disch := first | assumption | positivity)
  rw [circleIntegral.integral_sub hf hb, circleIntegral.integral_const_mul, contour_lag] at he
  rw [sub_eq_zero.mp he]
  unfold c czValue
  push_cast
  ring

end CutConstruction
end
