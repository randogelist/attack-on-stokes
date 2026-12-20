import FRONTIER_PRIME.UniformChebotarev.Defs

/-! Comparison of the inverse-logarithm sum with the logarithmic integral. -/

set_option autoImplicit false

namespace FrontierPrime.UC

/-- Left and right endpoint sums bracket the integral. The full sum includes
both endpoints, so its excess is at most the first term. -/
theorem sum_invlog_li {v : ℕ} (hv : 2 ≤ v) :
    |(∑ q ∈ Finset.Icc 2 v, (Real.log (q : ℝ))⁻¹) - ES.liPart 2 v| ≤
      (Real.log 2)⁻¹ := by
  let f : ℝ → ℝ := fun x => (Real.log x)⁻¹
  have ha : AntitoneOn f (Set.Icc ((2 : ℕ) : ℝ) (v : ℝ)) := by
    intro x hx y _ hxy
    have hx1 : 1 < x := lt_of_lt_of_le (by norm_num : (1 : ℝ) < ((2 : ℕ) : ℝ)) hx.1
    change (Real.log y)⁻¹ ≤ (Real.log x)⁻¹
    simpa only [one_div] using
      one_div_le_one_div_of_le (Real.log_pos hx1) (Real.log_le_log (by linarith) hxy)
  have hleft : ES.liPart 2 v ≤ ∑ q ∈ Finset.Ico 2 v, f q :=
    AntitoneOn.integral_le_sum_Ico hv ha
  have hright : (∑ q ∈ Finset.Ico (2 + 1) (v + 1), f q) ≤ ES.liPart 2 v := by
    rw [← Finset.sum_Ico_add' (fun q : ℕ => f q) 2 v 1]
    exact AntitoneOn.sum_le_integral_Ico hv ha
  have hfull : ES.liPart 2 v ≤ ∑ q ∈ Finset.Icc 2 v, f q := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hv]
    have hv' : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
    exact hleft.trans (le_add_of_nonneg_right (inv_nonneg.mpr (Real.log_nonneg hv')))
  have hcut : Finset.Icc 2 v = insert 2 (Finset.Ico (2 + 1) (v + 1)) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  change |(∑ q ∈ Finset.Icc 2 v, f q) - ES.liPart 2 v| ≤ (Real.log 2)⁻¹
  rw [abs_of_nonneg (sub_nonneg.mpr hfull), hcut, Finset.sum_insert (by simp)]
  have htwo : f ((2 : ℕ) : ℝ) = (Real.log 2)⁻¹ := by norm_num [f]
  rw [htwo]
  exact sub_le_iff_le_add.mpr (add_le_add le_rfl hright)

end FrontierPrime.UC
