import CollatzDeltaOne.CountRoutes.Spine.MonksCount

/-! The parity partition supplies the progression limit directly.
No centered-time assumption enters this module. -/
namespace CollatzDeltaOne.CountRoutes
noncomputable section
open Filter Topology
set_option autoImplicit false

def monksProduct (n : ℕ) : ℝ :=
  ((count n : ℝ) / n)^2 * (1 - (apCount 3 2 n : ℝ) / n)

theorem monks_limit_of_density {δ : ℝ} (hd : HasDensity δ) :
    Tendsto monksProduct atTop (𝓝 (δ^2 * (1-δ))) := by
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hm := monks_rate hd
  unfold HasDensity at hd
  exact (hd.pow 2).mul (hc.sub hm)

theorem monks_zero_of_density_iff {δ : ℝ} (hd : HasDensity δ)
    (hp : 0 < δ) :
    Tendsto monksProduct atTop (𝓝 0) ↔ δ = 1 := by
  constructor
  · intro h
    have hz := tendsto_nhds_unique (monks_limit_of_density hd) h
    have hs := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hp.ne')
    exact (sub_eq_zero.mp hs).symm
  · intro h
    simpa only [h, sub_self, mul_zero] using monks_limit_of_density hd

/-- Compatibility with the r1 statements. -/
theorem monks_limit {δ : ℝ} (hd : HasDensity δ) (_ha : AllProgressions δ) :
    Tendsto monksProduct atTop (𝓝 (δ^2 * (1-δ))) :=
  monks_limit_of_density hd

theorem monks_zero_iff {δ : ℝ} (hd : HasDensity δ) (_ha : AllProgressions δ)
    (hp : 0 < δ) :
    Tendsto monksProduct atTop (𝓝 0) ↔ δ = 1 :=
  monks_zero_of_density_iff hd hp

theorem product_comparison {δ K : ℝ} (hp : 0 < K) (h : 3 / K ≤ δ)
    (hu : δ ≤ 1) :
    δ^2 * (1-δ) ≤ 1-δ ∧ 9 * (1-δ) ≤ K^2 * (δ^2 * (1-δ)) := by
  have hd : 0 ≤ δ := (div_nonneg (by norm_num) hp.le).trans h
  have h0 := sub_nonneg.mpr hu
  have h1 : δ^2 ≤ 1 := by simpa using pow_le_pow_left₀ hd hu 2
  have h2 : (3 : ℝ) ≤ K * δ := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp h
  have hs : (9 : ℝ) ≤ K^2 * δ^2 := by
    rw [← mul_pow, show (9 : ℝ) = 3^2 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) h2 2
  exact ⟨(mul_le_mul_of_nonneg_right h1 h0).trans_eq (one_mul _),
    (mul_le_mul_of_nonneg_right hs h0).trans_eq (mul_assoc _ _ _)⟩

end
end CollatzDeltaOne.CountRoutes
