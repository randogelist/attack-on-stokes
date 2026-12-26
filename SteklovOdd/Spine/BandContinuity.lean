import Spine.BandEndpoints

/-! Regularity of the actual reciprocal profile with its prescribed endpoint
values, obtained from finite Fourier truncations alone. -/

namespace SteklovOdd

open Filter Set

theorem band_error_small {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → 1 / (2 * (n : ℝ) + 1) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hp : 0 < N := Nat.cast_pos.mp ((one_div_pos.mpr hε).trans hN)
  refine ⟨N, hp, ?_⟩
  intro n hn
  have h := hN.trans_le (Nat.cast_le.mpr hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have he : 1 / ε < 2 * (n : ℝ) + 1 := by linarith only [h, hn0]
  have hpos := (one_div_pos.mpr hε).trans he
  rw [div_lt_iff₀ hpos, mul_comm]
  exact (div_lt_iff₀ hε).mp he

/-- A common cutoff works simultaneously at all interior fractions. -/
theorem bandProfile_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t ∈ Ioo (0 : ℝ) 1,
      |oddCosRecip t - bandProfile n t| < ε := by
  intro ε hε
  obtain ⟨N, hp, h⟩ := band_error_small hε
  exact ⟨N, fun n hn _ ht => (oddCosRecip_band_error (hp.trans_le hn) ht).trans_lt (h n hn)⟩

theorem tendsto_bandProfile {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => bandProfile n t) atTop (nhds (oddCosRecip t)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := bandProfile_uniform ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq, abs_sub_comm]
  exact hN n hn t ht

/-- The extension at zero and the prescribed value at one are continuous
without any concavity or eigenfunction assumption. -/
theorem oddCosRecip_continuousOn : ContinuousOn oddCosRecip (Icc (0 : ℝ) 1) := by
  intro x hx
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hp, hN⟩ := band_error_small hhalf
  have hc : 0 < 2 * (N : ℝ) := mul_pos zero_lt_two (Nat.cast_pos.mpr hp)
  refine ⟨ε / 2 / (2 * (N : ℝ)), div_pos hhalf hc, ?_⟩
  intro y hy hd
  rw [Real.dist_eq, lt_div_iff₀ hc, mul_comm] at hd
  rw [Real.dist_eq]
  refine (oddCosRecip_modulus_closed hp hx hy).trans_lt ?_
  exact (add_lt_add hd (hN N le_rfl)).trans_eq (add_halves ε)

theorem oddCosRecip_continuousOn_interior : ContinuousOn oddCosRecip (Ioo (0 : ℝ) 1) :=
  oddCosRecip_continuousOn.mono Ioo_subset_Icc_self

end SteklovOdd
