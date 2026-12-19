import PreLean.Spine.Admission.PAHVRBRShift

/-!
# Uniform noise control at arbitrary shift depth

After division by two per step, the excess factors are bounded by a
telescoping product. The same tail cutoff works for every depth.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

private noncomputable def brNoiseCorrection (d : ℕ) : ℝ :=
  2 * ((d : ℝ) + 1) / ((d : ℝ) + 2)

private theorem brNoiseCorrection_step (d : ℕ) :
    (1 + ‖brBase (d + 1)‖) * brNoiseCorrection d ≤ 2 * brNoiseCorrection (d + 1) := by
  rw [brBase, Complex.norm_of_nonneg (add_nonneg zero_le_one (point_mem (d + 1)).1)]
  simp only [point, brNoiseCorrection, Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith [sq_nonneg ((d : ℝ) + 2)]

private theorem brShift_noise_sharp (u : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (B : ℕ)
    (h : ∀ N, B ≤ N → ‖u N‖ ≤ C) (d N : ℕ) (hN : B ≤ N) :
    ‖brShift d u N‖ ≤ C * 2 ^ d * brNoiseCorrection d := by
  induction d generalizing N with
  | zero =>
    have hzero : brNoiseCorrection 0 = 1 := by norm_num [brNoiseCorrection]
    simpa only [brShift, pow_zero, hzero, mul_one] using h N hN
  | succ d ih =>
    rw [brShift]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (ih (N + 1) (hN.trans (Nat.le_succ N)))
      (mul_le_mul_of_nonneg_left (ih N hN) (norm_nonneg _))).trans ?_
    calc
      _ = C * 2 ^ d * ((1 + ‖brBase (d + 1)‖) * brNoiseCorrection d) := by ring
      _ ≤ C * 2 ^ d * (2 * brNoiseCorrection (d + 1)) :=
        mul_le_mul_of_nonneg_left (brNoiseCorrection_step d) (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem brShift_noise (u : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (B : ℕ)
    (h : ∀ N, B ≤ N → ‖u N‖ ≤ C) (d N : ℕ) (hN : B ≤ N) :
    ‖brShift d u N‖ ≤ 2 * C * 2 ^ d := by
  have hcorr : brNoiseCorrection d ≤ 2 := by
    unfold brNoiseCorrection
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine (brShift_noise_sharp u C hC B h d N hN).trans ?_
  exact (mul_le_mul_of_nonneg_left hcorr (by positivity : 0 ≤ C * 2 ^ d)).trans_eq (by ring)

/-- No growth restriction is needed on the schedule of shift depths. -/
theorem brShift_noise_limit (u : ℕ → ℂ) (h : Tendsto u atTop (𝓝 0)) (d : ℕ → ℕ) :
    Tendsto (fun N => brShift (d N) u N / (2 : ℂ) ^ (d N)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B, hB⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h (ε / 4) (by positivity))
  have htail : ∀ N, B ≤ N → ‖u N‖ ≤ ε / 4 := by
    intro N hN
    simpa only [dist_zero_right] using (hB N hN).le
  filter_upwards [eventually_ge_atTop B] with N hN
  rw [dist_zero_right, norm_div, norm_pow, Complex.norm_two, div_lt_iff₀ (by positivity)]
  exact (brShift_noise u (ε / 4) (by positivity) B htail (d N) N hN).trans_lt
    (mul_lt_mul_of_pos_right (by linarith) (by positivity))

end Secondgen.Admission
