import Spine.ProfileBounds
import Mathlib.Data.Finsupp.Basic

/-! Truncation at the first N odd frequencies. The discarded part has
boundary mass at most its energy divided by the first omitted frequency. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def lowBand (N : ℕ) (a : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  a.filter (fun i => i < N)

noncomputable def highBand (N : ℕ) (a : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  a.filter (fun i => N ≤ i)

theorem lowBand_support (N : ℕ) (a : ℕ →₀ ℝ) :
    (lowBand N a).support ⊆ Finset.range N := by
  intro i hi
  rw [lowBand, Finsupp.support_filter] at hi
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2

private theorem sum_band_split (N : ℕ) (a : ℕ →₀ ℝ) (g : ℕ → ℝ → ℝ) :
    a.sum g = (lowBand N a).sum g + (highBand N a).sum g := by
  have h : highBand N a = a.filter (fun i => ¬i < N) := by
    apply Finsupp.ext
    intro i
    by_cases hi : i < N
    · simp only [highBand, Finsupp.filter_apply, if_neg (not_le.mpr hi), if_neg (not_not.mpr hi)]
    · simp only [highBand, Finsupp.filter_apply, if_pos (le_of_not_gt hi), if_pos hi]
  rw [h]
  exact (Finsupp.sum_filter_add_sum_filter_not (fun i => i < N) a g).symm

theorem eval_band_split (N : ℕ) (a : ℕ →₀ ℝ) (x : ℝ) :
    trigEval (baseMode 1 a) x =
      trigEval (baseMode 1 (lowBand N a)) x + trigEval (baseMode 1 (highBand N a)) x := by
  simp only [eval_baseMode]
  exact sum_band_split N a (fun i b => b * Real.cos ((modeFreq 1 i : ℝ) * x))

theorem energy_band_split (N : ℕ) (a : ℕ →₀ ℝ) :
    dirichletEnergy (baseMode 1 a) =
      dirichletEnergy (baseMode 1 (lowBand N a)) + dirichletEnergy (baseMode 1 (highBand N a)) := by
  simp only [energy_baseMode_formula Nat.one_pos]
  rw [← mul_add]
  exact congrArg (Real.pi * ·) (sum_band_split N a (fun i b => (modeFreq 1 i : ℝ) * b ^ 2))

theorem highBand_mass_le {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi))
    (N : ℕ) (a : ℕ →₀ ℝ) :
    bdryL2 Γ (baseMode 1 (highBand N a)) ≤
      (1 / (2 * (N : ℝ) + 1)) * dirichletEnergy (baseMode 1 (highBand N a)) := by
  let f (x : ℝ) := (trigEval (baseMode 1 (highBand N a)) x) ^ 2
  have hc : Continuous f := (continuous_pow 2).comp (analyticOnNhd_trigEval _).continuous
  have hi : IntegrableOn f (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
    hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hb : bdryL2 Γ (baseMode 1 (highBand N a)) ≤ ∫ x in Set.Ico (0 : ℝ) (2 * Real.pi), f x :=
    setIntegral_mono_set hi (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ h => hΓ h)
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hb
  unfold f at hb
  rw [full_baseMode_mass] at hb
  have hN : 0 < 2 * (N : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg zero_lt_two.le (Nat.cast_nonneg N)) one_pos
  refine hb.trans ?_
  rw [energy_baseMode_formula Nat.one_pos, mul_comm (1 / (2 * (N : ℝ) + 1)), ← mul_div_assoc, mul_one,
    le_div_iff₀ hN, mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) Real.pi_pos.le
  intro i hi
  rw [highBand, Finsupp.support_filter] at hi
  have h : N ≤ i := (Finset.mem_filter.mp hi).2
  have hf : 2 * N + 1 ≤ modeFreq 1 i := by
    simp only [modeFreq, Nat.mul_one]
    omega
  have hr : 2 * (N : ℝ) + 1 ≤ modeFreq 1 i := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (Nat.cast_le.mpr hf : ((2 * N + 1 : ℕ) : ℝ) ≤ modeFreq 1 i)
  rw [mul_comm ((highBand N a i) ^ 2)]
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)

end SteklovOdd
