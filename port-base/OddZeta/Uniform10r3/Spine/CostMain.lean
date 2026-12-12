import OddZeta.Uniform10r3.Spine.Scale

/-! Size estimates and the cost of the determinant expansion and Cauchy factors. -/
noncomputable section
namespace UniformOddZeta.Sampling

theorem cost_sizes (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : r ≤ t) :
    4 ≤ (M t : ℝ) ∧ 1 ≤ (size r t : ℝ) ∧
      (size r t : ℝ) ≤ halfDegree r t ∧
      (halfDegree r t : ℝ) ≤ (r : ℝ) * M t ∧
      (halfDegree r t : ℝ) - size r t ≤ defect r ∧ size r t ≤ M t ^ 2 := by
  obtain ⟨he, hs⟩ := size_exact r t hr h3 (by omega)
  have hm : 4 ≤ M t := by unfold M; omega
  have hrm : r ≤ M t := by unfold M; omega
  have hd : 1 ≤ defect r := by unfold defect; omega
  have hk : size r t ≤ halfDegree r t := by omega
  have hu : halfDegree r t ≤ r * M t := by
    obtain ⟨_, _, _, hc, _⟩ := cutoff_spec r hr h3
    have h : 7 * cutoff r - 10 * r ≤ r * 20 := by omega
    unfold halfDegree M
    rw [← Nat.mul_assoc r]
    exact Nat.mul_le_mul_right t h
  refine ⟨by exact_mod_cast hm, by exact_mod_cast (show 1 ≤ size r t by omega),
    by exact_mod_cast hk, by exact_mod_cast hu, ?_, ?_⟩
  · apply sub_le_iff_le_add.mpr
    exact_mod_cast (show halfDegree r t ≤ defect r + size r t by omega)
  · rw [pow_two]
    exact (hk.trans hu).trans (Nat.mul_le_mul_right _ hrm)

theorem cost_main (k m r : ℕ) (B S : ℝ) (hk : k ≤ m ^ 2)
    (hkr : (k : ℝ) ≤ (r : ℝ) * m) (hm : 4 ≤ m) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hs : S ≤ Real.exp (B * Real.log m)) :
    (k.factorial : ℝ) * (((((m : ℝ)⁻¹) ^ 3)⁻¹) ^ (r - 1) * S) ^ k ≤
      Real.exp (((2 + 3 * (r : ℝ) + B) * r) * m * Real.log m) := by
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  have hl := Real.log_nonneg hm1
  have hf : (k.factorial : ℝ) ≤ ((m : ℝ) ^ 2) ^ k := by
    have hf' : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
      exact_mod_cast Nat.factorial_le_pow k
    exact hf'.trans (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk) k)
  have hd : ((((m : ℝ)⁻¹) ^ 3)⁻¹) ^ (r - 1) ≤ ((m : ℝ) ^ 3) ^ r := by
    have hm3 : 1 ≤ (m : ℝ) ^ 3 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hm1 3
    rw [show ((m : ℝ)⁻¹) ^ 3 = ((m : ℝ) ^ 3)⁻¹ by rw [inv_pow], inv_inv]
    exact pow_le_pow_right₀ hm3 (Nat.sub_le r 1)
  have hp (n : ℕ) : (m : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log m) := by
    rw [Real.exp_nat_mul, Real.exp_log hm0]
  calc
    _ ≤ ((m : ℝ) ^ 2) ^ k * (((m : ℝ) ^ 3) ^ r * Real.exp (B * Real.log m)) ^ k := by
      refine mul_le_mul hf ?_ (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul hd hs hS (by positivity)) k
    _ = Real.exp ((k : ℝ) * ((2 + 3 * (r : ℝ) + B) * Real.log m)) := by
      rw [← mul_pow, hp 2, hp 3, ← Real.exp_nat_mul, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_nat_mul]
      push_cast
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ((r : ℝ) * m) * ((2 + 3 * (r : ℝ) + B) * Real.log m) :=
          mul_le_mul_of_nonneg_right hkr (by positivity)
        _ = _ := by ring

end UniformOddZeta.Sampling
