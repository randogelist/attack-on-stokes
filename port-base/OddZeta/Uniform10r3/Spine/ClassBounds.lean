import OddZeta.Uniform10r3.Spine.Cancellation

/-! Finite class-size inequalities in the valuation calculation, pages 6–7. -/
noncomputable section
namespace UniformOddZeta

section
variable {ι : Type*}

/-- No integrality or capacity relaxation can increase the proposed lower bound. -/
theorem class_variance (s : Finset ι) (m Y : ι → ℝ) (r K μ v : ℝ)
    (hK : ∑ i ∈ s, m i = K)
    (hμ : (s.card : ℝ) * μ = K)
    (hv : ∑ i ∈ s, Y i = (s.card : ℝ) * v) :
    K * μ + r * K * v - r ^ 2 / 4 * (∑ i ∈ s, (Y i - v) ^ 2) ≤
      ∑ i ∈ s, (m i ^ 2 + r * Y i * m i) := by
  have hh : ∑ i ∈ s, (2 * μ * m i - μ ^ 2 + r * v * m i +
      r * μ * (Y i - v) - r ^ 2 / 4 * (Y i - v) ^ 2) ≤
      ∑ i ∈ s, (m i ^ 2 + r * Y i * m i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    linarith only [sq_nonneg (m i - μ + r * (Y i - v) / 2)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hK, hv, sub_self, mul_zero, add_zero] at hh
  rw [Finset.sum_add_distrib]
  linear_combination hh + μ * hμ

/-- Adding the same linear charge to each block permits us to use total size K.
The good blocks pay nothing and the bad blocks are completed to squares. -/
theorem shifted_classes (s bad : Finset ι) (m L cost : ι → ℝ) (r K : ℝ)
    (hbad : bad ⊆ s) (hK : ∑ i ∈ s, m i = K)
    (hr : 0 ≤ r) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hg : ∀ i ∈ s, i ∉ bad → 0 ≤ cost i)
    (hb : ∀ i ∈ bad, m i ^ 2 - r * L i * m i ≤ cost i) :
    (∑ i ∈ bad, -(r ^ 2) / 4 * (L i - 1) ^ 2) - r * K ≤ ∑ i ∈ s, cost i := by
  classical
  have h : (∑ i ∈ bad, -(r ^ 2) / 4 * (L i - 1) ^ 2) ≤
      ∑ i ∈ s, (cost i + r * m i) := by
    calc
      _ ≤ ∑ i ∈ bad, (cost i + r * m i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        linarith only [hb i hi, sq_nonneg (m i - r * (L i - 1) / 2)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hbad fun i hi hn =>
        add_nonneg (hg i hi hn) (mul_nonneg hr (hm i hi))
  rw [Finset.sum_add_distrib] at h
  apply sub_le_iff_le_add.mpr
  rw [← hK, Finset.mul_sum]
  exact h

end

theorem shift_gain (x u : ℝ) :
    ((2 * x - 1) * (d - u / 2) - (1 + d - 2 * u)) / 2 - C x -
      (d - u / 2) / 4 = d / 8 + (11 - 4 * x) * (u - d) / 8 := by
  unfold C
  ring

theorem integrated_saving (x : ℝ) :
    ((1 + d) / 2 - d) *
      (d / 8 + (d / 8 + (11 - 4 * x) * ((1 + d) / 2 - d) / 8)) / 2 =
        classSaving x := by
  unfold classSaving
  ring

end UniformOddZeta
