import FRONTIER_PRIME.UniformChebotarev.Defs

/-! Lower bounds on the sum of Poisson kernels along the positive even integers. -/

set_option autoImplicit false

namespace FrontierPrime.UC

noncomputable def poisson (j : ℕ) (z : ℂ) : ℝ :=
  (2 * (j : ℝ) - z.re) / ((2 * (j : ℝ) - z.re) ^ 2 + z.im ^ 2)

/-- If both the first k indices and the ordinate are bounded by B, each of
the first k weighted terms contributes at least 1 / (5 B²). -/
private theorem poisson_block {z : ℂ} (hz : z.re = (1 : ℝ) / 2)
    {k N : ℕ} (hk : 1 ≤ k) (hle : k ≤ N) {B : ℝ}
    (hkB : (k : ℝ) ≤ B) (him : |z.im| ≤ B) :
    (k : ℝ) / (5 * B ^ 2) ≤ ∑ j ∈ Finset.Icc 1 N, poisson j z / (j : ℝ) := by
  have hB : 0 < B := lt_of_lt_of_le (Nat.cast_pos.mpr hk) hkB
  have hnum (j : ℕ) (hj : 1 ≤ j) : (j : ℝ) ≤ 2 * (j : ℝ) - z.re := by
    have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have him2 : z.im ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) him 2
  calc
    (k : ℝ) / (5 * B ^ 2) = ∑ _j ∈ Finset.Icc 1 k, 1 / (5 * B ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      ring
    _ ≤ ∑ j ∈ Finset.Icc 1 k, poisson j z / (j : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
      have hj0 : 0 < (j : ℝ) := Nat.cast_pos.mpr hj1
      have hjB : (j : ℝ) ≤ B := (Nat.cast_le.mpr hjk).trans hkB
      have hp := hj0.trans_le (hnum j hj1)
      have hsq : (2 * (j : ℝ) - z.re) ^ 2 ≤ (2 * B) ^ 2 :=
        pow_le_pow_left₀ hp.le (by linarith) 2
      have hden : (2 * (j : ℝ) - z.re) ^ 2 + z.im ^ 2 ≤ 5 * B ^ 2 := by
        nlinarith only [hsq, him2]
      have hd : 0 < (2 * (j : ℝ) - z.re) ^ 2 + z.im ^ 2 :=
        add_pos_of_pos_of_nonneg (pow_pos hp 2) (sq_nonneg _)
      unfold poisson
      rw [le_div_iff₀ hj0, div_mul_eq_mul_div, one_mul,
        div_le_div_iff₀ (by positivity : 0 < 5 * B ^ 2) hd]
      exact mul_le_mul (hnum j hj1) hden hd.le hp.le
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro j hj
        obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨hj1, hjk.trans hle⟩
      · intro j hj _
        have hp : 0 ≤ 2 * (j : ℝ) - z.re :=
          (Nat.cast_nonneg j).trans (hnum j (Finset.mem_Icc.mp hj).1)
        unfold poisson
        exact div_nonneg (div_nonneg hp (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          (Nat.cast_nonneg _)

theorem poisson_lower {z : ℂ} (hz : z.re = (1 : ℝ) / 2) {k N : ℕ}
    (hk : 1 ≤ k) (hle : k ≤ N) (him : |z.im| ≤ (k : ℝ)) :
    1 / (5 * (k : ℝ)) ≤ ∑ j ∈ Finset.Icc 1 N, poisson j z / (j : ℝ) := by
  have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  calc
    1 / (5 * (k : ℝ)) = (k : ℝ) / (5 * (k : ℝ) ^ 2) := by
      rw [div_eq_div_iff (by positivity : 5 * (k : ℝ) ≠ 0)
        (by positivity : 5 * (k : ℝ) ^ 2 ≠ 0)]
      ring
    _ ≤ _ := poisson_block hz hk hle le_rfl him

theorem poisson_tail {z : ℂ} (hz : z.re = (1 : ℝ) / 2) {N : ℕ}
    (hN : 1 ≤ N) (him : (N : ℝ) ≤ |z.im|) :
    (N : ℝ) / (5 * z.im ^ 2) ≤ ∑ j ∈ Finset.Icc 1 N, poisson j z / (j : ℝ) := by
  simpa only [sq_abs] using poisson_block hz hN (le_refl N) him le_rfl

end FrontierPrime.UC
