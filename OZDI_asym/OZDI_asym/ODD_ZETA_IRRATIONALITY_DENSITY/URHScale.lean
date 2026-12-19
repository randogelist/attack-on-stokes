import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProfile

/-! Uniform estimates for the square-root weight between consecutive squares. -/

noncomputable section

namespace Secondgen.Admission.OddURH

theorem window_sqrt (j k : ℕ) (hk : j ^ 2 ≤ k) :
    ((j : ℝ) + 1) / 2 ≤ Real.sqrt ((k : ℝ) + 1) := by
  have hl : (j : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hk
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith only [hl, sq_nonneg ((j : ℝ) - 1), sq_nonneg (j : ℝ)]

theorem window_scale (j k : ℕ) (hk : j ^ 2 ≤ k) (hk' : k < (j + 1) ^ 2) :
    |((2 : ℝ) * j + 1) / Real.sqrt ((k : ℝ) + 1) - 2| ≤ 2 / ((j : ℝ) + 1) := by
  have hl : (j : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have hu : (k : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.succ_le_of_lt hk'
  let s := Real.sqrt ((k : ℝ) + 1)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have h₁ : (j : ℝ) ≤ s := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) hs.le).mp
    linarith only [hl, hs2]
  have h₂ : s ≤ (j : ℝ) + 1 := by
    apply (sq_le_sq₀ hs.le (by positivity)).mp
    exact hs2.le.trans hu
  have hnum : |(2 : ℝ) * j + 1 - 2 * s| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂]
  have he : ((2 : ℝ) * j + 1) / s - 2 = (2 * j + 1 - 2 * s) / s := by
    rw [eq_div_iff hs.ne', sub_mul, div_mul_cancel₀ _ hs.ne']
  change |((2 : ℝ) * j + 1) / s - 2| ≤ 2 / ((j : ℝ) + 1)
  rw [he, abs_div, abs_of_pos hs]
  refine (div_le_div_of_nonneg_right hnum hs.le).trans ?_
  rw [div_le_div_iff₀ hs (by positivity)]
  have hhalf : ((j : ℝ) + 1) / 2 ≤ s := window_sqrt j k hk
  linarith only [hhalf]

#print axioms window_sqrt
#print axioms window_scale

end Secondgen.Admission.OddURH

end
