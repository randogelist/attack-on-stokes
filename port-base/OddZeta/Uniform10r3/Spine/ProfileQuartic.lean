import OddZeta.Uniform10r3.Spine.Scale
import OddZeta.Uniform10r3.Spine.Circles

/-! Identification of the four main terms with the quartic on the sample circles. -/
noncomputable section
namespace UniformOddZeta.Sampling

def profileMain (r t : ℕ) (m : ℝ) (n : ℕ) : ℝ :=
  ((cutoff r : ℝ) * (poleEnd t : ℝ)^(2*n+1) - (r : ℝ) * (M t : ℝ)^(2*n+1)) /
    ((n : ℝ) * ((2 : ℝ) * n + 1) * m^(2*n))

set_option maxHeartbeats 800000 in
theorem profile_quartic (r t : ℕ) (m : ℝ) (h3 : 3 ≤ r) (hm : (M t : ℝ) < m) :
    (∑ n ∈ Finset.range 5, profileMain r t m n) =
      (r : ℝ) * M t * Fourier.quartic (ratio r) (((M t : ℝ) / m)^2) := by
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hm0 : m ≠ 0 := (lt_of_le_of_lt (Nat.cast_nonneg (M t)) hm).ne'
  have ha : (poleEnd t : ℝ) = d * M t := by
    unfold poleEnd M d
    push_cast
    ring
  have hq : (cutoff r : ℝ) = ratio r * (r : ℝ) := by
    unfold ratio
    rw [div_mul_cancel₀ _ hr]
  norm_num [Finset.sum_range_succ, profileMain, ha, hq, Fourier.quartic,
    Fourier.poly, U1, U2, U3, U4]
  field_simp [hm0] <;> ring

end UniformOddZeta.Sampling
