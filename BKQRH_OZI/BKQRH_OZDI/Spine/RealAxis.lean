import OZDI.main
namespace BKQRH_OZDI
theorem real_axis (k : ℕ) (hk : 1 ≤ k) :
    (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).im = 0 := by
  rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < 2 * k + 1)]
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ (2 * k + 1)
  have he : (∑' n : ℕ, 1 / (n : ℂ) ^ (2 * k + 1)) =
      Complex.ofReal (∑' n : ℕ, f n) := by
    rw [Complex.ofReal_tsum]
    congr 1
    funext n
    simp [f]
  rw [he, Complex.ofReal_im]
end BKQRH_OZDI
