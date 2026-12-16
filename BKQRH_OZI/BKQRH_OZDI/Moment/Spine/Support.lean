import BKQRH_OZDI.Unbounded.main
namespace BKQRH_OZDI.Moment
-- Atomic moment model. Native coefficient extraction and summability
-- adapters are separate obligations.
noncomputable def moment (a : ℕ → ℝ) (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑' n, a n * (x n)^m
theorem moment_zero (a x : ℕ → ℝ) :
    moment a x 0 = ∑' n, a n := by
  simp [moment]
theorem moment_succ (a x : ℕ → ℝ) (m : ℕ) :
    moment a x (m+1) = moment (fun n => a n * x n) x m := by
  unfold moment
  congr 1
  funext n
  rw [pow_succ]
  ring
end BKQRH_OZDI.Moment
