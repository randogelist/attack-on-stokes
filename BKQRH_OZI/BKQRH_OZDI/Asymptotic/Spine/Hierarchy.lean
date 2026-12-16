import BKQRH_OZDI.Accelerated.main
namespace BKQRH_OZDI.Asymptotic
noncomputable def sample (k m : ℕ) : ℝ :=
  (1 / (m : ℝ)) ^ (2*k+1)
-- Pending native adapter: zeta Dirichlet expansion, leading term
-- and uniform integral tail estimate for k >= 1, M >= 1.
theorem separation (x y e : ℝ) (h : |x-y| ≤ e)
    (hg : e < |y|) : x ≠ 0 := by
  intro hz
  rw [hz, zero_sub, abs_neg] at h
  exact (not_lt_of_ge h) hg
end BKQRH_OZDI.Asymptotic
