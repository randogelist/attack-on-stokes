import BKQRH_OZDI.Stage2.Spine.ResidueCover
namespace BKQRH_OZDI.Phase
-- Abstract finite-phase interface. Analytic Euler truncation estimates
-- must be supplied by a separate adapter.
theorem finite_certificate (a : ℂ) (S : ℂ → ℂ) (T : ℂ)
    (e : ℝ) (hz : S 0 = 1) (hstable : ‖S a - T‖ ≤ e)
    (hgap : e < ‖1 - T‖) : a ≠ 0 := by
  intro h
  rw [h, hz] at hstable
  exact (not_lt_of_ge hstable) hgap
end BKQRH_OZDI.Phase
