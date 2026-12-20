import OZDI.Spine.Certification

namespace OZDI
open Filter
open scoped Topology

/-- A lower bound beating the error at one index certifies nonvanishing. -/
theorem separation_certificate (a : ℝ) (u e b : ℕ → ℝ)
    (herr : ∀ n, |u n - a| ≤ e n)
    (hlower : ∀ n, b n ≤ |u n|)
    (hgap : ∃ n, e n < b n) : a ≠ 0 := by
  intro ha
  obtain ⟨n, hn⟩ := hgap
  have h := herr n
  rw [ha, sub_zero] at h
  exact (not_lt_of_ge (le_trans (hlower n) h)) hn

end OZDI
