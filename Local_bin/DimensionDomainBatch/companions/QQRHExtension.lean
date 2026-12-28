import QQRH

namespace DimensionDomainBatch

/-- A strict product bound on the remaining height band proves the slope-14 wedge. -/
theorem qqrh_fourteen_of_height_band
    (band : ∀ s : ℂ, 0 < s.re → s.re < 1 → 13 / 2 < |s.im| → |s.im| ≤ 7 →
      ‖s * (s - 1) * completedRiemannZeta₀ s‖ < 1) :
    QQRH 14 := by
  have height (s : ℂ) (hz : AWPIRH.xi s = 0) : 7 < |s.im| := by
    by_contra! h
    obtain ⟨hl, hr⟩ := AngularMaster.xi_zero_mem_critical_strip hz
    have low := AngularMaster.actual_xi_zero_thirteen_halves_lt_abs_im hz
    have hraw : 1 + s * (s - 1) * completedRiemannZeta₀ s = 0 := by
      simpa [AWPIRH.xi] using hz
    have heq : s * (s - 1) * completedRiemannZeta₀ s = -1 := by
      linear_combination hraw
    have := band s hl hr low h
    simp [heq] at this
  convert AngularMaster.QQRH_of_zero_height (H := 7) (by norm_num) height using 1
  norm_num

end DimensionDomainBatch

#print axioms DimensionDomainBatch.qqrh_fourteen_of_height_band
