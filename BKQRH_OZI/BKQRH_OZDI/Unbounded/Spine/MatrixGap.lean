import BKQRH_OZDI.Unbounded.Spine.Transport
namespace BKQRH_OZDI.Unbounded
-- Scalar row readout of an integer approximation matrix.
-- Full rank must supply a nonzero row; the native asymptotic
-- construction must supply the strict error bound.
theorem integer_row_gap (z : ℤ) (e : ℝ)
    (hn : z ≠ 0) (he : |(z : ℝ)| ≤ e) (hs : e < 1) : False := by
  have h : (z : ℝ) ≠ 0 := by exact_mod_cast hn
  by_cases hp : 0 < (z : ℝ)
  · exact Accelerated.integer_gap z hp
      (lt_of_le_of_lt (by simpa [abs_of_pos hp] using he) hs)
  · have hm : (z : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hp) h
    apply Accelerated.integer_gap (-z)
    · simpa using neg_pos.mpr hm
    · simpa [abs_of_neg hm] using (lt_of_le_of_lt he hs)
-- Pending: concrete finite monomial enumeration, matrix rank readout,
-- BKQQRH binding and Ball–Rivoal construction of normalized residuals.
end BKQRH_OZDI.Unbounded
#print axioms BKQRH_OZDI.Unbounded.integer_row_gap
