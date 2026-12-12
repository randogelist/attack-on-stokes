import KTheta6N.Spine.FourthRateSemantics

/-!
# Exact floor values from cell endpoint bounds

These candidate lemmas reduce the integer and natural floor components of
the continuum profile to inequalities at the two rational cell endpoints.
They do not provide the complete partition or prove certificate attachment.
External Lean compilation and axiom audit are required.
-/

namespace KTheta.FourthRateFloorBand
noncomputable section

/-- A positive rescaling remains in one integer floor band on an open cell. -/
theorem int_floor_on_open (a b c : ℝ) (m : ℤ)
    (hc : 0 < c) (hleft : (m:ℝ) ≤ c*a)
    (hright : c*b ≤ ((m+1:ℤ):ℝ)) :
    ∀ x ∈ Set.Ioo a b, (⌊c*x⌋ : ℤ) = m := by
  intro x hx
  apply Int.floor_eq_iff.mpr
  constructor
  · have hm := mul_pos hc (sub_pos.mpr hx.1)
    nlinarith
  · simp only [Int.cast_add, Int.cast_one] at hright ⊢
    have hm := mul_pos hc (sub_pos.mpr hx.2)
    nlinarith

/-- The natural-floor variant covers the quotient integral's floor band. -/
theorem nat_floor_on_open (a b c : ℝ) (m : ℕ)
    (ha : 0 ≤ a) (hc : 0 < c) (hleft : (m:ℝ) ≤ c*a)
    (hright : c*b ≤ (m:ℝ)+1) :
    ∀ x ∈ Set.Ioo a b, ⌊c*x⌋₊ = m := by
  intro x hx
  have hxpos : 0 < x := lt_of_le_of_lt ha hx.1
  apply (Nat.floor_eq_iff (show (0:ℝ) ≤ c*x by positivity)).2
  constructor
  · have hm := mul_pos hc (sub_pos.mpr hx.1)
    nlinarith
  · have hm := mul_pos hc (sub_pos.mpr hx.2)
    nlinarith

end
end KTheta.FourthRateFloorBand
