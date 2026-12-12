import KTheta6N.Spine.P2High

/-!
Finite arithmetic edges for the frozen high-prime determinant argument.
These declarations are A-tier candidates: no compiler or axiom audit has
been run. They do not assert `HighCoefficients`; the analytic and p-adic
bridges from the concrete determinant to these budgets remain to be proved.
-/

namespace KTheta.HighFormalFinite

/-- For an unprotected nonzero residue class with `h` high poles and `s`
low poles, selecting `r` and `t` respectively costs at most `7*h` after the
paired Vandermonde-minor gain. Variables are integer counts; hypotheses make
all enumeration finite. -/
theorem unprotected_class_budget
    (h s r t : ℤ)
    (hh : 1 ≤ h ∧ h ≤ 4) (hs : 0 ≤ s ∧ s ≤ 2)
    (hr : 0 ≤ r ∧ r ≤ h) (ht : 0 ≤ t ∧ t ≤ s) :
    (r+t) * (h+s-r-t) + 5*r ≤ 7*h := by
  obtain ⟨hhlo, hhhi⟩ := hh
  obtain ⟨hslo, hshi⟩ := hs
  obtain ⟨hrlo, hrhi⟩ := hr
  obtain ⟨htlo, hthi⟩ := ht
  interval_cases h <;> interval_cases s <;> interval_cases r <;>
    interval_cases t <;> norm_num at * <;> omega

/-- The protected class has at most three high poles and one low pole. The
four powers from the numerator reduce the cost to at most `2*h`. -/
theorem protected_class_budget
    (h s r t : ℤ)
    (hh : 1 ≤ h ∧ h ≤ 3) (hs : 0 ≤ s ∧ s ≤ 1)
    (hr : 0 ≤ r ∧ r ≤ h) (ht : 0 ≤ t ∧ t ≤ s) :
    (r+t) * (h+s-r-t-4) + 5*r ≤ 2*h := by
  obtain ⟨hhlo, hhhi⟩ := hh
  obtain ⟨hslo, hshi⟩ := hs
  obtain ⟨hrlo, hrhi⟩ := hr
  obtain ⟨htlo, hthi⟩ := ht
  interval_cases h <;> interval_cases s <;> interval_cases r <;>
    interval_cases t <;> norm_num at * <;> omega

/-- The left middle-high branch uses the inclusive endpoint in the
protected count. The `+1` is essential for the frozen `+4`. -/
theorem second_strip_left_budget (n p corner : ℤ) (h : 2*p ≤ 9*n) :
    -7*(8*n-p) + 5*(n + max 0 (9*n-2*p+1)) - 1 - corner =
      4 - 3*p - 6*n - corner := by
  rw [max_eq_right (by omega : (0 : ℤ) ≤ 9*n-2*p+1)]
  ring

/-- Once `2p` exceeds `9n`, the additional protected interval is empty. -/
theorem second_strip_right_budget (n p corner : ℤ) (h : 9*n < 2*p) :
    -7*(8*n-p) + 5*(n + max 0 (9*n-2*p+1)) - 1 - corner =
      7*p - 51*n - 1 - corner := by
  rw [max_eq_left (by omega : 9*n-2*p+1 ≤ (0 : ℤ))]
  ring

end KTheta.HighFormalFinite
