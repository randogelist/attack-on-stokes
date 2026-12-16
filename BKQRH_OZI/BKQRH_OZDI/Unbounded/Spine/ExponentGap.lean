import BKQRH_OZDI.Unbounded.Spine.MatrixGap
namespace BKQRH_OZDI.Unbounded
theorem normalized_exp_bound (Q E C D alpha beta n : ℝ)
    (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (hq : Q ≤ C * Real.exp (beta*n))
    (he : E ≤ D * Real.exp (-alpha*n)) :
    Q*E ≤ C*D*Real.exp (-(alpha-beta)*n) := by
  calc
    Q*E ≤ Q*(D*Real.exp (-alpha*n)) :=
      mul_le_mul_of_nonneg_left he hQ
    _ ≤ (C*Real.exp (beta*n))*(D*Real.exp (-alpha*n)) :=
      mul_le_mul_of_nonneg_right hq (mul_nonneg hD (Real.exp_pos _).le)
    _ = C*D*Real.exp (-(alpha-beta)*n) := by
      rw [show -(alpha-beta)*n = beta*n + -alpha*n by ring, Real.exp_add]
      ring
theorem exponent_gap_integer (z : ℤ) (Q E C D alpha beta n : ℝ)
    (hn : z ≠ 0) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (hq : Q ≤ C * Real.exp (beta*n))
    (he : E ≤ D * Real.exp (-alpha*n))
    (hz : |(z : ℝ)| ≤ Q*E)
    (hs : C*D*Real.exp (-(alpha-beta)*n) < 1) : False :=
  integer_row_gap z (Q*E) hn hz
    (lt_of_le_of_lt (normalized_exp_bound Q E C D alpha beta n hQ hD hq he) hs)
-- Pending: eventual strict bound from alpha > beta; native construction
-- of Q,E and nonzero row for the SAME fixed polynomial probe.
end BKQRH_OZDI.Unbounded
#print axioms BKQRH_OZDI.Unbounded.normalized_exp_bound
#print axioms BKQRH_OZDI.Unbounded.exponent_gap_integer
