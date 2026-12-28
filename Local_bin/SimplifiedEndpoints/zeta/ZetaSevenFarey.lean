import FareyDenominatorCertificate
import ZetaSevenSeriesBounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# A finite Farey denominator bound for ζ(7)

The weight-seven Dirichlet series places the actual zeta value between
`121/120` and `120/119`. Their denominators sum to 239.
-/

open scoped BigOperators

namespace ZetaSevenFarey

open ZetaSevenSeriesBounds

/-- The actual Riemann zeta value equals the positive real series embedded
in the complex numbers. -/
theorem zeta7_eq_ofReal_z7Real :
    riemannZeta (7 : ℂ) = Complex.ofReal z7Real := by
  rw [z7Real]
  exact ZetaNatSeries.zeta_eq_ofReal 5

/-- Real-part form of the analytic binding. -/
theorem zeta7_re_eq_z7Real :
    (riemannZeta (7 : ℂ)).re = z7Real := by
  rw [zeta7_eq_ofReal_z7Real, Complex.ofReal_re]

/-- The actual zeta value lies strictly inside the certified Farey interval. -/
theorem zeta7_re_bounds :
    (121 : ℝ) / 120 < (riemannZeta (7 : ℂ)).re ∧
      (riemannZeta (7 : ℂ)).re < (120 : ℝ) / 119 := by
  simpa only [zeta7_re_eq_z7Real] using z7Real_bounds

/-- Every positive integer denominator in a rational representation of the
actual zeta value is at least 239. No analytic enclosure is a hypothesis. -/
theorem zeta7_denominator_ge_239 (p q : ℤ)
    (hrep : (riemannZeta (7 : ℂ)).re = (p : ℝ) / (q : ℝ))
    (hq : 0 < q) :
    239 ≤ q := by
  exact FareyDenominatorCertificate.denominator_ge_239_real
    (riemannZeta (7 : ℂ)).re p q
    zeta7_re_bounds.1 zeta7_re_bounds.2 hrep hq

/-- Direct finite exclusion for all positive denominators at most 238. -/
theorem zeta7_ne_rat_of_den_le_238 (p q : ℤ)
    (hq : 0 < q) (hsmall : q ≤ 238) :
    (riemannZeta (7 : ℂ)).re ≠ (p : ℝ) / (q : ℝ) := by
  intro hrep
  have h := zeta7_denominator_ge_239 p q hrep hq
  omega

end ZetaSevenFarey
