import FareyDenominatorCertificate
import ZetaSevenSeriesBounds
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Actual zeta(7): a finite Farey denominator exclusion

Prepared for the user-assigned native E worker 03. No compiler result is
asserted for this source. The series enclosure is proved in
`ZetaSevenSeriesBounds`; no AHVR, GRH, or custom analytic provider is assumed.

The conclusion excludes positive denominators at most 238. It does not
assert irrationality. The real/complex series identification follows the
existing proof in `attack-on-zeta/OddZetaConditional/Zeta7EulerEnclosure.lean`
at source 83fbd25120a447a6c1cc495365f60dfbdf655bbf, specialized directly to
Mathlib's `riemannZeta` to avoid adding a cross-package dependency.
-/

open scoped BigOperators

namespace ZetaSevenFarey

open ZetaSevenSeriesBounds

/-- The actual Riemann zeta value equals the positive real series embedded
in the complex numbers. -/
theorem zeta7_eq_ofReal_z7Real :
    riemannZeta (7 : ℂ) = Complex.ofReal z7Real := by
  have hC : riemannZeta (7 : ℂ) =
      ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (7 : ℂ) :=
    zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)
  have h : riemannZeta (7 : ℂ) =
      ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (7 : ℕ) := by
    simpa only [Complex.cpow_ofNat] using hC
  have hc : (∑' n : ℕ, 1 / (n + 1 : ℂ) ^ (7 : ℕ)) =
      Complex.ofReal z7Real := by
    rw [z7Real, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp [reciprocal]
  exact h.trans hc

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
