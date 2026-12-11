import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/-- The actual odd Riemann-zeta value used by the KGRH-only route. -/
def oddZeta (k : ℕ) : ℝ :=
  (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re

end AttackOnZetaSeriousCandidateKGRH
