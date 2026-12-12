import Spine.Core
import Spine.Bounds
import Spine.Cert
import Spine.CorrectionSum
import Spine.Grids
import Spine.Localization
import Spine.Shift
import Mathlib.NumberTheory.LSeries.RiemannZeta

noncomputable section

namespace OddZetaTwoThirds

def oddZeta (k : ℕ) : ℝ := (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re

/-- The frozen unrestricted statement, expressed without real cube roots. -/
def ODD_ZETA_TWO_THIRDS : Prop :=
  ∀ N : ℕ, 10^22 ≤ N →
    ((8 * (10 : ℝ)^9) * (count oddZeta N : ℝ))^3 * Real.log (N : ℝ) ≥ (N : ℝ)^2

/-- This implication retains the small-form construction as an explicit premise. -/
theorem odd_zeta_two_thirds_of_forms
    (forms : ∀ N : ℕ, 10^22 ≤ N → ∀ r : ℕ, 16 ≤ r →
      (10 : ℝ)^26 * (r : ℝ)^3 * Real.log (r : ℝ) ≤ (2 * (N : ℝ) + 1)^2 →
      ∀ I : Finset ℕ, I ⊆ Finset.Icc 1 N → 4 * I.card ≤ r →
      ∀ Q : ℕ, 0 < Q → SmallForm oddZeta (Finset.Icc 1 N \ I) Q) :
    ODD_ZETA_TWO_THIRDS := by
  intro N hN
  exact count_bound_of_forms oddZeta N hN (forms N hN)

end OddZetaTwoThirds

end
