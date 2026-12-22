import RHRed.AHVRQuick.Spine.Selection
import RHRed.AHVRQuick.Spine.Local
import RHRed.AHVRQuick.Spine.Test
import RHRed.FitBudget

/-!
TOP10_ARITHMETIC, A08 through A10.
The direct route uses the existing paired height construction and polar window.
The two analytic transfers have independent, explicit hypotheses.
-/

namespace RHRed.AHVRQuick

open Finset Filter

variable {P : Parameters}

/-- A10. The full level-one term is retained. -/
theorem A10 (D : Data P) :
    D.remainder = D.a * (#D.thick *
      (primeError P.d P.N₀ D.x - primeError P.d P.N₀ D.x₁) +
        #D.tops * primeError P.d 1 D.x₁) :=
  orbit_remainder D

/-- A08. The supplied paired family has exponent two. -/
theorem A08 (D : Data P) : D.m * D.remainder ≤ D.logB ^ 2 * D.budget :=
  RHRed.Twist.star D (RHRed.Twist.singletonSupply D)

/-- The normalized comparison needs no long-order cutoff. -/
theorem reduced_A08 (D : Data P) : Cut D :=
  (star_iff_cut D).mp (A08 D)

/-- A09 with the original parameters and exponent. -/
theorem A09 (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) :=
  eventual_of_selected P (fun D _ => reduced_A08 D) h

#print axioms RHRed.AHVRQuick.A10
#print axioms RHRed.AHVRQuick.star_iff_cut
#print axioms RHRed.AHVRQuick.A08
#print axioms RHRed.AHVRQuick.reduced_A08
#print axioms RHRed.AHVRQuick.A09
#print axioms RHRed.AHVRQuick.eventual_of_shell
#print axioms RHRed.AHVRQuick.single_test

end RHRed.AHVRQuick
