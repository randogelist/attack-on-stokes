import LanglandsAssembly.AHVRPNTFixedTailBoundaryTailRate

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryTailRateAudit

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailBoundaryDecay
open AHVRPNTFixedTailBoundaryTailRate

/-!
# Boundary tail-rate capstone audit

The critical-boundary contribution to the fixed-abscissa response tail now has
the exact rate required by FixedAbscissaTailControl, uniformly in the compact
abscissa interval. The principal-character cell correction is deliberately not
included in this theorem.
-/

example
    (b0 b1 : ℝ) (hb0 : 0 < b0) (hb01 : b0 ≤ b1) :
    0 ≤ uniformBoundaryAbelCoefficient b0 b1 :=
  uniformBoundaryAbelCoefficient_nonneg b0 b1 hb0 hb01

example
    (b0 b1 b : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1)
    (hbL : b0 ≤ b) (hbR : b ≤ b1) :
    boundaryAbelCoefficient (b0 / 2) b ≤
      uniformBoundaryAbelCoefficient b0 b1 :=
  boundaryAbelCoefficient_le_uniform b0 b1 b hb0 hb01 hbL hbR

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b0 b1 C : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1) (hC : 0 ≤ C)
    (hscaled :
      ∀ X : ℕ, scaledBoundaryNorm χ T (b0 / 2) X ≤ C)
    (X Y : ℕ) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (b : ℝ) (hbL : b0 ≤ b) (hbR : b ≤ b1) :
    ‖boundaryAbelBlock χ T b (X - 1) (Y - X)‖ ≤
      C * uniformBoundaryAbelCoefficient b0 b1 *
        tailRate b0 X :=
  BOUNDARY_ABEL_BLOCK_NORM_LE_TAIL_RATE
    χ T b0 b1 C hb0 hb01 hC hscaled X Y hX hXY b hbL hbR

#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryTailRate.uniformBoundaryAbelCoefficient_nonneg
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryTailRate.boundaryAbelCoefficient_le_uniform
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryTailRate.BOUNDARY_ABEL_BLOCK_NORM_LE_TAIL_RATE

end AHVRPNTFixedTailBoundaryTailRateAudit
end LanglandsAssembly
