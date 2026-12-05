import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellTail

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailPrincipalCellTailAudit

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailPrincipalCellBound
open AHVRPNTFixedTailPrincipalCellTail

/-!
# Principal-cell scalar finite-tail audit

The pointwise principal correction is already bounded by
b*N^(-b-3/2).  This audit checks that the finite scalar tail is uniformly
absorbed by the frozen tailRate on every compact abscissa interval.

No compact-height integration is performed here; that is the next receiving
layer.  No RH, GRH, PLSI, HVR, AHVR-resolvent, or Ramanujan proposition enters.
-/

example
    (b0 b1 : ℝ) (hb0 : 0 < b0) (hb01 : b0 ≤ b1) :
    0 ≤ principalCellTailCoefficient b0 b1 :=
  principalCellTailCoefficient_nonneg b0 b1 hb0 hb01

example
    (b0 b1 b : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1)
    (hbL : b0 ≤ b) (hbR : b ≤ b1)
    (N : ℕ) (hN : 1 ≤ N) :
    b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ)) ≤
      b1 * Real.rpow (N : ℝ) (-b0 - (3 / 2 : ℝ)) :=
  principalCellTerm_le_uniform b0 b1 b hb0 hb01 hbL hbR N hN

example
    (r : ℝ) (hr : r < -1)
    (X Y : ℕ) (hX : 2 ≤ X) (hXY : X ≤ Y) :
    (∑ N ∈ Finset.Ico X Y, Real.rpow (N : ℝ) r) ≤
      ∫ x in Ioi ((X - 1 : ℕ) : ℝ), Real.rpow x r :=
  rpow_sum_Ico_le_integral r hr X Y hX hXY

example
    (b0 : ℝ) (hb0 : 0 < b0)
    (X : ℕ) (hX : 2 ≤ X) :
    (∫ x in Ioi ((X - 1 : ℕ) : ℝ),
        Real.rpow x (-b0 - (3 / 2 : ℝ))) ≤
      (Real.rpow 3 (b0 / 2) / (b0 + 1 / 2)) *
        tailRate b0 X :=
  rpow_integral_tail_le_tailRate b0 hb0 X hX

example
    (b0 b1 b : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1)
    (hbL : b0 ≤ b) (hbR : b ≤ b1)
    (X Y : ℕ) (hX : 2 ≤ X) (hXY : X ≤ Y) :
    (∑ N ∈ Finset.Ico X Y,
      b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ))) ≤
      principalCellTailCoefficient b0 b1 *
        tailRate b0 X :=
  PRINCIPAL_CELL_SCALAR_TAIL_LE_TAIL_RATE
    b0 b1 b hb0 hb01 hbL hbR X Y hX hXY

#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellTail.principalCellTailCoefficient_nonneg
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellTail.principalCellTerm_le_uniform
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellTail.rpow_sum_Ico_le_integral
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellTail.rpow_integral_tail_le_tailRate
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellTail.PRINCIPAL_CELL_SCALAR_TAIL_LE_TAIL_RATE

end AHVRPNTFixedTailPrincipalCellTailAudit
end LanglandsAssembly
