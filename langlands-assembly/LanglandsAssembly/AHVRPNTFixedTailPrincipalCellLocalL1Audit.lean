import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellLocalL1

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailPrincipalCellLocalL1Audit

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailPrincipalCellIdentity
open AHVRPNTFixedTailPrincipalCellTail
open AHVRPNTFixedTailPrincipalCellLocalL1

/-!
# Compact-height principal-cell tail audit

The scalar principal-cell tail has now been lifted to the exact project
localL1 norm. The bound is uniform in height and in b over a compact abscissa
interval. No boundary-Abel contribution is included in this module.
-/

example
    (b : ℝ) (hb : 0 ≤ b)
    (N : ℕ) (hN : 1 ≤ N) :
    Continuous (fun t : ℝ => principalCellError b t N) :=
  principalCellError_continuous b hb N hN

example
    (b : ℝ) (hb : 0 ≤ b)
    (X Y : ℕ) (hX : 1 ≤ X) :
    Continuous (principalCellRealTail b X Y) :=
  principalCellRealTail_continuous b hb X Y hX

example
    (b0 b1 b : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1)
    (hbL : b0 ≤ b) (hbR : b ≤ b1)
    (X Y : ℕ) (hX : 2 ≤ X) (hXY : X ≤ Y)
    (t : ℝ) :
    |principalCellRealTail b X Y t| ≤
      principalCellTailCoefficient b0 b1 *
        tailRate b0 X :=
  abs_principalCellRealTail_le
    b0 b1 b hb0 hb01 hbL hbR X Y hX hXY t

example
    (b0 b1 b T : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1)
    (hbL : b0 ≤ b) (hbR : b ≤ b1)
    (hT : 0 < T)
    (X Y : ℕ) (hX : 2 ≤ X) (hXY : X ≤ Y) :
    localL1 (principalCellRealTail b X Y) T ≤
      (2 * T * principalCellTailCoefficient b0 b1) *
        tailRate b0 X :=
  PRINCIPAL_CELL_LOCAL_L1_TAIL_LE_TAIL_RATE
    b0 b1 b T hb0 hb01 hbL hbR hT X Y hX hXY

#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellLocalL1.principalCellError_continuous
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellLocalL1.principalCellRealTail_continuous
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellLocalL1.abs_principalCellRealTail_le
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellLocalL1.PRINCIPAL_CELL_LOCAL_L1_TAIL_LE_TAIL_RATE

end AHVRPNTFixedTailPrincipalCellLocalL1Audit
end LanglandsAssembly
