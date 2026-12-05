import LanglandsAssembly.AHVRPNTFixedTailMainRange

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailMainRangeAudit

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailBoundaryTailRate
open AHVRPNTFixedTailPrincipalCellLocalL1
open AHVRPNTFixedTailMainRange

/-!
# Fixed-tail main-range audit

For every X >= 2 the actual fixed-response difference now has the exact frozen
tailRate, uniformly in b on [b0,b1]. The remaining gap to
FixedAbscissaTailControl is finite: the two initial cutoffs X=0 and X=1.
-/

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (X Y : ℕ) (hX : 1 ≤ X) :
    Continuous (boundaryRealTail χ b X Y) :=
  boundaryRealTail_continuous χ b X Y hX

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (X Y : ℕ)
    (hX : 1 ≤ X) (hXY : X ≤ Y) :
    boundaryRealTailL1 χ T b X Y hX =
      boundaryAbelBlock χ T b (X - 1) (Y - X) :=
  boundaryRealTailL1_eq_boundaryAbelBlock χ T b X Y hX hXY

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b t : ℝ)
    (X Y : ℕ) (hX : 1 ≤ X) (hXY : X ≤ Y) :
    fixedResponse χ Y b t - fixedResponse χ X b t =
      -boundaryRealTail χ b X Y t +
        selectedPrincipalTail q b X Y t :=
  FIXED_RESPONSE_SUB_EQ_BOUNDARY_PLUS_PRINCIPAL
    χ b t X Y hX hXY

example
    (T b0 b1 C : ℝ)
    (hT : 0 < T) (hb0 : 0 < b0)
    (hb01 : b0 ≤ b1) (hC : 0 ≤ C) :
    0 ≤ mainRangeTailCoefficient T b0 b1 C :=
  mainRangeTailCoefficient_nonneg T b0 b1 C hT hb0 hb01 hC

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b0 b1 C : ℝ)
    (hT : 0 < T) (hb0 : 0 < b0)
    (hb01 : b0 ≤ b1) (hC : 0 ≤ C)
    (hscaled :
      ∀ X : ℕ, scaledBoundaryNorm χ T (b0 / 2) X ≤ C)
    (X Y : ℕ) (hX : 2 ≤ X) (hXY : X ≤ Y)
    (b : ℝ) (hbL : b0 ≤ b) (hbR : b ≤ b1) :
    localL1
        (fun t => fixedResponse χ Y b t -
          fixedResponse χ X b t) T
      ≤ mainRangeTailCoefficient T b0 b1 C *
          tailRate b0 X :=
  FIXED_RESPONSE_LOCAL_L1_TAIL_LE_TAIL_RATE_OF_TWO_LE
    χ T b0 b1 C hT hb0 hb01 hC hscaled
    X Y hX hXY b hbL hbR

#print axioms LanglandsAssembly.AHVRPNTFixedTailMainRange.boundaryRealTail_continuous
#print axioms LanglandsAssembly.AHVRPNTFixedTailMainRange.boundaryRealTailL1_eq_boundaryAbelBlock
#print axioms LanglandsAssembly.AHVRPNTFixedTailMainRange.LOCAL_L1_BOUNDARY_REAL_TAIL_LE_TAIL_RATE
#print axioms LanglandsAssembly.AHVRPNTFixedTailMainRange.FIXED_RESPONSE_SUB_EQ_BOUNDARY_PLUS_PRINCIPAL
#print axioms LanglandsAssembly.AHVRPNTFixedTailMainRange.localL1_neg_add_le
#print axioms LanglandsAssembly.AHVRPNTFixedTailMainRange.mainRangeTailCoefficient_nonneg
#print axioms LanglandsAssembly.AHVRPNTFixedTailMainRange.FIXED_RESPONSE_LOCAL_L1_TAIL_LE_TAIL_RATE_OF_TWO_LE

end AHVRPNTFixedTailMainRangeAudit
end LanglandsAssembly
