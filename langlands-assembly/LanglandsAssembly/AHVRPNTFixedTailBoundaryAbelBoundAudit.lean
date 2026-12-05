import LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelBound

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryAbelBoundAudit

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailKernel
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailBoundaryAbelBound

/-!
# Boundary Abel raw norm audit

The actual compact-height boundary L1 block is bounded solely by its polynomial
boundary envelope and scalar fixedTailStep weights. No asymptotic tail
simplification or RH-level input occurs here.
-/

example (a : ℝ) (n : ℕ) :
    0 ≤ boundaryGrowth a n :=
  boundaryGrowth_nonneg a n

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T a C : ℝ)
    (hscaled :
      ∀ X : ℕ, scaledBoundaryNorm χ T a X ≤ C)
    (n : ℕ) :
    ‖boundaryL1 χ T n‖ ≤ C * boundaryGrowth a n :=
  boundaryL1_norm_le_growth χ T a C hscaled n

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T a b C : ℝ)
    (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hscaled :
      ∀ X : ℕ, scaledBoundaryNorm χ T a X ≤ C)
    (m N : ℕ) :
    ‖boundaryAbelBlock χ T b m N‖ ≤
      boundaryWeight b (m + (N - 1)) *
        (C * boundaryGrowth a (m + N) +
          C * boundaryGrowth a m) +
      ∑ i ∈ Finset.range (N - 1),
        fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
          (C * boundaryGrowth a (m + i + 1) +
            C * boundaryGrowth a m) :=
  BOUNDARY_ABEL_BLOCK_NORM_LE_RAW χ T a b C hb hC hscaled m N

#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelBound.boundaryL1_norm_le_growth
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelBound.BOUNDARY_ABEL_BLOCK_NORM_LE_RAW

end AHVRPNTFixedTailBoundaryAbelBoundAudit
end LanglandsAssembly
