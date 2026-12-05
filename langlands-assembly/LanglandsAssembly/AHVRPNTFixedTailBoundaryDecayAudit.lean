import LanglandsAssembly.AHVRPNTFixedTailBoundaryDecay

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryDecayAudit

open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailBoundaryAbelBound
open AHVRPNTFixedTailBoundaryDecay

/-!
# Boundary start-power decay audit

The actual compact-height boundary Abel block is bounded independently of its
terminal cutoff by one start power. The coefficient is still allowed to depend
on the fixed abscissa b; uniformization over a compact b-interval is separate.
-/

example
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b) :
    0 ≤ boundaryAbelCoefficient a b :=
  boundaryAbelCoefficient_nonneg a b ha hb hab

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T a b C : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hab : a < b) (hC : 0 ≤ C)
    (hscaled :
      ∀ X : ℕ, AHVRPNTSharpCutoff.scaledBoundaryNorm χ T a X ≤ C)
    (m N : ℕ) :
    ‖AHVRPNTFixedTailBoundaryAbelIdentity.boundaryAbelBlock χ T b m N‖ ≤
      C * boundaryAbelCoefficient a b *
        Real.rpow ((m + 2 : ℕ) : ℝ) (a - b) :=
  BOUNDARY_ABEL_BLOCK_NORM_LE_START_POWER
    χ T a b C ha hb hab hC hscaled m N

#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryDecay.boundaryAbelCoefficient_nonneg
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryDecay.BOUNDARY_ABEL_BLOCK_NORM_LE_START_POWER

end AHVRPNTFixedTailBoundaryDecayAudit
end LanglandsAssembly
