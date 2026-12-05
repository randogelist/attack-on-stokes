import LanglandsAssembly.AHVRPNTFixedTailBoundaryBlockBound

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryBlockBoundAudit

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailBoundaryBlockBound

/-!
# Actual boundary block audit

This audit checks the uniform coefficient bound and its instantiation on the
literal compact-height boundary L1 sequence. No FixedTailTarget inhabitant is
asserted here.
-/

example
    (b0 b : ℝ) (hb0 : 0 < b0) (hb : b0 ≤ b) :
    polynomialAbelCoefficient (b0 / 2) b ≤
      3 * (2 : ℝ) ^ (b0 / 2) + 2 :=
  POLYNOMIAL_ABEL_HALF_COEFFICIENT_LE b0 b hb0 hb

example
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b0 C : ℝ)
    (hb0 : 0 < b0) (hC : 0 ≤ C)
    (hscaled :
      ∀ X : ℕ,
        scaledBoundaryNorm χ T (b0 / 2) X ≤ C)
    (b : ℝ) (hb : b0 ≤ b)
    (m N : ℕ) :
    ‖boundaryAbelBlock χ T b m N‖ ≤
      C * (3 * (2 : ℝ) ^ (b0 / 2) + 2) *
        tailRate b0 (m + 1) :=
  BOUNDARY_ABEL_BLOCK_FIXED_TAIL_BOUND
    χ T b0 C hb0 hC hscaled b hb m N

#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryBlockBound.FIXED_TAIL_HALF_COEFFICIENT_LE
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryBlockBound.POLYNOMIAL_ABEL_HALF_COEFFICIENT_LE
#print axioms LanglandsAssembly.AHVRPNTFixedTailBoundaryBlockBound.BOUNDARY_ABEL_BLOCK_FIXED_TAIL_BOUND

end AHVRPNTFixedTailBoundaryBlockBoundAudit
end LanglandsAssembly
