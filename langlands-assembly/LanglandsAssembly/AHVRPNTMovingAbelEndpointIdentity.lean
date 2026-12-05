import LanglandsAssembly.AHVRPNTFixedTailL1BlockIdentity
import LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelIdentity
import LanglandsAssembly.AHVRPNTMovingAbelScalarKernel

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTMovingAbelEndpointIdentity

open Finset
open AHVRPNTSharpCutoff
open AHVRPNTFixedTailKernel
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedResponseL1
open AHVRPNTFixedTailPrincipalErrorL1
open AHVRPNTFixedTailL1BlockIdentity

/-- The literal critical boundary sum at cutoff one is zero. -/
theorem BOUNDARY_SUM_ONE_EQ_ZERO
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (t : ℝ) :
    boundarySum χ 1 t = 0 := by
  unfold boundarySum correctedPrimeSum primeSum
  simp [twistCoeff]

/-- Consequently the successor-indexed boundary L1 sequence starts at zero. -/
theorem BOUNDARY_L1_ZERO
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) :
    boundaryL1 χ T 0 = 0 := by
  rw [Lp.ext_iff]
  filter_upwards
    [(boundaryIntegrable χ T 0).coeFn_toL1]
    with t ht
  rw [ht]
  simp [BOUNDARY_SUM_ONE_EQ_ZERO]

/--
Exact endpoint solve for the moving-Abel problem.

For N>=1, the weighted terminal boundary vector is equal to the difference
between the cutoff-one and cutoff-(N+1) fixed responses, plus the principal
error block, minus the weighted prefix boundary kernel.
-/
theorem MOVING_ABEL_ENDPOINT_IDENTITY
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (hb : 0 < b)
    (N : ℕ) (hN : 1 ≤ N) :
    boundaryWeight b (N - 1) •
        boundaryL1 χ T N =
      fixedResponseL1 χ T b hb 0 -
        fixedResponseL1 χ T b hb N +
        principalErrorBlock χ T b hb 0 N -
        ∑ i ∈ range (N - 1),
          fixedTailStep b ((i + 2 : ℕ) : ℝ) •
            boundaryL1 χ T (i + 1) := by
  have hBlock :=
    FIXED_RESPONSE_L1_BLOCK_IDENTITY
      χ T b hb 0 N
  have hAbel :=
    boundaryAbelBlock_by_parts
      χ T b 0 N
  have hAbel' :
      boundaryAbelBlock χ T b 0 N =
        boundaryWeight b (N - 1) •
          boundaryL1 χ T N +
        ∑ i ∈ range (N - 1),
          fixedTailStep b ((i + 2 : ℕ) : ℝ) •
            boundaryL1 χ T (i + 1) := by
    simpa [BOUNDARY_L1_ZERO χ T] using hAbel
  have hBlock' :
      boundaryAbelBlock χ T b 0 N =
        fixedResponseL1 χ T b hb 0 -
          fixedResponseL1 χ T b hb N +
          principalErrorBlock χ T b hb 0 N := by
    calc
      boundaryAbelBlock χ T b 0 N
          =
        -(-boundaryAbelBlock χ T b 0 N +
            principalErrorBlock χ T b hb 0 N) +
          principalErrorBlock χ T b hb 0 N := by abel
      _ =
        -(fixedResponseL1 χ T b hb N -
            fixedResponseL1 χ T b hb 0) +
          principalErrorBlock χ T b hb 0 N := by
            rw [← hBlock]
      _ =
        fixedResponseL1 χ T b hb 0 -
          fixedResponseL1 χ T b hb N +
          principalErrorBlock χ T b hb 0 N := by abel
  rw [hAbel'] at hBlock'
  calc
    boundaryWeight b (N - 1) • boundaryL1 χ T N
        =
      (boundaryWeight b (N - 1) • boundaryL1 χ T N +
        ∑ i ∈ range (N - 1),
          fixedTailStep b ((i + 2 : ℕ) : ℝ) •
            boundaryL1 χ T (i + 1)) -
        ∑ i ∈ range (N - 1),
          fixedTailStep b ((i + 2 : ℕ) : ℝ) •
            boundaryL1 χ T (i + 1) := by abel
    _ =
      (fixedResponseL1 χ T b hb 0 -
        fixedResponseL1 χ T b hb N +
        principalErrorBlock χ T b hb 0 N) -
        ∑ i ∈ range (N - 1),
          fixedTailStep b ((i + 2 : ℕ) : ℝ) •
            boundaryL1 χ T (i + 1) := by
          rw [hBlock']
    _ = _ := by abel

#print axioms BOUNDARY_SUM_ONE_EQ_ZERO
#print axioms BOUNDARY_L1_ZERO
#print axioms MOVING_ABEL_ENDPOINT_IDENTITY

end AHVRPNTMovingAbelEndpointIdentity
end LanglandsAssembly
