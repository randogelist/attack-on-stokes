import LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTOnlyCompletionBridgeClosureAudit

open AHVRPNTSharpCutoff
open AHVRPNTOnlyGRHCore
open AHVRPNTOnlyCompletionBridgeClosure
open PoissonLelong

/-!
# AHVRPNT-only completion bridge audit

This audit checks that the fixed anchor and the primitive completion bridge are
theorem-constructed from Mathlib's ordinary Euler-product nonvanishing and the
primitive functional equation.

No RH, GRH, PLSI-conservation, HVR, AHVR-resolvent, or Ramanujan inhabitant is
introduced.  The remaining analytic frontier is the four-field
`ReducedGRHAnalyticClosure`.
-/

/-- Fixed principal anchor. -/
example : entireRiemannXi 2 ≠ 0 :=
  entireRiemannXi_two_ne_zero

/-- Fixed arbitrary-character anchor. -/
example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    completion χ 2 ≠ 0 :=
  completion_two_ne_zero χ

/-- Primitive strip L-zero readout is unconditional. -/
example
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}
    (hχ : χ.IsPrimitive)
    (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) :
    completion χ s = 0 :=
  completion_eq_zero_of_LFunction_eq_zero hχ h0 h1 hz

/-- Primitive completion reflection is unconditional. -/
example
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (s : ℂ)
    (hz : completion χ s = 0) :
    completion χ⁻¹ (1 - s) = 0 :=
  completion_reflected_zero χ hχ s hz

/-- The completion bridge is an actual definition, not an axiom. -/
example : PrimitiveCompletionBridge :=
  primitiveCompletionBridge

/-- A reduced four-field analytic closure fills the old anchor automatically. -/
example (A : ReducedGRHAnalyticClosure) : GRHAnalyticClosure :=
  A.toGRHAnalyticClosure

/-- Four analytic targets suffice for primitive Dirichlet GRH from AHVRPNT. -/
example (h : FourAnalyticTargets) : PrimitiveDirichletGRH :=
  AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_FOUR_TARGETS h

#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.entireRiemannXi_eq_completedRiemannZeta
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.entireRiemannXi_two_ne_zero
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.completedLFunction_two_ne_zero
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.completion_two_ne_zero
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.entireRiemannXi_one_sub
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.completion_one_sub_nonprincipal
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.completion_eq_zero_of_LFunction_eq_zero
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.completion_reflected_zero
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.primitiveCompletionBridge
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.ReducedGRHAnalyticClosure.toGRHAnalyticClosure
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_FOUR_ANALYTIC_TARGETS
#print axioms LanglandsAssembly.AHVRPNTOnlyCompletionBridgeClosure.AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_FOUR_TARGETS
#print axioms LanglandsAssembly.AHVRPNTSharpCutoff.ahvrpntUnconditional

end AHVRPNTOnlyCompletionBridgeClosureAudit
end LanglandsAssembly
