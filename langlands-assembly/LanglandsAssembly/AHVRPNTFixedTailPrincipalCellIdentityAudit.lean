import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellIdentity

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFixedTailPrincipalCellIdentityAudit

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailArithmeticIdentity
open AHVRPNTFixedTailPrincipalCellIdentity

/-!
# Principal-cell kernel audit

The audit keeps the distinction between exact factorization and asymptotic
control.  No bound on the real r-power difference is asserted here.
-/

example (u b t : ℝ) (hu : 0 < u) :
    (u : ℂ) ^ (-(point b t)) =
      ((u ^ (-b) : ℝ) : ℂ) *
        (u : ℂ) ^ (-(criticalPoint t)) :=
  cpow_point_factor u b t hu

example (u t : ℝ) (hu : 0 < u) :
    ‖(u : ℂ) ^ (-(criticalPoint t))‖ =
      u ^ (-(1 / 2 : ℝ)) :=
  norm_cpow_neg_criticalPoint u t hu

example (b t : ℝ) (N : ℕ) (u : ℝ) (hu : 0 < u) :
    ‖principalCellKernel b t N u‖ =
      u ^ (-(1 / 2 : ℝ)) *
        |u ^ (-b) - Real.rpow ((N + 1 : ℕ) : ℝ) (-b)| :=
  norm_principalCellKernel b t N u hu

example (b t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    principalCellError b t N =
      ∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ),
        principalCellKernel b t N u :=
  principalCellError_eq_integral_kernel b t N hN

example (b t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ‖principalCellError b t N‖ ≤
      ∫ u in (N : ℝ)..((N + 1 : ℕ) : ℝ),
        u ^ (-(1 / 2 : ℝ)) *
          |u ^ (-b) - Real.rpow ((N + 1 : ℕ) : ℝ) (-b)| :=
  norm_principalCellError_le_real_kernel b t N hN

#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellIdentity.cpow_point_factor
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellIdentity.norm_cpow_neg_criticalPoint
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellIdentity.principalCellKernel_eq
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellIdentity.principalCellError_eq_integral_kernel
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellIdentity.norm_principalCellError_le_real_kernel

end AHVRPNTFixedTailPrincipalCellIdentityAudit
end LanglandsAssembly
