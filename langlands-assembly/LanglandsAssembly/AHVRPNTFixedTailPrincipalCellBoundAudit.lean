import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellBound

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFixedTailPrincipalCellBoundAudit

open AHVRPNTFixedTailPrincipalCellIdentity
open AHVRPNTFixedTailPrincipalCellBound

/-!
# Principal-cell quantitative audit

The principal pole-subtraction discrepancy is now uniformly summable in height:
its bound is independent of t and decays like b*N^(-b-3/2).
-/

example
    (b : ℝ) (hb : 0 ≤ b)
    (N : ℕ) (hN : 1 ≤ N)
    (u : ℝ)
    (hu : u ∈ Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) :
    u ^ (-b) -
        Real.rpow ((N + 1 : ℕ) : ℝ) (-b) ≤
      b * Real.rpow (N : ℝ) (-b - 1) :=
  rpow_cell_difference_le b hb N hN u hu

example
    (b : ℝ) (hb : 0 ≤ b)
    (N : ℕ) (hN : 1 ≤ N)
    (u : ℝ)
    (hu : u ∈ Set.Icc (N : ℝ) ((N + 1 : ℕ) : ℝ)) :
    u ^ (-(1 / 2 : ℝ)) *
        |u ^ (-b) - Real.rpow ((N + 1 : ℕ) : ℝ) (-b)| ≤
      b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ)) :=
  real_principal_kernel_le b hb N hN u hu

example
    (b : ℝ) (hb : 0 ≤ b)
    (t : ℝ)
    (N : ℕ) (hN : 1 ≤ N) :
    ‖principalCellError b t N‖ ≤
      b * Real.rpow (N : ℝ) (-b - (3 / 2 : ℝ)) :=
  PRINCIPAL_CELL_ERROR_BOUND b hb t N hN

#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellBound.rpow_cell_difference_nonneg
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellBound.rpow_cell_difference_le
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellBound.real_principal_kernel_le
#print axioms LanglandsAssembly.AHVRPNTFixedTailPrincipalCellBound.PRINCIPAL_CELL_ERROR_BOUND

end AHVRPNTFixedTailPrincipalCellBoundAudit
end LanglandsAssembly
