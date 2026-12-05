import LanglandsAssembly.AHVRPNTFixedTailKernel

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFixedTailKernelAudit

open AHVRPNTFixedTailKernel

/-!
# Fixed-tail scalar kernel audit

No arithmetic endpoint is asserted here. The audit checks only the real
telescoping kernel and its frozen exponent specialization.
-/

example
    (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a < b) (hx : 1 ≤ x) :
    fixedTailKernel a b x ≤
      fixedTailCoefficient a b *
        (x ^ (a - b) - (x + 1) ^ (a - b)) :=
  FIXED_TAIL_KERNEL_STEP a b x ha hb hab hx

example
    (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a < b) (hx : 1 ≤ x) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      fixedTailKernel a b (x + j)) ≤
      fixedTailCoefficient a b * x ^ (a - b) :=
  FIXED_TAIL_KERNEL_SUM_LE_START a b x ha hb hab hx N

example
    (b0 b x : ℝ) (hb0 : 0 < b0) (hb : b0 ≤ b)
    (hx : 1 ≤ x) :
    x ^ (b0 / 2 - b) ≤ x ^ (-(b0 / 2)) :=
  FIXED_TAIL_START_POWER_LE_TARGET b0 b x hb0 hb hx

#print axioms LanglandsAssembly.AHVRPNTFixedTailKernel.FIXED_TAIL_KERNEL_STEP
#print axioms LanglandsAssembly.AHVRPNTFixedTailKernel.FIXED_TAIL_KERNEL_SUM_BOUND
#print axioms LanglandsAssembly.AHVRPNTFixedTailKernel.FIXED_TAIL_KERNEL_SUM_LE_START
#print axioms LanglandsAssembly.AHVRPNTFixedTailKernel.FIXED_TAIL_START_POWER_LE_TARGET

end AHVRPNTFixedTailKernelAudit
end LanglandsAssembly
