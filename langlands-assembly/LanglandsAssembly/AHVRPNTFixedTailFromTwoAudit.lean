import LanglandsAssembly.AHVRPNTFixedTailFromTwo

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFixedTailFromTwoAudit

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailFromTwo

/-!
# Eventual fixed-tail interface audit

The new provider is a theorem for every character. It has no field at X=0 or
X=1, and those cutoffs are not needed to derive FixedAbscissaCauchy.

This audit therefore distinguishes:
* the old all-cutoff FixedAbscissaTailControl, which is not asserted here;
* the exact eventual provider FixedAbscissaTailControlFromTwo, which is native;
* the downstream FixedAbscissaCauchy property, which follows from the eventual
  provider and SubpolynomialCancellation.
-/

example {q : ℕ} (χ : DirichletCharacter ℂ q) :
    FixedAbscissaTailControlFromTwo χ :=
  nativeFixedAbscissaTailControlFromTwo χ

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : SubpolynomialCancellation χ) :
    FixedAbscissaCauchy χ :=
  SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_FROM_TWO
    χ (nativeFixedAbscissaTailControlFromTwo χ) h

example : FixedTailFromTwoTarget :=
  FIXED_TAIL_FROM_TWO_TARGET_NATIVE

#print axioms LanglandsAssembly.AHVRPNTFixedTailFromTwo.nativeFixedAbscissaTailControlFromTwo
#print axioms LanglandsAssembly.AHVRPNTFixedTailFromTwo.SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_FROM_TWO
#print axioms LanglandsAssembly.AHVRPNTFixedTailFromTwo.FIXED_TAIL_FROM_TWO_TARGET_NATIVE
#print axioms LanglandsAssembly.AHVRPNTFixedTailMainRange.FIXED_RESPONSE_LOCAL_L1_TAIL_LE_TAIL_RATE_OF_TWO_LE

end AHVRPNTFixedTailFromTwoAudit
end LanglandsAssembly
