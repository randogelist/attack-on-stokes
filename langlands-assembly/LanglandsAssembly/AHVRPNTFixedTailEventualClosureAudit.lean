import LanglandsAssembly.AHVRPNTFixedTailEventualClosure

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFixedTailEventualClosureAudit

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailEventualClosure

/-!
# Eventual fixed-tail closure audit

The selected theoremic provider has no arithmetic or RH-level field.  The old
all-cutoff fixed-tail target is intentionally not asserted; only the eventual
form actually consumed by FixedAbscissaCauchy is used.
-/

example {q : ℕ} (χ : DirichletCharacter ℂ q) :
    EventualFixedAbscissaTailControl χ :=
  nativeEventualFixedAbscissaTailControl χ

example {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : SubpolynomialCancellation χ) :
    FixedAbscissaCauchy χ :=
  SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_NATIVE χ h

#print axioms LanglandsAssembly.AHVRPNTFixedTailEventualClosure.nativeEventualFixedAbscissaTailControl
#print axioms LanglandsAssembly.AHVRPNTFixedTailEventualClosure.SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_EVENTUAL
#print axioms LanglandsAssembly.AHVRPNTFixedTailEventualClosure.SUBPOLYNOMIAL_SUM_TO_FIXED_ABSCISSA_CAUCHY_NATIVE

end AHVRPNTFixedTailEventualClosureAudit
end LanglandsAssembly
