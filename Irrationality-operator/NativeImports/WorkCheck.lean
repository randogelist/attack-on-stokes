import NativeImports

/-!
# Native import-link work check

This checks the stable facade rather than an internal FRONTDOOR module path.
Run only on an assigned native E worker. A successful result is a native work
check, not provider final certification or database admission.
-/

#check NumberTheory.NativeImports.FRONTDOOR
#check NumberTheory.NativeImports.FRONTDOOR_CRITICAL_MEASURE

#print axioms NumberTheory.NativeImports.FRONTDOOR
#print axioms NumberTheory.NativeImports.FRONTDOOR_CRITICAL_MEASURE
