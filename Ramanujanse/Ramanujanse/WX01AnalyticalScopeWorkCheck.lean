import Ramanujanse.Spine.WX01AnalyticalScope

open Ramanujanse RamanujansPackage MethbokeAddon.EhrenfestObstruction

#check (WX01_AN_EXCLUSION_NORMAL_FORM :
  ∀ F : RSFamily, AnalyticalExclusion F ↔
    (¬ RAMANUJAN_1_4 F ∨ StoppedCommutatorBound 1))
#check @WX01_AN_CLASS_SCOPE_IFF
#check @WX01_AN_CLASS_SCOPE_COLLAPSE
#check @WX01_AN_DIAGNOSTIC_NONEMPTY
#check (WX01_AN_DIAGNOSTIC_RAMANUJAN :
  RAMANUJAN_1_4 wx01DiagnosticFamily)
#check @WX01_AN_DIAGNOSTIC_ZERO_DEFECT
#check (WX01_AN_UNIVERSAL_IFF_UNIT_STOPPED :
  (∀ F : RSFamily, AnalyticalExclusion F) ↔ StoppedCommutatorBound 1)
#check @WX01_AN_UNDER_UNIT_REGULARITY
#check (WX01_AN_UNIVERSAL_REFUTES_UNIT_REGULARITY :
  (∀ F : RSFamily, AnalyticalExclusion F) → ¬ NSE_B 1)

#print axioms WX01_AN_EXCLUSION_NORMAL_FORM
#print axioms WX01_AN_CLASS_SCOPE_IFF
#print axioms WX01_AN_CLASS_SCOPE_COLLAPSE
#print axioms WX01_AN_DIAGNOSTIC_RAMANUJAN
#print axioms WX01_AN_UNIVERSAL_IFF_UNIT_STOPPED
#print axioms WX01_AN_UNDER_UNIT_REGULARITY
#print axioms WX01_AN_UNIVERSAL_REFUTES_UNIT_REGULARITY
