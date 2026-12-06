import Frontdoor

/-!
# Native FRONTDOOR endpoint and assumption work check

Run only on the assigned native E workers. These diagnostics record the
actual exported theorem types and transitive axiom dependencies. They do
not represent provider final certification or database admission.
-/

#check NumberTheory.Frontdoor.frontdoor_native
#check NumberTheory.Frontdoor.frontdoor_of_project_axioms
#check NumberTheory.Frontdoor.native_hausdorffMeasure_critical

#print axioms NumberTheory.Frontdoor.frontdoor_native
#print axioms NumberTheory.Frontdoor.frontdoor_of_project_axioms
#print axioms NumberTheory.Frontdoor.native_hausdorffMeasure_critical
#print axioms NumberTheory.Frontdoor.family_location_irrational_of_variable_tail
#print axioms NumberTheory.Frontdoor.topologyCertificate_of_variable_tail
#print axioms NumberTheory.Frontdoor.concrete_scale_product_limit
