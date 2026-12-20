import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeNewtonCheck
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindContour
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandCounts
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05EulerCheck
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06FiniteCheck
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06ProbeCheck

/-!
# Joint check of the DAI pre-Lean extensions for WX-01 through WX-06

The six imports also pull in the WX-03 conductor tests through WX-01.
Keep this target separate from URHWXCheck, which the probe proofs use.
The selected applications retain their supplier hypotheses.
-/

namespace Secondgen.Admission.OddURH

#print axioms WX01.selected_euler_orders
#print axioms WX01.selected_place_orders
#print axioms WX01.selected_newton_orders
#print axioms WX02.Prefix.selected_shared_of_moments
#print axioms WX03.selected_orders_literal
#print axioms WX03.selected_orders_labels
#print axioms GrandReadout.selected_root_of_growth
#print axioms WX05.selected_root_of_euler
#print axioms WX06.selected_urh_iff_order_windows
#print axioms WX06.selected_urh_of_character_probes

end Secondgen.Admission.OddURH
