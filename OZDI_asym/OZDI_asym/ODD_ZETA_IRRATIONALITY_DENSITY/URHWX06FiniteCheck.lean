import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Orders
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Products

/-!
# WX-06 finite tests. Opt-in PreLean checks

Inspect the arguments as well as the axiom lists. In particular the
arithmetic inequalities on the selected family are still inputs.
-/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.WX06

#check rootCount
#check movingCount
#check WindowTest
#check Persistent
#check UnitMatch
#check energy_iff_product
#check line_of_movingCount
#check selected_budget_iff_windows
#check selected_root_of_movingCount
#check GrandImage.of_windows
#check selected_root_shared_image
#check selected_root_of_residual_windows
#check line_iff_euler_windows
#check energy_iff_euler_windows
#check selected_urh_iff_euler_split
#check selected_urh_iff_euler_windows
#check selected_urh_iff_order_windows

#print axioms rootCount_mono
#print axioms windowTest_of_growing
#print axioms windowTest_of_moving
#print axioms persistent_pair
#print axioms axis_of_windowTest
#print axioms line_of_windowTest
#print axioms persistent_of_local
#print axioms persistent_of_windows
#print axioms count_eventually_zero
#print axioms line_iff_windowTest
#print axioms budget_iff_windowTest
#print axioms subexponential_logarithmicTaylor_of_disk_nonzero
#print axioms sparseEnergy_iff_disk_nonzero
#print axioms primeCayley_right
#print axioms UnitMatch.energy_iff_line
#print axioms UnitMatch.energy_iff_windowTest
#print axioms UnitMatch.diskMatch
#print axioms energy_iff_product
#print axioms line_of_movingCount
#print axioms selected_budget_iff_windows
#print axioms selected_root_of_movingCount
#print axioms GrandImage.of_windows
#print axioms selected_root_shared_image
#print axioms selected_root_of_residual_windows
#print axioms root_error_on_disk
#print axioms count_zero_of_germ
#print axioms persistent_of_germ
#print axioms line_iff_germ_windows
#print axioms line_iff_euler_windows
#print axioms budget_iff_euler_windows
#print axioms energy_iff_euler_windows
#print axioms selected_line_iff_euler_windows
#print axioms selected_urh_iff_euler_split
#print axioms selected_urh_iff_euler_windows
#print axioms motivic_of_orders
#print axioms selected_urh_iff_order_windows

end Secondgen.Admission.OddURH.WX06
