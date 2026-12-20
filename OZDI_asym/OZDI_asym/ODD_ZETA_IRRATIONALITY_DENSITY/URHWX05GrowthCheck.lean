import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Growth
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Twist
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05EulerCheck

/-!
# WX-05. PreLean checks for the growth route

The older checks stay independently addressable. All commands below
are source probes for this extension.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open scoped Topology

open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}

theorem selected_root_of_growth
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (G : ResidualGrowth)
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J,
      bM m j * (fM (supplyOfGrowth G) m j - aM (supplyOfGrowth G) m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 h3 h4 (selected_readout_of_growth G) h6 h7

#check Completion.equation_global
#check Completion.extract_disk
#check Completion.partner_order
#check LogDisk.oscillation
#check Completion.disk_error
#check Completion.CircleGrowth
#check Completion.growth_of_log
#check Completion.growth_of_power
#check Completion.diskLimit_of_growth
#check Completion.all_radii
#check FullFormula
#check Completion.formula_iff
#check Completion.diskLimit_of_signed
#check Completion.twist_no_diskLimit
#check Realization.ofGrowth
#check GrowthData
#check ResidualGrowth
#check selected_readout_of_growth
#check selected_h7_iff
#check selected_root_of_growth

#print axioms mirror_twice
#print axioms mirror_sub
#print axioms mirror_dist
#print axioms reflected_deriv
#print axioms reflected_diff
#print axioms Completion.diff
#print axioms Completion.equation_global
#print axioms Completion.logDeriv_mirror
#print axioms Completion.partner_twice
#print axioms Completion.mem_disk
#print axioms Completion.partner_mem

#print axioms extract_one
#print axioms rootProduct_diff
#print axioms rootProduct_ne
#print axioms Completion.order_eq
#print axioms Completion.extract_roots
#print axioms Completion.extract_disk

#print axioms poleTerm_re
#print axioms rootProduct_logDeriv
#print axioms Completion.partner_order
#print axioms Completion.partner_term
#print axioms Completion.remainder_mirror
#print axioms Completion.remainder_anchor
#print axioms Completion.remainder_eq

#print axioms LogDisk.log_primitive
#print axioms LogDisk.derivative_bound
#print axioms LogDisk.oscillation

#print axioms shifted_logDeriv
#print axioms normalized_bound
#print axioms Completion.product_compare
#print axioms Completion.quotient_bound
#print axioms Completion.remainder_change

#print axioms real_part_le_change
#print axioms Completion.disk_error
#print axioms Completion.disk_convergence
#print axioms Completion.diskLimit_of_growth

#print axioms Completion.growth_of_majorant
#print axioms Completion.growth_of_log
#print axioms Completion.growth_of_power
#print axioms Completion.full_hasSum
#print axioms Completion.full_unique

#print axioms Completion.disk_atTop
#print axioms Completion.all_radii
#print axioms Completion.order_sum_iff
#print axioms Completion.formula_iff
#print axioms Completion.formula_of_growth

#print axioms FullFormula.finite_order
#print axioms FullFormula.weights_mul
#print axioms FullFormula.full_mul
#print axioms FullFormula.of_const
#print axioms FullFormula.mul
#print axioms FullFormula.product
#print axioms FullFormula.cancel
#print axioms Completion.diskLimit_of_signed

#print axioms quadraticUnit
#print axioms quadraticUnit_ne
#print axioms quadraticUnit_diff
#print axioms quadraticUnit_mirror
#print axioms quadraticUnit_log
#print axioms Completion.twist
#print axioms Completion.twist_full
#print axioms Completion.twist_no_diskLimit
#print axioms Completion.twist_no_growth

#print axioms Realization.ofGrowth
#print axioms GrowthData.realization
#print axioms ResidualGrowth
#print axioms supplyOfGrowth
#print axioms selected_readout_of_growth
#print axioms Model.full_eq
#print axioms Model.arithmetic_eq
#print axioms selected_readings_eq
#print axioms selected_h7_iff
#print axioms selected_root_of_growth

end Secondgen.Admission.OddURH.WX05

end
