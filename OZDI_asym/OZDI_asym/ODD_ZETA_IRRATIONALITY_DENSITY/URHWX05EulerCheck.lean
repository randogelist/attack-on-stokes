import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Cauchy
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Check

/-!
# WX-05 PreLean checks for the Euler estimate

The new route supplies H-05 from the two matches and the disk limit.
The old entry point stays separate. WX-07 concerns these same readings.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}

theorem selected_root_of_euler
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (R : ResidualRealizations)
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J,
      bM m j * (fM (supplyOfEuler R) m j - aM (supplyOfEuler R) m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 h3 h4 (selected_readout_of_euler R) h6 h7

#check kernelSum_tendsto
#check kernel_limit
#check EulerMatch.GeometricJets
#check EulerMatch.germ_bound
#check EulerMatch.disk_error
#check EulerMatch.geometricJets
#check EulerMatch.removed_slope
#check EulerMatch.jump_uniform
#check EulerMatch.localComparison
#check trace_integral
#check EulerMatch.all_compact
#check EulerMatch.compact_recovery
#check Model.ofEuler
#check Realization
#check ResidualRealizations
#check supplyOfEuler
#check selected_readout_of_euler
#check selected_root_of_euler

#print axioms degree_ge_one
#print axioms degree_pos
#print axioms mesh_pos
#print axioms eta_pos
#print axioms degree_atTop
#print axioms degree_grows
#print axioms eta_tendsto
#print axioms mesh_ratio
#print axioms ratio_tendsto
#print axioms ratio_le
#print axioms mem_indices
#print axioms PoleGrid.mem_cell
#print axioms PoleGrid.bracket
#print axioms PoleGrid.scaled_tendsto
#print axioms PoleGrid.node_tendsto
#print axioms PoleGrid.eventually_inside
#print axioms PoleGrid.steps_eq
#print axioms PoleGrid.piece_integrable
#print axioms PoleGrid.steps_integrable
#print axioms PoleGrid.integral_steps

#print axioms PoleGrid.scaling_identity
#print axioms PoleGrid.integral_weight
#print axioms PoleGrid.cauchy_bound
#print axioms PoleGrid.steps_bound
#print axioms PoleGrid.steps_tendsto
#print axioms kernelSum_tendsto
#print axioms kernel_limit

#print axioms axis_mem
#print axioms right_side
#print axioms left_side
#print axioms IsSide.tendsto
#print axioms IsSide.sample
#print axioms IsSide.separation
#print axioms IsSide.away
#print axioms IsSide.punctured
#print axioms geometric_scale
#print axioms EulerMatch.scaled_error

#print axioms quotient_identity
#print axioms EulerMatch.factor_at
#print axioms EulerMatch.unit_limit
#print axioms EulerMatch.regular_limit
#print axioms EulerMatch.slope_error
#print axioms EulerMatch.removed_slope

#print axioms side_sub
#print axioms difference_re
#print axioms other_profile
#print axioms point_of_window
#print axioms EulerMatch.window_order
#print axioms EulerMatch.pole_remainder
#print axioms EulerMatch.jump_remainder
#print axioms EulerMatch.jump_local
#print axioms EulerMatch.jump_uniform

#print axioms active_length
#print axioms fits_some_window
#print axioms oddTest_fits
#print axioms weighted_bound
#print axioms weighted_tendsto
#print axioms sampledPoles_eq
#print axioms difference_eq
#print axioms EulerMatch.windowComparison
#print axioms EulerMatch.localComparison
#print axioms EulerMatch.recover
#print axioms trace_integral
#print axioms EulerMatch.trace_limit
#print axioms Model.ofJets

#print axioms halfPlane_ne
#print axioms halfPlane_pos
#print axioms halfPlane_diff
#print axioms disk_ne
#print axioms disk_lt
#print axioms disk_diff
#print axioms halfPlane_disk
#print axioms decay_pos
#print axioms decay_tendsto
#print axioms PrimeData.germ_diff
#print axioms PrimeData.approx_diff
#print axioms PrimeData.log_norm
#print axioms PrimeData.tail_term
#print axioms PrimeData.tail_sum
#print axioms EulerMatch.diskValue_diff
#print axioms EulerMatch.mass_summable
#print axioms EulerMatch.germ_bound

#print axioms DiskTaylor.term_sub
#print axioms DiskTaylor.term_bound
#print axioms DiskTaylor.cutoff_cost
#print axioms DiskTaylor.remainder
#print axioms EulerMatch.coefficient_error
#print axioms EulerMatch.disk_error

#print axioms EulerMatch.local_values
#print axioms EulerMatch.geometricJets
#print axioms EulerMatch.all_compact
#print axioms EulerMatch.compact_recovery
#print axioms Model.ofEuler
#print axioms Realization.model
#print axioms supplyOfEuler
#print axioms selected_readout_of_euler
#print axioms selected_root_of_euler

end Secondgen.Admission.OddURH.WX05

end
