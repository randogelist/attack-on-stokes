import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Estimates
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Descent

/-!
O02 has two distinct uses here. The direct substitution at the URH
receiver needs only O01 and a cofinal zero law. The arithmetic result
is studied separately in Estimates with its own named hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open SplitPNT Infrastructure TheEndOfRH TheEndOfRH.RHAxioms LanglandsAssembly

/-- Replace O02 at its sole use. The other five frozen premises
are unchanged. The separate arithmetic O02 implication stays open. -/
theorem URH_of_galois_grh_direct {T : Tower} (data : TowerBackground T)
    (grh : GALOIS_DEDEKIND_RH)
    (g : GrandData selectedFamilies.grand)
    (h : Sector selectedFamilies.hecke selectedFamilies.grand)
    (f : Sector selectedFamilies.finiteHecke selectedFamilies.grand)
    (m : Sector selectedFamilies.motivic selectedFamilies.grand) :
    UNIVERSAL_RH selectedUniversal :=
  universal_of_galois_grh selectedFamilies data grh g h f m

#print axioms cofinalLaw_of_grh
#print axioms cofinalLaw_of_O02
#print axioms stripLaw_of_cofinal
#print axioms grh_iff_continuations_and_cofinal
#print axioms literal_of_cofinal
#print axioms literal_of_galois_grh
#print axioms universal_of_galois_grh
#print axioms splitRow_norm_le
#print axioms degree_one_of_atNorm
#print axioms field_split_at_prime
#print axioms field_split_prime_match
#print axioms prime_match_riesz
#print axioms splitRow_log
#print axioms fieldLambda_nonneg
#print axioms riesz_mono
#print axioms split_le_field
#print axioms fieldFourth_of_fourth
#print axioms paired_le_field
#print axioms riesz_discard
#print axioms fourth_of_fieldFourth
#print axioms fourth_iff_fieldFourth
#print axioms fieldError_one
#print axioms field_prefix
#print axioms field_prefix_total
#print axioms field_riesz_exact
#print axioms fieldFourth_of_mean
#print axioms fourth_of_mean
#print axioms fourth_iff_mean
#print axioms fieldFourth_iff_mean
#print axioms lower_iff_fourth
#print axioms reciprocal_kernel_le
#print axioms mass_le_first_pole
#print axioms reciprocal_mass_summable
#print axioms reciprocal_mass_of_expansion
#print axioms field_reciprocal_mass
#print axioms field_root_line
#print axioms archTerm_le_log
#print axioms archTerm_le
#print axioms pairedKernel_bound
#print axioms fieldRow_im_zero
#print axioms phase_nonneg
#print axioms log_term_nonneg
#print axioms zeta_product
#print axioms continuation_boundary
#print axioms field_cleared_one
#print axioms boundary_free
#print axioms sample_coe
#print axioms prime_slope_sum
#print axioms adjacent_prime_sum
#print axioms adjacent_slope
#print axioms adjacent_zero_sum
#print axioms zeroTerm_bound
#print axioms zero_series
#print axioms arch_sum
#print axioms square_root_field
#print axioms fieldFourth_mono
#print axioms gamma_diff
#print axioms gamma_slope_step
#print axioms factor_slope
#print axioms arch_difference
#print axioms paired_sample
#print axioms continuous_zero_of_moments
#print axioms tent_cont
#print axioms paired_zero
#print axioms paired_nonneg
#print axioms tent_nonneg
#print axioms tent_sum
#print axioms tent_majorant
#print axioms tent_moment
#print axioms prime_compact_cont
#print axioms prime_compact_moment
#print axioms compact_recovery
#print axioms formula_real
#print axioms formula_of_moments
#print axioms root_countable
#print axioms compactZero_linear
#print axioms compactZero_bound
#print axioms paired_continuous
#print axioms compactZero_single
#print axioms compactZero_cont
#print axioms compactZero_interchange
#print axioms compact_spectral_eq
#print axioms moments_of_kernels
#print axioms O02_of_field_riesz
#print axioms O02_iff_field_riesz
#print axioms O02_iff_mean_levels
#print axioms lower_iff_prefix
#print axioms lower_of_effective
#print axioms O02_of_grh_and_riesz
#print axioms O02_iff_grh_via_riesz
#print axioms fieldFourth_of_formula
#print axioms lower_of_formulas
#print axioms O02_of_cofinal_formulas
#print axioms formulaData_of_samples
#print axioms O02_of_cofinal_samples
#print axioms order_of_hecke
#print axioms O02_of_cofinal_hecke
#print axioms O02_of_cofinal_kernels
#print axioms URH_of_field_riesz
#print axioms URH_of_grh_and_riesz
#print axioms URH_of_cofinal_formulas
#print axioms URH_of_galois_grh_direct

end Secondgen.Admission.OddURH.O02Riesz

end
