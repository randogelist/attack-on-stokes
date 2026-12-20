import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Right
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05GrowthCheck

/-!
# WX-05. PreLean checks for the right-half-plane construction

The check target includes the earlier stages. The selected root
retains the same sparse estimate for the actual limiting readings.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open scoped Topology

open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}

theorem selected_root_of_right
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (R : ResidualRight)
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J,
      bM m j * (fM (supplyOfRight R) m j - aM (supplyOfRight R) m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 h3 h4 (selected_readout_of_right R) h6 h7

#check fill_equal_order
#check RightData
#check RightData.completion
#check RightData.omega_norm
#check RightData.log_bound
#check RightData.in_band
#check RightData.growth
#check Controlled.gammaR
#check GammaData.controlled
#check BandGrowth.rational
#check OnBoundary.paired_order
#check StandardData
#check StandardData.corrected_samples
#check StandardData.circle
#check RightInput
#check RightData.toGrowth
#check ResidualRight
#check selected_readout_of_right
#check selected_reflection_of_samples
#check selected_root_of_right

#print axioms fill_germ
#print axioms fill_regular
#print axioms fill_equal_order

#print axioms polynomial_high
#print axioms RightData.den_analytic
#print axioms RightData.den_ne
#print axioms RightData.den_finite
#print axioms RightData.den_high
#print axioms RightData.boundary
#print axioms RightData.right_analytic
#print axioms RightData.right_eq
#print axioms RightData.right_ne

#print axioms mirror_diff_at
#print axioms SampleEquation
#print axioms StripMatch.equation_of_samples
#print axioms StripMatch.reflect_of_samples
#print axioms RightData.Samples
#print axioms RightData.strip_eq
#print axioms RightData.stripMatch
#print axioms RightData.overlap
#print axioms RightData.omega_norm
#print axioms RightData.omega_ne

#print axioms RightData.glue
#print axioms RightData.glue_right
#print axioms RightData.glue_left
#print axioms RightData.glue_diff
#print axioms RightData.glue_inside
#print axioms RightData.glueMatch
#print axioms RightData.completion
#print axioms RightData.mirror_norm

#print axioms PrimeData.mass_bound
#print axioms RightData.total_nonneg
#print axioms RightData.log_bound
#print axioms RightData.euler_bound
#print axioms RightData.exterior
#print axioms RightData.edge

#print axioms weight_mirror
#print axioms weight_lower
#print axioms weight_one
#print axioms closure_band
#print axioms RightData.band_bound
#print axioms RightData.edge_weight

#print axioms BandBound.maximum
#print axioms band_polynomial
#print axioms RightData.in_band

#print axioms radius_bounds
#print axioms weight_exp
#print axioms RightData.right_circle
#print axioms RightData.circle_bound
#print axioms RightData.growth

#print axioms outer_re
#print axioms outer_log
#print axioms scaled_log
#print axioms Controlled.of_le
#print axioms Controlled.mul
#print axioms Controlled.constant
#print axioms Controlled.linear
#print axioms Controlled.product
#print axioms Controlled.integer

#print axioms Controlled.linear_product
#print axioms Controlled.polynomial
#print axioms Controlled.product_lower
#print axioms Controlled.reciprocal
#print axioms RightData.outer_of_factor

#print axioms gamma_integral_bound
#print axioms gamma_real_bound
#print axioms gammaR_bound
#print axioms power_control
#print axioms Controlled.gammaR

#print axioms Controlled.conductor
#print axioms gammaR_diff
#print axioms GammaData.factor
#print axioms GammaData.shift_pos
#print axioms GammaData.factor_ne
#print axioms GammaData.factor_analytic
#print axioms GammaData.controlled
#print axioms EulerMatch.withGamma

#print axioms BandGrowth.eventually_eq
#print axioms BandGrowth.mul
#print axioms BandGrowth.constant
#print axioms BandGrowth.linear
#print axioms BandGrowth.inverse_linear
#print axioms BandGrowth.roots
#print axioms BandGrowth.rational

#print axioms mate_eval
#print axioms paired_mirror
#print axioms OnBoundary.ne
#print axioms OnBoundary.mate_ne
#print axioms OnBoundary.paired_roots
#print axioms OnBoundary.paired_order
#print axioms OnBoundary.high

#print axioms StandardData.P
#print axioms StandardData.arch
#print axioms StandardData.data
#print axioms StandardData.Λ
#print axioms StandardData.correction
#print axioms StandardData.symmetry
#print axioms StandardData.raw_eq
#print axioms StandardData.corrected_samples
#print axioms StandardData.corrected_band
#print axioms StandardData.outer
#print axioms StandardData.circle

#print axioms RightData.toGrowth
#print axioms RightInput.toGrowth
#print axioms ResidualRight
#print axioms supplyOfRight
#print axioms selected_readout_of_right
#print axioms selected_reflection_of_samples
#print axioms selected_root_of_right

end Secondgen.Admission.OddURH.WX05

end
