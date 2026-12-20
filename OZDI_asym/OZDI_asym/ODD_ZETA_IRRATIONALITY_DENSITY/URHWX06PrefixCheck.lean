import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06PrefixImage
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXCheck

/-!
# WX-06 PreLean. The one-sided prefix test on the selected families

These declarations expose the remaining suppliers at the exact Grand
budget, the shared image and the joint conditional URH root.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology
open TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.PoissonLelongTopLevel

variable {S : AutomorphicData} {I : Set S.Datum} {P : PrimeCayleyContinuationInputs S}

theorem selected_grand_sparse_of_lower
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (test : ResidualProbes P I Lower) :
    ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1 :=
  (GrandImage.of_lower P image test).budget h4

theorem selected_urh_of_lower
    (C : DownwardProviders selectedFamilies)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (test : ResidualProbes P I Lower) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders C rhoG (GrandImage.of_lower P image test) orders

theorem selected_grand_sparse_of_weighted
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (test : ResidualProbes P I WeightedLower) :
    ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1 :=
  (GrandImage.of_weighted P image test).budget h4

/-- Apply the exact joint root from the B-tier register. -/
theorem selected_urh_of_prefix_data
    (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (liftL : ∀ L : selectedFamilies.hecke.Object, ∃ g : selectedFamilies.grand.Datum,
      Nonempty (WX01.GammaLift (selectedFamilies.hecke.value L) (G.data g)))
    (E : WX02.EulerRealization selectedFamilies.hecke)
    (M : WX03.MixedSupply selectedFamilies.finiteHecke)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (test : ResidualProbes P I Lower) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  selected_urh_shared_of_order_cases G liftL E M
    (GrandImage.of_lower P image test) orders

#check Lower
#check WeightedLower
#check prefixAverage_centered
#check lower_centered_iff
#check Lower.minus_abscissa
#check WeightedLower.minus_abscissa
#check prefix_sum
#check abel_shift
#check landau
#check rightBoundary
#check positive_ode_nonzero
#check prefix_germ
#check MellinMatch.nonzero_of_minus_abscissa
#check MellinMatch.nonzero_of_lower
#check ResidualProbes.lower_of_even
#check ResidualProbes.lower_of_span
#check ResidualProbes.lower_estimate
#check ResidualProbes.weighted_estimate
#check GrandImage.of_lower
#check GrandImage.of_weighted
#check selected_grand_sparse_of_lower
#check selected_grand_sparse_of_weighted
#check selected_urh_of_lower
#check selected_urh_of_prefix_data

#print axioms prefixPlus_nonneg
#print axioms prefixPlus_zero
#print axioms prefixMinus_zero
#print axioms prefix_split
#print axioms prefix_step
#print axioms Lower.minus_abscissa
#print axioms prefix_growth
#print axioms prefixPlus_abscissa
#print axioms abel_at
#print axioms shift_at
#print axioms abel_shift
#print axioms abel_nonneg
#print axioms positiveSlope_analytic
#print axioms continue_positive_ode
#print axioms exclude_positive_boundary
#print axioms positive_ode_nonzero
#print axioms prefixCorrection_analytic
#print axioms prefix_germ
#print axioms MellinMatch.nonzero_of_minus_abscissa
#print axioms MellinMatch.nonzero_of_lower
#print axioms lower_centered_iff
#print axioms ResidualProbes.lower_of_even
#print axioms ResidualProbes.lower_of_span
#print axioms ResidualProbes.estimate_of_minus
#print axioms ResidualProbes.lower_estimate
#print axioms ResidualProbes.weighted_estimate
#print axioms selected_grand_sparse_of_lower
#print axioms selected_urh_of_lower
#print axioms selected_grand_sparse_of_weighted
#print axioms selected_urh_of_prefix_data
#print axioms GrandImage.of_lower
#print axioms GrandImage.of_weighted

end Secondgen.Admission.OddURH.WX06

end
