import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Orders

/-!
# WX-05 PreLean checks

Exercise H-05 and WX-I05 at their two existing roots. The supplier
arguments stay visible in the types. These commands are future probes.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHAxiomTransport
open LanglandsAssembly.GrandRHNativeCircle LanglandsAssembly.GrandRHNativeAnalyticClosure

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}

/-- The retained root passes the identical sequences to WX-07. -/
theorem selected_root_with_wx05
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (supply : ResidualModels)
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM supply m j - aM supply m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 h3 h4 (selected_motivic_readout supply) h6 h7

/-- Finite comparisons supply only the motivic reflection in R_IMAGE. -/
theorem selected_images_with_wxi05 (C : DownwardProviders selectedFamilies)
    (G : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (grids : Motivic.Object → Grids) (test : ∀ m, (grids m).comparison Motivic m)
    {S T : AutomorphicData} {I : Set S.Datum} {J : Set T.Datum}
    (gmatch : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (mmatch : ∀ m, RightImage (selectedFamilies.motivic.marked.nontrivialZero m) T J)
    (gp : PrimeCayleyContinuationInputs S) (mp : PrimeCayleyContinuationInputs T)
    {r q : ℕ → ℝ} (hr : CofinalRadii r) (hq : CofinalRadii q)
    (ge : ∀ d ∈ I, RadiusBounds r (finitePrimeLaguerre S d))
    (me : ∀ d ∈ J, RadiusBounds q (finitePrimeLaguerre T d)) :
    UNIVERSAL_RH selectedUniversal :=
  selected_urh_of_images C G (selected_reflection_of_grids grids test)
    gmatch mmatch gp mp hr hq ge me

#check strip_odd_readout
#check AxisReadout
#check Scope.left_no_readout
#check Mark
#check HasAtoms
#check StripMatch
#check SampleTest
#check Grids
#check Grids.comparison
#check Grids.fine
#check Grids.threshold
#check Exhausts
#check Completion
#check Completion.DiskLimit
#check PrimeData
#check KernelLimit
#check LocalComparison
#check CompactRecovery
#check EulerMatch
#check Model
#check ResidualModels
#check selected_motivic_readout
#check selected_b_tier_root
#check selected_root_with_wx05
#check selected_reflection_of_grids
#check selected_reflection_of_threshold
#check selected_urh_of_images
#check selected_images_with_wxi05
#check SignedOrders
#check SignedOrders.RightDetect
#check SignedOrders.OffDetect
#check OrderCase
#check selected_detection_of_orders
#check selected_reflection_of_orders
#check WX06.selected_urh_with_grand_image
#check selected_shared_of_orders

#print axioms strip_open
#print axioms strip_preconnected
#print axioms strip_analytic
#print axioms mark_countable
#print axioms multiplicity_pos
#print axioms point_injective
#print axioms divisor
#print axioms singleton_mass
#print axioms real_mass
#print axioms supported_points
#print axioms supported
#print axioms atoms_iff

#print axioms mirror_re
#print axioms mirror_im
#print axioms one_sub_mem
#print axioms mirror_mem
#print axioms StripMatch.eq
#print axioms StripMatch.zero_iff
#print axioms StripMatch.order
#print axioms StripMatch.reflect
#print axioms StripMatch.of_dual
#print axioms reflect_of_orders
#print axioms sampleTest_iff
#print axioms Grids.samples
#print axioms Grids.threshold_samples

#print axioms exhausts_iff
#print axioms abscissa_lt
#print axioms fullTerm_nonneg
#print axioms term_sub
#print axioms testTerm_bounds
#print axioms summable_line
#print axioms test_limit
#print axioms off_sum
#print axioms integral_gap

#print axioms shift_centeredPoint
#print axioms centeredPoint_shift
#print axioms shift_reflected
#print axioms Completion.zero_iff
#print axioms Completion.mirror_zero
#print axioms Completion.reflection
#print axioms Completion.order_pos
#print axioms Completion.ae_zero
#print axioms Completion.atom_order
#print axioms Completion.centered
#print axioms Completion.full
#print axioms Completion.anchor_ne_zero
#print axioms Completion.disk_finite
#print axioms Completion.exhausts

#print axioms PrimeData.statistic
#print axioms PrimeData.slope_zero
#print axioms PrimeData.statistic_congr
#print axioms reading
#print axioms outer_limit
#print axioms readout
#print axioms pole_jump
#print axioms segment_finite
#print axioms mem_window
#print axioms test_sum
#print axioms model_limit
#print axioms recovery_iff

#print axioms Model.ofComparison
#print axioms Model.same_zeros
#print axioms Model.same_orders
#print axioms Model.axis
#print axioms Model.viaCentered
#print axioms unit_approx
#print axioms unit_statistic
#print axioms no_zero
#print axioms unitMatch
#print axioms unitCompletion
#print axioms unitEuler
#print axioms unitModel
#print axioms no_left_model

#print axioms extendModels
#print axioms bM
#print axioms fM
#print axioms aM
#print axioms selected_motivic_readout
#print axioms selected_reflection_of_models
#print axioms selected_motivic_reflection
#print axioms selected_reflection_of_grids
#print axioms selected_reflection_of_threshold
#print axioms selected_atoms_iff
#print axioms selected_root_with_wx05
#print axioms selected_images_with_wxi05

#print axioms SignedOrders.squares
#print axioms SignedOrders.signed_sq
#print axioms SignedOrders.detected
#print axioms SignedOrders.grand
#print axioms SignedOrders.right_image
#print axioms SignedOrders.reflect_of_off
#print axioms orderCase_of_match
#print axioms OrderCase.outputs
#print axioms selected_detection_of_orders
#print axioms selected_reflection_of_orders
#print axioms selected_shared_of_orders

end Secondgen.Admission.OddURH.WX05

end
