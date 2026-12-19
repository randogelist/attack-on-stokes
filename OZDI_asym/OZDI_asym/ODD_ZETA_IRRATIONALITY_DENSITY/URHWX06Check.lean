import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Grand
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXI06Grand

/-!
# WX-06 PreLean check

The retained root below supplies h6 with the selected theorem. The
active revision 4 root is selected_urh_with_grand_image. Both retain
their own explicit inputs. The probes cover both implications.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}

/-- Exercise the existing seven-input theorem at its original target. -/
theorem selected_root_with_wx06
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1)
    {T : AutomorphicData} {I : Set T.Datum}
    (classify : ∀ g, CasesFor (selectedFamilies.grand.nontrivialZero g)
      (bG g) (fG g) (aG g) T I)
    (P : PrimeCayleyContinuationInputs T) (estimate : ImageEstimate T I) :
    UNIVERSAL_RH selectedUniversal := by
  have h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1 :=
    selected_grand_sparse h4 classify P estimate
  exact selected_b_tier_root h1 h2 h3 h4 h5 h6 h7

#check MeanTest
#check CharacterGerm
#check RemovalCase
#check CasesFor
#check residualImage
#check SparseEnergy
#check ImageEstimate
#check selected_grand_sparse
#check selected_b_tier_root
#check DiskMatch
#check GrandImage
#check GrandImage.of_range
#check GrandImage.of_diskMatch
#check GrandImage.budget
#check selected_urh_of_images
#check selected_urh_with_grand_image

#print axioms budget_iff_line
#print axioms signed_mean_atBot
#print axioms signed_mean_obstruction
#print axioms budget_iff_meanTest
#print axioms budget_of_comparison
#print axioms budget_of_vanishing_mean_error
#print axioms budget_of_reciprocal_error
#print axioms radius_anti
#print axioms sparseEnergy_iff
#print axioms restrict_image
#print axioms budget_of_image
#print axioms obstruction_of_failure
#print axioms budget_of_character_germ
#print axioms characterGerm_of_xi
#print axioms removal_of_signed
#print axioms budget_of_removal
#print axioms budget_of_cases
#print axioms selected_grand_iff_meanTest
#print axioms selected_grand_sparse_of_image
#print axioms selected_grand_sparse
#print axioms selected_failure
#print axioms zero_of_diskMatch
#print axioms sparseEnergy_iff_subexponential
#print axioms sparseEnergy_iff_taylor
#print axioms sparseEnergy_iff_of_germ
#print axioms imageEstimate_of_representatives
#print axioms imageEstimate_iff_radiusBounds
#print axioms GrandImage.of_range
#print axioms GrandImage.of_diskMatch
#print axioms GrandImage.no_right
#print axioms GrandImage.line
#print axioms GrandImage.budget
#print axioms selected_urh_with_grand_image
#print axioms selected_root_with_wx06

end Secondgen.Admission.OddURH.WX06

end
