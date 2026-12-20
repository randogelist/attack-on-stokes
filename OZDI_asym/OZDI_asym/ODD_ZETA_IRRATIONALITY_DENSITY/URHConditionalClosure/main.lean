import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHConditionalClosure.Spine.Joint

/-!
# URH under joint grid, finite product, arithmetic and order hypotheses

The character theorem uses AHVRPNT_UNCONDITIONAL as an explicit premise.
The fixed-statistic theorem instead asks for estimates on the actual
matched cells. Both retain the same selected families and URH conclusion.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open LanglandsAssembly.AHVRPNTSharpCutoff

variable {S : AutomorphicData} {I : Set S.Datum} {P : PrimeCayleyContinuationInputs S}

/-- Character reconstruction, actual residual comparisons and joint grids. -/
theorem selected_joint_characters
    (D : ∀ g, GrandReadout.Completion (selectedFamilies.grand.nontrivialZero g))
    {d : GridSamples trivialHeckeSector} {a : GridSamples selectedFamilies.hecke}
    {b : GridSamples (GrandValues.ofCompletion (F := selectedFamilies.grand) D).family}
    (h : JointGrids d a b) (M : WX03.MixedSupply selectedFamilies.finiteHecke)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (cx : AHVRPNT_UNCONDITIONAL)
    (test : WX06.ResidualProbes P I WX06.CharacterPair)
    (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  selected_joint_readings D h M image (WX06.ResidualProbes.of_characters cx test) orders

/-- The selected statistic estimates suffice with local disk and center data.
No separate motivic arithmetic model or preassembled Grand image is assumed. -/
theorem selected_joint_matched_cells
    (D : ∀ g, GrandReadout.Completion (selectedFamilies.grand.nontrivialZero g))
    {d : GridSamples trivialHeckeSector} {a : GridSamples selectedFamilies.hecke}
    {b : GridSamples (GrandValues.ofCompletion (F := selectedFamilies.grand) D).family}
    (h : JointGrids d a b) (M : WX03.MixedSupply selectedFamilies.finiteHecke)
    (P : PrimeCayleyContinuationInputs S)
    (encode : selectedFamilies.grand.Datum → S.Datum)
    (matchesG : ∀ g, WX06.DiskMatch (selectedFamilies.grand.nontrivialZero g) S (encode g))
    (cells : ∀ x ∈ WX06.residualImage S (Set.range encode), WX06.EulerCenter S x ∧
      ∃ B : ℕ → ℂ, B 0 = 0 ∧ B 1 = 0 ∧ WX06.SampleCorrection S x B ∧
        WX06.MatchedReadings (WX06.centeredPrime S x B))
    (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  selected_joint_orders D h M (grandImage_of_matched_cells P encode matchesG cells) orders

#check @selected_joint_readings
#check @selected_joint_characters
#check @selected_joint_matched_cells

#print axioms WX06.characterSpan_of_small
#print axioms WX06.characterPair_iff_twoReadings
#print axioms WX06.residualCharacters_iff_twoReadings
#print axioms WX06.MatchedStatistic.of_limit
#print axioms WX06.MatchedStatistic.of_primitive
#print axioms WX06.MatchedStatistic.small
#print axioms WX06.MatchedReadings.two
#print axioms WX06.residualReadings_of_cells
#print axioms grandImage_of_matched_cells
#print axioms selected_joint_readings
#print axioms selected_joint_characters
#print axioms selected_joint_matched_cells

end Secondgen.Admission.OddURH.WX01

end
