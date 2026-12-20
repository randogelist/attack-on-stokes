import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHConditionalClosure.Spine.Arithmetic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeGridCheck

/-!
# URH. One arithmetic image for the Grand and motivic arguments

The two covers use the same Hecke samples. The Grand samples use the
same completions as reflection. The range construction permits repeated
encodings and asks for estimates only on the residual part of that range.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open LanglandsAssembly.AHVRPNTSharpCutoff

variable {S : AutomorphicData} {I : Set S.Datum} {P : PrimeCayleyContinuationInputs S}

/-- Supply the two actual readings instead of a Grand image record. -/
theorem selected_joint_readings
    (D : ∀ g, GrandReadout.Completion (selectedFamilies.grand.nontrivialZero g))
    {d : GridSamples trivialHeckeSector} {a : GridSamples selectedFamilies.hecke}
    {b : GridSamples (GrandValues.ofCompletion (F := selectedFamilies.grand) D).family}
    (h : JointGrids d a b) (M : WX03.MixedSupply selectedFamilies.finiteHecke)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (test : WX06.ResidualProbes P I WX06.TwoReadings)
    (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  selected_joint_orders D h M (WX06.GrandImage.of_probes P I image test) orders

/-- Build both the right-zero transfer and the radius field. -/
def grandImage_of_matched_cells
    (P : PrimeCayleyContinuationInputs S)
    (encode : selectedFamilies.grand.Datum → S.Datum)
    (matchesG : ∀ g, WX06.DiskMatch (selectedFamilies.grand.nontrivialZero g) S (encode g))
    (cells : ∀ x ∈ WX06.residualImage S (Set.range encode), WX06.EulerCenter S x ∧
      ∃ B : ℕ → ℂ, B 0 = 0 ∧ B 1 = 0 ∧ WX06.SampleCorrection S x B ∧
        WX06.MatchedReadings (WX06.centeredPrime S x B)) :
    WX06.GrandImage := by
  have h : WX06.ResidualProbes P (Set.range encode) WX06.TwoReadings :=
    WX06.residualReadings_of_cells cells
  refine WX06.GrandImage.of_diskMatch P encode matchesG ?_
  intro g hbad
  exact h.estimate (encode g) ⟨⟨g, rfl⟩, hbad⟩

end Secondgen.Admission.OddURH.WX01

end
