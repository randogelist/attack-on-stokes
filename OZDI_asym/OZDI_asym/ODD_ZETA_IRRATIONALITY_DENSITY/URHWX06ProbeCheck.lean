import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06ProbeImage
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Cells
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXCheck

/-!
# WX-06 PreLean. Two scalar readings for the residual image

The retained and active routes use the same selected families. The
character variant has a reconstruction hypothesis and a separate match.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open LanglandsAssembly.AHVRPNTSharpCutoff

variable {S : AutomorphicData} {I : Set S.Datum} {P : PrimeCayleyContinuationInputs S}

theorem selected_grand_sparse_of_probes
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (test : ResidualProbes P I TwoReadings) :
    ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1 :=
  (GrandImage.of_probes P I image test).budget h4

theorem selected_urh_of_probes
    (C : DownwardProviders selectedFamilies)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (test : ResidualProbes P I TwoReadings) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders C rhoG (GrandImage.of_probes P I image test) orders

/-- Apply the exact joint root from the revision 7 register. -/
theorem selected_urh_of_character_probes
    (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (liftL : ∀ L : selectedFamilies.hecke.Object, ∃ g : selectedFamilies.grand.Datum,
      Nonempty (WX01.GammaLift (selectedFamilies.hecke.value L) (G.data g)))
    (E : WX02.EulerRealization selectedFamilies.hecke)
    (M : WX03.MixedSupply selectedFamilies.finiteHecke)
    (image : ∀ g, RightImage (selectedFamilies.grand.nontrivialZero g) S I)
    (cx : AHVRPNT_UNCONDITIONAL)
    (test : ResidualProbes P I CharacterPair) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  selected_urh_shared_of_order_cases G liftL E M
    (GrandImage.of_probes P I image (ResidualProbes.of_characters cx test)) orders

#check small_damped_iff_prefix
#check halfBound_of_inverse
#check probeVariation
#check squareRootError_of_readings
#check squareRootError_of_conjugate
#check small_of_sharp
#check CellMatch
#check CellMatch.span
#check CharacterPair.of_real
#check CharacterPair.readings
#check SquareRootError.abscissa
#check MellinMatch.disk_nonzero
#check EulerCenter
#check SampleCorrection
#check mellinMatch_of_center
#check ResidualProbes.of_center
#check ResidualProbes.estimate
#check GrandImage.of_probes
#check selected_grand_sparse_of_probes
#check selected_urh_of_probes
#check selected_urh_of_character_probes

#print axioms abel_identity
#print axioms Small.of_bound
#print axioms Small.of_limit
#print axioms Small.add
#print axioms Small.scale
#print axioms halfBound_of_probe
#print axioms conjugate_reading
#print axioms small_components
#print axioms squareRootError_of_readings
#print axioms squareRootError_of_conjugate
#print axioms small_of_sharp
#print axioms CharacterReading.small
#print axioms Small.sum
#print axioms CharacterSpan.small
#print axioms CharacterPair.readings
#print axioms CharacterPair.of_real
#print axioms CellMatch.error
#print axioms CellMatch.small
#print axioms CellMatch.span
#print axioms SquareRootError.abscissa
#print axioms analytic_cayley_disk
#print axioms SquareRootError.analytic
#print axioms MellinMatch.disk_nonzero
#print axioms sparseEnergy_of_squareRootError
#print axioms mellinMatch_of_center
#print axioms probeVariation
#print axioms ResidualProbes.of_center
#print axioms ResidualProbes.of_characters
#print axioms ResidualProbes.estimate
#print axioms selected_grand_sparse_of_probes
#print axioms selected_urh_of_probes
#print axioms selected_urh_of_character_probes
#print axioms GrandImage.of_probes

end Secondgen.Admission.OddURH.WX06

end
