import MontgomeryTheoremPackage.Spine.Receiver
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.UpperFlexibleReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeTwoFaceAssembly_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceKroneckerContracts_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.SquareMassFromCriticalSupport_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PairSumRigidityFromFaceLI_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Classical/theoremic support still to be ported or natively checked.

No Montgomery research conclusion is stored in this structure.
-/
structure ActualWA07Support (hRH : RiemannHypothesis) : Type where
  zeroCountPort : ClassicalZeroCountPort
  squareMassPort : CriticalZeroSupportToHighShellSquareMass
  reproduction : FlexibleFourthLocalReproductionPort
  terminal : FlexibleFourthSupToActualTailPort hRH
  kronecker : QuantitativeKroneckerFacePort
  li81 : Li81SplineTwoFaceReceiver hRH

/--
The two current internal research manifestations of the one semantic WA07
root. They are kept explicit to avoid claiming that either follows from the
other.
-/
structure ActualWA07ResearchContent : Prop where
  upper : CriticalHighShellNonzeroPairMixingFlexibleLaw
  face : CanonicalFaceKroneckerLogarithmicLI

/-- Upper research content plus theoremic support supplies actual WA01. -/
theorem actualWA07_upper_to_WA01
    (hRH : RiemannHypothesis)
    (S : ActualWA07Support hRH)
    (hFace : CanonicalFaceKroneckerLogarithmicLI)
    (hUpper : CriticalHighShellNonzeroPairMixingFlexibleLaw) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hSq : CriticalHighShellSquareMassLaw :=
    criticalZeroSupport_to_highShellSquareMass S.squareMassPort Z
  have hPair : CriticalHighShellCenteredPairSumFlexibleLaw :=
    faceLI_and_nonzeroMixingFlexible_to_centeredPairSumFlexible
      hFace hUpper
  have hWA04 :=
    pairSumFlexible_to_actual_WA04
      hRH Z hSq
      S.reproduction S.terminal hPair
  exact WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.to_WA01 hWA04

/-- Face research content plus theoremic support supplies both lower faces. -/
theorem actualWA07_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07Support hRH)
    (hFace : CanonicalFaceKroneckerLogarithmicLI) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile :=
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  kroneckerLogarithmicLI_to_actual_WA02_WA03
    hRH S.kronecker Z S.li81 hFace

/--
Current strongest reduced actual-zeta Montgomery capstone.

Only ActualWA07ResearchContent is research-level content.
ActualWA07Support consists of classical zero counting, exact explicit-formula
receivers, local Fourier reproduction, quantitative Kronecker, and reconnect work.
-/
theorem ACTUAL_MONTGOMERY_FROM_REDUCED_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07Support hRH)
    (W : ActualWA07ResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper := actualWA07_upper_to_WA01 hRH S W.face W.upper
  have hLower := actualWA07_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
