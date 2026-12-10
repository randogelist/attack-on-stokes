import MontgomeryTheoremPackage.Spine.Receiver
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.UpperFlexibleReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeTwoFaceAssembly_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreCompatibleKroneckerReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreAsymptoticsPort_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.SquareMassFromCriticalSupport_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.CorePairSumKroneckerBridge_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Theorem-port support for the target-compatible reduced route. -/
structure ActualWA07CompatibleSupport (hRH : RiemannHypothesis) : Type where
  zeroCountPort : ClassicalZeroCountPort
  squareMassPort : CriticalZeroSupportToHighShellSquareMass
  coreLimits : CriticalZeroSupportToFaceCoreLimits
  reproduction : FlexibleFourthLocalReproductionPort
  terminal : FlexibleFourthSupToActualTailPort hRH
  kroneckerCompatible : QuantitativeKroneckerFaceCoreCompatiblePort
  li81 : Li81SplineTwoFaceReceiver hRH

/--
Strictly weaker research payload than the exact-relation-free shared route.

Exact target-compatible core relations are allowed on the face.  The upper
sector therefore keeps the full centered pair-sum law, including any exact
collision contribution, instead of requiring pair rigidity separately.
-/
structure ActualWA07CompatibleResearchContent : Prop where
  face : CanonicalFaceCoreCompatibleKroneckerLaw
  upper : CriticalHighShellCenteredPairSumFlexibleLaw

/-- The centered pair-sum research leaf directly supplies actual WA01. -/
theorem actualWA07_compatible_upper_to_WA01
    (hRH : RiemannHypothesis)
    (S : ActualWA07CompatibleSupport hRH)
    (hUpper : CriticalHighShellCenteredPairSumFlexibleLaw) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hSq : CriticalHighShellSquareMassLaw :=
    criticalZeroSupport_to_highShellSquareMass S.squareMassPort Z
  have hWA04 :=
    pairSumFlexible_to_actual_WA04
      hRH Z hSq S.reproduction S.terminal hUpper
  exact WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.to_WA01 hWA04

/-- Compatible thin-core face law supplies the retained WA05 witness. -/
theorem actualWA07_compatible_face_to_WA05
    (hRH : RiemannHypothesis)
    (S : ActualWA07CompatibleSupport hRH)
    (hFace : CanonicalFaceCoreCompatibleKroneckerLaw) :
    WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hAsym : FaceCoreAsymptotics :=
    criticalZeroSupport_to_faceCoreAsymptotics S.coreLimits Z
  exact compatibleCoreKronecker_to_WA05
    Z hAsym S.kroneckerCompatible hFace

/-- Compatible face law supplies both actual recurrence endpoints. -/
theorem actualWA07_compatible_face_to_WA02_WA03
    (hRH : RiemannHypothesis)
    (S : ActualWA07CompatibleSupport hRH)
    (hFace : CanonicalFaceCoreCompatibleKroneckerLaw) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds actualPrimeCountingProfile := by
  let Z : CriticalZeroCountSupport :=
    criticalZeroCountSupport_of_classicalPort S.zeroCountPort hRH
  have hWA05 := actualWA07_compatible_face_to_WA05 hRH S hFace
  exact
    ⟨WA05_to_actual_WA02_from_classicalSupport hRH Z S.li81.1 hWA05,
      WA05_to_actual_WA03_from_classicalSupport hRH Z S.li81.2 hWA05⟩

/--
Target-compatible reduced actual-zeta Montgomery capstone.

Research content:
  * quarter-compatible thin-core quantitative relation law;
  * full signed centered pair-sum positive-log-reserve law.
-/
theorem ACTUAL_MONTGOMERY_FROM_COMPATIBLE_REDUCED_WA07
    (hRH : RiemannHypothesis)
    (S : ActualWA07CompatibleSupport hRH)
    (W : ActualWA07CompatibleResearchContent) :
    MontgomeryMaximalPNT actualPrimeCountingProfile := by
  have hUpper := actualWA07_compatible_upper_to_WA01 hRH S W.upper
  have hLower := actualWA07_compatible_face_to_WA02_WA03 hRH S W.face
  exact
    (MontgomeryTheoremPackage.montgomery_ax_wa_normal_form
      actualPrimeCountingProfile).2
      ⟨hUpper, hLower⟩

/--
The stronger exact-relation-free research content theoremically maps to the
weaker compatible research content.
-/
theorem coreResearchContent_to_compatibleResearchContent
    (W : ActualWA07CoreResearchContent) :
    ActualWA07CompatibleResearchContent := by
  refine
    { face := coreKroneckerLI_implies_compatibleLaw W.face
      upper := ?_ }
  exact coreFaceKronecker_and_nonzeroMixing_to_flexiblePairSum
    W.face W.upper

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
