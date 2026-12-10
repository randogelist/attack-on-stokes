import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeLowerAssembly_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeNegativeReceiver_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceNegativeScaleCalibration_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceSplineMass_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Two-sign Li_81 analytical receiver on the same spline smoothing kernel. -/
def Li81SplineTwoFaceReceiver (hRH : RiemannHypothesis) : Prop :=
  Li81SplinePrimeExcursionReceiver hRH ∧
    Li81SplinePrimeNegativeExcursionReceiver hRH

/-- WA05 supplies the actual negative WA03 once the common classical layers are inserted. -/
theorem WA05_to_actual_WA03_from_classicalSupport
    (hRH : RiemannHypothesis)
    (Z : CriticalZeroCountSupport)
    (hLi81 : Li81SplinePrimeNegativeExcursionReceiver hRH)
    (hWA05 :
      WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds) :
    WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds
      actualPrimeCountingProfile :=
  WA05_to_actual_WA03
    hRH
    (criticalZeroSupport_to_splineFaceMassSharpLower Z)
    hLi81
    faceNegativeTripleCriticalScaleCalibration
    faceTripleBlockPrimeCofinality
    faceBlockTimeLower
    hWA05

/--
The narrow logarithmic Kronecker donor plus one two-sign Li_81 smoothing port
supplies both lower recurrence interfaces for the actual Chebyshev profile.
-/
theorem kroneckerLogarithmicLI_to_actual_WA02_WA03
    (hRH : RiemannHypothesis)
    (hPort : QuantitativeKroneckerFacePort)
    (Z : CriticalZeroCountSupport)
    (hLi81 : Li81SplineTwoFaceReceiver hRH)
    (hLI : CanonicalFaceKroneckerLogarithmicLI) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds
        actualPrimeCountingProfile ∧
      WA03_MONTGOMERY_NEGATIVE_RECURRENCE.Holds
        actualPrimeCountingProfile := by
  have hWA05 :
      WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds :=
    kroneckerFaceClosure_to_WA05 hPort Z hLI
  exact
    ⟨WA05_to_actual_WA02_from_classicalSupport
        hRH Z hLi81.1 hWA05,
      WA05_to_actual_WA03_from_classicalSupport
        hRH Z hLi81.2 hWA05⟩

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
