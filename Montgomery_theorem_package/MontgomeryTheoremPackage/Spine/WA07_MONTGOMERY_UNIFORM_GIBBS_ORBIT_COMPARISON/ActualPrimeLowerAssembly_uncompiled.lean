import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualPrimeLowerElementary_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceScaleCalibration_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceSplineMass_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceKroneckerTransport_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Collapsed Li_81 lower receiver for the actual Chebyshev psi profile.

After the theoremic scale/cofinality/mass layers are supplied, the only
analytic receiver premise is the cubic-spline smoothing explicit formula.
-/
theorem WA05_to_actual_WA02_from_classicalSupport
    (hRH : RiemannHypothesis)
    (Z : CriticalZeroCountSupport)
    (hLi81 : Li81SplinePrimeExcursionReceiver hRH)
    (hWA05 :
      WA05_MONTGOMERY_WEIGHTED_POSITIVE_PHASE_RECURRENCE.Holds) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds
      actualPrimeCountingProfile :=
  WA05_to_actual_WA02
    hRH
    (criticalZeroSupport_to_splineFaceMassSharpLower Z)
    hLi81
    faceLowerCriticalScaleCalibration
    faceBlockPrimeCofinality
    faceBlockTimeLower
    hWA05

/--
Direct lower-chain composition from the narrow logarithmic Kronecker donor.

No full ELI or Gibbs MGF comparison remains in this route.
-/
theorem kroneckerLogarithmicLI_to_actual_WA02
    (hRH : RiemannHypothesis)
    (hPort : QuantitativeKroneckerFacePort)
    (Z : CriticalZeroCountSupport)
    (hLi81 : Li81SplinePrimeExcursionReceiver hRH)
    (hLI : CanonicalFaceKroneckerLogarithmicLI) :
    WA02_MONTGOMERY_POSITIVE_RECURRENCE.Holds
      actualPrimeCountingProfile := by
  apply WA05_to_actual_WA02_from_classicalSupport hRH Z hLi81
  exact kroneckerFaceClosure_to_WA05 hPort Z hLI

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
