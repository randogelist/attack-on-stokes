import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreAsymptoticsPort_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreScale_uncompiled

set_option autoImplicit false
noncomputable section

open Filter

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

def FaceCoreReciprocalIncrementLimit : Prop :=
  Tendsto
    (fun H : ℕ =>
      (criticalReciprocalMass (faceHeight H) -
        criticalReciprocalMass (faceCoreHeight H)) /
        (faceLogScale H) ^ 2)
    atTop (𝓝 0)

def FaceCoreClassicalEntropyEnvelopeLimit : Prop :=
  Tendsto
    (fun H : ℕ =>
      ((criticalZeroCount (faceCoreHeight H) : ℝ) +
        2 * Real.sqrt (faceTilt H) *
          Real.sqrt (criticalZeroCount (faceCoreHeight H)) *
          Real.sqrt (criticalReciprocalMass (faceCoreHeight H))) /
        (faceTilt H * (faceLogScale H) ^ 2))
    atTop (𝓝 0)

/-- Final classical theorem-port normal form for the face core. -/
def CriticalZeroSupportToScalarFaceCoreLimits : Prop :=
  ∀ Z : CriticalZeroCountSupport,
    FaceCoreReciprocalIncrementLimit ∧
      FaceCoreClassicalEntropyEnvelopeLimit

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
