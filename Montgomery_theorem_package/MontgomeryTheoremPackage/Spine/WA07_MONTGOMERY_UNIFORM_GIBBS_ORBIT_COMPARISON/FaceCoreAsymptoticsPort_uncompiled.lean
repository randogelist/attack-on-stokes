import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreMassIdentity_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.FaceCoreEntropy_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ClassicalZeroCountPort_uncompiled

set_option autoImplicit false
noncomputable section

open Filter

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Normalized loss of Fejer mass when the thin face core is retained. -/
def faceCoreMassLossRatio (H : ℕ) : ℝ :=
  ((positiveFaceWeightedPacket H).mass - faceCoreMass H) /
    (faceLogScale H) ^ 2

/-- Core entropy normalized by the critical Gibbs pressure scale. -/
def faceCoreEntropyRatio (H : ℕ) : ℝ :=
  faceCoreEntropy H /
    (faceTilt H * (faceLogScale H) ^ 2)

/--
Limit form of the first classical core asymptotic.  The exact mass identity
reduces this to the reciprocal-mass increment R(T)-R(T/L^3).
-/
def FaceCoreMassLossLimit : Prop :=
  Tendsto faceCoreMassLossRatio atTop (𝓝 0)

/-- Limit form of the deterministic core-entropy estimate. -/
def FaceCoreEntropyLimit : Prop :=
  Tendsto faceCoreEntropyRatio atTop (𝓝 0)

/--
The two normalized zero limits are exactly sufficient for the epsilon-form
FaceCoreAsymptotics interface.
-/
theorem faceCoreAsymptotics_of_limits
    (hmass : FaceCoreMassLossLimit)
    (hentropy : FaceCoreEntropyLimit) :
    FaceCoreAsymptotics := by
  constructor
  · intro ε hε
    have hev :
        ∀ᶠ H : ℕ in atTop,
          |faceCoreMassLossRatio H| < ε :=
      (Metric.tendsto_atTop.mp hmass ε hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, ?_⟩
    intro H hH
    have hh := hN H hH
    have hL : 0 < (faceLogScale H) ^ 2 := by
      have := faceLogScale_ge_one H
      positivity
    unfold faceCoreMassLossRatio at hh
    have hup :
        ((positiveFaceWeightedPacket H).mass - faceCoreMass H) /
            (faceLogScale H) ^ 2 < ε :=
      (lt_of_le_of_lt (le_abs_self _) hh)
    exact le_of_lt ((div_lt_iff₀ hL).mp hup)
  · intro ε hε
    have hev :
        ∀ᶠ H : ℕ in atTop,
          |faceCoreEntropyRatio H| < ε :=
      (Metric.tendsto_atTop.mp hentropy ε hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, ?_⟩
    intro H hH
    have hh := hN H hH
    have hscale :
        0 < faceTilt H * (faceLogScale H) ^ 2 := by
      unfold faceTilt faceLogScale faceHeight
      positivity
    unfold faceCoreEntropyRatio at hh
    have hup :
        faceCoreEntropy H /
            (faceTilt H * (faceLogScale H) ^ 2) < ε :=
      (lt_of_le_of_lt (le_abs_self _) hh)
    exact le_of_lt ((div_lt_iff₀ hscale).mp hup)

/--
Exact theorem-port objective.  No Montgomery-specific cancellation enters:
the classical critical zero count and reciprocal-mass asymptotic should imply
both normalized limits.
-/
def CriticalZeroSupportToFaceCoreLimits : Prop :=
  ∀ Z : CriticalZeroCountSupport,
    FaceCoreMassLossLimit ∧ FaceCoreEntropyLimit

/-- Once the classical limit port is supplied, FaceCoreAsymptotics follows. -/
theorem criticalZeroSupport_to_faceCoreAsymptotics
    (hPort : CriticalZeroSupportToFaceCoreLimits)
    (Z : CriticalZeroCountSupport) :
    FaceCoreAsymptotics :=
  faceCoreAsymptotics_of_limits (hPort Z).1 (hPort Z).2

/--
The mass-loss part is already reduced pointwise to a pure reciprocal-mass
increment; no zero-count taper correction survives.
-/
theorem faceCoreMassLossRatio_le_reciprocalIncrement (H : ℕ) :
    faceCoreMassLossRatio H ≤
      (criticalReciprocalMass (faceHeight H) -
        criticalReciprocalMass (faceCoreHeight H)) /
        (faceLogScale H) ^ 2 := by
  unfold faceCoreMassLossRatio
  have hL : 0 ≤ (faceLogScale H) ^ 2 := sq_nonneg _
  exact div_le_div_of_nonneg_right
    (positiveFaceMass_sub_core_le_reciprocal_increment H) hL

/--
The entropy part is reduced to the classical count, reciprocal mass, and
deterministic Cauchy estimate.
-/
theorem faceCoreEntropyRatio_le_classicalEnvelope (H : ℕ) :
    faceCoreEntropyRatio H ≤
      ((criticalZeroCount (faceCoreHeight H) : ℝ) +
        2 * Real.sqrt (faceTilt H) *
          Real.sqrt (criticalZeroCount (faceCoreHeight H)) *
          Real.sqrt (criticalReciprocalMass (faceCoreHeight H))) /
        (faceTilt H * (faceLogScale H) ^ 2) := by
  unfold faceCoreEntropyRatio
  have hcard := faceCoreCard_le_criticalZeroCount H
  have hcard_cast :
      (faceCoreCard H : ℝ) ≤
        criticalZeroCount (faceCoreHeight H) := by
    exact_mod_cast hcard
  have hmass := faceCoreMassUpperBridge H
  have hsqrtCard :
      Real.sqrt (faceCoreCard H) ≤
        Real.sqrt (criticalZeroCount (faceCoreHeight H)) :=
    Real.sqrt_le_sqrt hcard_cast
  have hsqrtMass :
      Real.sqrt (faceCoreMass H) ≤
        Real.sqrt (criticalReciprocalMass (faceCoreHeight H)) :=
    Real.sqrt_le_sqrt hmass
  have htilt : 0 ≤ Real.sqrt (faceTilt H) := Real.sqrt_nonneg _
  have hprod :
      2 * Real.sqrt (faceTilt H) *
          Real.sqrt (faceCoreCard H) *
          Real.sqrt (faceCoreMass H) ≤
        2 * Real.sqrt (faceTilt H) *
          Real.sqrt (criticalZeroCount (faceCoreHeight H)) *
          Real.sqrt (criticalReciprocalMass (faceCoreHeight H)) := by
    have h1 :
        2 * Real.sqrt (faceTilt H) *
            Real.sqrt (faceCoreCard H) ≤
          2 * Real.sqrt (faceTilt H) *
            Real.sqrt (criticalZeroCount (faceCoreHeight H)) :=
      mul_le_mul_of_nonneg_left hsqrtCard (by positivity)
    exact mul_le_mul h1 hsqrtMass
      (by positivity) (Real.sqrt_nonneg _)
  have hnum := (faceCoreEntropy_le_cauchy H).trans
    (add_le_add hcard_cast hprod)
  have hscale :
      0 ≤ faceTilt H * (faceLogScale H) ^ 2 := by positivity
  exact div_le_div_of_nonneg_right hnum hscale

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
