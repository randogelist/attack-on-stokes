import BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime.ActionMeasure
import BTierLeanTreeMirror.QUANTUM_EXCLUSION.Certificates

/-!
# Certificate exhaustion at infinitesimal QF time

The existing finite-certificate catalogue now receives an exact endpoint in the
zero-germ set. Certificate construction, soundness/completeness, and full prefix
mass remain explicit provider obligations.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime

universe u v w

/-- A sound and complete catalogue defines exactly the infinitesimal-QF
preimage. -/
theorem certificateDomain_eq_infinitesimalQFPreimage
    {D : Type u} {E : Type v}
    (C : CertificateFamily D) (B : QFActionBridge D E)
    (hcomplete : C.SoundComplete B.action) :
    C.domain = B.evolution ⁻¹' infinitesimalQFSet B.provider := by
  calc
    C.domain = regularityDomain B.action :=
      C.domain_eq_regularityDomain B.action hcomplete
    _ = B.evolution ⁻¹' infinitesimalQFSet B.provider :=
      actionDomain_eq_infinitesimalQFPreimage B

/-- The same catalogue domain is exactly the positive-time strong preimage. -/
theorem certificateDomain_eq_positiveTimeStrongPreimage
    {D : Type u} {E : Type v}
    (C : CertificateFamily D) (B : QFActionBridge D E)
    (hcomplete : C.SoundComplete B.action) :
    C.domain = B.evolution ⁻¹' positiveTimeStrongSet B.provider := by
  calc
    C.domain = regularityDomain B.action :=
      C.domain_eq_regularityDomain B.action hcomplete
    _ = B.evolution ⁻¹' positiveTimeStrongSet B.provider :=
      actionDomain_eq_positiveTimeStrongPreimage B

/-- Full mass of the infinitesimal-QF preimage is exactly full finite-prefix
mass at each fixed horizon. -/
theorem full_infinitesimalQFPreimage_iff_prefix_full
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (C : CertificateFamily D) (B : QFActionBridge D E)
    (hcomplete : C.SoundComplete B.action)
    (hregion : ∀ n j, MeasurableSet (C.region n j))
    (hshorten : Antitone C.horizon) :
    μ (B.evolution ⁻¹' infinitesimalQFSet B.provider) = 1 ↔
      ∀ n, (⨆ N, μ (C.prefix n N)) = 1 := by
  have hfinite : ∀ n, MeasurableSet (finiteRegularity B.action n) :=
    fun n => C.measurable_finiteRegularity B.action hcomplete hregion n
  exact
    (zeroDefect_iff_full_infinitesimalQFPreimage μ B hfinite).symm.trans
      (C.zeroDefect_iff_prefix_full μ B.action hcomplete hregion hshorten)

/-- Full mass of the positive-time strong preimage is exactly full finite-prefix
mass at each fixed horizon. -/
theorem full_positiveTimeStrongPreimage_iff_prefix_full
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (C : CertificateFamily D) (B : QFActionBridge D E)
    (hcomplete : C.SoundComplete B.action)
    (hregion : ∀ n j, MeasurableSet (C.region n j))
    (hshorten : Antitone C.horizon) :
    μ (B.evolution ⁻¹' positiveTimeStrongSet B.provider) = 1 ↔
      ∀ n, (⨆ N, μ (C.prefix n N)) = 1 := by
  have hfinite : ∀ n, MeasurableSet (finiteRegularity B.action n) :=
    fun n => C.measurable_finiteRegularity B.action hcomplete hregion n
  exact
    (zeroDefect_iff_full_positiveTimeStrongPreimage μ B hfinite).symm.trans
      (C.zeroDefect_iff_prefix_full μ B.action hcomplete hregion hshorten)

/-- Certificate exhaustion plus the existing null selected-representation gap
supplies the MMSM coverage route, now identified through the positive-time
strong set. -/
theorem coverage_of_positiveTimeStrong_certificates
    {D : Type u} {E : Type v} [MeasurableSpace D]
    (μ : Measure D) [IsProbabilityMeasure μ]
    (M : MMSM.Model.{u,w} D)
    (C : CertificateFamily D) (B : QFActionBridge D E)
    (hregular :
      B.evolution ⁻¹' positiveTimeStrongSet B.provider = M.regular)
    (hcomplete : C.SoundComplete B.action)
    (hregion : ∀ n j, MeasurableSet (C.region n j))
    (hshorten : Antitone C.horizon)
    (hfull : ∀ n, (⨆ N, μ (C.prefix n N)) = 1)
    (hgap : μ (M.regular \ M.admitted) = 0) :
    MMSM.CoverageRoute μ M :=
  coverage_of_certificate_exhaustion μ M B.action C
    ((actionDomain_eq_positiveTimeStrongPreimage B).trans hregular)
    hcomplete hregion hshorten hfull hgap

end BTierLeanTreeMirror.QUANTUM_EXCLUSION.InfinitesimalTime
