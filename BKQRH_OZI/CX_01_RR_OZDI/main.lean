import CX_01_OZDI.Spine.RR16_IteratedDifferentiability
import CX_01_OZDI.Spine.RR15_ChainRule
import CX_01_OZDI.Spine.RR14_AxisDerivative
import CX_01_OZDI.Spine.RR13_RealAxis
import CX_01_OZDI.Spine.RR12_NativeSineAPI
import CX_01_OZDI.Spine.RR11_SineReflection
import CX_01_OZDI.Spine.RR10_SineAdapters
import CX_01_OZDI.Spine.RR09_SineFactor
import CX_01_OZDI.Spine.RR08_NativeJet
import CX_01_OZDI.Spine.RR07_RealCoefficients
import CX_01_OZDI.Spine.RR06_Reflection
import CX_01_OZDI.Spine.RR05_DualCancellation
import CX_01_OZDI.Spine.RR04_ImaginaryRecovery
import CX_01_OZDI.Spine.RR03_Admission
namespace CX01OZDI
-- Native CX remains an explicit parameter until source reconciliation.
theorem rr_spine (CX : Prop) (S : ℂ → ℂ)
    (hS : ∀ z, reflect S z = S z) (ha : RRHBAdapter S)
    (hNative : CX ↔ DualWeakHB S) : CX ↔ OZDI.Statement :=
  hNative.trans (rr_dual_iff_ozdi S hS ha)

theorem rr_annihilation_spine : RRMinimalBounded ↔ UpperAnnihilation :=
  rr_minimal_bounded_iff_ozdi.trans upper_annihilation_iff_ozdi.symm
end CX01OZDI

namespace CX01OZDI
-- R50 receiver: no holomorphic constancy or local boundedness hypothesis.
theorem rr_spine_direct (CX : Prop) (S : ℂ → ℂ)
    (hS : ∀ z, reflect S z = S z)
    (hr : RRRealCoefficients)
    (ha : RRMinimalDualHB S → RRMinimalImaginary)
    (hNative : CX ↔ DualWeakHB S) : CX ↔ OZDI.Statement := by
  constructor
  · intro hc
    exact (rr_imaginary_iff_ozdi hr).mp (ha (rr_minimal_dual_of_full S (hNative.mp hc)))
  · intro ho
    exact hNative.mpr (dual_weak_hb_of_ozdi S hS ho)
end CX01OZDI

namespace CX01OZDI
-- R52: the dual-modulus adapter is now a theorem candidate, not an input.
theorem rr_spine_r52 (CX : Prop) (S : ℂ → ℂ)
    (hS : ∀ z, reflect S z = S z)
    (hNZ : ∀ z : ℂ, 0 < z.im → S z ≠ 0)
    (hF : ∀ p : Poly, ∀ z : ℂ, reflect (PFunctional p) z = PFunctional p z)
    (hr : RRRealCoefficients)
    (hNative : CX ↔ DualWeakHB S) : CX ↔ OZDI.Statement :=
  rr_spine_direct CX S hS hr (rr_minimal_dual_imaginary S hS hNZ hF) hNative
end CX01OZDI

namespace CX01OZDI
-- R53: functional reflection is derived from coefficient realness.
theorem rr_spine_r53 (CX : Prop) (S : ℂ → ℂ)
    (hS : ∀ z, reflect S z = S z)
    (hNZ : ∀ z : ℂ, 0 < z.im → S z ≠ 0)
    (hr : RRRealCoefficients)
    (hNative : CX ↔ DualWeakHB S) :
    CX ↔ OZDI.Statement :=
  rr_spine_r52 CX S hS hNZ (rr_functional_reflection hr) hr hNative
end CX01OZDI

namespace CX01OZDI
-- R54: coefficient realness is derived from the native jet.
theorem rr_spine_r54 (CX : Prop) (S : ℂ → ℂ)
    (hS : ∀ z, reflect S z = S z)
    (hNZ : ∀ z : ℂ, 0 < z.im → S z ≠ 0)
    (hj : RRRealJet)
    (hNative : CX ↔ DualWeakHB S) :
    CX ↔ OZDI.Statement :=
  rr_spine_r53 CX S hS hNZ (rr_real_coefficients hj) hNative
end CX01OZDI

namespace CX01OZDI
-- R55: the native series identification supplies jet realness.
theorem rr_spine_r55 (CX : Prop) (S : ℂ → ℂ)
    (hS : ∀ z, reflect S z = S z)
    (hNZ : ∀ z : ℂ, 0 < z.im → S z ≠ 0)
    (hj : RRNativeJetSeries)
    (hNative : CX ↔ DualWeakHB S) :
    CX ↔ OZDI.Statement :=
  rr_spine_r54 CX S hS hNZ (rr_real_jet_of_series hj) hNative
end CX01OZDI

namespace CX01OZDI
-- R56: canonical factor specialized; native sine APIs remain explicit inputs.
theorem rr_spine_r56 (CX : Prop)
    (hS : ∀ z, reflect rrSine z = rrSine z)
    (hNZ : ∀ z : ℂ, 0 < z.im → rrSine z ≠ 0)
    (hj : RRNativeJetSeries)
    (hNative : CX ↔ DualWeakHB rrSine) :
    CX ↔ OZDI.Statement :=
  rr_spine_r55 CX rrSine hS hNZ hj hNative
end CX01OZDI

namespace CX01OZDI
-- R57: upper-half-plane nonvanishing is derived from explicit native API contracts.
theorem rr_spine_r57 (CX : Prop)
    (hS : ∀ z, reflect rrSine z = rrSine z)
    (hsq : ∀ z : ℂ, Complex.sqrt z ^ 2 = z)
    (hzs : ∀ w : ℂ, Complex.sin ((Real.pi : ℂ) * w) = 0 →
      ∃ n : ℤ, w = (n : ℂ))
    (hj : RRNativeJetSeries)
    (hNative : CX ↔ DualWeakHB rrSine) :
    CX ↔ OZDI.Statement :=
  rr_spine_r56 CX hS (rr_sine_upper_nonzero hsq hzs) hj hNative
end CX01OZDI

namespace CX01OZDI
-- R58: reflection derived from square identity and sine conjugation.
theorem rr_spine_r58 (CX : Prop)
    (hsq : ∀ z : ℂ, Complex.sqrt z ^ 2 = z)
    (hzs : ∀ w : ℂ, Complex.sin ((Real.pi : ℂ) * w) = 0 →
      ∃ n : ℤ, w = (n : ℂ))
    (hsin : ∀ a : ℂ, star (Complex.sin a) = Complex.sin (star a))
    (hj : RRNativeJetSeries)
    (hNative : CX ↔ DualWeakHB rrSine) :
    CX ↔ OZDI.Statement :=
  rr_spine_r57 CX (rr_sine_reflection hsq hsin) hsq hzs hj hNative
end CX01OZDI

namespace CX01OZDI
-- R59: classical API discharge candidates; not kernel checked.
theorem rr_spine_r59 (CX : Prop)
    (hj : RRNativeJetSeries)
    (hNative : CX ↔ DualWeakHB rrSine) :
    CX ↔ OZDI.Statement :=
  rr_spine_r58 CX rr_native_sqrt_sq rr_native_sin_zero
    rr_native_sin_star hj hNative
end CX01OZDI

namespace CX01OZDI
-- R64: native admission interface; no external CX naming assumption.
theorem rr_native_equivalence_r64 (hj : RRRealJet) :
    DualWeakHB rrSine ↔ OZDI.Statement :=
  rr_spine_r54 (DualWeakHB rrSine) rrSine
    (rr_sine_reflection rr_native_sqrt_sq rr_native_sin_star)
    (rr_sine_upper_nonzero rr_native_sqrt_sq rr_native_sin_zero)
    hj Iff.rfl

theorem rr_axis_equivalence_r64 (h0 : RRRealAxis riemannZeta)
    (hs : RRZetaAxisStep) : DualWeakHB rrSine ↔ OZDI.Statement :=
  rr_native_equivalence_r64 (rr_native_jet_of_axis h0 hs)
end CX01OZDI

namespace CX01OZDI
-- R65: scalar chain rule remains an explicit native API contract.
theorem rr_axis_equivalence_r65 (h0 : RRRealAxis riemannZeta)
    (hd : RRAxisScalarDerivative) : DualWeakHB rrSine ↔ OZDI.Statement :=
  rr_axis_equivalence_r64 h0 (rr_axis_step_of_scalar hd)
end CX01OZDI

namespace CX01OZDI
theorem rr_axis_equivalence_r66 (h0 : RRRealAxis riemannZeta)
    (hc : RRNativeComplexStep) : DualWeakHB rrSine ↔ OZDI.Statement :=
  rr_axis_equivalence_r65 h0 (rr_scalar_of_complex_step hc)
end CX01OZDI

namespace CX01OZDI
theorem rr_axis_equivalence_r67 (h0 : RRRealAxis riemannZeta) :
    DualWeakHB rrSine ↔ OZDI.Statement :=
  rr_axis_equivalence_r66 h0 rr_native_complex_step
end CX01OZDI
