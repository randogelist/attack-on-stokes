import BKQR_CERTIFICATE.Native
import BKQR_CERTIFICATE.Spine.Strip.DiskSamples

/-! The two-order arithmetic theorem with the standard analytic obligations
made explicit. No claim is made here that the input proofs are available. -/

namespace BKQ.Certificate.Strip

/-- The project conjecture is unchanged, including the arithmetic
construction of the continuation. -/
theorem cx_eq_project : CX_BKQRH = BKQ.PrimeBKQRH := rfl

/-- This type is the goal. The following two reductions state explicitly
which proofs are needed in order to inhabit it. -/
def BKQRH_57 : Prop :=
  BKQ.PrimeBKQRH → (Irrational (riemannZeta 5).re ∧ Irrational (riemannZeta 7).re) ∧ CofinalChecks

theorem bkqrh_57_of_enclosures (hr : BKQ.PrimePolynomialWeyl)
    (hz : ZetaEnclosures) : BKQRH_57 :=
  native_bkqrh_certificate hr hz

theorem bkqrh_57_of_estimates (hr : BKQ.PrimePolynomialWeyl)
    (he : EM12Estimate) (hc : DiskSampleAccuracy) : BKQRH_57 :=
  native_bkqrh_certificate hr (zetaEnclosures_of_tests he (diskCoefficientTests_of_samples hc))

end BKQ.Certificate.Strip
