import BKQR_CERTIFICATE.Apery
import BKQR_CERTIFICATE.Primes

/-! The two outstanding proof inputs are an equidistribution theorem and
bounds for two explicitly tabulated quartics. The sole conjecture is BKQRH
for the original prime-pair series. -/

namespace BKQ.Certificate.Strip

theorem native_bkqrh_certificate (hr : BKQ.PrimePolynomialWeyl) (hz : ZetaEnclosures)
    (cx : CX_BKQRH) :
    (Irrational (riemannZeta 5).re ∧ Irrational (riemannZeta 7).re) ∧ CofinalChecks :=
  certificate_of_rhin hr apery_proved hz cx

end BKQ.Certificate.Strip
