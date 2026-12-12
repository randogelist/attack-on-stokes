import BKQR_CERTIFICATE.Spine.Strip.Enclosures
import BKQRH_OZI.Spine.Density
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePolynomial
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.TailExpansion

/-! The two projects use the same prime phase, weights, kernel and order of limits.
The comparison is by definitional equality. -/

namespace BKQ.Certificate.Strip

theorem limit_evaluation_of_rhin (h : BKQ.PrimePolynomialWeyl) :
    PrimeLimitEvaluation := by
  intro c hc
  have hw := BKQ.progressionWeyl_of_prime_polynomials BKQ.fixedProgressionDensity h
  have hm := BKQ.moments_of_polynomial_inputs BKQ.tailExpansion hw
  change BKQ.PairLaw c at hc
  change c = BKQ.evaluatedRows
  exact BKQ.identify_pairLaw hm hc

theorem certificate_of_rhin (hr : BKQ.PrimePolynomialWeyl) (ha : AperyAtThree)
    (hz : ZetaEnclosures) (cx : CX_BKQRH) :
    (Irrational (riemannZeta 5).re ∧ Irrational (riemannZeta 7).re) ∧ CofinalChecks :=
  certificate_of_enclosures (limit_evaluation_of_rhin hr) ha hz cx

end BKQ.Certificate.Strip
