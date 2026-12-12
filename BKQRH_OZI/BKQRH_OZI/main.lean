import BKQRH_OZI.Spine.VaughanEnergy
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.EMIdentity
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskBoxCheck
import BKQRH_OZI.Spine.Apery
import BKQRH_OZI.Spine.Density
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZIImplication

/-!
# BKQRH → OZI

CX_BKQRH is exactly PrimeBKQRH. It is the only conjectural input.
The final reductions below leave the prime cancellation proof explicit.
The requested final type is BKQRH_IMPLIES_OZI, definitionally
CX_BKQRH → OZI, without additional proof arguments.
-/

namespace BKQ

/-- Native source reduction. Supplying the two proofs would give the
requested single-premise theorem. -/
theorem bkqrh_implies_ozi
    (rhin : PrimePolynomialWeyl) (disk : ZetaEnclosures) :
    CX_BKQRH → OZI :=
  bkqrh_implies_ozi_of_inputs fixedProgressionDensity rhin ozi_apery disk

/-- Form with the continuation fixed. The critical-line hypothesis is
used only at the zero inside the disk. -/
theorem bkqrh_implies_ozi_for
    (rhin : PrimePolynomialWeyl) (disk : ZetaEnclosures)
    {B : ℂ → ℂ} (hb : FromPrimePairs B) (cx : BKQRH B) : OZI :=
  ozi_of_bkqrh_at_continuation fixedProgressionDensity rhin ozi_apery disk hb cx

/-- Alternative arithmetic and analytic proof inputs. The prime theorem is
reduced to a von Mangoldt sum. The two disk tests are on the explicit
Euler–Maclaurin approximant at 16. -/
theorem bkqrh_implies_ozi_from_estimates
    (hw : MangoldtPolynomialWeyl) (he : EM12Estimate) (hc : DiskCoefficientTests) :
    CX_BKQRH → OZI :=
  bkqrh_implies_ozi (primePolynomialWeyl_of_mangoldt hw)
    (zetaEnclosures_of_tests he hc)

/-- The arithmetic comparison against the 26 tabulated centers is internal.
A rigorous error estimate for each approximant coefficient is still needed. -/
theorem bkqrh_implies_ozi_from_samples
    (hw : MangoldtPolynomialWeyl) (he : EM12Estimate) (hs : DiskSampleAccuracy) :
    CX_BKQRH → OZI :=
  bkqrh_implies_ozi_from_estimates hw he (diskCoefficientTests_of_samples hs)

/-- The order-twelve integral identity supplies the error estimate.
The exact identity, sample accuracy and cancellation remain explicit. -/
theorem bkqrh_implies_ozi_from_integral
    (hw : MangoldtPolynomialWeyl) (he : EM12Identity) (hs : DiskSampleAccuracy) :
    CX_BKQRH → OZI :=
  bkqrh_implies_ozi_from_samples hw (em12Estimate_of_identity he) hs

/-- With the integral identity supplied internally, only the twisted sum
and the finite Taylor coefficient enclosures remain as proof arguments. -/
theorem bkqrh_implies_ozi_from_weyl_and_samples
    (hw : MangoldtPolynomialWeyl) (hs : DiskSampleAccuracy) :
    CX_BKQRH → OZI :=
  bkqrh_implies_ozi_from_samples hw em12Estimate hs

/-- The analytic checks here are just two rows of finite expressions.
No Taylor derivatives, integral identities or zeta enclosures are inputs. -/
theorem bkqrh_implies_ozi_from_finite_tests
    (hw : MangoldtPolynomialWeyl) (ht : FiniteDiskTests) :
    CX_BKQRH → OZI :=
  bkqrh_implies_ozi_from_weyl_and_samples hw (sampleAccuracy_of_finite ht)

/-- The remaining disk tests evaluate only finite rational expressions. -/
theorem bkqrh_implies_ozi_from_rational_tests
    (hw : MangoldtPolynomialWeyl) (ht : AlgebraicDiskTests) :
    CX_BKQRH → OZI :=
  bkqrh_implies_ozi_from_finite_tests hw (finiteDiskTests_of_algebraic ht)

/-- The arithmetic comparison closes the disk estimates without any
hypotheses on zeta, prime phases or the critical line. -/
theorem ozi_zeta_enclosures : ZetaEnclosures :=
  zetaEnclosures_of_tests em12Estimate
    (diskCoefficientTests_of_samples (sampleAccuracy_of_finite
      (finiteDiskTests_of_algebraic algebraicDiskTests)))

theorem bkqrh_implies_ozi_from_prime_weyl
    (hw : PrimePolynomialWeyl) : CX_BKQRH → OZI :=
  bkqrh_implies_ozi hw ozi_zeta_enclosures

theorem bkqrh_implies_ozi_from_mangoldt
    (hw : MangoldtPolynomialWeyl) : CX_BKQRH → OZI :=
  bkqrh_implies_ozi_from_prime_weyl (primePolynomialWeyl_of_mangoldt hw)

/-- Optional sufficient number-theoretic input. Its proof remains open
here and is unnecessary if polynomial cancellation is supplied directly. -/
theorem bkqrh_implies_ozi_from_inverse
    (hi : MangoldtInverse) : CX_BKQRH → OZI :=
  bkqrh_implies_ozi_from_mangoldt (mangoldtPolynomialWeyl_of_inverse hi)

open Filter
open scoped Topology

/-- Sufficient limits for one choice of power cutoffs. The Type I and
Type II limits below are still open proof obligations. -/
theorem bkqrh_implies_ozi_from_vaughan (γ δ : ℝ) (hδ : δ < 1)
    (h : ∀ Q : Polynomial ℝ, 0 < Q.natDegree → Irrational Q.leadingCoeff →
      Tendsto (fun X => vaughanI Q X (vaughanCut γ X) (vaughanCut δ X)) atTop (𝓝 0) ∧
      Tendsto (fun X => vaughanII Q X (vaughanCut γ X) (vaughanCut δ X)) atTop (𝓝 0)) :
    CX_BKQRH → OZI :=
  bkqrh_implies_ozi_from_mangoldt (mangoldtPolynomialWeyl_of_power_cuts γ δ hδ h)

end BKQ
