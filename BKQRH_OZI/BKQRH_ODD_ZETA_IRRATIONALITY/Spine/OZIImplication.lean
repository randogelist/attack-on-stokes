import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZIApprox
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZIEnergy
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZIMonomial
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.TailExpansion
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Implication
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Enclosures

/-!
The target is the implication from the original prime-series critical-line
statement to the Euler-product energy limit. BKQRH is the only conjectural
input. The remaining mathematical dependencies in the reduction are
explicit theorem arguments. No global axiom is declared.
-/

namespace BKQ
open Filter
open scoped Topology

/-- CX. The continuation must exist and agree with the prime series.
All its zeros in 0 < Re s < 1 have real part 1/2. -/
abbrev CX_BKQRH : Prop := PrimeBKQRH

/-- The requested proposition. A proof of this type alone would be the
single-premise endpoint. Its definition does not inhabit it. -/
def BKQRH_IMPLIES_OZI : Prop := CX_BKQRH → OZI

theorem ozi_of_all_odd (hw : PrimePolynomialWeyl) (ho : AllOddIrrational) : OZI := by
  apply ozi_of_modes
  intro k b
  exact ozi_transfer k b (oziModel_zero hw k b (allOdd_iff_rows.mp ho k))

/-- The converse uses only the one frequency that clears a rational denominator. -/
theorem all_odd_of_ozi (h : OZI) : AllOddIrrational := by
  apply allOdd_iff_rows.mpr
  intro k
  by_contra hk
  obtain ⟨b, hb⟩ := oziModel_rational k hk
  have ht : Tendsto (oziMean (oziModel k b)) atTop (𝓝 1) := by
    rw [hb]
    exact oziMean_one
  exact zero_ne_one (tendsto_nhds_unique (ozi_mode_zero h k b) (ozi_transfer k b ht))

theorem ozi_iff_all_odd (hw : PrimePolynomialWeyl) :
    OZI ↔ AllOddIrrational :=
  ⟨all_odd_of_ozi, ozi_of_all_odd hw⟩

/-- The forward argument uses only the disk zero, without assuming RH
for the ordinary zeta function or invoking the converse. -/
theorem ozi_of_bkqrh_at_continuation
    (hd : FixedProgressionDensity) (hw : PrimePolynomialWeyl)
    (ha : AperyAtThree) (hz : ZetaEnclosures)
    {B : ℂ → ℂ} (hb : FromPrimePairs B) (cx : BKQRH B) : OZI := by
  have hprog := progressionWeyl_of_prime_polynomials hd hw
  have hev := evaluation_of_continuation
    (moments_of_polynomial_inputs tailExpansion hprog) hb
  have hbounds := diskBounds_of_enclosures hz
  obtain ⟨s, ⟨hs, hzero⟩, _⟩ := one_disk_zero hev ha hbounds hb
  have hline : s.re = 1 / 2 := cx s (disk_in_strip hs) hzero
  have ho : AllOddIrrational := (one_zero_iff hev hbounds hb hs hzero).mp hline
  exact ozi_of_all_odd hw ho

/-- Portable reduction. The native entry point supplies density and Apéry
from the project theorem sources. -/
theorem bkqrh_implies_ozi_of_inputs
    (hd : FixedProgressionDensity) (hw : PrimePolynomialWeyl)
    (ha : AperyAtThree) (hz : ZetaEnclosures) : BKQRH_IMPLIES_OZI := by
  unfold BKQRH_IMPLIES_OZI
  rintro ⟨B, hb, cx⟩
  exact ozi_of_bkqrh_at_continuation hd hw ha hz hb cx

end BKQ
