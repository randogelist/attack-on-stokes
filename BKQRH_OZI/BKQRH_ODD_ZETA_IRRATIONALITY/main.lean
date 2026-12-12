import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskSamples
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZIImplication
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Evaluated
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.FirstFrequency
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Enclosures
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Prefix
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePolynomial
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PairCheck

/-!
Portable entry point. The native BKQRH_OZI target additionally derives
the density and Apéry inputs from the two project source packages.
The original ordered prime limits are part of PrimeBKQRH through FromPrimePairs.
The proof of the forward direction uses no classical RH assumption.
-/

namespace BKQ

/-- Portable form of the forward target, with each required result explicit. -/
theorem bkqrh_implies_ozi_portable
    (hd : FixedProgressionDensity) (hw : PrimePolynomialWeyl)
    (ha : AperyAtThree) (hz : ZetaEnclosures) : CX_BKQRH → OZI :=
  bkqrh_implies_ozi_of_inputs hd hw ha hz

/-- Every row has unbounded successful levels. This is a sufficient
arithmetic condition independent of BKQRH and of prime equidistribution. -/
theorem odd_zeta_of_cofinal_pairs (h : ∀ k : ℕ, CofinalPairs k) : AllOddIrrational := by
  apply allOdd_iff_rows.mpr
  intro k
  rw [oddValue_eq_zeta]
  exact irrational_of_cofinal_pairs k (h k)

theorem zeta_five_of_cofinal_pairs (h : CofinalPairs 1) : Irrational (riemannZeta 5).re := by
  have hi := irrational_of_cofinal_pairs 1 h
  norm_num [oddOrder] at hi
  exact hi

theorem zeta_seven_of_cofinal_pairs (h : CofinalPairs 2) : Irrational (riemannZeta 7).re := by
  have hi := irrational_of_cofinal_pairs 2 h
  norm_num [oddOrder] at hi
  exact hi

/-- Local test conditional on an actual prime-series zero and a certified
measurement r of its real part. No critical-line assumption is used. -/
theorem odd_prefix_iff_measurement
    (hw : ProgressionWeyl) (hz : ZetaEnclosures)
    {B : ℂ → ℂ} (hb : FromPrimePairs B) {s : ℂ} (hs : InDisk s) (h0 : B s = 0)
    (K : ℕ) {r : ℝ} (hr : |r - s.re| ≤ (1 / 4 : ℝ)^K / 9) :
    (∀ k : ℕ, 1 ≤ k → k ≤ K → Irrational (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re) ↔
      r - 1 / 2 < 2 * (1 / 4 : ℝ)^K := by
  have hp := evaluation_of_continuation (moments_of_polynomial_inputs tailExpansion hw) hb
  have he := (disk_link hp hb hs).mp h0
  exact (prefix_iff_zeta K).symm.trans
    (measured_prefix K (diskBounds_of_enclosures hz) hs he hr).1

/-- For K = 2 a single reading tests both ζ(3) and ζ(5). -/
theorem zeta_five_of_measurement
    (hw : ProgressionWeyl) (hz : ZetaEnclosures)
    {B : ℂ → ℂ} (hb : FromPrimePairs B) {s : ℂ} (hs : InDisk s) (h0 : B s = 0)
    {r : ℝ} (hr : |r - s.re| ≤ 1 / 144) (hlt : r < 5 / 8) :
    Irrational (riemannZeta 5).re := by
  have ho := (odd_prefix_iff_measurement hw hz hb hs h0 2 (r := r)
    (by simpa only [show (1 / 4 : ℝ)^2 / 9 = 1 / 144 by norm_num] using hr)).mpr
      (by linarith only [hlt])
  have h := ho 2 (by decide) le_rfl
  norm_num at h
  exact h

/-- For K = 3 the test covers all of ζ(3), ζ(5), ζ(7). -/
theorem zeta_seven_of_measurement
    (hw : ProgressionWeyl) (hz : ZetaEnclosures)
    {B : ℂ → ℂ} (hb : FromPrimePairs B) {s : ℂ} (hs : InDisk s) (h0 : B s = 0)
    {r : ℝ} (hr : |r - s.re| ≤ 1 / 576) (hlt : r < 17 / 32) :
    Irrational (riemannZeta 7).re := by
  have ho := (odd_prefix_iff_measurement hw hz hb hs h0 3 (r := r)
    (by simpa only [show (1 / 4 : ℝ)^3 / 9 = 1 / 576 by norm_num] using hr)).mpr
      (by linarith only [hlt])
  have h := ho 3 (by decide) le_rfl
  norm_num at h
  exact h

/-- Only the existence of the continuation is needed to recover the full
coefficient law from information on the tail of the progressions. -/
theorem evaluation_under_bkqrh (hw : ProgressionWeyl)
    (h : PrimeBKQRH) : PrimeLimitEvaluation := by
  obtain ⟨_, hb, _⟩ := h
  exact evaluation_of_continuation (moments_of_polynomial_inputs tailExpansion hw) hb

/-- The arithmetic implication with the original positive index. -/
theorem bkqrh_implies_odd_zeta
    (hw : ProgressionWeyl) (ha : AperyAtThree)
    (hz : ZetaEnclosures) (h : PrimeBKQRH) :
    ∀ k : ℕ, 1 ≤ k → Irrational (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re :=
  odd_from_evaluated_pairs (evaluation_under_bkqrh hw h) ha
    (diskBounds_of_enclosures hz) h

/-- The converse requires only the unweighted prime estimate beyond its two premises.
No disk input or Apéry input is needed here. -/
theorem bkqrh_of_stripRH_and_odd (hw : ProgressionWeyl)
    (hr : StripRH) (ho : AllOddIrrational) : PrimeBKQRH := by
  have hp := evaluation_of_all_odd (moments_of_polynomial_inputs tailExpansion hw) ho
  exact converse_from_evaluated_pairs hp hr ho

/-- BX-06. Each direction supplies the ordered limit evaluation separately. -/
theorem bkqrh_iff_stripRH_and_odd
    (hw : ProgressionWeyl) (ha : AperyAtThree)
    (hz : ZetaEnclosures) :
    PrimeBKQRH ↔ StripRH ∧ AllOddIrrational := by
  constructor
  · intro h
    have hp := evaluation_under_bkqrh hw h
    exact (equivalence_from_evaluated_pairs hp ha (diskBounds_of_enclosures hz)).mp h
  · rintro ⟨hr, ho⟩
    exact bkqrh_of_stripRH_and_odd hw hr ho

/-- Full equivalence with two standard prime inputs in place of cancellation
on the specific filtered progressions. -/
theorem bkqrh_iff_of_prime_polynomials
    (hd : FixedProgressionDensity) (hp : PrimePolynomialWeyl)
    (ha : AperyAtThree) (hz : ZetaEnclosures) :
    PrimeBKQRH ↔ StripRH ∧ AllOddIrrational :=
  bkqrh_iff_stripRH_and_odd (progressionWeyl_of_prime_polynomials hd hp) ha hz

/-- The prime-pair version of the full statement. Only the reverse
implication of the arithmetic criterion uses prime equidistribution. -/
theorem bkqrh_iff_stripRH_and_pairs
    (hw : ProgressionWeyl) (ha : AperyAtThree) (hz : ZetaEnclosures) :
    PrimeBKQRH ↔ StripRH ∧ ∀ k : ℕ, CofinalPairs k := by
  rw [bkqrh_iff_stripRH_and_odd hw ha hz]
  constructor
  · rintro ⟨hr, ho⟩
    refine ⟨hr, fun k => (cofinal_pairs_iff hw k).mpr ?_⟩
    rw [← oddValue_eq_zeta]
    exact allOdd_iff_rows.mp ho k
  · rintro ⟨hr, hc⟩
    exact ⟨hr, odd_zeta_of_cofinal_pairs hc⟩

theorem bkqrh_implies_zeta_five
    (hw : ProgressionWeyl) (ha : AperyAtThree)
    (hz : ZetaEnclosures) (h : PrimeBKQRH) : Irrational (riemannZeta 5).re := by
  have ho := bkqrh_implies_odd_zeta hw ha hz h 2 (by decide)
  norm_num at ho
  exact ho

theorem bkqrh_implies_zeta_seven
    (hw : ProgressionWeyl) (ha : AperyAtThree)
    (hz : ZetaEnclosures) (h : PrimeBKQRH) : Irrational (riemannZeta 7).re := by
  have ho := bkqrh_implies_odd_zeta hw ha hz h 3 (by decide)
  norm_num at ho
  exact ho

end BKQ
