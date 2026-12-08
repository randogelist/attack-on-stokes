import AttackOnCollatz.PrimeSupportCounts

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace AttackOnCollatz
namespace Certificate

/-- Abstract AHVRPNT-style detector for a natural-number support count.

`statistic` is the finite arithmetic statistic, `limitValue` is its reconstructed
spectral limit, and `vanishesWhenEmpty` is the support-localization theorem. A
strictly positive limit then forces the count to be positive at some finite
stage. -/
structure PositiveLimitCountDetector (count : ℕ → ℕ) where
  statistic : ℕ → ℝ
  limitValue : ℝ
  convergence : Tendsto statistic atTop (𝓝 limitValue)
  positiveLimit : 0 < limitValue
  vanishesWhenEmpty :
    ∀ n : ℕ, count n = 0 → statistic n = 0

/-- A positive reconstructed limit together with exact support localization
forces an actual finite support witness. -/
theorem PositiveLimitCountDetector.exists_count_pos
    {count : ℕ → ℕ} (detector : PositiveLimitCountDetector count) :
    ∃ n : ℕ, 0 < count n := by
  have hstat : ∀ᶠ n : ℕ in atTop, 0 < detector.statistic n :=
    detector.convergence.eventually
      (gt_mem_nhds detector.positiveLimit)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hstat
  have hpositive : 0 < detector.statistic N := hN N le_rfl
  have hcountNe : count N ≠ 0 := by
    intro hzero
    have hvanish := detector.vanishesWhenEmpty N hzero
    rw [hvanish] at hpositive
    exact (lt_irrefl (0 : ℝ)) hpositive
  exact ⟨N, Nat.pos_of_ne_zero hcountNe⟩

/-- A moving-cutoff positive-limit detector for the backward-basin prime count
of one target. -/
structure AHVRBasinCountDetector (a : ℕ) where
  cutoff : ℕ → ℕ
  horizon : ℕ → ℕ
  detector : PositiveLimitCountDetector (fun n =>
    basinPrimeCount a (cutoff n) (horizon n))

/-- One positive-limit detector produces one positive finite basin count. -/
theorem AHVRBasinCountDetector.countPositive {a : ℕ}
    (detector : AHVRBasinCountDetector a) :
    ∃ X T : ℕ, 0 < basinPrimeCount a X T := by
  obtain ⟨n, hn⟩ := detector.detector.exists_count_pos
  exact ⟨detector.cutoff n, detector.horizon n, hn⟩

/-- Target-wise AHVR positive-limit detectors for every admissible backward
basin. The structure remains explicit and no donor theorem is imported by this
name. -/
def AHVRBasinDetectorFamily : Prop :=
  ∀ a : ℕ, 0 < a → a % 3 ≠ 0 →
    Nonempty (AHVRBasinCountDetector a)

/-- A complete basin-detector family supplies the first finite count-positivity
input. -/
theorem AHVRBasinDetectorFamily.toCountPositivity
    (family : AHVRBasinDetectorFamily) : BasinPrimeCountPositivity := by
  intro a ha hthree
  obtain ⟨detector⟩ := family a ha hthree
  exact detector.countPositive

/-- A moving-cutoff positive-limit detector for the strict smaller-prime
coalescence count of one source prime. -/
structure AHVRPrimeDescentCountDetector (p : ℕ) where
  cutoff : ℕ → ℕ
  horizon : ℕ → ℕ
  detector : PositiveLimitCountDetector (fun n =>
    primeDescentCount p (cutoff n) (horizon n))

/-- One positive-limit detector produces one positive finite strict-descent
count. -/
theorem AHVRPrimeDescentCountDetector.countPositive {p : ℕ}
    (detector : AHVRPrimeDescentCountDetector p) :
    ∃ X T : ℕ, 0 < primeDescentCount p X T := by
  obtain ⟨n, hn⟩ := detector.detector.exists_count_pos
  exact ⟨detector.cutoff n, detector.horizon n, hn⟩

/-- Prime-wise AHVR positive-limit detectors for every prime above two. -/
def AHVRPrimeDescentDetectorFamily : Prop :=
  ∀ p : ℕ, Nat.Prime p → 2 < p →
    Nonempty (AHVRPrimeDescentCountDetector p)

/-- A complete strict-descent detector family supplies the second finite
count-positivity input. -/
theorem AHVRPrimeDescentDetectorFamily.toCountPositivity
    (family : AHVRPrimeDescentDetectorFamily) :
    PrimeDescentCountPositivity := by
  intro p hp htwo
  obtain ⟨detector⟩ := family p hp htwo
  exact detector.countPositive

end Certificate

/-- Two families of positive AHVRPNT-style support detectors imply positive
Collatz through the finite-count closure. -/
theorem COLLATZ_FROM_AHVR_POSITIVE_LIMIT_SUPPORT_DETECTORS
    (basin : Certificate.AHVRBasinDetectorFamily)
    (descent : Certificate.AHVRPrimeDescentDetectorFamily) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_TWO_FINITE_PRIME_COUNT_POSITIVITY
    basin.toCountPositivity descent.toCountPositivity

/-- Frozen A-Tier receiving theorem for the AHVRPNT detector route. The
historical reconstruction theorem can discharge the convergence fields only
after an exact statistic/test-function adapter is supplied; positivity and
support localization remain separate explicit obligations. -/
theorem COLLATZ_A_TIER_AHVR_POSITIVE_DETECTOR_CLOSURE
    (basin : Certificate.AHVRBasinDetectorFamily)
    (descent : Certificate.AHVRPrimeDescentDetectorFamily) :
    Certificate.PositiveCollatz :=
  COLLATZ_FROM_AHVR_POSITIVE_LIMIT_SUPPORT_DETECTORS basin descent

end AttackOnCollatz
