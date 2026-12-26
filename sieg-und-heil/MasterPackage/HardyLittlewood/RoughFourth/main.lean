import MasterPackage.HardyLittlewood.RoughFourth.Spine.Accuracy
import MasterPackage.HardyLittlewood.RoughFourth.Spine.Support

/-!
# Rough fourth moment for fixed even prime gaps, revision 9

PreLean source. The original upper test uses AnalyticInputs.
The observed-total test uses the weaker signed comparison ProjectedInputs.
The upper bounds are unresolved.
The full fixed-shift conjecture quantifies over arbitrary admissible patterns.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace MasterPackage.HardyLittlewood.RoughFourth

open MasterPackage.ArithmeticSpecialisations MasterPackage.AffineSingularSeriesPositivityV33
open MasterPackage.AffinePrimePowerNativeBoundV32

/-- Equation (131). The implicit constant may depend on the prescribed gap. -/
theorem ROUGH_FOURTH_RATE {h : ℕ} (H : AnalyticInputs h (pairSeries h)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop,
      |excess h (pairSeries h) j - (deviation h (pairSeries h))^2| ≤ C / (j : ℝ) :=
  H.rate

/-- The gap and the accuracy are independent. X tends to infinity first. -/
theorem ROUGH_FOURTH_IFF_PAIR {h : ℕ} (hh : 0 < h) (he : 2 ∣ h)
    (H : AnalyticInputs h (pairSeries h)) :
    UpperTest h (pairSeries h) ↔ ShiftPatternLaw (pairPattern h) :=
  H.test_iff_log.trans (log_iff_native hh he)

/-- An explicit ordinary prime-pair count on (X, 2X]. -/
theorem ROUGH_FOURTH_IFF_DYADIC_COUNT {h : ℕ} (H : AnalyticInputs h (pairSeries h)) :
    UpperTest h (pairSeries h) ↔
      Tendsto (fun X : ℕ => ((Real.log (X : ℝ)) ^ 2 / (X : ℝ)) *
        (((Finset.Ioc X (2 * X)).filter (fun n => n.Prime ∧ (n + h).Prime)).card : ℝ))
        atTop (𝓝 (pairSeries h)) := by
  have heq : countMean h = fun X : ℕ => ((Real.log (X : ℝ)) ^ 2 / (X : ℝ)) *
      (((Finset.Ioc X (2 * X)).filter (fun n => n.Prime ∧ (n + h).Prime)).card : ℝ) :=
    funext (countMean_eq_card h)
  rw [← heq]
  exact H.test_iff_count

/-- Apply the project's deweighting theorem after recovering the prefix law. -/
theorem ROUGH_FOURTH_TO_PREFIX_COUNT {h : ℕ} (hh : 0 < h)
    (H : AnalyticInputs h (pairSeries h)) (hu : UpperTest h (pairSeries h)) :
    Tendsto (fun X : ℕ => (primeTupleCount (pairPattern h) X : ℝ) *
      (Real.log (X : ℝ)) ^ 2 / (X : ℝ)) atTop (𝓝 (pairSeries h)) := by
  have hw := (log_iff_weighted hh (pairSeries h)).mp (H.test_iff_log.mp hu)
  have hc := count_limit_of_weighted (pairPattern h) (pair_slopes h) hw
  have hcard : (pairPattern h).shifts.card = 2 := Finset.card_pair hh.ne
  rw [hcard] at hc
  exact hc

theorem ROUGH_FOURTH_IFF_TWINS (H : AnalyticInputs 2 (pairSeries 2)) :
    UpperTest 2 (pairSeries 2) ↔ TwinPairSector :=
  ROUGH_FOURTH_IFF_PAIR (by decide : 0 < (2 : ℕ)) (dvd_refl 2) H

/-- The qualitative consequence still requires the upper estimate at gap two. -/
theorem ROUGH_FOURTH_TO_TPC (H : AnalyticInputs 2 (pairSeries 2))
    (hu : UpperTest 2 (pairSeries 2)) : AttackOnTPC.TwinPrimeConjecture :=
  TWIN_PAIR_SECTOR_AND_POSITIVE_SERIES_TO_TPC
    ((ROUGH_FOURTH_IFF_TWINS H).mp hu) TWIN_SINGULAR_SERIES_POS

theorem ROUGH_FOURTH_IFF_PAIR_SECTOR
    (H : ∀ h : ℕ, 0 < h → 2 ∣ h → AnalyticInputs h (pairSeries h)) :
    (∀ h : ℕ, 0 < h → 2 ∣ h → UpperTest h (pairSeries h)) ↔ PrimePairSector := by
  constructor
  · intro hup h hh he
    exact (ROUGH_FOURTH_IFF_PAIR hh he (H h hh he)).mp (hup h hh he)
  · intro laws h hh he
    exact (ROUGH_FOURTH_IFF_PAIR hh he (H h hh he)).mpr (laws h hh he)

/-- Construct the revision 8 input using one model upper estimate, the
ordinary prime windows, and arithmetic on the two uncut rows, two prime
orientations and the indicated squarefree exceptional set. -/
theorem ROUGH_FOURTH_INPUTS {h : ℕ} (hh : 0 < h) (he : 2 ∣ h)
    (P : ∀ᶠ X : ℕ in atTop, PrimeWindows X) (B : ModelBound)
    (R : SieveEstimates h (pairSeries h)) : AnalyticInputs h (pairSeries h) :=
  inputs_of_sieve hh he P B R

theorem ROUGH_FOURTH_SEPARATE_IFF_PAIR {h : ℕ} (hh : 0 < h) (he : 2 ∣ h)
    (H : AnalyticInputs h (pairSeries h)) :
    SeparateUpper h (pairSeries h) ↔ ShiftPatternLaw (pairPattern h) :=
  H.separate_iff.trans (ROUGH_FOURTH_IFF_PAIR hh he H)

/-- The adjusted comparison uses neither an independent bound on the pair
count nor a uniform cap on the finite calibration. -/
theorem ROUGH_FOURTH_ADJUSTED_IFF_PAIR {h : ℕ} (hh : 0 < h) (he : 2 ∣ h)
    (H : ProjectedInputs h (pairSeries h)) :
    AdjustedUpper h (pairSeries h) ↔ ShiftPatternLaw (pairPattern h) :=
  H.upper_iff_count.trans ((logMean_iff_countMean h (pairSeries h)).symm.trans
    (log_iff_native hh he))

theorem ROUGH_FOURTH_ADJUSTED_FROM_SIEVE {h : ℕ} (hh : 0 < h) (he : 2 ∣ h)
    (P : ∀ᶠ X : ℕ in atTop, PrimeWindows X)
    (R : SieveEstimates h (pairSeries h)) :
    AdjustedUpper h (pairSeries h) ↔ ShiftPatternLaw (pairPattern h) :=
  ROUGH_FOURTH_ADJUSTED_IFF_PAIR hh he (projected_of_sieve hh he P R)

theorem ROUGH_FOURTH_ADJUSTED_IFF_ORIGINAL {h : ℕ} {S : ℝ}
    (H : AnalyticInputs h S) : AdjustedUpper h S ↔ UpperTest h S :=
  H.projected.upper_iff_count.trans H.test_iff_count.symm

theorem ROUGH_FOURTH_ADJUSTED_IFF_TWINS (H : ProjectedInputs 2 (pairSeries 2)) :
    AdjustedUpper 2 (pairSeries 2) ↔ TwinPairSector :=
  ROUGH_FOURTH_ADJUSTED_IFF_PAIR (by decide : 0 < (2:ℕ)) (dvd_refl 2) H

theorem ROUGH_FOURTH_ADJUSTED_IFF_PAIR_SECTOR
    (H : ∀ h : ℕ, 0 < h → 2 ∣ h → ProjectedInputs h (pairSeries h)) :
    (∀ h : ℕ, 0 < h → 2 ∣ h → AdjustedUpper h (pairSeries h)) ↔ PrimePairSector := by
  constructor
  · intro hup h hh he
    exact (ROUGH_FOURTH_ADJUSTED_IFF_PAIR hh he (H h hh he)).mp (hup h hh he)
  · intro laws h hh he
    exact (ROUGH_FOURTH_ADJUSTED_IFF_PAIR hh he (H h hh he)).mpr (laws h hh he)

end MasterPackage.HardyLittlewood.RoughFourth
