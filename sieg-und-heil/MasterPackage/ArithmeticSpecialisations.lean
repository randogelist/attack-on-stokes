import MasterPackage.Challengers
import GoldbachConjecture.QuarterScaleReceiving
import AttackOnTPC.ArithmeticCore

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.ArithmeticSpecialisations

open ChallengerDefinitions
open GoldbachConjecture

/-- Full quantitative affine correlation sector. -/
abbrev AffineSector : Prop :=
  FiniteAffineSystem.AffineHardyLittlewoodConjecture

/-- Full weighted fixed-shift Hardy--Littlewood sector. -/
abbrev FixedShiftSector : Prop :=
  ShiftPattern.HardyLittlewoodFixedShiftConjecture

/-- The per-pattern fixed-shift law. -/
def ShiftPatternLaw (H : ShiftPattern) : Prop :=
  H.Nonempty → H.Admissible →
    H.SingularSeriesConverges ∧
      Tendsto
        (fun X : ℕ => H.weightedCorrelation X / (X : ℝ))
        atTop
        (𝓝 H.singularSeries)

/-- Two-point fixed-shift pattern of gap d. -/
def pairPattern (d : ℕ) : ShiftPattern where
  shifts := {0, d}

/-- All fixed positive even-gap weighted pair laws. -/
def PrimePairSector : Prop :=
  ∀ d : ℕ, 0 < d → 2 ∣ d → ShiftPatternLaw (pairPattern d)

/-- The weighted twin-pair law at the distinguished gap two. -/
def TwinPairSector : Prop :=
  ShiftPatternLaw (pairPattern 2)

/--
The project-native Goldbach reflection sector: actual prime-pair weighted mass
has a positive quarter-scale tail margin.
-/
abbrev GoldbachReflectionSector : Prop :=
  QuarterScaleArithmetic.QuarterScaleMargin FiniteCore.weightedCount

/-- Equal-slope systems are automatically positive-slope eligible once the
shift pattern is nonempty and admissible. -/
theorem shiftPattern_eligible
    (H : ShiftPattern)
    (hne : H.Nonempty) (hadm : H.Admissible) :
    H.toAffineSystem.Eligible := by
  constructor
  · change
      (H.shifts.image (fun h => (⟨1, h⟩ : AffineForm))).Nonempty
    simpa [ShiftPattern.Nonempty] using hne
  constructor
  · intro L hL
    change
      L ∈ H.shifts.image (fun h => (⟨1, h⟩ : AffineForm)) at hL
    rcases Finset.mem_image.mp hL with ⟨h, _hh, hEq⟩
    subst L
    norm_num
  · exact hadm

/-- Quantitative all-affine Hardy--Littlewood specializes to fixed shifts. -/
theorem AFFINE_HARDY_LITTLEWOOD_TO_FIXED_SHIFT
    (h : AffineSector) :
    FixedShiftSector := by
  intro H hne hadm
  have hs := h H.toAffineSystem (shiftPattern_eligible H hne hadm)
  simpa [ShiftPattern.SingularSeriesConverges,
    ShiftPattern.weightedCorrelation, ShiftPattern.singularSeries] using hs

/-- Full fixed-shift Hardy--Littlewood restricts to every fixed even pair gap. -/
theorem FIXED_SHIFT_TO_PRIME_PAIR_SECTOR
    (h : FixedShiftSector) :
    PrimePairSector := by
  intro d _hd _heven
  simpa [ShiftPatternLaw] using h (pairPattern d)

/-- The pair sector restricts to the distinguished twin gap. -/
theorem PRIME_PAIR_SECTOR_TO_TWIN_PAIR
    (h : PrimePairSector) :
    TwinPairSector := by
  exact h 2 (by norm_num) (by norm_num)

/-- The existing Goldbach receiving theorem turns the reflection margin into
literal eventual Strong Goldbach. -/
theorem GOLDBACH_REFLECTION_TO_EVENTUAL_STRONG_GOLDBACH
    (h : GoldbachReflectionSector) :
    QuarterScaleArithmetic.EventualStrongGoldbach :=
  QuarterScaleReceiving.eventualGoldbach_of_weightedMargin h

/-- Number of simultaneous affine-prime hits in one finite tail window. -/
def affineTailPrimePatternCount
    (S : FiniteAffineSystem) (R X : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc R X).filter (fun n => S.PrimePatternAt n)).card

/--
A quantitative finite-window affine sector stronger than qualitative Dickson:
every eligible affine system has a simultaneous prime hit in some finite tail
window beyond every requested lower bound.
-/
def AffineTailPrimeCountPositiveSector : Prop :=
  ∀ S : FiniteAffineSystem, S.Eligible →
    ∀ R : ℕ, ∃ X : ℕ, R ≤ X ∧ 0 < affineTailPrimePatternCount S R X

/-- Finite positive tail counts imply the literal Dickson challenger. -/
theorem AFFINE_TAIL_PRIME_COUNT_POSITIVE_TO_DICKSON
    (h : AffineTailPrimeCountPositiveSector) :
    FiniteAffineSystem.DicksonConjecture := by
  classical
  intro S hEligible R
  obtain ⟨X, _hRX, hcount⟩ := h S hEligible R
  have hnonempty :
      ((Finset.Icc R X).filter (fun n => S.PrimePatternAt n)).Nonempty :=
    Finset.card_pos.mp hcount
  obtain ⟨n, hn⟩ := hnonempty
  have hmem := Finset.mem_filter.mp hn
  have hinterval := Finset.mem_Icc.mp hmem.1
  exact ⟨n, hinterval.1, hmem.2⟩

/-- Existing GP tail specialization for the twin-prime sector. -/
abbrev TwinGPTailSector : Prop :=
  AttackOnTPC.GPTailFloor

/-- The project already proves the twin GP tail condition equivalent to TPC. -/
theorem TWIN_GP_TAIL_TO_TPC
    (h : TwinGPTailSector) :
    AttackOnTPC.TwinPrimeConjecture :=
  AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.mpr h

/--
All-range Goldbach reflection positivity, stated on the existing exact
prime-only logarithmic weighted count.
-/
def GoldbachAllRangeWeightedPositiveSector : Prop :=
  ∀ N : ℕ, 4 ≤ N → 2 ∣ N → 0 < FiniteCore.weightedCount N

/-- Positive actual weighted count gives a literal prime pair at every even N. -/
theorem GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE_TO_STRONG_GOLDBACH
    (h : GoldbachAllRangeWeightedPositiveSector) :
    FiniteCore.StrongGoldbach := by
  intro N h4 heven
  exact FiniteCore.pair_of_weightedCount_pos (h N h4 heven)

end MasterPackage.ArithmeticSpecialisations
