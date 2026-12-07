import MasterPackage.Challengers
import GoldbachConjecture.QuarterScaleReceiving

set_option autoImplicit false
noncomputable section

open Filter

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

end MasterPackage.ArithmeticSpecialisations
