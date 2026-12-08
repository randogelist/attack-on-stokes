import Zeta7Spine.NativeFamilyClosure_uncompiled
import Zeta7Spine.NativeNormalizationCompatibility_uncompiled
import Zeta7Spine.NativePrimeCostCompatibility_uncompiled
import Zeta7Spine.SeriesIsolation.Identification_uncompiled
import SelfContainedZeta7.StrongConditionalClosure

/-!
Preserve the exact original public theorem signature. A finite list readout
is chosen for each original rational numerator; every finite object and
every research field is transported through equalities, never through an
unproved stronger research assertion.

This compatibility root is separate from the independent native-arithmetic
receiver. The native receiver does not import this module or the original
polynomial closure. No final certification or RE discharge.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial

namespace Zeta7Spine.NativeFamilyStandardAdapter

open Zeta7Native
open Zeta7Spine.NativeMomentCompatibility
open Zeta7Spine.NativePoleMomentCompatibility
open Zeta7Spine.NativeNormalizationCompatibility
open Zeta7Spine.NativePrimeCostCompatibility

namespace Original
export SelfContainedZeta7
  (Zeta7MomentFamily weightedMomentFiniteDifference actualNormalizedMoment
   actualFullPencilDenominator actualFullPencilCost RE01_WeightedKummerSmith
   RE02_FullPencilSmithTransfer RE03Data RE03_AggregateProvider
   RE04_ActualAnalyticEnergy)
end Original

namespace Native
export Zeta7Spine.NativeFamilyClosure
  (evalRatReal evalIntReal fullPencilCost RE01_WeightedKummerSmith
   RE02_FullPencilSmithTransfer RE03Data RE03_AggregateProvider
   RE04_ActualAnalyticEnergy strongConditionalClosure)
end Native

/-- An exact rational list readout for each original numerator. The choice
here is only a representation map, not the native constructive generator. -/
def toNativeFamily (F : Original.Zeta7MomentFamily) : MomentFamilyCore where
  dimension := F.dimension
  numerator := fun k => Classical.choose (toPolynomial_surjective (F.numerator k))
  poles := F.poles
  dimension_bound := F.dimension_bound

theorem numerator_eq (F : Original.Zeta7MomentFamily) (k : Nat) :
    toPolynomial ((toNativeFamily F).numerator k) = F.numerator k :=
  Classical.choose_spec (toPolynomial_surjective (F.numerator k))

theorem weightedMomentFiniteDifferenceCore_eq (order step start : Nat) :
    weightedMomentFiniteDifferenceCore order step start =
      Original.weightedMomentFiniteDifference order step start := by
  unfold weightedMomentFiniteDifferenceCore SelfContainedZeta7.weightedMomentFiniteDifference
  simp only [sumRatFin_eq_sum, chooseCore_eq_choose, monomialMomentCore_eq,
    Fin.sum_univ_eq_sum_range]

theorem raw_eq (F : Original.Zeta7MomentFamily) (k : Nat) :
    toPolynomial ((toNativeFamily F).raw k) =
      AffineMomentDeterminant.momentDeterminant (F.numerator k) (F.poles k) := by
  unfold MomentFamilyCore.raw
  rw [native_pole_moment_determinant_eq, numerator_eq] <;> rfl

theorem normalized_eq (F : Original.Zeta7MomentFamily) (k : Nat) :
    toPolynomial ((toNativeFamily F).normalized k) =
      Original.actualNormalizedMoment F k := by
  rw [MomentFamilyCore.normalized, positiveNormalizeCore_eq, raw_eq] <;> rfl

theorem denominator_eq (F : Original.Zeta7MomentFamily) (k : Nat) :
    (toNativeFamily F).denominator k = Original.actualFullPencilDenominator F k := by
  rw [MomentFamilyCore.denominator, commonDenominator_eq, normalized_eq] <;> rfl

theorem cost_eq (F : Original.Zeta7MomentFamily) (k p : Nat) :
    Native.fullPencilCost (toNativeFamily F) k p = Original.actualFullPencilCost F k p := by
  unfold Zeta7Spine.NativeFamilyClosure.fullPencilCost MomentFamilyCore.primeCost
    SelfContainedZeta7.actualFullPencilCost
  rw [primeCostCore_eq_factorization, denominator_eq]

theorem cleared_eq (F : Original.Zeta7MomentFamily) (k : Nat) :
    toIntegerPolynomial ((toNativeFamily F).cleared k) =
      CanonicalNormalization.integerPolynomial (Original.actualNormalizedMoment F k) := by
  rw [MomentFamilyCore.cleared, clearCoefficients_eq, normalized_eq]

theorem toPolynomial_eval₂_real (p : RatPolynomial) (x : ℝ) :
    (toPolynomial p).eval₂ (Rat.castHom ℝ) x = Native.evalRatReal p x := by
  induction p with
  | nil => simp [toPolynomial, Zeta7Spine.NativeFamilyClosure.evalRatReal]
  | cons c cs ih =>
      simp [toPolynomial, Zeta7Spine.NativeFamilyClosure.evalRatReal, ih]

theorem raw_real_eq (F : Original.Zeta7MomentFamily) (k : Nat) (x : ℝ) :
    Native.evalRatReal ((toNativeFamily F).raw k) x =
      (AffineMomentDeterminant.momentDeterminant (F.numerator k) (F.poles k)).eval₂
        (Rat.castHom ℝ) x := by
  rw [← toPolynomial_eval₂_real, raw_eq]

theorem normalized_real_eq (F : Original.Zeta7MomentFamily) (k : Nat) (x : ℝ) :
    Native.evalRatReal ((toNativeFamily F).normalized k) x =
      (Original.actualNormalizedMoment F k).eval₂ (Rat.castHom ℝ) x := by
  rw [← toPolynomial_eval₂_real, normalized_eq]

theorem RE01_equivalent :
    Native.RE01_WeightedKummerSmith ↔ Original.RE01_WeightedKummerSmith := by
  constructor
  · intro H
    constructor
    simpa only [weightedMomentFiniteDifferenceCore_eq, isPrimeCore_iff_prime,
      Nat.coprime_iff_gcd_eq_one] using H.finite_difference_divisibility
  · intro H
    constructor
    simpa only [weightedMomentFiniteDifferenceCore_eq, isPrimeCore_iff_prime,
      Nat.coprime_iff_gcd_eq_one] using H.finite_difference_divisibility

def transportRE01 (K : Original.RE01_WeightedKummerSmith) :
    Native.RE01_WeightedKummerSmith := RE01_equivalent.mpr K

def transportRE02 (F : Original.Zeta7MomentFamily)
    (K : Original.RE01_WeightedKummerSmith)
    (S : Original.RE02_FullPencilSmithTransfer F K) :
    Native.RE02_FullPencilSmithTransfer (toNativeFamily F) (transportRE01 K) where
  localSmithBound := S.localSmithBound
  actual_full_pencil_cost := fun k p => (cost_eq F k p).trans_le (S.actual_full_pencil_cost k p)

def transportRE03Data (F : Original.Zeta7MomentFamily) (R : Original.RE03Data F) :
    Native.RE03Data (toNativeFamily F) where
  Lsmall := R.Lsmall
  Llarge := R.Llarge
  q := R.q
  eta := R.eta
  a := R.a
  e := R.e
  w := R.w
  denominator_split := fun k => (denominator_eq F k).trans (R.denominator_split k)
  nonnegative_w := R.nonnegative_w
  strict_threshold := R.strict_threshold
  multiplier_bound := R.multiplier_bound
  vanishing_error := R.vanishing_error
  exact_readout := R.exact_readout
  cofinal_recovery := R.cofinal_recovery

def transportRE03 (F : Original.Zeta7MomentFamily)
    (K : Original.RE01_WeightedKummerSmith)
    (A : Original.RE03_AggregateProvider F K) :
    Native.RE03_AggregateProvider (toNativeFamily F) (transportRE01 K) :=
  ⟨transportRE02 F K A.smith, transportRE03Data F A.data⟩

theorem RE04_equivalent (F : Original.Zeta7MomentFamily) (R : Original.RE03Data F) :
    Native.RE04_ActualAnalyticEnergy (toNativeFamily F) (transportRE03Data F R) ↔
      Original.RE04_ActualAnalyticEnergy F R := by
  constructor
  · intro H
    constructor
    · simpa only [raw_real_eq, SeriesIsolation.Identification.riemannZeta_seven_re_eq]
        using H.raw_positive
    · simpa only [normalized_real_eq, transportRE03Data,
        SeriesIsolation.Identification.riemannZeta_seven_re_eq] using H.arbitrary_slack
  · intro H
    constructor
    · simpa only [raw_real_eq, SeriesIsolation.Identification.riemannZeta_seven_re_eq]
        using H.raw_positive
    · simpa only [normalized_real_eq, transportRE03Data,
        SeriesIsolation.Identification.riemannZeta_seven_re_eq] using H.arbitrary_slack

/-- Same statement as the original public receiver, using the new native
arithmetic receiver and the separate standard zeta identification. -/
theorem strongConditionalClosureViaNative
    (F : Original.Zeta7MomentFamily)
    (K : Original.RE01_WeightedKummerSmith)
    (A : Original.RE03_AggregateProvider F K)
    (H : Original.RE04_ActualAnalyticEnergy F A.data) :
    Irrational (riemannZeta (7 : ℂ)).re := by
  rw [SeriesIsolation.Identification.riemannZeta_seven_re_eq]
  exact Native.strongConditionalClosure (toNativeFamily F) (transportRE01 K)
    (transportRE03 F K A) ((RE04_equivalent F A.data).mpr H)

end Zeta7Spine.NativeFamilyStandardAdapter
