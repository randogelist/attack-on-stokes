import MasterPackage.WeilIntegerZeroCountReceiptV45_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.WeilRoundedIntervalPacketV45

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open AttackOnTPC.TraceReceiver
open AttackOnTPC.UniversalShiftedEdge
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilFiniteKernelStabilityV42
open WeilNormalizedKernelErrorV43
open WeilFiniteZeroCountingV43
open WeilNormalizedPacketV44
open WeilIntegerZeroCountReceiptV45
open WeilLocalThreeHalvesHeight_uncompiled
open WeilLocalNumericalMargin_uncompiled
open WeilNumericalCountingV43

/-! UNCOMPILED. After exact integer rounding the weight error is zero.
Use the known listed mass for the remaining ordinate and normalized
kernel tolerances. An independent tight count verifies completeness.
All approximation and counting certificates are explicit inputs. -/

structure RoundedWindowData (M : ℕ) where
  list : RoundedZeroList M
  center : ℝ → ℝ
  kernelValue : ℕ → ℝ → ℝ
  correctionValue : ℕ → ℝ
  output : ℕ → ℝ

namespace RoundedWindowData
variable {M : ℕ} (P : RoundedWindowData M)

def toPacket (hComplete : CompleteZeroWindow M P.list.zeros) :
    NormalizedPacket M where
  zeros := P.list.zeros
  complete := hComplete
  inside := P.list.inside
  center := P.center
  weight := fun t => (P.list.weight t : ℝ)
  kernelValue := P.kernelValue
  correctionValue := P.correctionValue
  output := P.output

theorem roundedWeightError_zero
    (hComplete : CompleteZeroWindow M P.list.zeros) :
    (P.toPacket hComplete).weightError = 0 := by
  unfold NormalizedPacket.weightError
  apply Finset.sum_eq_zero
  intro t ht
  change |(P.list.weight t : ℝ) - (multiplicity principal t : ℝ)| = 0
  rw [P.list.weight_exact t ht, sub_self, abs_zero]

/-- Reallocate the former multiplicity allowance to zero locations.
Both tolerances use the recovered finite mass, not an asymptotic count. -/
def locationTolerance (X : ℕ) : ℝ :=
  Real.sqrt (X : ℝ) / (384 * (P.list.mass + 1))

def kernelTolerance : ℝ := 1 / (128 * (P.list.mass + 1))

theorem locationTolerance_sound
    (X : ℕ) (hComplete : CompleteZeroWindow M P.list.zeros)
    (hLoc : ∀ t ∈ P.list.zeros, |t - P.center t| ≤ P.locationTolerance X) :
    (P.toPacket hComplete).locationError ≤ Real.sqrt (X : ℝ) / 384 := by
  change zeroLocationBudget P.list.zeros P.center ≤ _
  apply UNIFORM_LOCATION_TOLERANCE_SOUND X P.list.zeros P.center
  intro t ht
  have hh := hLoc t ht
  unfold uniformLocationTolerance
  rw [← P.list.mass_eq_retained]
  exact hh

theorem kernelTolerance_sound (n : ℕ)
    (hComplete : CompleteZeroWindow M P.list.zeros)
    (hKernel : ∀ t ∈ P.list.zeros,
      |P.kernelValue n t - normalizedKernel M n (P.center t)| ≤ P.kernelTolerance) :
    (P.toPacket hComplete).kernelError n ≤ 1/128 := by
  have hw := P.list.mass_nonneg
  have hden : 0 < 128 * (P.list.mass + 1) := by linarith
  change (∑ t ∈ P.list.zeros, |(P.list.weight t : ℝ)| *
    |P.kernelValue n t - normalizedKernel M n (P.center t)|) ≤ _
  calc
    _ ≤ ∑ t ∈ P.list.zeros, (P.list.weight t : ℝ) * P.kernelTolerance := by
      apply Finset.sum_le_sum
      intro t ht
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hKernel t ht) (Nat.cast_nonneg _)
    _ = P.list.mass * P.kernelTolerance := by
      unfold RoundedZeroList.mass
      rw [Finset.sum_mul]
    _ ≤ _ := by
      unfold kernelTolerance
      rw [← mul_div_assoc, mul_one]
      apply (div_le_iff₀ hden).mpr
      linarith

/-- Per-entry tolerances and independently certified normalized
correction and arithmetic radii imply the full 1/32 numerical bound.
No multiplicity approximation error remains. -/
structure PrecisionBudget (X Y : ℕ) : Prop where
  location : ∀ t ∈ P.list.zeros, |t - P.center t| ≤ P.locationTolerance X
  kernel : ∀ n : ℕ, X < n → n ≤ Y+2 → ∀ t ∈ P.list.zeros,
    |P.kernelValue n t - normalizedKernel M n (P.center t)| ≤ P.kernelTolerance
  correction : ∀ n : ℕ, X < n → n ≤ Y+2 →
    |P.correctionValue n - readoutScale n * AttackOnTPC.WeilKernel.correction n| ≤ 1/128
  rounding : ∀ n : ℕ, X < n → n ≤ Y+2 →
    |P.output n - (P.correctionValue n -
      ∑ t ∈ P.list.zeros, (P.list.weight t : ℝ) * P.kernelValue n t)| ≤ 1/128

theorem ROUNDED_PACKET_ERROR_BOUND (X Y n : ℕ) (hX : 1 ≤ X)
    (hComplete : CompleteZeroWindow M P.list.zeros)
    (h : P.PrecisionBudget X Y) (hnX : X < n) (hnY : n ≤ Y+2) :
    |P.output n - middleReadout M n| ≤ 1/32 := by
  let Q := P.toPacket hComplete
  have hn : 2 ≤ n := by omega
  have hs : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hsle := Real.sqrt_le_sqrt (show (X : ℝ) ≤ (n : ℝ) by
    exact_mod_cast hnX.le)
  have hLoc : (3 / Real.sqrt (n : ℝ)) * Q.locationError ≤ 1/128 := by
    calc
      _ ≤ (3 / Real.sqrt (n : ℝ)) * (Real.sqrt (X : ℝ) / 384) :=
        mul_le_mul_of_nonneg_left (P.locationTolerance_sound X hComplete h.location)
          (by positivity)
      _ ≤ (3 / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / 384) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsle (by norm_num))
          (by positivity)
      _ = _ := by field_simp [hs.ne'] <;> ring
  have hK : Q.kernelError n ≤ 1/128 :=
    P.kernelTolerance_sound n hComplete (h.kernel n hnX hnY)
  have hC : Q.correctionError n ≤ 1/128 := h.correction n hnX hnY
  have hR : Q.roundingError n ≤ 1/128 := h.rounding n hnX hnY
  have hW : Q.weightError = 0 := P.roundedWeightError_zero hComplete
  have he := Q.NORMALIZED_PACKET_OUTPUT_ERROR n hn
  rw [hW, mul_zero, add_zero] at he
  change |P.output n - middleReadout M n| ≤ 1/32
  exact he.trans (by linarith only [hLoc, hK, hC, hR])

end RoundedWindowData

/-- The receiving theorem no longer assumes completeness or exact
weights as separate premises. It derives both from the strict
half-unit weight enclosures and the tight independent upper count.
It does NOT produce those certificates or a numerical zero list. -/
theorem TIGHT_COUNT_ROUNDED_PACKET_TO_EXACT_WINDOW_SETS
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a X Y : ℕ) (ha : 0 < a) (hScale : 9216 * C ≤ (a : ℝ))
    (haX : a ≤ X) (hX : 5 ≤ X) (hXY : X < Y) (hY : Y ≤ 2*X)
    (P : RoundedWindowData (localThreeHalvesHeight a Y)) (U : ℝ)
    (hUpper : boundedZeroCount (localThreeHalvesHeight a Y + 1) ≤ U)
    (hTight : U < P.list.mass + 1) (h : P.PrecisionBudget X Y) :
    numericalPrimeSet P.output X Y = literalPrimeSet X Y ∧
      numericalTwinSet P.output X Y = literalTwinSet X Y := by
  have hComplete := P.list.COMPLETE_OF_TIGHT_UPPER_COUNT hS U hUpper hTight
  have hNum : LocalNumericalAccuracy a X Y P.output := by
    intro n hnX hnY
    exact P.ROUNDED_PACKET_ERROR_BOUND X Y n (by omega) hComplete h hnX hnY
  exact THREE_HALVES_NUMERICAL_SETS_EXACT hS hW hRH C hC hCount
    a X Y ha hScale haX hX hXY hY P.output hNum

end MasterPackage.WeilRoundedIntervalPacketV45
