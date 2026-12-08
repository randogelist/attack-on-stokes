import MasterPackage.WeilLocalPacketBudgetV44_uncompiled
import Mathlib.Algebra.Order.Floor.Semiring

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.WeilIntegerZeroCountReceiptV45

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open AttackOnTPC.TraceReceiver
open AttackOnTPC.UniversalShiftedEdge
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilFiniteKernelStabilityV42
open WeilFiniteZeroCountingV43

/-! UNCOMPILED. Exact integer recovery from a strict half-unit
multiplicity enclosure, and completeness from a tight independent
upper count. The list is still anchored at distinct actual ordinates.
An asymptotic zero-count bound alone is NOT a completeness certificate.
The upper count here concerns the closed interval [-M-1,M+1]. -/

def roundedMultiplicity (w : ℝ) : ℕ := Nat.floor (w + 1/2)

theorem ROUND_MULTIPLICITY_OF_STRICT_HALF_ERROR
    (w : ℝ) (m : ℕ) (h : |w - (m : ℝ)| < 1/2) :
    roundedMultiplicity w = m := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hw : 0 ≤ w + 1/2 := by linarith
  unfold roundedMultiplicity
  exact (Nat.floor_eq_iff hw).2 ⟨by linarith, by linarith⟩

/-- Distinct actual ordinates, each with a certified approximate weight.
This does not assert that a numerical list has been isolated or matched. -/
structure RoundedZeroList (M : ℕ) where
  zeros : Finset ℝ
  inside : ∀ t ∈ zeros, |t| ≤ (M : ℝ) + 1
  estimate : ℝ → ℝ
  half_error : ∀ t ∈ zeros,
    |estimate t - (multiplicity principal t : ℝ)| < 1/2

namespace RoundedZeroList
variable {M : ℕ} (L : RoundedZeroList M)

def weight (t : ℝ) : ℕ := roundedMultiplicity (L.estimate t)

def mass : ℝ := ∑ t ∈ L.zeros, (L.weight t : ℝ)

theorem weight_exact (t : ℝ) (ht : t ∈ L.zeros) :
    L.weight t = multiplicity principal t :=
  ROUND_MULTIPLICITY_OF_STRICT_HALF_ERROR _ _ (L.half_error t ht)

theorem mass_nonneg : 0 ≤ L.mass := by
  unfold mass
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem mass_eq_retained : L.mass = retainedZeroMultiplicity L.zeros := by
  unfold mass retainedZeroMultiplicity
  apply Finset.sum_congr rfl
  intro t ht
  rw [L.weight_exact t ht]

theorem mass_eq_bounded_sum :
    L.mass = ∑ t ∈ L.zeros, boundedZeroWeight (M+1) t := by
  unfold mass
  apply Finset.sum_congr rfl
  intro t ht
  have hi : |t| ≤ ((M+1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using L.inside t ht
  rw [L.weight_exact t ht]
  simp [boundedZeroWeight, hi]

theorem mass_le_count (hS : ZeroKernelSummable) :
    L.mass ≤ boundedZeroCount (M+1) := by
  rw [L.mass_eq_bounded_sum]
  exact (boundedZeroWeight_summable hS _).sum_le_tsum _
    (fun t _ => boundedZeroWeight_nonneg _ t)

/-- The existence of any missing nonzero ordinate forces at least
one additional unit of total multiplicity. No simplicity assumption. -/
theorem MISSING_ZERO_FORCES_UNIT_COUNT_GAP
    (hS : ZeroKernelSummable) (t : ℝ)
    (ht : |t| ≤ (M : ℝ)+1) (hm : multiplicity principal t ≠ 0)
    (hMissing : t ∉ L.zeros) :
    L.mass + 1 ≤ boundedZeroCount (M+1) := by
  classical
  have hInside : |t| ≤ ((M+1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using ht
  have hWeight : 1 ≤ boundedZeroWeight (M+1) t := by
    rw [boundedZeroWeight, if_pos hInside]
    exact_mod_cast (show 1 ≤ multiplicity principal t by omega)
  have hSum :
      (∑ z ∈ insert t L.zeros, boundedZeroWeight (M+1) z) ≤
        boundedZeroCount (M+1) :=
    (boundedZeroWeight_summable hS _).sum_le_tsum _
      (fun z _ => boundedZeroWeight_nonneg _ z)
  rw [Finset.sum_insert hMissing, ← L.mass_eq_bounded_sum] at hSum
  linarith only [hSum, hWeight]

/-- An independent upper bound within one unit of the listed mass
certifies every nonzero-multiplicity ordinate of the compact support. -/
theorem COMPLETE_OF_TIGHT_UPPER_COUNT
    (hS : ZeroKernelSummable) (U : ℝ)
    (hUpper : boundedZeroCount (M+1) ≤ U) (hTight : U < L.mass+1) :
    CompleteZeroWindow M L.zeros := by
  intro t ht hm
  by_contra hMissing
  have hGap := L.MISSING_ZERO_FORCES_UNIT_COUNT_GAP hS t ht.le hm hMissing
  linarith only [hGap, hUpper, hTight]

/-- Tightness in the closed interval gives exact multiplicity mass,
including possible endpoints at which the cutoff vanishes. -/
theorem EXACT_CLOSED_COUNT_OF_TIGHT_UPPER
    (hS : ZeroKernelSummable) (U : ℝ)
    (hUpper : boundedZeroCount (M+1) ≤ U) (hTight : U < L.mass+1) :
    L.mass = boundedZeroCount (M+1) := by
  classical
  have hs : ∀ t ∉ L.zeros, boundedZeroWeight (M+1) t = 0 := by
    intro t hMissing
    by_cases ht : |t| ≤ ((M+1 : ℕ) : ℝ)
    · by_cases hm : multiplicity principal t = 0
      · simp [boundedZeroWeight, ht, hm]
      · have ht' : |t| ≤ (M : ℝ)+1 := by
          simpa only [Nat.cast_add, Nat.cast_one] using ht
        have hGap := L.MISSING_ZERO_FORCES_UNIT_COUNT_GAP hS t ht' hm hMissing
        exact False.elim (by linarith only [hGap, hUpper, hTight])
    · simp [boundedZeroWeight, ht]
  unfold boundedZeroCount
  rw [tsum_eq_sum hs]
  exact L.mass_eq_bounded_sum

end RoundedZeroList
end MasterPackage.WeilIntegerZeroCountReceiptV45
