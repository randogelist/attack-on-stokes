import MasterPackage.WeilNormalizedKernelErrorV43_uncompiled
import MasterPackage.WeilNumericalCountingV43_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.WeilFiniteZeroCountingV43

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.WeilKernel
open AttackOnTPC.FixedAnchor
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver
open WeilFiniteKernelStabilityV42
open WeilNormalizedKernelErrorV43
open WeilNumericalCountingV43
open WeilLocalThreeHalvesHeight_uncompiled
open WeilQuantitativeHeightV41
open WeilLocalNumericalMargin_uncompiled

/-! UNCOMPILED. Combine an explicit finite-list precision budget with
the local three-halves tail receiver to recover the exact finite twin
set. The list is mathematically complete, not numerically constructed. -/

def retainedZeroMultiplicity (S : Finset ℝ) : ℝ :=
  ∑ t ∈ S, (multiplicity principal t : ℝ)

theorem retainedZeroMultiplicity_nonneg (S : Finset ℝ) :
    0 ≤ retainedZeroMultiplicity S := by
  unfold retainedZeroMultiplicity
  exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem zeroLocationBudget_le_uniform
    (S : Finset ℝ) (z : ℝ → ℝ) (δ : ℝ)
    (hδ : ∀ t ∈ S, |t - z t| ≤ δ) :
    zeroLocationBudget S z ≤ retainedZeroMultiplicity S * δ := by
  unfold zeroLocationBudget retainedZeroMultiplicity
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun t ht =>
    mul_le_mul_of_nonneg_left (hδ t ht) (by positivity))

def uniformLocationTolerance (X : ℕ) (S : Finset ℝ) : ℝ :=
  Real.sqrt (X : ℝ) / (384 * (retainedZeroMultiplicity S + 1))

theorem UNIFORM_LOCATION_TOLERANCE_SOUND
    (X : ℕ) (S : Finset ℝ) (z : ℝ → ℝ)
    (hδ : ∀ t ∈ S, |t - z t| ≤ uniformLocationTolerance X S) :
    zeroLocationBudget S z ≤ Real.sqrt (X : ℝ) / 384 := by
  have hW := retainedZeroMultiplicity_nonneg S
  have hden : 0 < 384 * (retainedZeroMultiplicity S + 1) := by linarith
  apply (zeroLocationBudget_le_uniform S z _ hδ).trans
  unfold uniformLocationTolerance
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hden).mpr
  have hs := Real.sqrt_nonneg (X : ℝ)
  calc
    _ ≤ (retainedZeroMultiplicity S + 1) * Real.sqrt (X : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hs
    _ = _ := by ring

/-- All true prime and twin locations in the specified window are
recovered from the numerical scores under the supplied precision
and spectral hypotheses. No cofinal margin is used. -/
theorem FINITE_ZERO_LIST_TO_EXACT_WINDOW_SETS
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a X Y : ℕ) (ha : 0 < a) (hScale : 9216 * C ≤ (a : ℝ))
    (haX : a ≤ X) (hX : 5 ≤ X) (hXY : X < Y) (hY : Y ≤ 2 * X)
    (S : Finset ℝ) (hComplete : CompleteZeroWindow (localThreeHalvesHeight a Y) S)
    (z : ℝ → ℝ) (c u : ℕ → ℝ)
    (hLoc : ∀ t ∈ S, |t - z t| ≤ uniformLocationTolerance X S)
    (hCorr : ∀ n : ℕ, X < n → n ≤ Y + 2 →
      readoutScale n * |c n - correction n| ≤ 1 / 128)
    (hRound : ∀ n : ℕ, X < n → n ≤ Y + 2 →
      |u n - finiteReadoutApprox (localThreeHalvesHeight a Y) S z c n| ≤ 1 / 128) :
    numericalPrimeSet u X Y = literalPrimeSet X Y ∧
      numericalTwinSet u X Y = literalTwinSet X Y := by
  have hNum := FINITE_ZERO_BUDGET_TO_LOCAL_NUMERICAL_ACCURACY a X Y
    (by omega) S hComplete z c u
    (UNIFORM_LOCATION_TOLERANCE_SOUND X S z hLoc) hCorr hRound
  exact THREE_HALVES_NUMERICAL_SETS_EXACT hS hW hRH C hC hCount
    a X Y ha hScale haX hX hXY hY u hNum

end MasterPackage.WeilFiniteZeroCountingV43
