import MasterPackage.WeilClusterCountReceiptV46_uncompiled
import MasterPackage.WeilRoundedIntervalPacketV45_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.WeilClusteredWindowPacketV46

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open AttackOnTPC.TraceReceiver
open AttackOnTPC.UniversalShiftedEdge
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilFiniteKernelStabilityV42
open WeilNormalizedPacketV44
open WeilClusterCountReceiptV46
open WeilLocalThreeHalvesHeight_uncompiled
open WeilLocalNumericalMargin_uncompiled
open WeilNumericalCountingV43

/-! UNCOMPILED. Cluster-center quadrature using exact aggregate integer
counts. Omitted zeros need not be excluded completely: their normalized
contribution is at most the certified count slack divided by sqrt(n).
No numerical counts or enclosures are constructed by this receiver. -/

theorem NORMALIZED_ZERO_STATISTIC_FINITE
    (hS : ZeroKernelSummable) (M n : ℕ) :
    readoutScale n * zeroStatistic principal (cutoffTest M n) =
      ∑ t ∈ closedZeroSet hS (M+1),
        (multiplicity principal t : ℝ) * normalizedKernel M n t := by
  have hc : CompleteZeroWindow M (closedZeroSet hS (M+1)) := by
    intro t ht hm
    apply (mem_closedZeroSet hS (M+1) t).2
    exact ⟨by simpa only [Nat.cast_add, Nat.cast_one] using ht.le, hm⟩
  rw [ZERO_STATISTIC_EQ_COMPLETE_FINITE_SUM M n _ hc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  unfold normalizedKernel
  ring

structure ClusteredPacket (M : ℕ) where
  receipt : ClusterCountReceipt (M+1)
  kernelValue : ℕ → ℕ → ℝ
  correctionValue : ℕ → ℝ
  output : ℕ → ℝ

namespace ClusteredPacket
variable {M : ℕ} (P : ClusteredPacket M)

def approximateSum (n : ℕ) : ℝ :=
  ∑ i ∈ P.receipt.layout.cells, (P.receipt.count i : ℝ) * P.kernelValue n i

theorem CLUSTER_CELL_ERROR
    (hS : ZeroKernelSummable) (n i : ℕ) (hn : 2 ≤ n)
    (hi : i ∈ P.receipt.layout.cells) (δ ε : ℝ)
    (hLoc : ∀ t : ℝ, P.receipt.layout.Contains i t →
      |t - P.receipt.layout.center i| ≤ δ)
    (hKernel : |P.kernelValue n i -
      normalizedKernel M n (P.receipt.layout.center i)| ≤ ε) :
    |(P.receipt.count i : ℝ)*P.kernelValue n i -
      ∑ t ∈ P.receipt.layout.cellZeros hS (M+1) i,
        (multiplicity principal t : ℝ)*normalizedKernel M n t| ≤
      (P.receipt.count i : ℝ)*(ε+(3/Real.sqrt (n : ℝ))*δ) := by
  let L := P.receipt.layout
  let A := L.cellZeros hS (M+1) i
  let v := P.kernelValue n i
  let e := ε+(3/Real.sqrt (n : ℝ))*δ
  have hcount : (P.receipt.count i : ℝ) =
      ∑ t ∈ A, (multiplicity principal t : ℝ) := by
    rw [P.receipt.count_exact hS i hi, L.CELL_MASS_EQ_FINITE_SUM hS (M+1) i]
  have hpoint (t : ℝ) (ht : t ∈ A) :
      |v-normalizedKernel M n t| ≤ e := by
    have hc := ((L.mem_cellZeros hS (M+1) i t).1 ht).2
    have hl := hLoc t hc
    have hk := NORMALIZED_KERNEL_LOCATION_BOUND M n hn (L.center i) t
    rw [abs_sub_comm (L.center i) t] at hk
    have hh := hk.trans (mul_le_mul_of_nonneg_left hl (by positivity))
    calc
      _ = |(v-normalizedKernel M n (L.center i)) +
          (normalizedKernel M n (L.center i)-normalizedKernel M n t)| := by
            congr 1
            ring
      _ ≤ ε + (3/Real.sqrt (n : ℝ))*δ :=
        (abs_add_le _ _).trans (add_le_add hKernel hh)
  change |(P.receipt.count i : ℝ)*v -
      ∑ t ∈ A, (multiplicity principal t : ℝ)*normalizedKernel M n t| ≤
    (P.receipt.count i : ℝ)*e
  rw [hcount, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ A,
        |(multiplicity principal t : ℝ)*v -
          (multiplicity principal t : ℝ)*normalizedKernel M n t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ A, (multiplicity principal t : ℝ)*e := by
      apply Finset.sum_le_sum
      intro t ht
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hpoint t ht) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

theorem CLUSTER_RETAINED_SUM_ERROR
    (hS : ZeroKernelSummable) (n : ℕ) (hn : 2 ≤ n) (δ ε : ℝ)
    (hLoc : ∀ i ∈ P.receipt.layout.cells, ∀ t : ℝ,
      P.receipt.layout.Contains i t → |t-P.receipt.layout.center i| ≤ δ)
    (hKernel : ∀ i ∈ P.receipt.layout.cells,
      |P.kernelValue n i - normalizedKernel M n (P.receipt.layout.center i)| ≤ ε) :
    |P.approximateSum n -
        ∑ t ∈ P.receipt.layout.coveredZeros hS (M+1),
          (multiplicity principal t : ℝ)*normalizedKernel M n t| ≤
      P.receipt.mass*(ε+(3/Real.sqrt (n : ℝ))*δ) := by
  rw [P.receipt.layout.COVERED_SUM_EQ_CELL_SUM hS (M+1)]
  unfold approximateSum ClusterCountReceipt.mass
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i hi =>
      P.CLUSTER_CELL_ERROR hS n i hn hi δ ε (hLoc i hi) (hKernel i hi)))

theorem OMITTED_NORMALIZED_SUM_BOUND
    (hS : ZeroKernelSummable) (n : ℕ) (hn : 2 ≤ n)
    (U : ℝ) (hU : boundedZeroCount (M+1) ≤ U) :
    |∑ t ∈ P.receipt.omittedZeros hS,
        (multiplicity principal t : ℝ)*normalizedKernel M n t| ≤
      (U-P.receipt.mass)/Real.sqrt (n : ℝ) := by
  have hs := P.receipt.OMITTED_MASS_LE_COUNT_SLACK hS U hU
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2
    (by exact_mod_cast (show 0 < n by omega))
  calc
    _ ≤ ∑ t ∈ P.receipt.omittedZeros hS,
        |(multiplicity principal t : ℝ)*normalizedKernel M n t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ P.receipt.omittedZeros hS,
        (multiplicity principal t : ℝ)*(1/Real.sqrt (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (NORMALIZED_KERNEL_ABS_BOUND M n hn t) (Nat.cast_nonneg _)
    _ = P.receipt.omittedMass hS / Real.sqrt (n : ℝ) := by
      unfold ClusterCountReceipt.omittedMass
      rw [← Finset.sum_mul]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right hs hsqrt.le

theorem CLUSTER_TOTAL_ZERO_ERROR
    (hS : ZeroKernelSummable) (n : ℕ) (hn : 2 ≤ n) (δ ε U : ℝ)
    (hU : boundedZeroCount (M+1) ≤ U)
    (hLoc : ∀ i ∈ P.receipt.layout.cells, ∀ t : ℝ,
      P.receipt.layout.Contains i t → |t-P.receipt.layout.center i| ≤ δ)
    (hKernel : ∀ i ∈ P.receipt.layout.cells,
      |P.kernelValue n i - normalizedKernel M n (P.receipt.layout.center i)| ≤ ε) :
    |P.approximateSum n-readoutScale n*zeroStatistic principal (cutoffTest M n)| ≤
      P.receipt.mass*(ε+(3/Real.sqrt (n : ℝ))*δ) +
        (U-P.receipt.mass)/Real.sqrt (n : ℝ) := by
  classical
  let f : ℝ → ℝ := fun t => (multiplicity principal t : ℝ)*normalizedKernel M n t
  let A := P.receipt.layout.coveredZeros hS (M+1)
  let B := P.receipt.omittedZeros hS
  have hs : (∑ t ∈ B, f t)+(∑ t ∈ A, f t) =
      ∑ t ∈ closedZeroSet hS (M+1), f t := by
    exact Finset.sum_sdiff (P.receipt.layout.covered_subset hS (M+1))
  have hr := P.CLUSTER_RETAINED_SUM_ERROR hS n hn δ ε hLoc hKernel
  have ho := P.OMITTED_NORMALIZED_SUM_BOUND hS n hn U hU
  rw [NORMALIZED_ZERO_STATISTIC_FINITE hS M n]
  change |P.approximateSum n-∑ t ∈ closedZeroSet hS (M+1), f t| ≤ _
  rw [← hs]
  rw [show P.approximateSum n-((∑ t ∈ B, f t)+(∑ t ∈ A, f t)) =
      (P.approximateSum n-∑ t ∈ A, f t)-(∑ t ∈ B, f t) by ring]
  exact (abs_sub_le _ _).trans (add_le_add hr ho)

/-- Allow explicit nonzero count slack. Four normalized error slots. -/
structure ClusterPrecision (X Y : ℕ) (U δ ε : ℝ) : Prop where
  upper : boundedZeroCount (M+1) ≤ U
  loc_nonneg : 0 ≤ δ
  ker_nonneg : 0 ≤ ε
  radius : ∀ i ∈ P.receipt.layout.cells, ∀ t : ℝ,
    P.receipt.layout.Contains i t → |t-P.receipt.layout.center i| ≤ δ
  kernel : ∀ n : ℕ, X < n → n ≤ Y+2 → ∀ i ∈ P.receipt.layout.cells,
    |P.kernelValue n i - normalizedKernel M n (P.receipt.layout.center i)| ≤ ε
  retained : P.receipt.mass*(ε+(3/Real.sqrt (X : ℝ))*δ) ≤ 1/128
  omitted : U-P.receipt.mass ≤ Real.sqrt (X : ℝ)/128
  correction : ∀ n : ℕ, X < n → n ≤ Y+2 →
    |P.correctionValue n-readoutScale n*AttackOnTPC.WeilKernel.correction n| ≤ 1/128
  rounding : ∀ n : ℕ, X < n → n ≤ Y+2 →
    |P.output n-(P.correctionValue n-P.approximateSum n)| ≤ 1/128

theorem CLUSTER_PACKET_ERROR_BOUND (hS : ZeroKernelSummable)
    (X Y n : ℕ) (hX : 1 ≤ X) (U δ ε : ℝ)
    (h : P.ClusterPrecision X Y U δ ε) (hnX : X < n) (hnY : n ≤ Y+2) :
    |P.output n-middleReadout M n| ≤ 1/32 := by
  have hn : 2 ≤ n := by omega
  have hx : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.2
    (by exact_mod_cast (show 0 < X by omega))
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2
    (by exact_mod_cast (show 0 < n by omega))
  have hRoots := Real.sqrt_le_sqrt (show (X : ℝ) ≤ (n : ℝ) by exact_mod_cast hnX.le)
  have hInv : 3/Real.sqrt (n : ℝ) ≤ 3/Real.sqrt (X : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hx hRoots
  have hRet : P.receipt.mass*(ε+(3/Real.sqrt (n : ℝ))*δ) ≤ 1/128 :=
    (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right hInv h.loc_nonneg) ε)
      P.receipt.mass_nonneg).trans h.retained
  have hOmit : (U-P.receipt.mass)/Real.sqrt (n : ℝ) ≤ 1/128 := by
    apply (div_le_iff₀ hs).mpr
    have hbound := h.omitted.trans
      (div_le_div_of_nonneg_right hRoots (by norm_num : (0 : ℝ) ≤ 128))
    linarith only [hbound]
  have hz := P.CLUSTER_TOTAL_ZERO_ERROR hS n hn δ ε U h.upper
    h.radius (h.kernel n hnX hnY)
  have hc := h.correction n hnX hnY
  have hr := h.rounding n hnX hnY
  unfold middleReadout
  rw [if_pos hn, mul_sub]
  rw [show P.output n-(readoutScale n*AttackOnTPC.WeilKernel.correction n -
      readoutScale n*zeroStatistic principal (cutoffTest M n)) =
      (P.output n-(P.correctionValue n-P.approximateSum n))+
      ((P.correctionValue n-readoutScale n*AttackOnTPC.WeilKernel.correction n)-
        (P.approximateSum n-readoutScale n*zeroStatistic principal (cutoffTest M n))) by ring]
  apply (abs_add_le _ _).trans
  have hh := abs_sub_le
    (P.correctionValue n-readoutScale n*AttackOnTPC.WeilKernel.correction n)
    (P.approximateSum n-readoutScale n*zeroStatistic principal (cutoffTest M n))
  linarith only [hh, hz, hc, hr, hRet, hOmit]

end ClusteredPacket

theorem CLUSTER_PACKET_TO_EXACT_WINDOW_SETS
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (C : ℝ) (hC : 0 ≤ C)
    (hCount : ExplicitZeroCountBound C)
    (a X Y : ℕ) (ha : 0 < a) (hScale : 9216*C ≤ (a : ℝ))
    (haX : a ≤ X) (hX : 5 ≤ X) (hXY : X < Y) (hY : Y ≤ 2*X)
    (P : ClusteredPacket (localThreeHalvesHeight a Y)) (U δ ε : ℝ)
    (h : P.ClusterPrecision X Y U δ ε) :
    numericalPrimeSet P.output X Y = literalPrimeSet X Y ∧
      numericalTwinSet P.output X Y = literalTwinSet X Y := by
  have hNum : LocalNumericalAccuracy a X Y P.output := by
    intro n hnX hnY
    exact P.CLUSTER_PACKET_ERROR_BOUND hS X Y n (by omega) U δ ε h hnX hnY
  exact THREE_HALVES_NUMERICAL_SETS_EXACT hS hW hRH C hC hCount
    a X Y ha hScale haX hX hXY hY P.output hNum

end MasterPackage.WeilClusteredWindowPacketV46
