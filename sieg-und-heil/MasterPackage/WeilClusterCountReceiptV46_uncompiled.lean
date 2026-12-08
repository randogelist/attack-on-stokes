import MasterPackage.WeilIntegerZeroCountReceiptV45_uncompiled
import Mathlib.Order.Filter.Cofinite

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilClusterCountReceiptV46

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open AttackOnTPC.TraceReceiver
open AttackOnTPC.UniversalShiftedEdge
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41
open WeilIntegerZeroCountReceiptV45

/-! UNCOMPILED. Finite support is a mathematical proof witness, not a
supplied numerical zero enumeration. Half-open disjoint intervals carry
aggregate counts. No singleton isolation or simplicity assumption. -/

theorem boundedWeight_ge_one_of_nonzero (H : ℕ) (t : ℝ)
    (h : boundedZeroWeight H t ≠ 0) : 1 ≤ boundedZeroWeight H t := by
  classical
  by_cases ht : |t| ≤ (H : ℝ)
  · rw [boundedZeroWeight, if_pos ht] at h ⊢
    have hm : multiplicity principal t ≠ 0 := by exact_mod_cast h
    exact_mod_cast (show 1 ≤ multiplicity principal t by omega)
  · rw [boundedZeroWeight, if_neg ht] at h
    exact False.elim (h rfl)

theorem closedZeroSupport_finite (hS : ZeroKernelSummable) (H : ℕ) :
    {t : ℝ | boundedZeroWeight H t ≠ 0}.Finite := by
  have hlim := (boundedZeroWeight_summable hS H).tendsto_cofinite_zero
  have he : ∀ᶠ t : ℝ in Filter.cofinite, boundedZeroWeight H t < 1 :=
    (tendsto_order.1 hlim).2 1 zero_lt_one
  apply (Filter.eventually_cofinite.mp he).subset
  intro t ht
  exact not_lt_of_ge (boundedWeight_ge_one_of_nonzero H t ht)

def closedZeroSet (hS : ZeroKernelSummable) (H : ℕ) : Finset ℝ :=
  (closedZeroSupport_finite hS H).toFinset

theorem mem_closedZeroSet (hS : ZeroKernelSummable) (H : ℕ) (t : ℝ) :
    t ∈ closedZeroSet hS H ↔
      |t| ≤ (H : ℝ) ∧ multiplicity principal t ≠ 0 := by
  classical
  unfold closedZeroSet
  rw [Set.Finite.mem_toFinset]
  change boundedZeroWeight H t ≠ 0 ↔ _
  by_cases ht : |t| ≤ (H : ℝ) <;> simp [boundedZeroWeight, ht]

theorem boundedWeight_zero_outside (hS : ZeroKernelSummable) (H : ℕ)
    (t : ℝ) (ht : t ∉ closedZeroSet hS H) :
    boundedZeroWeight H t = 0 := by
  classical
  by_cases hi : |t| ≤ (H : ℝ)
  · have hm : multiplicity principal t = 0 := by
      by_contra hm
      exact ht ((mem_closedZeroSet hS H t).2 ⟨hi, hm⟩)
    simp [boundedZeroWeight, hi, hm]
  · simp [boundedZeroWeight, hi]

theorem CLOSED_COUNT_EQ_FINITE_MASS (hS : ZeroKernelSummable) (H : ℕ) :
    boundedZeroCount H =
      ∑ t ∈ closedZeroSet hS H, (multiplicity principal t : ℝ) := by
  classical
  unfold boundedZeroCount
  rw [tsum_eq_sum (boundedWeight_zero_outside hS H)]
  apply Finset.sum_congr rfl
  intro t ht
  have hi := ((mem_closedZeroSet hS H t).1 ht).1
  simp [boundedZeroWeight, hi]

/-- Half-open cells avoid double counting. The outer closed height
is imposed by boundedZeroWeight, even for cells crossing that height. -/
structure ClusterLayout where
  cells : Finset ℕ
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  center : ℕ → ℝ
  unique : ∀ i ∈ cells, ∀ j ∈ cells, ∀ t : ℝ,
    lower i ≤ t → t < upper i → lower j ≤ t → t < upper j → i = j

namespace ClusterLayout
variable (L : ClusterLayout)

def Contains (i : ℕ) (t : ℝ) : Prop :=
  L.lower i ≤ t ∧ t < L.upper i

def cellWeight (H i : ℕ) (t : ℝ) : ℝ := by
  classical
  exact if L.Contains i t then boundedZeroWeight H t else 0

def cellMass (H i : ℕ) : ℝ := ∑' t : ℝ, L.cellWeight H i t

def cellZeros (hS : ZeroKernelSummable) (H i : ℕ) : Finset ℝ := by
  classical
  exact (closedZeroSet hS H).filter (L.Contains i)

theorem mem_cellZeros (hS : ZeroKernelSummable) (H i : ℕ) (t : ℝ) :
    t ∈ L.cellZeros hS H i ↔ t ∈ closedZeroSet hS H ∧ L.Contains i t := by
  classical
  simp [cellZeros]

theorem CELL_MASS_EQ_FINITE_SUM (hS : ZeroKernelSummable) (H i : ℕ) :
    L.cellMass H i =
      ∑ t ∈ L.cellZeros hS H i, (multiplicity principal t : ℝ) := by
  classical
  have hout : ∀ t ∉ L.cellZeros hS H i, L.cellWeight H i t = 0 := by
    intro t ht
    by_cases hc : L.Contains i t
    · have hz : t ∉ closedZeroSet hS H := by
        intro hz
        exact ht ((L.mem_cellZeros hS H i t).2 ⟨hz, hc⟩)
      simp [cellWeight, hc, boundedWeight_zero_outside hS H t hz]
    · simp [cellWeight, hc]
  unfold cellMass
  rw [tsum_eq_sum hout]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨hz, hc⟩ := (L.mem_cellZeros hS H i t).1 ht
  have hi := ((mem_closedZeroSet hS H t).1 hz).1
  simp [cellWeight, hc, boundedZeroWeight, hi]

theorem CELL_MASS_IS_INTEGER (hS : ZeroKernelSummable) (H i : ℕ) :
    ∃ k : ℕ, L.cellMass H i = (k : ℝ) := by
  refine ⟨∑ t ∈ L.cellZeros hS H i, multiplicity principal t, ?_⟩
  rw [L.CELL_MASS_EQ_FINITE_SUM hS H i]
  push_cast <;> rfl

theorem cellZeros_pairwise (hS : ZeroKernelSummable) (H : ℕ) :
    Set.PairwiseDisjoint (↑L.cells : Set ℕ) (L.cellZeros hS H) := by
  classical
  intro i hi j hj hij
  apply Finset.disjoint_left.mpr
  intro t hti htj
  have ha := ((L.mem_cellZeros hS H i t).1 hti).2
  have hb := ((L.mem_cellZeros hS H j t).1 htj).2
  exact hij (L.unique i hi j hj t ha.1 ha.2 hb.1 hb.2)

def coveredZeros (hS : ZeroKernelSummable) (H : ℕ) : Finset ℝ := by
  classical
  exact L.cells.biUnion (L.cellZeros hS H)

theorem covered_subset (hS : ZeroKernelSummable) (H : ℕ) :
    L.coveredZeros hS H ⊆ closedZeroSet hS H := by
  classical
  intro t ht
  unfold coveredZeros at ht
  obtain ⟨i, hi, hz⟩ := Finset.mem_biUnion.mp ht
  exact ((L.mem_cellZeros hS H i t).1 hz).1

theorem COVERED_SUM_EQ_CELL_SUM (hS : ZeroKernelSummable) (H : ℕ)
    (f : ℝ → ℝ) :
    (∑ t ∈ L.coveredZeros hS H, f t) =
      ∑ i ∈ L.cells, ∑ t ∈ L.cellZeros hS H i, f t := by
  classical
  unfold coveredZeros
  exact Finset.sum_biUnion (L.cellZeros_pairwise hS H)

end ClusterLayout

/-- Only interval mass estimates are supplied. No individual zero
matching or individual multiplicity enclosure is part of the receipt. -/
structure ClusterCountReceipt (H : ℕ) where
  layout : ClusterLayout
  estimate : ℕ → ℝ
  half_error : ∀ i ∈ layout.cells,
    |estimate i - layout.cellMass H i| < 1/2

namespace ClusterCountReceipt
variable {H : ℕ} (R : ClusterCountReceipt H)

def count (i : ℕ) : ℕ := roundedMultiplicity (R.estimate i)
def mass : ℝ := ∑ i ∈ R.layout.cells, (R.count i : ℝ)

theorem count_exact (hS : ZeroKernelSummable) (i : ℕ)
    (hi : i ∈ R.layout.cells) :
    (R.count i : ℝ) = R.layout.cellMass H i := by
  obtain ⟨k, hk⟩ := R.layout.CELL_MASS_IS_INTEGER hS H i
  have he := R.half_error i hi
  rw [hk] at he
  unfold count
  rw [ROUND_MULTIPLICITY_OF_STRICT_HALF_ERROR _ _ he]
  exact hk.symm

theorem mass_nonneg : 0 ≤ R.mass :=
  Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem MASS_EQ_COVERED_SUM (hS : ZeroKernelSummable) :
    R.mass = ∑ t ∈ R.layout.coveredZeros hS H, (multiplicity principal t : ℝ) := by
  rw [R.layout.COVERED_SUM_EQ_CELL_SUM hS H]
  unfold mass
  apply Finset.sum_congr rfl
  intro i hi
  rw [R.count_exact hS i hi, R.layout.CELL_MASS_EQ_FINITE_SUM hS H i]

def omittedZeros (hS : ZeroKernelSummable) : Finset ℝ := by
  classical
  exact closedZeroSet hS H \ R.layout.coveredZeros hS H

def omittedMass (hS : ZeroKernelSummable) : ℝ :=
  ∑ t ∈ R.omittedZeros hS, (multiplicity principal t : ℝ)

theorem OMITTED_MASS_IDENTITY (hS : ZeroKernelSummable) :
    R.omittedMass hS + R.mass = boundedZeroCount H := by
  classical
  rw [R.MASS_EQ_COVERED_SUM hS, CLOSED_COUNT_EQ_FINITE_MASS hS H]
  unfold omittedMass omittedZeros
  exact Finset.sum_sdiff (R.layout.covered_subset hS H)

theorem OMITTED_MASS_LE_COUNT_SLACK (hS : ZeroKernelSummable)
    (U : ℝ) (hU : boundedZeroCount H ≤ U) :
    R.omittedMass hS ≤ U - R.mass := by
  have he := R.OMITTED_MASS_IDENTITY hS
  linarith only [he, hU]

theorem omittedMass_nonneg (hS : ZeroKernelSummable) :
    0 ≤ R.omittedMass hS :=
  Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem MASS_LE_UPPER (hS : ZeroKernelSummable)
    (U : ℝ) (hU : boundedZeroCount H ≤ U) : R.mass ≤ U := by
  have hn := R.omittedMass_nonneg hS
  have hs := R.OMITTED_MASS_LE_COUNT_SLACK hS U hU
  linarith only [hn, hs]

theorem TIGHT_CLUSTER_COUNT_COVERS_ALL (hS : ZeroKernelSummable)
    (U : ℝ) (hU : boundedZeroCount H ≤ U) (hTight : U < R.mass+1) :
    R.layout.coveredZeros hS H = closedZeroSet hS H := by
  classical
  apply Finset.Subset.antisymm (R.layout.covered_subset hS H)
  intro t ht
  by_contra hMissing
  have hmem : t ∈ R.omittedZeros hS := by
    unfold omittedZeros
    exact Finset.mem_sdiff.mpr ⟨ht, hMissing⟩
  have hm : 1 ≤ (multiplicity principal t : ℝ) := by
    have hn := ((mem_closedZeroSet hS H t).1 ht).2
    exact_mod_cast (show 1 ≤ multiplicity principal t by omega)
  have hsingle : (multiplicity principal t : ℝ) ≤ R.omittedMass hS := by
    unfold omittedMass
    exact Finset.single_le_sum (fun z hz => Nat.cast_nonneg _) hmem
  have hs := R.OMITTED_MASS_LE_COUNT_SLACK hS U hU
  linarith only [hm, hsingle, hs, hTight]

end ClusterCountReceipt
end MasterPackage.WeilClusterCountReceiptV46
