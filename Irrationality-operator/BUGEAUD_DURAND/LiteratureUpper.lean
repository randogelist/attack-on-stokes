import BUGEAUD_DURAND.RemainderTarget
import BUGEAUD_DURAND.LiteratureNearCritical

/-! Part A: use the upper half of He–Liao Theorem 1.1
(arXiv:2608.15686) in the near-critical range; retain only
the upper shell estimate outside that range. The literature
statement is a Prop, not a Lean axiom or a native proof. -/
namespace BugeaudDurand.LiteratureUpper

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.Boundary
open BugeaudDurand.UpperShell BugeaudDurand.IntrinsicMeasure BugeaudDurand.LowerMerge
open BugeaudDurand.UpperCost BugeaudDurand.LiteratureRawBridge
open BugeaudDurand.LiteratureNearCritical
open BugeaudDurand.ZeroModeBound BugeaudDurand.GlobalDiscrepancy
open BugeaudDurand.RemainderTarget

noncomputable section

def UpperCountAt (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
    (totalHits t j:ℝ) ≤ C*((2:ℝ)^(countExponent t + ε))^j

theorem BD_upper_hausdorff_zero_at (t d : ℝ) (A : UpperCountAt t) (ht : 2 < t) (hd : max (δ/t) (δ+2/t-1) < d) :
    Measure.hausdorffMeasure d (approximationSet t) = 0 := by
  have ht0 : 0 < t := by linarith
  have hb : 0 < max (δ/t) (δ+2/t-1) :=
    (div_pos BD_delta_pos_lt_one.1 ht0).trans_le (le_max_left _ _)
  have hd0 : 0 < d := hb.trans hd
  have hmul := mul_lt_mul_of_pos_left hd ht0
  rw [← BD_countExponent_exact t ht0] at hmul
  let ε := (t*d-countExponent t)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hslack : countExponent t+ε-t*d < 0 := by dsimp [ε]; linarith
  obtain ⟨C,hC,hcount⟩ := A ε hε
  let r : ℕ → ENNReal := fun j => ENNReal.ofReal (3*((2:ℝ)^(-t))^j)
  have hbase0 : 0 ≤ (2:ℝ)^(-t) := Real.rpow_nonneg (by norm_num) _
  have hbase1 : (2:ℝ)^(-t) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ht0)
  have hr : Tendsto r atTop (𝓝 0) := by
    have hh := (summable_geometric_of_lt_one hbase0 hbase1).tendsto_atTop_zero.const_mul (3:ℝ)
    simpa [r] using ENNReal.tendsto_ofReal hh
  have hra : Antitone r := by
    apply antitone_nat_of_succ_le
    intro n
    apply ENNReal.ofReal_le_ofReal
    change 3*((2:ℝ)^(-t))^(n+1) ≤ 3*((2:ℝ)^(-t))^n
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hbase1.le (pow_nonneg hbase0 n))
      (by norm_num)
  let ρ := ENNReal.ofReal ((2:ℝ)^(countExponent t+ε-t*d))
  have hρ : ρ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hslack)
  refine BD_geometric_tail_hausdorff_zero d (approximationSet t)
    (fun j (w : ↥(hitWords t j)) => cylinderInterval w.val)
    r hr hra ?_ ?_ (ENNReal.ofReal (C*(3:ℝ)^d)) ρ ENNReal.ofReal_ne_top hρ ?_
  · intro j w
    rw [BD_cylinder_ediam]
    exact ENNReal.ofReal_le_ofReal (BD_shell_radius t ht0 j).2
  · intro N
    exact BD_upper_tail_cover t (by linarith) N
  · intro j
    exact BD_shell_cost_bound t d ε C ht0 hd0.le hC hcount j

theorem BD_predicted_upper_from_counts_at (t : ℝ) (A : UpperCountAt t) (ht : 2 < t) :
    dimH (approximationSet t) ≤ predictedDim t := by
  unfold predictedDim
  apply BD_le_ofReal_of_intermediate
  intro d hd
  have ht0 : 0 < t := by linarith
  have hb : 0 < max (δ/t) (δ+2/t-1) :=
    (div_pos BD_delta_pos_lt_one.1 ht0).trans_le (le_max_left _ _)
  have hd0 : 0 ≤ d := (hb.trans hd).le
  let e : ℝ≥0 := ⟨d,hd0⟩
  have h := BD_dimH_le_from_null (approximationSet t) e (BD_upper_hausdorff_zero_at t d A ht hd)
  rw [← ENNReal.ofReal_coe_nnreal] at h
  exact h


theorem BD_reduced_subset_raw (t : ℝ) (ht : 1 ≤ t) :
    approximationSet t ⊆ rawCantorApproximation t := by
  intro x hx
  refine ⟨hx.1,?_⟩
  intro N
  obtain ⟨pq,hpq,hN⟩ := BD_witness_unbounded x t ht hx N
  exact ⟨pq.1,pq.2,hpq.1,hN,hpq.2.2⟩

theorem BD_raw_dim_eq_reduced (t : ℝ) (ht : 1 ≤ t) :
    dimH (rawCantorApproximation t) = dimH (approximationSet t) :=
  le_antisymm (BD_raw_dim_le_reduced t ht)
    (dimH_mono (BD_reduced_subset_raw t ht))

def HeLiaoNearCriticalUpper (ε : ℝ) : Prop :=
  ∀ t : ℝ, 2 < t → t < 2+ε →
    dimH (rawCantorApproximation t) ≤ ENNReal.ofReal (δ+2/t-1)

def CX_HELIAO_NEARCRITICAL_EQUALITY : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ HeLiaoNearCritical ε ∧ HeLiaoNearCriticalUpper ε

def UpperCountOutside (ε : ℝ) : Prop :=
  ∀ t : ℝ, 2 < t → 2+ε ≤ t → UpperCountAt t

def RemainderAt (t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 5 ≤ j →
    globalRemainder t j ≤ C*((2:ℝ)^(countExponent t + ε))^j

theorem BD_upper_counts_of_remainder_at (t : ℝ) (ht : 2 < t)
    (A : RemainderAt t) : UpperCountAt t := by
  classical
  intro ε hε
  obtain ⟨C,hC,hrem⟩ := A ε hε
  let L : ℝ := 8*(3:ℝ)^(1-δ)
  let D : ℝ := ∑ j ∈ Finset.range 5, (totalHits t j:ℝ)
  let s : ℝ := countExponent t+ε
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hs : 0 ≤ s := by
    have hδ := BD_delta_pos_lt_one.1
    have hβ : δ ≤ countExponent t := le_max_left _ _
    dsimp [s]
    linarith
  have hbase : 1 ≤ (2:ℝ)^s := by
    have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hs
    simpa using he
  refine ⟨L+C+D,by positivity,?_⟩
  intro j
  change (totalHits t j:ℝ) ≤ (L+C+D)*((2:ℝ)^s)^j
  have hp : 0 ≤ ((2:ℝ)^s)^j := by positivity
  have hp1 : 1 ≤ ((2:ℝ)^s)^j := one_le_pow₀ hbase
  by_cases hj : 5 ≤ j
  · have hQ : 1 ≤ (shellQ j:ℝ) := by
      have hN : 1 ≤ shellQ j := BD_shellQ_pos j
      exact_mod_cast hN
    have hex : 2-(1-δ)*t ≤ s := by
      have hh : 2-(1-δ)*t ≤ countExponent t := le_max_right _ _
      dsimp [s]
      linarith
    have hz : globalZeroMode t j ≤ L*((2:ℝ)^s)^j := by
      calc
        _ ≤ L*((shellQ j:ℕ):ℝ)^(2-(1-δ)*t) := by
          unfold globalZeroMode
          have he := BD_global_zero_mode_bound t (by linarith) j 2
          convert he using 1 <;> norm_num [L]
        _ ≤ L*((shellQ j:ℕ):ℝ)^s :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hex) hL
        _ = _ := by rw [BD_shell_Q_rpow]
    rw [BD_global_count_decomposition t ht.le j hj]
    calc
      _ ≤ L*((2:ℝ)^s)^j + C*((2:ℝ)^s)^j := add_le_add hz (hrem j hj)
      _ = (L+C)*((2:ℝ)^s)^j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hp
  · have hjs : j ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
    have hsingle : (totalHits t j:ℝ) ≤ D := by
      unfold D
      exact Finset.single_le_sum (fun k _ => Nat.cast_nonneg (totalHits t k)) hjs
    calc
      _ ≤ D := hsingle
      _ ≤ D*((2:ℝ)^s)^j := by simpa using mul_le_mul_of_nonneg_left hp1 hD
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hp


def UpperRemainderOutside (ε : ℝ) : Prop :=
  ∀ t : ℝ, 2 < t → 2+ε ≤ t → RemainderAt t

theorem BD_outside_counts_of_remainder (ε : ℝ)
    (A : UpperRemainderOutside ε) : UpperCountOutside ε :=
  fun t ht hnear => BD_upper_counts_of_remainder_at t ht (A t ht hnear)

theorem BD_partA_near_critical (ε : ℝ) (A : HeLiaoNearCriticalUpper ε)
    (t : ℝ) (ht : 2 < t) (hn : t < 2+ε) :
    dimH (approximationSet t) ≤ predictedDim t := by
  rw [← BD_raw_dim_eq_reduced t (by linarith)]
  exact (A t ht hn).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))

theorem BD_PART_A_FROM_HELIAO_AND_OUTSIDE (ε : ℝ)
    (A : HeLiaoNearCriticalUpper ε) (B : UpperCountOutside ε) :
    ∀ t : ℝ, 2 < t → dimH (approximationSet t) ≤ predictedDim t := by
  intro t ht
  by_cases hn : t < 2+ε
  · exact BD_partA_near_critical ε A t ht hn
  · exact BD_predicted_upper_from_counts_at t (B t ht (le_of_not_gt hn)) ht

theorem BD_near_critical_exact (ε : ℝ) (L : HeLiaoNearCritical ε)
    (U : HeLiaoNearCriticalUpper ε) (t : ℝ) (ht : 2 < t)
    (hn : t < 2+ε) :
    dimH (approximationSet t) = predictedDim t :=
  le_antisymm (BD_partA_near_critical ε U t ht hn)
    (BD_partB_near_critical ε L t ht hn)

theorem BD_PART_A_FROM_HELIAO_AND_REMAINDER (ε : ℝ)
    (A : HeLiaoNearCriticalUpper ε) (B : UpperRemainderOutside ε) :
    ∀ t : ℝ, 2 < t → dimH (approximationSet t) ≤ predictedDim t :=
  BD_PART_A_FROM_HELIAO_AND_OUTSIDE ε A (BD_outside_counts_of_remainder ε B)

#print axioms BD_upper_counts_of_remainder_at
#print axioms BD_PART_A_FROM_HELIAO_AND_REMAINDER
#print axioms BD_reduced_subset_raw
#print axioms BD_raw_dim_eq_reduced
#print axioms BD_predicted_upper_from_counts_at
#print axioms BD_PART_A_FROM_HELIAO_AND_OUTSIDE
#print axioms BD_near_critical_exact

end
end BugeaudDurand.LiteratureUpper
