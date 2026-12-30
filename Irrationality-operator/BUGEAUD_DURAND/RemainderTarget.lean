import BUGEAUD_DURAND.GlobalDiscrepancy

/-! Exact A-side arithmetic endpoint after disposing of the zero mode
and finitely many small shell indices. The nonzero remainder bound
is an OPEN property; this file supplies only the explicit receiver. -/
namespace BugeaudDurand.RemainderTarget

open scoped BigOperators
open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.UpperShell BugeaudDurand.UpperCost
open BugeaudDurand.ZeroModeBound BugeaudDurand.GlobalDiscrepancy
open BugeaudDurand.IntrinsicMeasure

noncomputable section

def GlobalRemainderArithmetic : Prop :=
  ∀ t ε : ℝ, 2 < t → 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 5 ≤ j →
      globalRemainder t j ≤ C*((2:ℝ)^(countExponent t + ε))^j

theorem BD_shell_Q_rpow (s : ℝ) (j : ℕ) :
    ((shellQ j:ℕ):ℝ)^s = ((2:ℝ)^s)^j := by
  unfold shellQ
  push_cast
  calc
    _ = (2:ℝ)^((j:ℝ)*s) := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    _ = _ := by
      rw [mul_comm (j:ℝ) s,Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]

/-- Sharp upper shell arithmetic follows from one signed nonzero-mode
bound. No absolute-value estimate is required. -/
theorem BD_upper_counts_of_remainder (A : GlobalRemainderArithmetic) :
    UpperCountArithmetic := by
  classical
  intro t ε ht hε
  obtain ⟨C,hC,hrem⟩ := A t ε ht hε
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

#print axioms BD_shell_Q_rpow
#print axioms BD_upper_counts_of_remainder

end
end BugeaudDurand.RemainderTarget
