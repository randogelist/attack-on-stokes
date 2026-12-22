import CX_CUT_UNCONDITIONAL.Spine.CutCount
import CX_CUT_UNCONDITIONAL.Spine.PrimeTail
import CX_CUT_UNCONDITIONAL.Spine.MangoldtTail

/-! The logarithmic endpoint of the cut and its reciprocal-prime mass. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open Finset

private theorem cut_log_three : Real.log 3 ≤ 11/10 := by
  have h := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < 3^10 / 2^16 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_lt_d9]

private theorem cut_log_ninth (k m : ℕ) (hm : 1 ≤ m) (hh : m^9 < 3^(4*k)) :
    Real.log (m : ℝ) ≤ (22/45 : ℝ) * k := by
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpow : (m : ℝ)^9 ≤ (3 : ℝ)^(4*k) := by exact_mod_cast hh.le
  have h := Real.log_le_log (pow_pos hp 9) hpow
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h, mul_le_mul_of_nonneg_left cut_log_three (Nat.cast_nonneg k)]

private theorem cut_log_endpoint (k n : ℕ) (hk : 100 ≤ k)
    (hn : n ∈ insert k (cutPoints k)) : Real.log (n : ℝ) ≤ (k : ℝ) / 2 := by
  have hlo : (100 : ℝ) ≤ k := by exact_mod_cast hk
  rcases Finset.mem_insert.mp hn with he | hp
  · rw [he]
    have hpos : (0 : ℝ) < k := by linarith only [hlo]
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / 2 by positivity)
    rw [Real.log_div hpos.ne' (by norm_num)] at h
    linarith only [h, Real.log_two_lt_d9]
  · obtain ⟨hint, hcut⟩ := Finset.mem_filter.mp hp
    have h2 := (Finset.mem_Icc.mp hint).1
    have hm : 1 ≤ n - 1 := by omega
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm
    have hle : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
    have h := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hle
    rw [Real.log_mul (by norm_num) hpos.ne'] at h
    linarith only [h, cut_log_ninth k (n - 1) hm hcut, hlo, Real.log_two_lt_d9]

/-- Sum over the surviving primes, with the original strict lower cutoff. -/
theorem cut_prime_tail (k : ℕ) (hk : 100 ≤ k) :
    (∑ p ∈ cutPoints k, if k < p ∧ Nat.Prime p then 1 / (p : ℝ) else 0) ≤
      Real.log ((k : ℝ) / (2 * Real.log (k : ℝ))) + (3 / 2 : ℝ) / Real.log (k : ℝ) := by
  have hkS : k ∈ insert k (cutPoints k) := Finset.mem_insert_self _ _
  have hs : (insert k (cutPoints k)).Nonempty := ⟨k, hkS⟩
  let n := (insert k (cutPoints k)).max' hs
  have hn : n ∈ insert k (cutPoints k) := Finset.max'_mem _ hs
  have hkn : k ≤ n := Finset.le_max' _ _ hkS
  have sub : ((cutPoints k).filter (fun p => k < p ∧ Nat.Prime p)) ⊆
      (Ioc k n).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp0, hkp, hpp⟩ := Finset.mem_filter.mp hp
    have hpS : p ∈ insert k (cutPoints k) := Finset.mem_insert.mpr (Or.inr hp0)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hkp, Finset.le_max' _ _ hpS⟩, hpp⟩
  have htail := prime_reciprocal_tail k n hk hkn (3/2) (by norm_num)
    (fun m hkm _ => prime_log_tail k m hk hkm)
  have hlk : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hln : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hrat : Real.log (n : ℝ) / Real.log (k : ℝ) ≤
      (k : ℝ) / (2 * Real.log (k : ℝ)) := by
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (cut_log_endpoint k n hk hn) hlk.le
  calc
    _ ≤ (∑ p ∈ Ioc k n, if Nat.Prime p then 1 / (p : ℝ) else 0) := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ _ := htail.trans (add_le_add (Real.log_le_log (div_pos hln hlk) hrat) le_rfl)

end CutConstruction
end
