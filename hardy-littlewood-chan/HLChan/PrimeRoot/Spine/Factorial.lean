import HLChan.Composite194.main

/-! Integer approximation to t/log q. The logarithm is used only in the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def inverseTick (t q : ℕ) : ℕ :=
  ((Finset.range (2 * t + 1)).filter (fun a => q ^ a * t.factorial ≤ t ^ t)).sup id

def logRatio (t : ℕ) : ℝ := (t : ℝ) * Real.log (t : ℝ) - Real.log (t.factorial : ℝ)

private theorem consecutive_logs (y : ℝ) (hy : 0 < y) :
    y * (Real.log (y + 1) - Real.log y) ≤ 1 ∧
    1 ≤ (y + 1) * (Real.log (y + 1) - Real.log y) := by
  have hp : 0 < y + 1 := by positivity
  have hu := Real.log_le_sub_one_of_pos (div_pos hp hy)
  have hl := Real.log_le_sub_one_of_pos (div_pos hy hp)
  rw [Real.log_div hp.ne' hy.ne',
    show (y + 1) / y - 1 = 1 / y by field_simp <;> ring] at hu
  rw [Real.log_div hy.ne' hp.ne',
    show y / (y + 1) - 1 = -(1 / (y + 1)) by field_simp <;> ring] at hl
  have h : 1 / (y + 1) ≤ Real.log (y + 1) - Real.log y := by linarith only [hl]
  rw [mul_comm y, mul_comm (y + 1)]
  exact ⟨(le_div_iff₀ hy).mp hu, (div_le_iff₀ hp).mp h⟩

theorem logRatio_bounds {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) - 1 - Real.log (t : ℝ) ≤ logRatio t ∧ logRatio t ≤ (t : ℝ) - 1 := by
  induction t, ht using Nat.le_induction with
  | base => simp [logRatio]
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hs : logRatio (n + 1) = logRatio n +
        (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
      unfold logRatio
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.log_mul (by positivity) hf.ne']
      ring
    obtain ⟨hu, hl⟩ := consecutive_logs n hn'
    rw [hs, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith only [hu, hl, ih.1, ih.2]

theorem tick_test {t q : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q) (a : ℕ) :
    q ^ a * t.factorial ≤ t ^ t ↔ (a : ℝ) * Real.log (q : ℝ) ≤ logRatio t := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hf : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have he : q ^ a * t.factorial ≤ t ^ t ↔
      (q : ℝ) ^ a * (t.factorial : ℝ) ≤ (t : ℝ) ^ t := by
    norm_cast
  rw [he, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) hf.ne', Real.log_pow, Real.log_pow, logRatio]
  exact le_sub_iff_add_le.symm

private theorem log_half {q : ℕ} (hq : 2 ≤ q) : 1 / 2 ≤ Real.log (q : ℝ) := by
  have h := (consecutive_logs 1 zero_lt_one).2
  have he : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [Real.log_one, one_add_one_eq_two] at h
  exact le_trans (by linarith only [h] : (1 : ℝ) / 2 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) he)

theorem inverseTick_bounds {t q : ℕ} (ht : 1 ≤ t) (hq : 2 ≤ q) :
    0 ≤ (t : ℝ) / Real.log (q : ℝ) - (inverseTick t q : ℝ) ∧
    (t : ℝ) / Real.log (q : ℝ) - (inverseTick t q : ℝ) ≤
      3 + 2 * Real.log (t : ℝ) := by
  let S := (Finset.range (2 * t + 1)).filter (fun a => q ^ a * t.factorial ≤ t ^ t)
  let a := inverseTick t q
  have hl := log_half hq
  have hp : 0 < Real.log (q : ℝ) := by linarith only [hl]
  obtain ⟨hlo, hhi⟩ := logRatio_bounds ht
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htest (b : ℕ) (hb : b ∈ S) : (b : ℝ) * Real.log (q : ℝ) ≤ logRatio t :=
    (tick_test ht hq b).mp (Finset.mem_filter.mp hb).2
  have hn : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    rw [tick_test ht hq, Nat.cast_zero, zero_mul]
    exact le_trans (by linarith only [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one ht')]) hlo
  have ha : a ∈ S := by
    have hb := Finset.max'_mem S hn
    have he : S.sup id = S.max' hn := by
      refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f := id) hb)
      exact fun b h => Finset.le_max' S b h
    change S.sup id ∈ S
    rw [he]
    exact hb
  have hu := htest a ha
  have hlt : a < 2 * t := by
    have hna := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)
    have hc : (a : ℝ) < 2 * (t : ℝ) := by linarith only [hna, hu, hhi]
    exact_mod_cast hc
  have hfail : logRatio t < ((a : ℝ) + 1) * Real.log (q : ℝ) := by
    by_contra! h
    have hm : a + 1 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (tick_test ht hq _).mpr ?_⟩
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hb : a + 1 ≤ a := Finset.le_sup (f := id) hm
    omega
  change 0 ≤ (t : ℝ) / Real.log (q : ℝ) - (a : ℝ) ∧
    (t : ℝ) / Real.log (q : ℝ) - (a : ℝ) ≤ 3 + 2 * Real.log (t : ℝ)
  constructor
  · rw [sub_nonneg, le_div_iff₀ hp]
    linarith only [hu, hhi]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp]
    have hc := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ 2 + 2 * Real.log (t : ℝ) by linarith only [Real.log_nonneg ht'])
    linarith only [hlo, hfail, hc]

end MasterPackage.HardyLittlewood.PrimeRoot
