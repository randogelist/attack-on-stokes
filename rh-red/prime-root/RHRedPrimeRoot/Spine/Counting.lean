import Mathlib

/-! A uniform bound for the weight that can come from prime predecessors. -/

namespace RHRedPrimeRoot
open Filter

/-- Every reduced residue modulo an even number is odd. Halving and
rounding down is therefore injective on the reduced residues. -/
private theorem totient_even_bound {q : ℕ} (he : 2 ∣ q) :
    (q.totient : ℝ) ≤ (q : ℝ) / 2 := by
  have hc : q.totient ≤ q / 2 := by
    rw [Nat.totient_eq_card_coprime, ← Finset.card_range (q / 2)]
    refine Finset.card_le_card_of_injOn (fun i : ℕ => i / 2) ?_ ?_
    · intro i hi
      change i ∈ (Finset.range q).filter (fun a => q.Coprime a) at hi
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      change i / 2 ∈ Finset.range (q / 2)
      exact Finset.mem_range.mpr (by omega)
    · intro i hi j hj hij
      change i ∈ (Finset.range q).filter (fun a => q.Coprime a) at hi
      change j ∈ (Finset.range q).filter (fun a => q.Coprime a) at hj
      have hi' : ¬ 2 ∣ i := fun h =>
        Nat.not_coprime_of_dvd_of_dvd one_lt_two he h (Finset.mem_filter.mp hi).2
      have hj' : ¬ 2 ∣ j := fun h =>
        Nat.not_coprime_of_dvd_of_dvd one_lt_two he h (Finset.mem_filter.mp hj).2
      change i / 2 = j / 2 at hij
      omega
  have h : q.totient * 2 ≤ q := by omega
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast h

private theorem log_power_small (m : ℕ) :
    ∀ᶠ y : ℝ in atTop, Real.log y ^ m ≤ y := by
  have ht := (isLittleO_log_rpow_rpow_atTop (m : ℝ)
    (show (0 : ℝ) < 1 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with y h hy
  simpa only [Real.rpow_natCast, Real.rpow_one, one_mul,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hy) m),
    Real.norm_of_nonneg (zero_le_one.trans hy)] using h

private theorem counting_cutoff :
    ∃ B : ℝ, ∀ u : ℝ, B ≤ u →
      (Nat.primeCounting ⌊u⌋₊ : ℝ) ≤ (3 / 2 : ℝ) * u / Real.log u := by
  have hε : 0 < (3 / 2 : ℝ) - Real.log 4 := by
    rw [Real.log_four_eq]
    linarith [Real.log_two_lt_d9]
  have h := Chebyshev.eventually_primeCounting_le hε
  rw [show Real.log 4 + ((3 / 2 : ℝ) - Real.log 4) = 3 / 2 by ring] at h
  exact eventually_atTop.mp h

/-- The factors 1/2, 3/2 and 16/15 come respectively from parity,
Chebyshev's estimate and the change from log (y/q) to log y. -/
theorem predecessor_budget (A : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ q : ℕ, 1 < q → 2 ∣ q → (q : ℝ) ≤ Real.log y ^ A →
      (q : ℝ) ^ 2 ≤ y ∧
      (q.totient : ℝ) * ((Nat.primeCounting ⌊y / q⌋₊ : ℝ) * Real.log y) ≤
        (4 : ℝ) / 5 * y := by
  obtain ⟨B, hB⟩ := counting_cutoff
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (B ^ 2),
    log_power_small (A * 16)] with y hy hyB hsmall q hq he hA
  have hy0 := zero_lt_one.trans hy
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 := zero_lt_one.trans hq1
  have h16 : (q : ℝ) ^ 16 ≤ y := by
    rw [pow_mul] at hsmall
    exact (pow_le_pow_left₀ hq0.le hA 16).trans hsmall
  have h2 : (q : ℝ) ^ 2 ≤ y :=
    (pow_le_pow_right₀ hq1.le (show 2 ≤ 16 by decide)).trans h16
  refine ⟨h2, ?_⟩
  have hcut : B ≤ y / q := by
    rw [le_div_iff₀ hq0]
    rcases le_total B (q : ℝ) with h | h
    · rw [sq] at h2
      exact (mul_le_mul_of_nonneg_right h hq0.le).trans h2
    · rw [sq] at hyB
      exact (mul_le_mul_of_nonneg_left h (hq0.le.trans h)).trans hyB
  have hlog : (15 / 16 : ℝ) * Real.log y ≤ Real.log (y / q) := by
    have h := Real.log_le_log (pow_pos hq0 16) h16
    rw [Real.log_pow] at h
    norm_num at h
    rw [Real.log_div hy0.ne' hq0.ne']
    linarith
  have hpos : 0 < Real.log (y / q) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos hy)) hlog
  let P : ℝ := Nat.primeCounting ⌊y / q⌋₊
  have hP : 0 ≤ P := Nat.cast_nonneg _
  have hcount : P * Real.log (y / q) ≤ (3 / 2 : ℝ) * (y / q) :=
    (le_div_iff₀ hpos).mp (hB _ hcut)
  have hweight : P * Real.log y ≤ (8 / 5 : ℝ) * (y / q) := by
    calc
      _ = (16 / 15 : ℝ) * (P * (15 / 16 * Real.log y)) := by ring
      _ ≤ (16 / 15 : ℝ) * (3 / 2 * (y / q)) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hlog hP).trans hcount)
          (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ ((q : ℝ) / 2) * (8 / 5 * (y / q)) :=
      mul_le_mul (totient_even_bound he) hweight
        (mul_nonneg hP (Real.log_pos hy).le) (by positivity)
    _ = _ := by field_simp <;> ring

end RHRedPrimeRoot
