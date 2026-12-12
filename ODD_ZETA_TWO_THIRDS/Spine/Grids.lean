import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# AX01. Choosing and separating the primitive grids

Count the divisors of each integer up to `16 * r` with weight `Nat.totient`.
After interchanging the sums, a denominator larger than `4 * r` occurs at
most three times. This gives the required number of grids by finite sums.
-/

namespace OddZetaTwoThirds.Grids

open Finset

private theorem count_multiples_le (N d : ℕ) (hd : 0 < d) :
    ((Icc 1 N).filter (fun n => d ∣ n)).card ≤ N / d := by
  have hsub : (Icc 1 N).filter (fun n => d ∣ n) ⊆
      (Icc 1 (N / d)).image (fun k => d * k) := by
    intro n hn
    obtain ⟨hn, k, hk⟩ := mem_filter.mp hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, hk.symm⟩
    · by_contra hk₀
      have : k = 0 := by omega
      simp [this] at hk
      omega
    · apply (Nat.le_div_iff_mul_le hd).mpr
      rw [mul_comm, ← hk]
      exact hn₂
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ (Icc 1 (N / d)).card := card_image_le
    _ = N / d := by simp

private theorem weighted_totient_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, n) ≤ ∑ d ∈ Icc 1 N, N / d * d.totient := by
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then d.totient else 0 := by
      refine sum_congr rfl ?_
      intro n hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
      have hpos : 0 < n := hn₁
      have hdiv : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
        ext d
        rw [mem_filter, mem_Icc]
        constructor
        · exact fun h => Nat.mem_divisors.mpr ⟨h.2, hpos.ne'⟩
        · intro hd
          have hdvd := (Nat.mem_divisors.mp hd).1
          exact ⟨⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hpos hdvd).trans hn₂⟩, hdvd⟩
      rw [← sum_filter, hdiv, Nat.sum_totient]
    _ = ∑ d ∈ Icc 1 N, ∑ n ∈ Icc 1 N, if d ∣ n then d.totient else 0 := sum_comm
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro d hd
      rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (count_multiples_le N d (mem_Icc.mp hd).1)

private theorem twice_sum_Icc (N : ℕ) :
    (∑ n ∈ Icc 1 N, n) * 2 = (N + 1) * N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_eq_add_one, sum_Icc_succ_top (Nat.succ_pos N), add_mul, ih]
    ring

/-- In fact more than `r` denominators meet the threshold when `r` is positive. -/
theorem many_denominators {r : ℕ} (hr : 0 < r) :
    r < ((Icc 1 (16 * r)).filter (fun d => r ≤ d.totient)).card := by
  apply lt_of_not_ge
  intro h
  let S := Icc 1 (16 * r)
  have hS : S.card = 16 * r := by simp [S]
  have hsmall : (S.filter (fun d => d ≤ 4 * r)).card ≤ 4 * r := by
    have hsub : S.filter (fun d => d ≤ 4 * r) ⊆ Icc 1 (4 * r) := by
      intro d hd
      obtain ⟨hd, hd'⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1, hd'⟩
    simpa using card_le_card hsub
  have htotal : (∑ n ∈ S, n) ≤ 16 * r * (3 * r) + 4 * r * (16 * r) + r * (16 * r) := by
    calc
      _ ≤ ∑ d ∈ S, 16 * r / d * d.totient := weighted_totient_sum (16 * r)
      _ ≤ ∑ d ∈ S, (3 * r + (if d ≤ 4 * r then 16 * r else 0) +
            (if r ≤ d.totient then 16 * r else 0)) := by
        refine sum_le_sum ?_
        intro d _
        have hcap : 16 * r / d * d.totient ≤ 16 * r :=
          (Nat.mul_le_mul_left _ (Nat.totient_le d)).trans (Nat.div_mul_le_self _ _)
        by_cases hd : d ≤ 4 * r
        · rw [if_pos hd]
          omega
        by_cases ht : r ≤ d.totient
        · rw [if_pos ht]
          omega
        have hq : 16 * r / d ≤ 3 := by
          by_contra hq'
          have h4 : 4 ≤ 16 * r / d := by omega
          have hmul := (Nat.mul_le_mul_right d h4).trans (Nat.div_mul_le_self _ _)
          omega
        rw [if_neg hd, if_neg ht, add_zero, add_zero]
        exact Nat.mul_le_mul hq (lt_of_not_ge ht).le
      _ = S.card * (3 * r) + (S.filter (fun d => d ≤ 4 * r)).card * (16 * r) +
            (S.filter (fun d => r ≤ d.totient)).card * (16 * r) := by
        simp only [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul]
      _ ≤ _ := by
        rw [hS]
        exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hsmall))
          (Nat.mul_le_mul_right _ h)
  have htwice := Nat.mul_le_mul_right 2 htotal
  change (∑ n ∈ Icc 1 (16 * r), n) * 2 ≤ _ at htwice
  rw [twice_sum_Icc] at htwice
  ring_nf at htwice
  omega

/-- An AX01 denominator set, with the exclusion of `1` made explicit. -/
theorem exists_denominators {r : ℕ} (hr : 2 ≤ r) :
    ∃ B : Finset ℕ, B.card = r ∧ ∀ b ∈ B, 1 < b ∧ b ≤ 16 * r ∧ r ≤ b.totient := by
  obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq (many_denominators (r := r) (by omega)).le
  refine ⟨B, hcard, ?_⟩
  intro b hb
  obtain ⟨hb', ht⟩ := mem_filter.mp (hB hb)
  exact ⟨hr.trans (ht.trans (Nat.totient_le b)), (mem_Icc.mp hb').2, ht⟩

/-- A reduced point determines its positive denominator, including for negative numerators. -/
theorem denominator_unique {a c : ℤ} {b d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (ha : b.Coprime a.natAbs) (hc : d.Coprime c.natAbs)
    (heq : (a : ℝ) / b = (c : ℝ) / d) : b = d := by
  have hcross := (div_eq_div_iff (Nat.cast_pos.mpr hb : (0 : ℝ) < b).ne'
    (Nat.cast_pos.mpr hd : (0 : ℝ) < d).ne').mp heq
  have hint : a * (d : ℤ) = c * (b : ℤ) := by exact_mod_cast hcross
  have habs : a.natAbs * d = c.natAbs * b := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hint
  apply Nat.dvd_antisymm
  · apply ha.dvd_of_dvd_mul_left
    rw [habs]
    exact dvd_mul_left _ _
  · apply hc.dvd_of_dvd_mul_left
    rw [← habs]
    exact dvd_mul_left _ _

/-- Distinct grid points are separated even without a coprimality hypothesis. -/
theorem farey_separation {a c : ℤ} {b d r : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hb' : b ≤ 16 * r) (hd' : d ≤ 16 * r)
    (hne : (a : ℝ) / b ≠ (c : ℝ) / d) :
    1 / (16 * (r : ℝ)) ^ 2 ≤ |(a : ℝ) / b - (c : ℝ) / d| := by
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdet : a * (d : ℤ) - (b : ℤ) * c ≠ 0 := by
    intro heq
    apply hne
    apply (div_eq_div_iff hb₀.ne' hd₀.ne').mpr
    rw [mul_comm (c : ℝ)]
    exact_mod_cast sub_eq_zero.mp heq
  have hnum : (1 : ℝ) ≤ |(a : ℝ) * d - (b : ℝ) * c| := by
    simpa only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using
      (Int.cast_one_le_of_pos (R := ℝ) (abs_pos.mpr hdet))
  have hden : (b : ℝ) * d ≤ (16 * (r : ℝ)) ^ 2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hb' hd'
  rw [div_sub_div _ _ hb₀.ne' hd₀.ne', abs_div, abs_of_pos (mul_pos hb₀ hd₀)]
  exact (one_div_le_one_div_of_le (mul_pos hb₀ hd₀) hden).trans
    (div_le_div_of_nonneg_right hnum (mul_pos hb₀ hd₀).le)

end OddZetaTwoThirds.Grids
