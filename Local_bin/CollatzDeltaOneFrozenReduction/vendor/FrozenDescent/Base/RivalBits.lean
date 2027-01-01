/- Adapted from Level.Descent.Base.RivalBits by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import Level.FixedTime.Word

/-! Counting endpoint images by the number of odd shortcut steps. -/

@[expose] public section

open Finset CollatzPosDens.Level.FixedTime

namespace CollatzLocal.Rival

/-- Number of odd inputs before the first k shortcut steps end. -/
def oddCount (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCount x k + tmap^[k] x % 2

variable (x k : ℕ)

theorem address :
    tmap^[k] (x + 2 ^ k) = tmap^[k] x + 3 ^ oddCount x k ∧
    oddCount (x + 2 ^ k) k = oddCount x k := by
  suffices ∀ u : ℕ, tmap^[k] (x + 2 ^ k * u) =
      tmap^[k] x + 3 ^ oddCount x k * u ∧
      oddCount (x + 2 ^ k * u) k = oddCount x k by simpa using this 1
  induction k with
  | zero => intro u; simp [oddCount]
  | succ k ih =>
    intro u
    rw [pow_succ, Nat.mul_assoc, Function.iterate_succ_apply',
        Function.iterate_succ_apply', oddCount, oddCount, (ih _).1, (ih _).2]
    generalize tmap^[k] x = y
    have hp : (y + 3 ^ oddCount x k * (2 * u)) % 2 = y % 2 := by
      rw [mul_left_comm (3 ^ oddCount x k) 2]; omega
    rw [hp, pow_add]
    simp only [tmap, hp]
    rcases Nat.mod_two_eq_zero_or_one y with h|h <;>
      simp [h, pow_one] <;> ring_nf <;> omega

theorem bounds :
    3 ^ oddCount x k * x ≤ 2 ^ k * tmap^[k] x ∧
    2 ^ k * (tmap^[k] x + 1) ≤ 3 ^ oddCount x k * (x + 2 ^ k) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply', oddCount, pow_succ, pow_add]
    generalize tmap^[k] x = y at *
    have hone : 1 ≤ 3 ^ oddCount x k := Nat.one_le_pow _ _ (by decide)
    rcases Nat.mod_two_eq_zero_or_one y with he|ho
    · have e : 2 * tmap y = y := by simp [tmap, he]; omega
      rw [he, pow_zero, mul_one]
      constructor
      · rw [mul_assoc, e]; exact ih.1
      · rw [mul_assoc, mul_add 2, e]
        nlinarith [ih.2, Nat.mul_le_mul_left (2 ^ k) hone]
    · have e : 2 * tmap y = 3 * y + 1 := by simp [tmap, ho]; omega
      rw [ho, pow_one]
      constructor
      · rw [mul_assoc (2 ^ k), e]
        nlinarith [ih.1, Nat.zero_le (2 ^ k)]
      · rw [mul_assoc, mul_add 2, e]
        nlinarith [ih.2, Nat.zero_le (3 ^ oddCount x k * 2 ^ k)]

theorem weighted :
    ∑ x ∈ range (2 ^ k), (7 / 4 : ℝ) ^ oddCount x k = (11 / 4 : ℝ) ^ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib, pow_succ, ← ih,
      Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [add_comm (2 ^ k), oddCount, oddCount, (address i k).1, (address i k).2,
      pow_add, pow_add]
    have h3 : Odd (3 ^ oddCount i k) := (by decide : Odd 3).pow
    rcases Nat.mod_two_eq_zero_or_one (tmap^[k] i) with h|h
    · have e : (tmap^[k] i + 3 ^ oddCount i k) % 2 = 1 := by
        rw [Nat.odd_iff] at h3; omega
      rw [h, e]; ring
    · have e : (tmap^[k] i + 3 ^ oddCount i k) % 2 = 0 := by
        rw [Nat.odd_iff] at h3; omega
      rw [h, e]; ring

private theorem heavy (b : ℕ) (i : ℕ)
    (h : (49 / 25 : ℝ) ^ b < (3 : ℝ) ^ oddCount i b) :
    (7 / 5 : ℝ) ^ b ≤ (7 / 4 : ℝ) ^ oddCount i b := by
  have e : ((7 / 5 : ℝ) ^ b) ^ 2 ≤ ((7 / 4 : ℝ) ^ oddCount i b) ^ 2 := by
    rw [pow_right_comm (7 / 5 : ℝ), pow_right_comm (7 / 4 : ℝ),
      show (7 / 5 : ℝ) ^ 2 = 49 / 25 by norm_num]
    exact h.le.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  nlinarith [show 0 ≤ (7 / 4 : ℝ) ^ oddCount i b by positivity]

private theorem small (b i : ℕ) (hi : i ∈ range (2 ^ b))
    (h : (3 : ℝ) ^ oddCount i b ≤ (49 / 25 : ℝ) ^ b) :
    (tmap^[b] (i + 2 ^ b) : ℝ) < 3 * (49 / 25 : ℝ) ^ b := by
  have hb : tmap^[b] (i + 2 ^ b) < 3 * 3 ^ oddCount i b := by
    rw [(address i b).1]
    have hj := (bounds i b).2
    have hi' := mem_range.mp hi
    suffices 2 ^ b * (tmap^[b] i + 3 ^ oddCount i b) < 2 ^ b * (3 * 3 ^ oddCount i b) by
      exact Nat.lt_of_mul_lt_mul_left this
    nlinarith [Nat.mul_le_mul_left (3 ^ oddCount i b) hi']
  exact lt_of_lt_of_le (by exact_mod_cast hb :
    (tmap^[b] (i + 2 ^ b) : ℝ) < 3 * (3 : ℝ) ^ oddCount i b) (by gcongr)

def cloud (b : ℕ) := (range (2 ^ b)).image fun i => tmap^[b] (i + 2 ^ b)

theorem image_bound (b : ℕ) :
    ((cloud b).card : ℝ) ≤ 5 * (55 / 28 : ℝ) ^ b := by
  classical
  let H := {i ∈ range (2 ^ b) | (49 / 25 : ℝ) ^ b < (3 : ℝ) ^ oddCount i b}
  let M := 3 * (49 / 25 : ℝ) ^ b
  have hH : (H.card : ℝ) * (7 / 5 : ℝ) ^ b ≤ (11 / 4 : ℝ) ^ b := by
    rw [← weighted]
    calc
      _ = ∑ _i ∈ H, (7 / 5 : ℝ) ^ b := by simp
      _ ≤ ∑ i ∈ H, (7 / 4 : ℝ) ^ oddCount i b :=
        sum_le_sum fun i hi => heavy b i (mem_filter.mp hi).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by exact filter_subset _ _)
        (fun i _ _ => by positivity)
  have hH' : (H.card : ℝ) ≤ (55 / 28 : ℝ) ^ b := by
    apply le_of_mul_le_mul_right _ (show 0 < (7 / 5 : ℝ) ^ b by positivity)
    rw [← mul_pow, show (55 / 28 : ℝ) * (7 / 5) = 11 / 4 by norm_num]
    exact hH
  have hc : cloud b ⊆ range ⌈M⌉₊ ∪ H.image (fun i => tmap^[b] (i + 2 ^ b)) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    by_cases e : (3 : ℝ) ^ oddCount i b ≤ (49 / 25 : ℝ) ^ b
    · apply mem_union_left
      apply mem_range.mpr
      exact_mod_cast lt_of_lt_of_le (small b i hi e) (Nat.le_ceil M)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hi, lt_of_not_ge e⟩))
  have hc' : (cloud b).card ≤ ⌈M⌉₊ + H.card := by
    apply (card_le_card hc).trans
    apply (card_union_le _ _).trans
    rw [card_range]
    exact Nat.add_le_add_left card_image_le _
  have hd : 0 ≤ M := by unfold M; positivity
  have ha : (⌈M⌉₊ : ℝ) < M + 1 := Nat.ceil_lt_add_one hd
  unfold M at ha
  have e1 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 49 / 25 by norm_num)
    (show (49 / 25 : ℝ) ≤ 55 / 28 by norm_num) b
  have e2 : 1 ≤ (55 / 28 : ℝ) ^ b := one_le_pow₀ (by norm_num)
  have hz : ((cloud b).card : ℝ) ≤ (⌈M⌉₊ : ℝ) + H.card := by exact_mod_cast hc'
  linarith

end CollatzLocal.Rival
