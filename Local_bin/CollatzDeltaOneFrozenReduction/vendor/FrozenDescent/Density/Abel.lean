/- Adapted from Level.Descent.Density.Abel by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Bias

/-! Partial summation on one multiplicative interval. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset
variable {n a b : ℕ}

private theorem log_gap (ha : 0 < a) :
    1 / ((a:ℝ)+1) ≤ Real.log ((a:ℝ)+1) - Real.log a ∧
    Real.log ((a:ℝ)+1) - Real.log a ≤ 1 / (a:ℝ) := by
  have hp : 0 < (a:ℝ) := by exact_mod_cast ha
  rw [← Real.log_div (by positivity) hp.ne']
  have h : (0:ℝ) < (a+1) / (a:ℝ) := by positivity
  constructor
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos h)
    rw [inv_div]
    field_simp
    <;> linarith
  · apply (Real.log_le_sub_one_of_pos h).trans
    field_simp
    <;> linarith

noncomputable def octaveMass (a b : ℕ) := ∑ x ∈ Ico a b, 1 / (x:ℝ)

theorem harmonic_error (ha : 0 < a) (hab : a ≤ b) :
    |octaveMass a b - (Real.log b - Real.log a)| ≤ 1 / (a:ℝ) := by
  have hs := sum_Ico_sub (fun i : ℕ => Real.log i) hab
  have ht := sum_Ico_sub (fun i : ℕ => 1 / (i:ℝ)) hab
  rw [octaveMass,← hs,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i ∈ Ico a b, -(1 / ((↑(i+1:ℕ)):ℝ) - 1 / (i:ℝ)) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨h1,h2⟩ := log_gap (ha.trans_le (mem_Ico.mp hi).1)
      rw [Nat.cast_succ,abs_of_nonneg (sub_nonneg.mpr h2)]
      linarith
    _ ≤ _ := by
      rw [sum_neg_distrib,ht]
      linarith [show 0 ≤ 1 / (b:ℝ) by positivity]

theorem harmonic_upper (hn : 0 < n) (ha : n ≤ a) (hb : b ≤ 6*n) :
    octaveMass a b ≤ 6 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ∑ _i ∈ Ico a b, 1 / (n:ℝ) := by
      apply sum_le_sum
      intro i hi
      exact one_div_le_one_div_of_le hn' (by exact_mod_cast ha.trans (mem_Ico.mp hi).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,mul_one_div,div_le_iff₀ hn']
      exact_mod_cast ((Nat.sub_le b a).trans hb)

noncomputable def ratioSum (f : ℕ → ℝ) (x : ℕ) := (∑ i ∈ range x, f i) / x

theorem abel_ratio (f : ℕ → ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∑ i ∈ Ico a b, f i / i =
      (ratioSum f b - ratioSum f a) + ∑ i ∈ Ico a b, ratioSum f (i+1) / i := by
  rw [← sum_Ico_sub (ratioSum f) hab,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hp := ha.trans_le (mem_Ico.mp hi).1
  rw [ratioSum,ratioSum,sum_range_succ,Nat.cast_succ]
  field_simp
  <;> ring

theorem abel_error (f : ℕ → ℝ) {z d : ℝ} (hn : 0 < n) (ha : n ≤ a)
    (hab : a ≤ b) (hb : b ≤ 6*n) (hd : 0 ≤ d)
    (ht : ∀ x, n ≤ x → x ≤ 6*n → |ratioSum f x - z| ≤ d) :
    |(∑ i ∈ Ico a b, f i / i) - z * octaveMass a b| ≤ 8*d := by
  have h1 := ht a ha (hab.trans hb)
  have h2 := ht b (ha.trans hab) hb
  rw [abel_ratio f (hn.trans_le ha) hab,add_sub_assoc]
  refine (abs_add_le ..).trans ?_
  have h3 : |ratioSum f b - ratioSum f a| ≤ d + d := by
    exact (abs_sub_le _ z _).trans (add_le_add h2 (by rwa [abs_sub_comm]))
  have h4 : |(∑ i ∈ Ico a b, ratioSum f (i+1) / i) - z * octaveMass a b| ≤
      d * octaveMass a b := by
    rw [octaveMass, mul_sum, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
    obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
    rw [mul_one_div,mul_one_div, ← sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ i from Nat.cast_nonneg i)]
    exact div_le_div_of_nonneg_right (ht _ (by omega) (by omega)) (Nat.cast_nonneg _)
  linarith only [h3,h4,mul_le_mul_of_nonneg_left (harmonic_upper hn ha hb) hd]

end CollatzLocal.Descent
end
