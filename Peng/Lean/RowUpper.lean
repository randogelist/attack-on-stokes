import RowReserve

/-! Upper estimates for the budget near the end of a prefix and for the part
beyond a smaller prefix. All fractional-power sums telescope algebraically. -/
noncomputable section
namespace Peng.Critical
open Finset
namespace Row

theorem cr_nn (n : ℕ) : 0 ≤ cr n := Real.rpow_nonneg (by positivity) _
theorem cr_zero : cr 0 = 0 := by
  unfold cr
  rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]

theorem cr_succ (n : ℕ) : cr n ≤ cr (n+1) := by
  by_cases hn : n = 0
  · rw [hn,cr_zero]; exact cr_nn _
  · exact cr_le (by omega) (by omega)

theorem one_step {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hle : y ≤ x)
    (hc : x^3 = y^3 + 1) :
    1/x ≤ 3/2*(x^2-y^2) := by
  field_simp
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < x^2+x*y+y^2)).mp
  have hh : 2*(x^2+x*y+y^2) ≤ 3*x*(x+y) := by
    linear_combination mul_nonneg (by positivity : 0 ≤ x+2*y) (sub_nonneg.mpr hle)
  linear_combination hh - 3*x*(x+y)*hc

theorem two_step {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hle : y ≤ x)
    (hc : x^3 = y^3 + 1) :
    1/x^2 ≤ 3*(x-y) := by
  field_simp
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < x^2+x*y+y^2)).mp
  have hh : x^2+x*y+y^2 ≤ 3*x^2 := by
    linear_combination mul_nonneg (by positivity : 0 ≤ 2*x+y) (sub_nonneg.mpr hle)
  linear_combination hh - 3*x^2*hc

theorem five_step {x y : ℝ} (hy : 0 < y) (hle : y ≤ x)
    (hc : x^3 = y^3 + 1) :
    1/x^5 ≤ 3/2*(1/y^2-1/x^2) := by
  have hx := hy.trans_le hle
  field_simp
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < x^2+x*y+y^2)).mp
  have hh : 2*y^2*(x^2+x*y+y^2) ≤ 3*x^3*(x+y) := by
    calc
      _ ≤ 2*(x*y)*(x^2+x*x+x^2) := by
        gcongr; nlinarith
      _ = 3*x^3*(y+y) := by ring
      _ ≤ _ := by gcongr
  linear_combination hh - 3*x^3*(x+y)*hc

theorem telescoping (F G : ℕ → ℝ) (k m : ℕ) (hkm : k ≤ m)
    (step : ∀ n : ℕ, k ≤ n → F (n+1) ≤ G (n+1)-G n) :
    ∑ a ∈ Icc (k+1) m, F a ≤ G m - G k := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [show Icc (k+1) (n+1) = insert (n+1) (Icc (k+1) n) by
           ext b; simp only [mem_insert, mem_Icc]; omega,
        sum_insert (by simp)]
    linarith only [ih,step n hn]

theorem one_sum (k m : ℕ) (hkm : k ≤ m) :
    ∑ a ∈ Icc (k+1) m, 1/cr a ≤ 3/2*(cr m^2-cr k^2) := by
  rw [mul_sub]
  refine telescoping (fun i => 1/cr i) (fun i => 3/2*cr i^2) k m hkm ?_
  intro n _
  rw [← mul_sub]
  exact one_step (cr_pos (by omega)) (cr_nn _) (cr_succ _) (by simp [cr_cube])

theorem two_sum (m : ℕ) :
    ∑ a ∈ Icc 1 m, 1/cr a^2 ≤ 3*cr m := by
  have hh := telescoping (fun i => 1/cr i^2) (fun i => 3*cr i) 0 m (by omega) (by
    intro n _
    rw [← mul_sub]
    exact two_step (cr_pos (by omega)) (cr_nn _) (cr_succ _) (by simp [cr_cube]))
  simpa only [zero_add, cr_zero, mul_zero, sub_zero] using hh

theorem five_sum (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∑ a ∈ Icc (k+1) m, 1/cr a^5 ≤ 3/2*(1/cr k^2) := by
  have hh := telescoping (fun i => 1/cr i^5) (fun i => -(3/2*(1/cr i^2))) k m hkm (by
    intro n hn
    rw [neg_sub_neg,← mul_sub]
    exact five_step (cr_pos (hk.trans hn)) (cr_succ _) (by simp [cr_cube]))
  rw [neg_sub_neg] at hh
  exact hh.trans (sub_le_self _ (by positivity))

theorem span (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) :
    ∑ b ∈ Icc 1 k, (if k < a+b then Q a b else 0) ≤
      (3/2 / cr k) * (1/cr a^2) := by
  have hx := cr_pos ha
  have hz := cr_pos (ha.trans hak)
  have hy := cr_nn (k-a)
  have hs : (Icc 1 k).filter (fun b => k < a+b) = Icc (k-a+1) k := by
    ext b; simp only [mem_filter,mem_Icc]; omega
  have hspan : cr k^2 - cr (k-a)^2 ≤ cr a^3/cr k := by
    have my : cr (k-a) ≤ cr k := by
      by_cases h : k-a = 0
      · rw [h,cr_zero];exact hz.le
      exact cr_le (by omega) (by omega)
    rw [le_div_iff₀ hz]
    have eq : cr k^3 = cr a^3 + cr (k-a)^3 := by
      rw [cr_cube,cr_cube,cr_cube,Nat.cast_sub hak];ring
    linear_combination eq + mul_nonneg (sq_nonneg (cr (k-a))) (sub_nonneg.mpr my)
  rw [← sum_filter,hs]
  calc
    _ = 1/cr a^5 * (∑ b ∈ Icc (k-a+1) k, 1/cr b) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      unfold Q
      ring
    _ ≤ 1/cr a^5 * (3/2 * (cr a^3/cr k)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (one_sum _ k (Nat.sub_le k a)).trans (mul_le_mul_of_nonneg_left hspan (by positivity))
    _ = _ := by field_simp

end Row

theorem box_bank_le {N k : ℕ} (hk : k ≤ N) : box N (bank k) ≤ 9/2 := by
  by_cases hk' : k = 0
  · subst k
    have hh : box N (bank 0) ≤ box N (fun _ _ => 0) := by
      apply box_le; intro a b ha _ _ _
      simp [bank,show ¬ a ≤ 0 by omega]
    simpa [box] using hh.trans (show box N (fun _ _ => 0) ≤ 9/2 by norm_num [box])
  have hz := cr_pos (a := k) (by omega)
  have he (f : ℕ → ℝ) : (∑ a ∈ Icc 1 N, if a ≤ k then f a else 0)
      = ∑ a ∈ Icc 1 k, f a := by
    rw [← sum_filter]
    congr 1
    ext a; simp only [mem_filter,mem_Icc]; omega
  calc
    _ ≤ ∑ a ∈ Icc 1 N, (if a ≤ k then (3/2 / cr k) * (1/cr a^2) else 0) := by
      unfold box
      apply sum_le_sum
      intro a ha
      split
      · rename_i h
        simp only [bank, h, true_and, ite_and]
        rw [he]
        exact Row.span a k (mem_Icc.mp ha).1 h
      · rename_i h
        simp [bank,h]
    _ = (3/2 / cr k) * (∑ a ∈ Icc 1 k, 1/cr a^2) := by rw [he,mul_sum]
    _ ≤ (3/2 / cr k) * (3*cr k) := mul_le_mul_of_nonneg_left (Row.two_sum k) (by positivity)
    _ = _ := by field_simp; norm_num

theorem tail_product {N k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (_hm : m ≤ N) :
    (∑ a ∈ Icc (k+1) m, ∑ b ∈ Icc 1 k, Q a b) ≤ 9/4 := by
  have hz := cr_pos hk
  have hs : ∑ b ∈ Icc 1 k, 1/cr b ≤ 3/2*cr k^2 := by
    simpa [Row.cr_zero] using Row.one_sum 0 k (Nat.zero_le _)
  have hp : 0 ≤ ∑ b ∈ Icc 1 k, 1/cr b := by
    exact sum_nonneg fun b hb => one_div_nonneg.mpr (Row.cr_nn b)
  calc
    _ = (∑ a ∈ Icc (k+1) m, 1/cr a^5) * (∑ b ∈ Icc 1 k, 1/cr b) := by
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      unfold Q
      ring
    _ ≤ (3/2*(1/cr k^2)) * (3/2*cr k^2) :=
      mul_le_mul (Row.five_sum k m hk hkm) hs hp (by positivity)
    _ = _ := by field_simp; norm_num

end Peng.Critical
