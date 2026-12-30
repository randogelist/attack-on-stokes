import CollatzDeltaOne.ShortCut.Average.Spine.Grid

/-!
A finite budget for the two terms in projectionCost. Neither the
pointwise Fourier estimate nor a bound for any stopped law is used here.
All decimal thresholds from the paper are replaced by rational inequalities.
-/
namespace CollatzDeltaOne.ShortCut.Average
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem exp_multiple (n : ℕ) :
    (2:ℝ)^n = Real.exp ((n:ℝ) * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]

private theorem exp_start : (2550000:ℝ) ≤ Real.exp (369/25) := by
  have ht : (41:ℝ)/40 ≤ Real.exp (1/40) := by
    linarith only [Real.add_one_le_exp (1/40)]
  have he : (41/40:ℝ)^8 ≤ Real.exp (1/5) := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 41/40) ht 8
    rw [← Real.exp_nat_mul, show ((8:ℕ):ℝ) * (1/40) = 1/5 by norm_num] at hh
    exact hh
  calc
    _ ≤ (2:ℝ)^21 * (41/40:ℝ)^8 := by norm_num
    _ ≤ (2:ℝ)^21 * Real.exp (1/5) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = Real.exp (((21:ℕ):ℝ) * Real.log 2 + 1/5) := by
      rw [exp_multiple 21, Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [Real.log_two_lt_d9]

private theorem exp_tail : (2:ℝ)^54 ≤ Real.exp 38 := by
  rw [exp_multiple 54]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [Real.log_two_lt_d9]

/-- Absorb the factor x by paying (x - 26.05)/25 in the exponent. -/
private theorem absorb {x : ℝ} (hx : 521/20 ≤ x) :
    x ≤ (521/20) * Real.exp ((x-521/20)/25) := by
  linarith only [hx, Real.add_one_le_exp ((x-521/20)/25)]

private theorem exp_discount (j : ℕ) {c : ℝ} (hc : 0 < c) :
    Real.exp (-((j:ℝ) * c)) ≤ (1/(1+c))^j := by
  rw [Real.exp_neg, Real.exp_nat_mul, ← one_div, div_pow, one_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp c]) j)

private theorem majorize (j : ℕ) {x u d B c : ℝ} (hx : 521/20 ≤ x)
    (hb : 0 < B) (hd : B ≤ Real.exp d) (hc : 0 < c)
    (hu : (x-521/20)/25 + u ≤ -d + -((j:ℝ)*c)) :
    x * Real.exp u ≤ ((521/20)/B) * (1/(1+c))^j := by
  have he : Real.exp (-d) ≤ 1/B := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hb hd
  calc
    _ ≤ 521/20 * Real.exp ((x-521/20)/25) * Real.exp u :=
      mul_le_mul_of_nonneg_right (absorb hx) (Real.exp_pos _).le
    _ = 521/20 * Real.exp ((x-521/20)/25 + u) := by
      rw [mul_assoc, ← Real.exp_add]
    _ ≤ 521/20 * Real.exp (-d + -((j:ℝ)*c)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu) (by norm_num)
    _ ≤ 521/20 * ((1/B) * (1/(1+c))^j) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul he (exp_discount j hc) (Real.exp_pos _).le (by positivity))
        (by norm_num)
    _ = _ := by ring

private theorem leading (j : ℕ) (x : ℝ)
    (hx : 521/20 + (j:ℝ)*(247/25000) ≤ x) :
    9/2 * Real.sqrt 6020 * x * Real.exp (x/2-((x-7/2)^2-100)/(147/10)) ≤
      (359/100000) * (10000/10247:ℝ)^j := by
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hx₀ : 521/20 ≤ x := by linarith only [hx,hj]
  have hx₁ : 0 ≤ x := by linarith only [hx₀]
  have hc : 9/2 * Real.sqrt 6020 ≤ 351 := by
    have hh : Real.sqrt 6020 ≤ 78 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith only [hh]
  let u := x/2-((x-7/2)^2-100)/(147/10)
  have hu : (x-521/20)/25 + u ≤ -(369/25) + -((j:ℝ)*(247/10000)) := by
    unfold u
    nlinarith only [sq_nonneg (x-521/20), hx₀, hx]
  have hm := majorize j hx₀ (by norm_num : (0:ℝ) < 2550000)
    exp_start (by norm_num : (0:ℝ) < 247/10000) hu
  rw [show (1:ℝ)/(1+247/10000) = 10000/10247 by norm_num] at hm
  calc
    _ = 9/2 * Real.sqrt 6020 * (x * Real.exp u) := by
      unfold u
      rw [mul_assoc]
    _ ≤ 351 * (((521/20:ℝ)/2550000) * (10000/10247:ℝ)^j) :=
      mul_le_mul hc hm (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem remainder (j : ℕ) (x : ℝ)
    (hx : 521/20 + (j:ℝ)*(247/25000) ≤ x) :
    36120 * Real.sqrt x * Real.exp (-(3/2)*x) ≤
      (1/1000000) * (1000/1013:ℝ)^j := by
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hx₀ : 521/20 ≤ x := by linarith only [hx,hj]
  have hx₁ : 0 ≤ x := by linarith only [hx₀]
  have hs : Real.sqrt x ≤ x :=
    Real.sqrt_le_iff.mpr ⟨hx₁, by nlinarith only [hx₀, sq_nonneg (x-1)]⟩
  have hu : (x-521/20)/25 + (-(3/2)*x) ≤ -38 + -((j:ℝ)*(13/1000)) := by
    linarith only [hx,hj]
  have hm := majorize j hx₀ (by positivity : (0:ℝ) < 2^54)
    exp_tail (by norm_num : (0:ℝ) < 13/1000) hu
  rw [show (1:ℝ)/(1+13/1000) = 1000/1013 by norm_num] at hm
  calc
    _ ≤ 36120 * x * Real.exp (-(3/2)*x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
        (Real.exp_pos _).le
    _ ≤ 36120 * (((521/20:ℝ)/2^54) * (1000/1013:ℝ)^j) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem finite_geom (n : ℕ) {a q : ℝ} (ha : 0 ≤ a)
    (hq : 0 ≤ q) (hl : q < 1) :
    ∑ j ∈ range n, a * q^j ≤ a / (1-q) := by
  have he : (∑ j ∈ range n, a*q^j) * (1-q) + a*q^n = a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      calc
        _ = (∑ j ∈ range n, a*q^j) * (1-q) + a*q^n := by ring
        _ = a := ih
  apply (le_div_iff₀ (sub_pos.mpr hl)).mpr
  exact (le_add_of_nonneg_right (show 0 ≤ a*q^n by positivity)).trans_eq he

theorem projection_majorant (j : ℕ) :
    projectionCost j ≤ (359/100000) * (10000/10247:ℝ)^j +
      (1/1000000) * (1000/1013:ℝ)^j := by
  unfold projectionCost
  exact add_le_add (leading j _ (grid_log j)) (remainder j _ (grid_log j))

/-- The budget is derived from the exact grid. No site or law is an input. -/
theorem projection_sum (n : ℕ) :
    (∑ j ∈ range n, projectionCost j) ≤ (15:ℝ)/100 := by
  have h₁ := finite_geom n (by norm_num : (0:ℝ) ≤ 359/100000)
    (by norm_num : (0:ℝ) ≤ 10000/10247) (by norm_num)
  have h₂ := finite_geom n (by norm_num : (0:ℝ) ≤ 1/1000000)
    (by norm_num : (0:ℝ) ≤ 1000/1013) (by norm_num)
  calc
    _ ≤ ∑ j ∈ range n, ((359/100000) * (10000/10247:ℝ)^j +
          (1/1000000) * (1000/1013:ℝ)^j) :=
      sum_le_sum (fun j _ => projection_majorant j)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add h₁ h₂).trans (by norm_num)

end
end CollatzDeltaOne.ShortCut.Average
