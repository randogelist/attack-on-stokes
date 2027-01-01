import CollatzDeltaOne.PrimeTransfer.Prices.Endpoint

/-!
The deficit 1587289 leaves 14425 after scaling by 2^24.
Read its sixteen binary digits from the left. At each step square
the current lower bound, multiply by 2 for a one bit, and round
down to ten decimal places. Only the small bounds are evaluated.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem opening_exponent : (1587289 : ℕ) - 24 * 65536 = 14425 := by decide

private theorem opening_square {x a b : ℝ} {n e : ℕ} (d : ℕ)
    (h : a ≤ x^n * (2:ℝ)^e) (ha : 0 ≤ a)
    (hb : b ≤ a^2 * (2:ℝ)^d) :
    b ≤ x^(n*2) * (2:ℝ)^(e*2+d) := by
  calc
    b ≤ a^2 * (2:ℝ)^d := hb
    _ ≤ (x^n * (2:ℝ)^e)^2 * (2:ℝ)^d :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) (by positivity)
    _ = _ := by
      rw [mul_pow, ← pow_mul x n 2, ← pow_mul (2:ℝ) e 2, mul_assoc, ← pow_add]

/-- The opening fraction is strictly below the scaled grid allowance
at index 1073925. -/
theorem opening_crossing {x : ℝ} (hx : 0 ≤ x)
    (h : x^65536 * (2:ℝ)^14425 ≤ 1) :
    x < 0.858501337661419686520291 := by
  by_contra! hlow
  have h0 : 0.8585013376 ≤ x^1 * (2:ℝ)^0 := by
    rw [pow_one, pow_zero, mul_one]
    linarith only [hx, hlow]
  have h1 : 0.7370245466 ≤ x^2 * (2:ℝ)^0 :=
    opening_square 0 h0 (by norm_num) (by norm_num)
  have h2 : 0.5432051822 ≤ x^4 * (2:ℝ)^0 :=
    opening_square 0 h1 (by norm_num) (by norm_num)
  have h3 : 0.5901437399 ≤ x^8 * (2:ℝ)^1 :=
    opening_square 1 h2 (by norm_num) (by norm_num)
  have h4 : 0.6965392674 ≤ x^16 * (2:ℝ)^3 :=
    opening_square 1 h3 (by norm_num) (by norm_num)
  have h5 : 0.9703339020 ≤ x^32 * (2:ℝ)^7 :=
    opening_square 1 h4 (by norm_num) (by norm_num)
  have h6 : 0.9415478813 ≤ x^64 * (2:ℝ)^14 :=
    opening_square 0 h5 (by norm_num) (by norm_num)
  have h7 : 0.8865124127 ≤ x^128 * (2:ℝ)^28 :=
    opening_square 0 h6 (by norm_num) (by norm_num)
  have h8 : 0.7859042578 ≤ x^256 * (2:ℝ)^56 :=
    opening_square 0 h7 (by norm_num) (by norm_num)
  have h9 : 0.6176455024 ≤ x^512 * (2:ℝ)^112 :=
    opening_square 0 h8 (by norm_num) (by norm_num)
  have h10 : 0.7629719332 ≤ x^1024 * (2:ℝ)^225 :=
    opening_square 1 h9 (by norm_num) (by norm_num)
  have h11 : 0.5821261708 ≤ x^2048 * (2:ℝ)^450 :=
    opening_square 0 h10 (by norm_num) (by norm_num)
  have h12 : 0.6777417574 ≤ x^4096 * (2:ℝ)^901 :=
    opening_square 1 h11 (by norm_num) (by norm_num)
  have h13 : 0.9186677794 ≤ x^8192 * (2:ℝ)^1803 :=
    opening_square 1 h12 (by norm_num) (by norm_num)
  have h14 : 0.8439504889 ≤ x^16384 * (2:ℝ)^3606 :=
    opening_square 0 h13 (by norm_num) (by norm_num)
  have h15 : 0.7122524277 ≤ x^32768 * (2:ℝ)^7212 :=
    opening_square 0 h14 (by norm_num) (by norm_num)
  have h16 : 1.0146070415 ≤ x^65536 * (2:ℝ)^14425 :=
    opening_square 1 h15 (by norm_num) (by norm_num)
  exact (not_le_of_gt (by norm_num : (1:ℝ) < 1.0146070415)) (h16.trans h)

#print axioms opening_crossing

end CollatzDeltaOne.PrimeTransfer.Prices
end
