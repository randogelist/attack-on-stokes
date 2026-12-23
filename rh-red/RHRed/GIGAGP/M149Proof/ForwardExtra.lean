import RHRed.GIGAGP.M149Proof.Forward

/-!
Numerical lemmas for the forward implication. The large-modulus range is
handled directly by coarse rational bounds. No zero estimate is used in
these numerical arguments.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace GPArithmetic.M149
noncomputable section
open Real Finset

private theorem sum_cutoff {f : ℝ → ℕ → ℝ} (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ x i, 0 ≤ f x i) (hm : ∀ i, Monotone (fun x => f x i)) :
    Monotone (fun x => ∑ i ∈ (Icc 2 ⌊x⌋₊).filter P, f x i) := by
  intro x y h
  refine (Finset.sum_le_sum (s := (Icc 2 ⌊x⌋₊).filter P) (fun i _ => hm i h)).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    exact ⟨⟨hi.1.1, hi.1.2.trans (Nat.floor_mono h)⟩, hi.2⟩
  · exact fun i _ _ => hp y i

theorem powerTail_mono (q : ℕ) : Monotone (powerTail q) := by
  unfold powerTail
  refine sum_cutoff Nat.Prime ?_ ?_
  · intro x p
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg p)
  · intro p
    refine sum_cutoff (fun k => p ^ k ≡ 1 [MOD q]) ?_ ?_
    · exact fun x k => mul_nonneg (le_max_right _ _) (Real.log_natCast_nonneg p)
    · intro k x y h
      exact mul_le_mul_of_nonneg_right
        (max_le_max (sub_le_sub h le_rfl) le_rfl) (Real.log_natCast_nonneg p)

private theorem half_log_two : (1 : ℝ) / 2 ≤ log 2 := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at hh
  linarith

private theorem log_ratio_le (q : ℕ) : log q / log 2 ≤ 2 * log q := by
  rw [div_le_iff₀ (by linarith [half_log_two] : (0 : ℝ) < log 2)]
  linarith only [mul_le_mul_of_nonneg_left half_log_two (Real.log_natCast_nonneg q)]

/-- Bound the error at the unshifted grid point without differentiating. -/
theorem explicitError_anti (q : ℕ) {x y : ℝ} (hx : 8 ≤ x) (hxy : x ≤ y) :
    explicitError q y ≤ explicitError q x := by
  have x0 : 0 < x := by linarith
  have y0 := x0.trans_le hxy
  have sx : 0 < √x := by positivity
  have sy : 0 < √y := by positivity
  have lq := Real.log_natCast_nonneg q
  have lx : 1 ≤ log x := by
    have e := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
      (by linarith : (2 : ℝ) ^ 2 ≤ x)
    rw [Real.log_pow] at e
    norm_num at e
    linarith only [e, half_log_two]
  let b := 1 + log q / log 2
  have bp : 0 ≤ b := add_nonneg zero_le_one
    (div_nonneg lq (by linarith [half_log_two]))
  have hbase : 2 * b ≤ 7 + 3 * log q + b * log x := by
    have hb : b ≤ 1 + 2 * log q := add_le_add le_rfl (log_ratio_le q)
    linarith only [hb, lq, mul_le_mul_of_nonneg_left lx bp]
  have z := Real.log_le_sub_one_of_pos (div_pos sy sx)
  rw [Real.log_div sy.ne' sx.ne', Real.log_sqrt y0.le, Real.log_sqrt x0.le,
    le_sub_iff_add_le, le_div_iff₀ sx] at z
  have u := mul_le_mul_of_nonneg_left z bp
  have v := mul_le_mul_of_nonneg_right hbase (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy))
  unfold explicitError
  apply add_le_add
  · rw [div_le_div_iff₀ sy sx]
    unfold b at u v
    linarith only [u, v]
  · exact div_le_div_of_nonneg_left (by positivity) x0 hxy

/-- Equation (2), only at the two grid arguments the comparison uses. -/
def GridFormula : Prop :=
  ∀ q t : ℕ, 2 ≤ q →
    let y := (q : ℝ) * t + 1
    8 ≤ y →
    |gridR q t + powerTail q y - y ^ 2 / (2 * Nat.totient q : ℝ)| ≤
      mass y * (zeroCost q + explicitError q y)

theorem analyticEstimates_of_gridFormula (h : GridFormula) : AnalyticEstimates := by
  constructor
  intro q t hq Y hY y hy
  have y0 : 0 < y := by linarith
  exact (h q t hq (hY.trans hy)).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (explicitError_anti q hY hy)) (by unfold mass; positivity))

/-- A coarse uniform bound from √Y ≤ √X. This avoids differentiation. -/
theorem mainRatio_large_lower {q n : ℝ} (hq : 0 < q) (hn : q ≤ n) :
    0.424 * q * √q ≤ mainRatio (q * (n * (n + q))) (q * (2 * n ^ 2)) := by
  have n0 := hq.trans_le hn
  let Y := q * (n * (n + q))
  let X := q * (2 * n ^ 2)
  have hy : 0 < Y := by unfold Y; positivity
  have hx : 0 < X := by unfold X; positivity
  have hxy : Y ≤ X := by
    unfold Y X
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ q * n by positivity)]
  have hs : √X ≤ 1.415 * n * √q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hx.le, mul_pow, Real.sq_sqrt hq.le]
    unfold X
    linarith only [show 0 ≤ q * n ^ 2 by positivity]
  have hmass : 4 * mass Y + mass X ≤ (4 * Y + X) * (1.415 * n * √q) := by
    unfold mass
    linarith only [mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hxy).trans hs) hy.le,
      mul_le_mul_of_nonneg_left hs hx.le]
  change 0.424 * q * √q ≤ mainRatio Y X
  rw [mainRatio, le_div_iff₀ (by unfold mass; positivity : 0 < 2 * (4 * mass Y + mass X))]
  calc
    _ ≤ 0.424 * q * √q * (2 * ((4 * Y + X) * (1.415 * n * √q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (by norm_num)) (by positivity)
    _ = 1.19992 * q ^ 3 * n ^ 2 * (6 * n + 4 * q) := by
      unfold Y X
      ring_nf
      rw [Real.sq_sqrt hq.le]
      ring
    _ ≤ 4 * Y ^ 2 - X ^ 2 := by
      unfold Y X
      linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ q ^ 3 * n ^ 2 by positivity),
        show 0 ≤ q ^ 4 * n ^ 2 by positivity]

private theorem log_ten_upper : log 10 ≤ 2.368 := by
  have e := Real.log_le_log (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (10 : ℝ) ≤ 1.037 ^ 64)
  rw [Real.log_pow] at e
  norm_num at e
  linarith only [e, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.037)]

private theorem large_log_bounds {q : ℝ} (hq : 100 ≤ q) :
    10 ≤ √q ∧ 3 ≤ log q ∧ log q ≤ 2.736 + 0.2 * √q := by
  have hq0 : 0 < q := by linarith
  have hs : 10 ≤ √q := le_of_sq_le_sq
    (by rw [Real.sq_sqrt hq0.le]; linarith) (Real.sqrt_nonneg q)
  have e := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 6)
    (by linarith : (2 : ℝ) ^ 6 ≤ q)
  rw [Real.log_pow] at e
  norm_num at e
  have u := Real.log_le_sub_one_of_pos (show 0 < √q / 10 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt hq0.le] at u
  exact ⟨hs, by linarith only [e, half_log_two],
    by linarith only [u, log_ten_upper]⟩

private theorem large_error {q : ℕ} (hq : 100 ≤ (q : ℝ)) :
    explicitError q ((q : ℝ) ^ 3) ≤ 0.185 := by
  obtain ⟨hs, hl, hu⟩ := large_log_bounds hq
  have q0 : 0 < (q : ℝ) := by linarith
  let u := √(q : ℝ)
  have u0 : 0 < u := by unfold u; positivity
  have u10 : 10 ≤ u := hs
  have h1 : log q ≤ 0.48 * u := by unfold u; linarith
  have h2 := pow_le_pow_left₀ (Real.log_natCast_nonneg q) h1 2
  have h3 := mul_le_mul_of_nonneg_left (log_ratio_le q) (Real.log_natCast_nonneg q)
  have h4 : u ^ 3 ≤ √((q : ℝ) ^ 3) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    unfold u
    rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt q0.le]
  have h5 : u ^ 6 = (q : ℝ) ^ 3 := by
    unfold u
    rw [show 6 = 2 * 3 by decide, pow_mul, Real.sq_sqrt q0.le]
  have h6 := mul_le_mul_of_nonneg_left u10 u0.le
  have h7 := mul_le_mul_of_nonneg_left u10 (show 0 ≤ u ^ 2 by positivity)
  unfold explicitError
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  refine (add_le_add (show _ ≤ (0.175 : ℝ) from ?_) (show _ ≤ (0.01 : ℝ) from ?_)).trans
    (by norm_num)
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h1, h2, h3, h4, h6, h7, u10]
  · rw [div_le_iff₀ (by positivity)]
    have h8 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) u10 5
    linarith only [h1, u10, mul_le_mul_of_nonneg_left h8 u0.le, h5]

theorem powerLoss_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    powerLoss y ≤ powerLoss x := by
  unfold powerLoss
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)) (by norm_num))

private theorem large_powerLoss {Y : ℝ} (hY : 10 ^ 6 ≤ Y) : powerLoss Y ≤ 0.7125 := by
  apply (powerLoss_anti (by positivity) hY).trans
  unfold powerLoss
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 10),
    show (↑(6 : ℕ) : ℝ) * (-(1 : ℝ) / 6) = -1 by norm_num, Real.rpow_neg_one]
  norm_num

theorem large_margin {q n : ℕ} (hq : 100 ≤ q) (hn : q ≤ n) :
    let Y := (q : ℝ) * (n * (n + q) : ℕ)
    let X := (q : ℝ) * (2 * n ^ 2 : ℕ)
    explicitError q Y + powerLoss Y ≤ mainRatio Y X / Nat.totient q - zeroCost q := by
  intro Y X
  have q100 : 100 ≤ (q : ℝ) := by exact_mod_cast hq
  have q0 : 0 < (q : ℝ) := by linarith
  have nq : (q : ℝ) ≤ n := by exact_mod_cast hn
  have hφ : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have φq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have yp : 10 ^ 6 ≤ (q : ℝ) ^ 3 :=
    (show (10 : ℝ) ^ 6 ≤ 100 ^ 3 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) q100 3)
  have qy : (q : ℝ) ^ 3 ≤ Y := by
    unfold Y
    push_cast
    rw [pow_succ, sq, mul_comm ((q : ℝ) * q)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul nq (le_add_of_nonneg_left (Nat.cast_nonneg n)) q0.le
        (Nat.cast_nonneg n)) q0.le
  have he := (explicitError_anti q (by linarith : 8 ≤ (q : ℝ) ^ 3) qy).trans (large_error q100)
  have hp := large_powerLoss (yp.trans qy)
  have hm : 0.424 * √(q : ℝ) ≤ mainRatio Y X / Nat.totient q := by
    rw [le_div_iff₀ hφ]
    refine (mul_le_mul_of_nonneg_left φq (show 0 ≤ 0.424 * √(q : ℝ) by positivity)).trans ?_
    unfold Y X
    push_cast
    linarith only [mainRatio_large_lower q0 nq]
  obtain ⟨hs, hl, hu⟩ := large_log_bounds q100
  have hz : (3 - log q) / Nat.totient q ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hφ.le
  rw [zeroCost, if_neg (by omega : q ≠ 2)]
  linarith only [he, hp, hm, hs, hu, hz]

/-- A lower envelope valid for every n ≥ 256. It is intentionally a little
weaker than evaluating the exact main ratio at n = 256. -/
def smallRatio (q : ℝ) : ℝ :=
  (4 * q * √q) / (4 * (1 + q / 256) + 2 * 1.415)

theorem mainRatio_small_lower {q n : ℝ} (hq : 0 < q) (hn : 256 ≤ n) :
    smallRatio q ≤ mainRatio (q * (n * (n + q))) (q * (2 * n ^ 2)) := by
  have n0 : 0 < n := by linarith
  let Y := q * (n * (n + q))
  let X := q * (2 * n ^ 2)
  let D := 4 * (1 + q / 256) + 2 * 1.415
  have hy : 0 < Y := by unfold Y; positivity
  have hx : 0 < X := by unfold X; positivity
  have hd : 0 < D := by unfold D; positivity
  have sy : √Y ≤ (n + q / 2) * √q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hy.le, mul_pow, Real.sq_sqrt hq.le]
    unfold Y
    linarith only [show 0 ≤ q ^ 3 by positivity]
  have sx : √X ≤ 1.415 * (n + q / 2) * √q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hx.le, mul_pow, Real.sq_sqrt hq.le]
    unfold X
    linarith only [show 0 ≤ q * n ^ 2 by positivity,
      show 0 ≤ n * q ^ 2 by positivity, show 0 ≤ q ^ 3 by positivity]
  have hmass : 4 * mass Y + mass X ≤ q * n ^ 2 * (n + q / 2) * √q * D := by
    unfold mass
    have e := mul_le_mul_of_nonneg_left hn
      (show 0 ≤ q ^ 2 * n * (n + q / 2) * √q by positivity)
    have a := mul_le_mul_of_nonneg_left sy hy.le
    have b := mul_le_mul_of_nonneg_left sx hx.le
    unfold Y at a
    unfold X at b
    unfold Y X
    unfold D
    linarith only [a, b, e]
  change 4 * q * √q / D ≤ mainRatio Y X
  rw [mainRatio, div_le_div_iff₀ hd (by unfold mass; positivity)]
  calc
    _ ≤ 4 * q * √q * (2 * (q * n ^ 2 * (n + q / 2) * √q * D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (by norm_num)) (by positivity)
    _ = _ := by
      unfold Y X
      ring_nf
      rw [Real.sq_sqrt hq.le]
      ring

def HigherPowerBound : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ y : ℝ, 8 ≤ y →
    powerTail q y ≤ mass y * ((2 / 3) * 1.387 +
      (3 / 4) * 3.5 * y ^ (-(1 : ℝ) / 6))

/-- The remaining 98 real inequalities use the lower envelope above. -/
def SmallMargins : Prop :=
  ∀ q : ℕ, 2 ≤ q → q < 100 →
    let Y := (q : ℝ) * (256 * (256 + q))
    explicitError q Y + powerLoss Y ≤ smallRatio q / Nat.totient q - zeroCost q

/-- Exactly 20,041 bounded comparisons without restricting parity. -/
def FiniteComparisons : Prop :=
  ∀ q n : ℕ, 2 ≤ q → q < n → q < 100 → n < 256 → A q n ≤ B q n

theorem numericalEstimates_of_bounds (hp : HigherPowerBound) (hs : SmallMargins)
    (hf : FiniteComparisons) : NumericalEstimates := by
  refine ⟨hp, fun q _ => powerTail_mono q, ?_, hf⟩
  intro q n hq hn hrange Y X
  by_cases large : 100 ≤ q
  · exact large_margin large hn.le
  have n256 : (256 : ℝ) ≤ n := by exact_mod_cast hrange.resolve_left large
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : 0 < (q : ℝ) := by linarith
  let y := (q : ℝ) * (256 * (256 + q))
  have y8 : 8 ≤ y := by
    unfold y
    nlinarith only [q2, sq_nonneg (q : ℝ)]
  have hy : y ≤ Y := by
    unfold y Y
    push_cast
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul n256 (add_le_add n256 le_rfl) (by positivity) (by positivity)) q0.le
  have hm : smallRatio q ≤ mainRatio Y X := by
    unfold Y X
    push_cast
    exact mainRatio_small_lower q0 n256
  exact ((add_le_add (explicitError_anti q y8 hy) (powerLoss_anti (by linarith : 0 < y) hy)).trans
    (hs q hq (by omega))).trans (sub_le_sub
      (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)) le_rfl)

theorem comparison_of_grid_bounds
    (hg : GridFormula) (hp : HigherPowerBound) (hs : SmallMargins) (hf : FiniteComparisons)
    {q n : ℕ} (hq : 2 ≤ q) (hn : q < n) : A q n ≤ B q n :=
  comparison_of_forwardEstimates
    ⟨analyticEstimates_of_gridFormula hg, numericalEstimates_of_bounds hp hs hf⟩ hq hn

#print axioms comparison_of_grid_bounds
end
end GPArithmetic.M149
