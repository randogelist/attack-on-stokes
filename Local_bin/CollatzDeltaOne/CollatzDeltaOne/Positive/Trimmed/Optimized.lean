import CollatzDeltaOne.Positive.TowardOne.Median
import CollatzDeltaOne.Positive.TowardOne.Square
import CollatzDeltaOne.Positive.TowardOne.Linear
import CollatzDeltaOne.Positive.Trimmed.Optimized.WindowTen
import CollatzDeltaOne.Positive.Trimmed.Optimized.CrossWindow

/-!
An unconditional lower bound on the ordinary density of the basin of 1.

The proof uses order 10 for the primitive coefficients and order 8 for
the histogram discrepancy. With the linear cap, five powers
are available to reduce the remaining cost at d ≥ D. Use the resulting
sixth-power test at 100 D, then keep the lower half of the odd counts.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Trimmed.Optimized
open CollatzUniformPrefixBound CollatzDeltaOne.Positive.Effective
open scoped Real Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

open Filter Topology Finset

/-- The good-word barrier limits the required ternary precision. -/
def digits (t : ℕ) : ℕ := (3*t+200)/5

private theorem good_wt {t : ℕ} (w : Word t) (h : Good w) : wt w ≤ digits t := by
  cases t with
  | zero => exact (wt_le w).trans (Nat.zero_le (digits 0))
  | succ t =>
    rw [Good] at h
    unfold digits
    omega

private theorem good_congr {t x y : ℕ} (h : x ≡ y [MOD 3^digits t]) :
    mass (good t) x = mass (good t) y := by
  unfold mass
  refine sum_congr rfl ?_
  intro w hw
  have hw' := good_wt w (mem_filter.mp hw).2
  have hh := (h.of_dvd (pow_dvd_pow (3:ℕ) hw')).mul_left (2^t)
  have he : Legal x w ↔ Legal y w :=
    ⟨fun hx => hh.symm.trans hx, fun hy => hh.trans hy⟩
  simp only [he]

private theorem compressed {T : ℕ} {K : ℝ} (ht : 2 ≤ T) (hK : 0 ≤ K)
    (hk : K / (T:ℝ) ≤ 1/4)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2) :
    ∃ δ : ℝ, floorAt (digits T) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  close_at_rank (T := T) (q := digits T) (fun {_ _} he => good_congr he) ht hK hk hs

private theorem from_sixth {D : ℕ} (hD : 500 ≤ D) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, 1 ≤ t → (t:ℝ)^8 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^8 * (99/100:ℝ)^n ≤ B)
    (hc : rateScale*A + rateScale*B ≤ 25*(D:ℝ)^6) :
    ∃ δ : ℝ, floorAt (TowardOne.Median.rank (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ rateScale := by unfold rateScale; positivity
  refine TowardOne.Median.close_at_rank (le_trans (by decide : 2 ≤ (50000:ℕ)) ht)
    (K := TowardOne.tailCostAt 5 D A B) (by unfold TowardOne.tailCostAt; positivity)
    ?_ (TowardOne.linear_rate_at 5 hD he hg)
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [TowardOne.tailCostAt, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

def start : ℕ := 100 * 2^2396

def bound : ℝ := floorAt (TowardOne.Median.rank start)

def priceTen (R : ℕ) : ℝ := ((R:ℝ)+1)^10 + 100 * Cross.outsideFive 10

def totalTen (R : ℕ) : ℝ :=
  (128:ℝ)^10 * (4 * geom 10 (3/4) + 3*(3^128+1) * priceTen R)

theorem histogram : 0 ≤ totalTen (2^1401) ∧ ∀ t : ℕ, 1 ≤ t →
    (t:ℝ)^8 * err t ≤ totalTen (2^1401) * (2:ℝ)^t := by
  refine TowardOne.Square.joint_bound_from 8 (priceTen (2^1401)) ?_
  exact Cross.coeff_five 10 (2^1401)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) Cross.fast_attenuation

/-- Reserve five powers of the argument for the cost. -/
private theorem reserve {d x s a : ℝ} (hd : 0 < d) (hx : d ≤ x)
    (hs : 0 ≤ s) (h : x^9 * s ≤ a) : x^4 * s ≤ a / d^5 := by
  rw [le_div_iff₀ (pow_pos hd 5)]
  calc
    _ ≤ x^4 * s * x^5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hx 5)
      (mul_nonneg (by positivity) hs)
    _ = x^9 * s := by ring
    _ ≤ a := h

private theorem payment {a b d : ℝ} (hd : 0 < d)
    (hc : rateScale*a + rateScale*b ≤ 25*d^6) :
    (rateScale*(a/d^5) + rateScale*(b/d^5)) / (100*d) ≤ 1/4 := by
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

theorem from_order_nine (D : ℕ) (hD : 500 ≤ D) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, 1 ≤ t → (t:ℝ)^9 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^9 * (99/100:ℝ)^n ≤ B)
    (hc : rateScale*A + rateScale*B ≤ 25*(D:ℝ)^6) :
    ∃ δ : ℝ, floorAt (digits (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have hd : 1 ≤ D := le_trans (by decide : 1 ≤ (500:ℕ)) hD
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr hd
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have herr : ∀ t : ℕ, D ≤ t →
      (t:ℝ)^4 * err t ≤ A/(D:ℝ)^5 * (2:ℝ)^t := by
    intro t h
    rw [div_mul_eq_mul_div]
    have hn : 0 ≤ err t := by
      unfold err
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    exact reserve hp (Nat.cast_le.mpr h) hn (he t (hd.trans h))
  have hgeom : ∀ n : ℕ, D ≤ n →
      ((n:ℝ)+1)^4 * (99/100:ℝ)^n ≤ B/(D:ℝ)^5 := by
    intro n h
    exact reserve hp ((Nat.cast_le.mpr h).trans (le_add_of_nonneg_right zero_le_one))
      (by positivity) (hg n)
  have hs : 0 ≤ rateScale := by unfold rateScale; positivity
  refine compressed (le_trans (by decide : 2 ≤ (50000:ℕ)) ht)
    (K := rateScale*(A/(D:ℝ)^5) + rateScale*(B/(D:ℝ)^5)) (by positivity) ?_ ?_
  · rw [Nat.cast_mul, Nat.cast_ofNat]
    exact payment hp hc
  intro t h
  have hh : D ≤ t/100 := (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    (by rw [Nat.mul_comm]; exact h)
  exact rate_from herr hgeom t (ht.trans h) hh

/-- Only the growing term needs a factor of R^10. The two fixed errors
fit inside a single extra copy of that power. -/
private def slope : ℝ := rateScale * (128:ℝ)^10 * (3*(3^128+1))

private def fixedCost : ℝ :=
  rateScale * (128:ℝ)^10 *
    (4 * geom 10 (3/4) + 3*(3^128+1) * (100 * Cross.outsideFive 10)) +
  rateScale * geom 8 (99/100)

set_option exponentiation.threshold 650 in
private theorem scalar_bounds :
    fixedCost ≤ (2:ℝ)^600 ∧ slope * (129/128)^10 + 1 ≤ 25 * (2:ℝ)^365 := by
  have f₁₀ : Nat.factorial 10 = 3628800 := by decide
  have f₈ : Nat.factorial 8 = 40320 := by decide
  have e₁₀ : ConditionalClosure.Reciprocal20.expConstant 10 = (2:ℝ)^10 * 3628800 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₁₀, Nat.cast_ofNat]
  have e₈ : ConditionalClosure.Reciprocal20.expConstant 8 = (2:ℝ)^8 * 40320 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₈, Nat.cast_ofNat]
  norm_num [fixedCost, slope, rateScale, Cross.outsideFive, geom, e₁₀, e₈]

private theorem separated (R : ℕ) (hr : 128 ≤ (R:ℝ)) (he : (2:ℝ)^600 ≤ (R:ℝ)^10) :
    rateScale * totalTen R + rateScale * geom 8 (99/100) ≤
      25 * (2:ℝ)^365 * (R:ℝ)^10 := by
  have hu : 0 ≤ slope := by unfold slope rateScale; positivity
  have hx : (R:ℝ)+1 ≤ (129/128)*(R:ℝ) := by linarith only [hr]
  calc
    _ = slope * ((R:ℝ)+1)^10 + fixedCost := by
      unfold slope fixedCost totalTen priceTen
      ring
    _ ≤ slope * ((129/128)*(R:ℝ))^10 + (R:ℝ)^10 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 10) hu)
        (scalar_bounds.1.trans he)
    _ = (slope * (129/128)^10 + 1) * (R:ℝ)^10 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scalar_bounds.2 (by positivity)

private theorem convert_cost (n d : ℕ) (hn : 7 ≤ n) (hl : 600 ≤ n*10)
    (he : 365 + n*10 ≤ d*6) :
    rateScale * totalTen (2^n) + rateScale * geom 8 (99/100) ≤
      25 * (((2^d:ℕ):ℝ))^6 := by
  have h : (1:ℝ) ≤ 2 := by norm_num
  have hr : 128 ≤ (((2^n:ℕ):ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (show (128:ℝ) ≤ 2^7 by norm_num).trans (pow_le_pow_right₀ h hn)
  have hp : (2:ℝ)^600 ≤ (((2^n:ℕ):ℝ))^10 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ h hl
  refine (separated _ hr hp).trans ?_
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul (2:ℝ) n 10,
    ← pow_mul (2:ℝ) d 6, mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h he) (by norm_num)

theorem sixth_budget : rateScale * totalTen (2^1401) + rateScale * geom 8 (99/100) ≤
    25 * (((2^2396:ℕ):ℝ))^6 :=
  convert_cost 1401 2396 (by decide) (by decide) (by decide)

private theorem lower_power {a b k : ℕ} (h : a ≤ 2^b) (h' : b ≤ k) : a ≤ 2^k :=
  h.trans (Nat.pow_le_pow_right (by decide) h')

theorem main : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha, he⟩ := histogram
  obtain ⟨hb, hg⟩ := geom_bound 8 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hd : 500 ≤ (2:ℕ)^2396 := lower_power (b := 9) (by decide) (by decide)
  refine ⟨floorAt_pos (TowardOne.Median.rank start), from_sixth hd ha hb he hg ?_⟩
  exact sixth_budget

private theorem smaller {d e : ℕ} (h : d < e) :
    floorAt (digits (100 * 2^e)) < floorAt (digits (100 * 2^d)) := by
  have hh : (2:ℕ)^d < 2^e := pow_lt_pow_right₀ (by decide) h
  have hq : digits (100 * 2^d) - 1 < digits (100 * 2^e) - 1 := by
    unfold digits
    omega
  have hp := Nat.mul_lt_mul_of_pos_left
    (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) hq) (by decide : 0 < (2:ℕ))
  unfold floorAt
  apply div_lt_div_of_pos_right _ drift_pos
  exact one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hp) (by norm_num))

private theorem smaller_median {d e : ℕ} (h : d < e) :
    floorAt (digits (100 * 2^e)) < floorAt (TowardOne.Median.rank (100 * 2^d)) := by
  have hh : (2:ℕ)^d < 2^e := pow_lt_pow_right₀ (by decide) h
  have hq : TowardOne.Median.rank (100 * 2^d) - 1 < digits (100 * 2^e) - 1 := by
    unfold digits TowardOne.Median.rank
    omega
  have hp := Nat.mul_lt_mul_of_pos_left
    (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) hq) (by decide : 0 < (2:ℕ))
  unfold floorAt
  apply div_lt_div_of_pos_right _ drift_pos
  exact one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) hp) (by norm_num))

/-- Strict comparison of the four successive density floors. -/
theorem comparison :
    floorAt (digits (100 * 2^7069)) < floorAt (digits (100 * 2^4417)) ∧
    floorAt (digits (100 * 2^4417)) < floorAt (digits (100 * 2^2875)) ∧
    floorAt (digits (100 * 2^2875)) < bound :=
  ⟨smaller (by decide : (4417:ℕ) < 7069), smaller (by decide : (2875:ℕ) < 4417),
    smaller_median (by decide : (2396:ℕ) < 2875)⟩

/-- Perform all exponent transport while the block counts are variables. -/
private theorem blocks (a b k i j m n : ℕ)
    (hu : (2:ℕ)^a ≤ 10^b) (hv : 31*(2:ℕ)^i ≤ 10^j)
    (hm : a*k+i = m) (hn : b*k+j = n) :
    31*(2:ℕ)^m ≤ 10^n := by
  subst m
  subst n
  rw [pow_add (2:ℕ) (a*k) i, pow_add (10:ℕ) (b*k) j,
    pow_mul (2:ℕ) a k, pow_mul (10:ℕ) b k, mul_left_comm 31]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hu k) hv

private theorem binary_to_decimal : 31*(2:ℕ)^2396 ≤ 10^723 :=
  blocks 93 28 25 71 23 2396 723
    (by decide) (by decide) (by decide) (by decide)

private theorem digit_estimate {a b : ℕ} (h : 31*a ≤ b) (ha : 20 ≤ a) :
    TowardOne.Median.rank (100*a) ≤ 2*b := by
  unfold TowardOne.Median.rank
  omega

theorem digits_le : TowardOne.Median.rank start ≤ 2*10^723 :=
  digit_estimate binary_to_decimal (lower_power (b := 5) (by decide) (by decide))

private theorem floor_decimal {q N : ℕ} (hn : 0 < N) (hq : q ≤ 2*N) :
    1 / (10:ℝ)^((10:ℕ)^N) < floorAt q := by
  have hlt : q - 1 < 2*N := by omega
  have hp : (3:ℕ)^(q-1) + 1 ≤ (10:ℕ)^N := by
    apply Nat.succ_le_of_lt
    refine lt_of_lt_of_le (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) hlt) ?_
    rw [pow_mul (3:ℕ) 2 N]
    exact Nat.pow_le_pow_left (by decide) _
  have hd : 16 * drift < 10 := by
    unfold drift
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  unfold floorAt
  rw [div_div]
  refine one_div_lt_one_div_of_lt (mul_pos (by positivity) drift_pos) ?_
  calc
    _ = ((2:ℝ)^2)^(3^(q-1)) * (16 * drift) := by
      rw [pow_mul (2:ℝ) 2, mul_comm 16, mul_assoc]
    _ < ((2:ℝ)^2)^(3^(q-1)) * 10 := mul_lt_mul_of_pos_left hd (by positivity)
    _ ≤ (10:ℝ)^(3^(q-1)) * 10 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    _ = (10:ℝ)^(3^(q-1)+1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp

/-- The reciprocal of the three-level decimal tower with top exponent n. -/
def decimalFloor (n : ℕ) : ℝ := 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^n))

private theorem decimal_of_digits (n : ℕ) (q : ℕ) (hq : q ≤ 2*10^n)
    (h : ∃ δ : ℝ, floorAt q ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ)) :
    ∃ δ : ℝ, decimalFloor n < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ, hl, hu, ht⟩ := h
  have hn : 0 < (10:ℕ)^n := by positivity
  exact ⟨δ, (floor_decimal hn hq).trans_le hl, hu, ht⟩

theorem decimal :
    ∃ δ : ℝ, decimalFloor 723 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  decimal_of_digits 723 (TowardOne.Median.rank start) digits_le main.2

#print axioms comparison
#print axioms histogram
#print axioms sixth_budget
#print axioms CollatzDeltaOne.Positive.Trimmed.Optimized.main
#print axioms decimal

end CollatzDeltaOne.Positive.Trimmed.Optimized
end
