import CollatzDeltaOne.Positive.Windows.Energy
import CollatzDeltaOne.Positive.Windows.Eight
import CollatzDeltaOne.Positive.Windows.Rate
import CollatzDeltaOne.Positive.TowardOne.Median

/-!
An unconditional lower bound using 281 pairs and a large-length
energy estimate. The eighth moment gives order six for the histogram.
The tail needs only the large-length version of that estimate.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Checked
open CollatzUniformPrefixBound CollatzDeltaOne.Positive.Effective
open CollatzDeltaOne.Positive.Trimmed.Optimized
open scoped Real Classical
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def start : ℕ := 100 * 2^2318
def bound : ℝ := floorAt (TowardOne.Median.rank start)
def price (R : ℕ) : ℝ := ((R:ℝ)+1)^8 + 100 * Cross.outsideFive 8
def total (R : ℕ) : ℝ :=
  (128:ℝ)^8 * (4 * geom 8 (3/4) + 3*2 * price R)

theorem histogram : 0 ≤ total (2^1141) ∧ ∀ t : ℕ, 3^128 ≤ t →
    (t:ℝ)^6 * err t ≤ total (2^1141) * (2:ℝ)^t := by
  refine Energy.joint_bound_from 6 (price (2^1141)) ?_
  exact Cross.coeff_five 8 (2^1141)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) Eight.fast_attenuation

private def slope : ℝ := Rate.constant * (128:ℝ)^8 * (3*2)
private def fixedCost : ℝ :=
  Rate.constant * (128:ℝ)^8 *
    (4 * geom 8 (3/4) + 3*2 * (100 * Cross.outsideFive 8)) +
  Rate.constant * geom 6 (99/100)

set_option exponentiation.threshold 650 in
private theorem scalar_bounds :
    fixedCost ≤ (2:ℝ)^600 ∧ slope * (129/128)^8 + 1 ≤ 25 * (2:ℝ)^144 := by
  have f₈ : Nat.factorial 8 = 40320 := by decide
  have f₆ : Nat.factorial 6 = 720 := by decide
  have e₈ : ConditionalClosure.Reciprocal20.expConstant 8 = (2:ℝ)^8 * 40320 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₈, Nat.cast_ofNat]
  have e₆ : ConditionalClosure.Reciprocal20.expConstant 6 = (2:ℝ)^6 * 720 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₆, Nat.cast_ofNat]
  norm_num [fixedCost, slope, Rate.constant, Cross.outsideFive, geom, e₈, e₆]

private theorem separated (R : ℕ) (hr : 128 ≤ (R:ℝ)) (he : (2:ℝ)^600 ≤ (R:ℝ)^8) :
    Rate.constant * total R + Rate.constant * geom 6 (99/100) ≤
      25 * (2:ℝ)^144 * (R:ℝ)^8 := by
  have hu : 0 ≤ slope := by unfold slope Rate.constant; positivity
  have hx : (R:ℝ)+1 ≤ (129/128)*(R:ℝ) := by linarith only [hr]
  calc
    _ = slope * ((R:ℝ)+1)^8 + fixedCost := by
      unfold slope fixedCost total price
      ring
    _ ≤ slope * ((129/128)*(R:ℝ))^8 + (R:ℝ)^8 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 8) hu)
        (scalar_bounds.1.trans he)
    _ = (slope * (129/128)^8 + 1) * (R:ℝ)^8 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scalar_bounds.2 (by positivity)

private theorem convert_cost (n d : ℕ) (hn : 7 ≤ n) (hl : 600 ≤ n*8)
    (he : 144 + n*8 ≤ d*4) :
    Rate.constant * total (2^n) + Rate.constant * geom 6 (99/100) ≤
      25 * (((2^d:ℕ):ℝ))^4 := by
  have h : (1:ℝ) ≤ 2 := by norm_num
  have hr : 128 ≤ (((2^n:ℕ):ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (show (128:ℝ) ≤ 2^7 by norm_num).trans (pow_le_pow_right₀ h hn)
  have hp : (2:ℝ)^600 ≤ (((2^n:ℕ):ℝ))^8 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ h hl
  refine (separated _ hr hp).trans ?_
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul (2:ℝ) n 8,
    ← pow_mul (2:ℝ) d 4, mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h he) (by norm_num)

theorem fourth_budget : Rate.constant * total (2^1141) + Rate.constant * geom 6 (99/100) ≤
    25 * (((2^2318:ℕ):ℝ))^4 :=
  convert_cost 1141 2318 (by decide) (by decide) (by decide)

private theorem lower_power {a b k : ℕ} (h : a ≤ 2^b) (h' : b ≤ k) : a ≤ 2^k :=
  h.trans (Nat.pow_le_pow_right (by decide) h')

private theorem from_fourth {D : ℕ} (hD : 500 ≤ D) (hl : 3^128 ≤ D)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, 3^128 ≤ t → (t:ℝ)^6 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^6 * (99/100:ℝ)^n ≤ B)
    (hc : Rate.constant*A + Rate.constant*B ≤ 25*(D:ℝ)^4) :
    ∃ δ : ℝ, floorAt (TowardOne.Median.rank (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ Rate.constant := by unfold Rate.constant; positivity
  refine TowardOne.Median.close_at_rank (le_trans (by decide : 2 ≤ (50000:ℕ)) ht)
    (K := Rate.tailCostAt 3 D A B) (by unfold Rate.tailCostAt; positivity)
    ?_ (Rate.linear_rate_at 3 hD hl he hg)
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [Rate.tailCostAt, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

theorem density : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha, he⟩ := histogram
  obtain ⟨hb, hg⟩ := geom_bound 6 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hd : 500 ≤ (2:ℕ)^2318 := lower_power (b := 9) (by decide) (by decide)
  have hl : 3^128 ≤ (2:ℕ)^2318 := lower_power (b := 256) (by decide) (by decide)
  exact ⟨floorAt_pos _, from_fourth hd hl ha hb he hg fourth_budget⟩

private theorem blocks (a b k i j m n : ℕ)
    (hu : (2:ℕ)^a ≤ 10^b) (hv : 31*(2:ℕ)^i ≤ 10^j)
    (hm : a*k+i = m) (hn : b*k+j = n) :
    31*(2:ℕ)^m ≤ 10^n := by
  subst m
  subst n
  rw [pow_add (2:ℕ) (a*k) i, pow_add (10:ℕ) (b*k) j,
    pow_mul (2:ℕ) a k, pow_mul (10:ℕ) b k, mul_left_comm 31]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hu k) hv

private theorem binary_to_decimal : 31*(2:ℕ)^2318 ≤ 10^700 :=
  blocks 93 28 24 86 28 2318 700
    (by decide) (by decide) (by decide) (by decide)

private theorem digit_estimate {a b : ℕ} (h : 31*a ≤ b) (ha : 20 ≤ a) :
    TowardOne.Median.rank (100*a) ≤ 2*b := by
  unfold TowardOne.Median.rank
  omega

theorem digits_le : TowardOne.Median.rank start ≤ 2*10^700 :=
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
    ∃ δ : ℝ, decimalFloor 700 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  decimal_of_digits 700 (TowardOne.Median.rank start) digits_le density.2

end CollatzDeltaOne.Positive.Windows.Checked
end
