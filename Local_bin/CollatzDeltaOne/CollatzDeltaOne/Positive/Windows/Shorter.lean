import CollatzDeltaOne.Positive.Windows.Improved
import CollatzDeltaOne.Positive.Windows.Band

/-! The 96-pair estimate with a ninth moment gives order seven for
the histogram, retaining five powers at the median cutoff. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Shorter
open CollatzUniformPrefixBound CollatzDeltaOne.Positive.Effective
open CollatzDeltaOne.Positive.Trimmed.Optimized
open scoped Real Classical
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def start : ℕ := 100 * 2^756
def bound : ℝ := floorAt (TowardOne.Median.rank start)
def price (R : ℕ) : ℝ := ((R:ℝ)+1)^9 + 100 * Cross.outsideFive 9
def total (R : ℕ) : ℝ :=
  (128:ℝ)^9 * (4 * geom 9 (3/4) + 3*2 * price R)

theorem histogram : 0 ≤ total (2^403) ∧ ∀ t : ℕ, 3^128 ≤ t →
    (t:ℝ)^7 * err t ≤ total (2^403) * (2:ℝ)^t := by
  refine Energy.joint_bound_from 7 (price (2^403)) ?_
  exact Cross.coeff_five 9 (2^403)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) Band.attenuation

private def slope : ℝ := Rate.constant * (128:ℝ)^9 * (3*2)
private def fixedCost : ℝ :=
  Rate.constant * (128:ℝ)^9 *
    (4 * geom 9 (3/4) + 3*2 * (100 * Cross.outsideFive 9)) +
  Rate.constant * geom 7 (99/100)

set_option exponentiation.threshold 650 in
private theorem scalar_bounds :
    fixedCost ≤ (2:ℝ)^600 ∧ slope * (129/128)^9 + 1 ≤ 25 * (2:ℝ)^151 := by
  have f₉ : Nat.factorial 9 = 362880 := by decide
  have f₇ : Nat.factorial 7 = 5040 := by decide
  have e₉ : ConditionalClosure.Reciprocal20.expConstant 9 = (2:ℝ)^9 * 362880 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₉, Nat.cast_ofNat]
  have e₇ : ConditionalClosure.Reciprocal20.expConstant 7 = (2:ℝ)^7 * 5040 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₇, Nat.cast_ofNat]
  norm_num [fixedCost, slope, Rate.constant, Cross.outsideFive, geom, e₉, e₇]

private theorem separated (R : ℕ) (hr : 128 ≤ (R:ℝ)) (he : (2:ℝ)^600 ≤ (R:ℝ)^9) :
    Rate.constant * total R + Rate.constant * geom 7 (99/100) ≤
      25 * (2:ℝ)^151 * (R:ℝ)^9 := by
  have hu : 0 ≤ slope := by unfold slope Rate.constant; positivity
  have hx : (R:ℝ)+1 ≤ (129/128)*(R:ℝ) := by linarith only [hr]
  calc
    _ = slope * ((R:ℝ)+1)^9 + fixedCost := by
      unfold slope fixedCost total price
      ring
    _ ≤ slope * ((129/128)*(R:ℝ))^9 + (R:ℝ)^9 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 9) hu)
        (scalar_bounds.1.trans he)
    _ = (slope * (129/128)^9 + 1) * (R:ℝ)^9 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scalar_bounds.2 (by positivity)

private theorem convert_cost (n d : ℕ) (hn : 7 ≤ n) (hl : 600 ≤ n*9)
    (he : 151 + n*9 ≤ d*5) :
    Rate.constant * total (2^n) + Rate.constant * geom 7 (99/100) ≤
      25 * (((2^d:ℕ):ℝ))^5 := by
  have h : (1:ℝ) ≤ 2 := by norm_num
  have hr : 128 ≤ (((2^n:ℕ):ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (show (128:ℝ) ≤ 2^7 by norm_num).trans (pow_le_pow_right₀ h hn)
  have hp : (2:ℝ)^600 ≤ (((2^n:ℕ):ℝ))^9 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ h hl
  refine (separated _ hr hp).trans ?_
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul (2:ℝ) n 9,
    ← pow_mul (2:ℝ) d 5, mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h he) (by norm_num)

theorem fifth_budget : Rate.constant * total (2^403) + Rate.constant * geom 7 (99/100) ≤
    25 * (((2^756:ℕ):ℝ))^5 :=
  convert_cost 403 756 (by decide) (by decide) (by decide)

private theorem from_fifth {D : ℕ} (hD : 500 ≤ D) (hl : 3^128 ≤ D)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, 3^128 ≤ t → (t:ℝ)^7 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^7 * (99/100:ℝ)^n ≤ B)
    (hc : Rate.constant*A + Rate.constant*B ≤ 25*(D:ℝ)^5) :
    ∃ δ : ℝ, floorAt (TowardOne.Median.rank (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ Rate.constant := by unfold Rate.constant; positivity
  refine TowardOne.Median.close_at_rank (le_trans (by decide : 2 ≤ (50000:ℕ)) ht)
    (K := Rate.tailCostAt 4 D A B) (by unfold Rate.tailCostAt; positivity)
    ?_ (Rate.linear_rate_at 4 hD hl he hg)
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [Rate.tailCostAt, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

theorem density : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha, he⟩ := histogram
  obtain ⟨hb, hg⟩ := geom_bound 7 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hd : 500 ≤ (2:ℕ)^756 := Checked.lower_power (b := 9) (by decide) (by decide)
  have hl : 3^128 ≤ (2:ℕ)^756 := Checked.lower_power (b := 256) (by decide) (by decide)
  exact ⟨floorAt_pos _, from_fifth hd hl ha hb he hg fifth_budget⟩

private theorem blocks (a b k i j m n : ℕ)
    (hu : (2:ℕ)^a ≤ 10^b) (hv : 25*(2:ℕ)^i ≤ 10^j)
    (hm : a*k+i = m) (hn : b*k+j = n) :
    25*(2:ℕ)^m ≤ 10^n := by
  subst m
  subst n
  rw [pow_add (2:ℕ) (a*k) i, pow_add (10:ℕ) (b*k) j,
    pow_mul (2:ℕ) a k, pow_mul (10:ℕ) b k, mul_left_comm 25]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hu k) hv

private theorem half_rank {a b : ℕ} (h : 25*a ≤ b) :
    TowardOne.Median.rank (100*a) ≤ 2*b := by
  unfold TowardOne.Median.rank
  omega

private theorem binary_to_decimal : 25*(2:ℕ)^756 ≤ 10^229 :=
  blocks 93 28 3 477 145 756 229
    (by decide) (by decide) (by decide) (by decide)

theorem digits_le : TowardOne.Median.rank start ≤ 2*10^229 :=
  half_rank binary_to_decimal

theorem decimal :
    ∃ δ : ℝ, Checked.decimalFloor 229 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  Checked.decimal_of_digits 229 (TowardOne.Median.rank start) digits_le density.2

end CollatzDeltaOne.Positive.Windows.Shorter
end
