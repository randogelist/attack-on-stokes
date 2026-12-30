import CollatzDeltaOne.Positive.Windows.Improved
import CollatzDeltaOne.Positive.Windows.Band

/-! The 108-pair estimate with a tenth moment gives order eight for
the histogram, retaining six powers at the median cutoff. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Shorter
open CollatzUniformPrefixBound CollatzDeltaOne.Positive.Effective
open CollatzDeltaOne.Positive.Trimmed.Optimized
open scoped Real Classical
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def start : ℕ := 100 * 2^773
def bound : ℝ := floorAt (TowardOne.Median.rank start)
def price (R : ℕ) : ℝ := ((R:ℝ)+1)^10 + 100 * Cross.outsideFive 10
def total (R : ℕ) : ℝ :=
  (128:ℝ)^10 * (4 * geom 10 (3/4) + 3*2 * price R)

theorem histogram : 0 ≤ total (2^448) ∧ ∀ t : ℕ, 3^128 ≤ t →
    (t:ℝ)^8 * err t ≤ total (2^448) * (2:ℝ)^t := by
  refine Energy.joint_bound_from 8 (price (2^448)) ?_
  exact Cross.coeff_five 10 (2^448)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) Band.attenuation

private def slope : ℝ := Rate.constant * (128:ℝ)^10 * (3*2)
private def fixedCost : ℝ :=
  Rate.constant * (128:ℝ)^10 *
    (4 * geom 10 (3/4) + 3*2 * (100 * Cross.outsideFive 10)) +
  Rate.constant * geom 8 (99/100)

set_option exponentiation.threshold 650 in
private theorem scalar_bounds :
    fixedCost ≤ (2:ℝ)^600 ∧ slope * (129/128)^10 + 1 ≤ 25 * (2:ℝ)^158 := by
  have f₁₀ : Nat.factorial 10 = 3628800 := by decide
  have f₈ : Nat.factorial 8 = 40320 := by decide
  have e₁₀ : ConditionalClosure.Reciprocal20.expConstant 10 = (2:ℝ)^10 * 3628800 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₁₀, Nat.cast_ofNat]
  have e₈ : ConditionalClosure.Reciprocal20.expConstant 8 = (2:ℝ)^8 * 40320 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₈, Nat.cast_ofNat]
  norm_num [fixedCost, slope, Rate.constant, Cross.outsideFive, geom, e₁₀, e₈]

private theorem separated (R : ℕ) (hr : 128 ≤ (R:ℝ)) (he : (2:ℝ)^600 ≤ (R:ℝ)^10) :
    Rate.constant * total R + Rate.constant * geom 8 (99/100) ≤
      25 * (2:ℝ)^158 * (R:ℝ)^10 := by
  have hu : 0 ≤ slope := by unfold slope Rate.constant; positivity
  have hx : (R:ℝ)+1 ≤ (129/128)*(R:ℝ) := by linarith only [hr]
  calc
    _ = slope * ((R:ℝ)+1)^10 + fixedCost := by
      unfold slope fixedCost total price
      ring
    _ ≤ slope * ((129/128)*(R:ℝ))^10 + (R:ℝ)^10 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 10) hu)
        (scalar_bounds.1.trans he)
    _ = (slope * (129/128)^10 + 1) * (R:ℝ)^10 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scalar_bounds.2 (by positivity)

private theorem convert_cost (n d : ℕ) (hn : 7 ≤ n) (hl : 600 ≤ n*10)
    (he : 158 + n*10 ≤ d*6) :
    Rate.constant * total (2^n) + Rate.constant * geom 8 (99/100) ≤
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

theorem sixth_budget : Rate.constant * total (2^448) + Rate.constant * geom 8 (99/100) ≤
    25 * (((2^773:ℕ):ℝ))^6 :=
  convert_cost 448 773 (by decide) (by decide) (by decide)

private theorem from_sixth {D : ℕ} (hD : 500 ≤ D) (hl : 3^128 ≤ D)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, 3^128 ≤ t → (t:ℝ)^8 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^8 * (99/100:ℝ)^n ≤ B)
    (hc : Rate.constant*A + Rate.constant*B ≤ 25*(D:ℝ)^6) :
    ∃ δ : ℝ, floorAt (TowardOne.Median.rank (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ Rate.constant := by unfold Rate.constant; positivity
  refine TowardOne.Median.close_at_rank (le_trans (by decide : 2 ≤ (50000:ℕ)) ht)
    (K := Rate.tailCostAt 5 D A B) (by unfold Rate.tailCostAt; positivity)
    ?_ (Rate.linear_rate_at 5 hD hl he hg)
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [Rate.tailCostAt, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

theorem density : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha, he⟩ := histogram
  obtain ⟨hb, hg⟩ := geom_bound 8 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hd : 500 ≤ (2:ℕ)^773 := Checked.lower_power (b := 9) (by decide) (by decide)
  have hl : 3^128 ≤ (2:ℕ)^773 := Checked.lower_power (b := 256) (by decide) (by decide)
  exact ⟨floorAt_pos _, from_sixth hd hl ha hb he hg sixth_budget⟩

private theorem binary_to_decimal : 31*(2:ℕ)^773 ≤ 10^235 :=
  Checked.blocks 93 28 8 29 11 773 235
    (by decide) (by decide) (by decide) (by decide)

theorem digits_le : TowardOne.Median.rank start ≤ 2*10^235 :=
  Checked.digit_estimate binary_to_decimal (Checked.lower_power (b := 5) (by decide) (by decide))

theorem decimal :
    ∃ δ : ℝ, Checked.decimalFloor 235 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) :=
  Checked.decimal_of_digits 235 (TowardOne.Median.rank start) digits_le density.2

end CollatzDeltaOne.Positive.Windows.Shorter
end
