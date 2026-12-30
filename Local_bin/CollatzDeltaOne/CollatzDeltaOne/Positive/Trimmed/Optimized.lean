import CollatzDeltaOne.Positive.TowardOne.main
import CollatzDeltaOne.Positive.Trimmed.Optimized.Threshold
import CollatzDeltaOne.Positive.Trimmed.Optimized.Budget

/-!
An unconditional lower bound on the ordinary density of the basin of 1.

The proof uses order 12 for the primitive coefficients and order 9 for
the histogram discrepancy. With the linear cap, six powers
are available to reduce the remaining cost at d ≥ D. Use the resulting
seventh-power test at 100 D, then compress to the odd-count width.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Trimmed.Optimized
open CollatzUniformPrefixBound CollatzDeltaOne.Positive.Effective
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Filter Topology Finset

def start : ℕ := 100 * 2^442678

def bound : ℝ := floorAt (TowardOne.digits start)

theorem histogram : 0 ≤ total (2^258197) ∧ ∀ t : ℕ, 1 ≤ t →
    (t:ℝ)^9 * err t ≤ total (2^258197) * (2:ℝ)^t := by
  refine joint_bound_from 9 (price (2^258197)) ?_
  exact coeff_bound_from 12 2960 (2^258197)
    (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) quota (fun _ hr => carry hr)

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
    ∃ δ : ℝ, floorAt (TowardOne.digits (100*D)) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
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
  refine TowardOne.compressed (le_trans (by decide : 2 ≤ (50000:ℕ)) ht)
    (K := rateScale*(A/(D:ℝ)^5) + rateScale*(B/(D:ℝ)^5)) (by positivity) ?_ ?_
  · rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (payment hp hc).trans (by norm_num)
  intro t h
  have hh : D ≤ t/100 := (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
    (by rw [Nat.mul_comm]; exact h)
  exact rate_from herr hgeom t (ht.trans h) hh

/-- Only the growing term needs a factor of R^12. The two fixed errors
fit inside a single extra copy of that power. -/
private def slope : ℝ := rateScale * (128:ℝ)^12 * (3*(3^128+1))

private def fixedCost : ℝ :=
  rateScale * (128:ℝ)^12 *
    (4 * geom 12 (3/4) + 3*(3^128+1) * (2 * outsideCost 12)) +
  rateScale * geom 9 (99/100)

set_option exponentiation.threshold 650 in
private theorem scalar_bounds :
    fixedCost ≤ (2:ℝ)^550 ∧ slope * (129/128)^12 + 1 ≤ 25 * (2:ℝ)^382 := by
  have f₁₂ : Nat.factorial 12 = 479001600 := by decide
  have f₉ : Nat.factorial 9 = 362880 := by decide
  have e₁₂ : ConditionalClosure.Reciprocal20.expConstant 12 = (2:ℝ)^12 * 479001600 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₁₂, Nat.cast_ofNat]
  have e₉ : ConditionalClosure.Reciprocal20.expConstant 9 = (2:ℝ)^9 * 362880 := by
    rw [ConditionalClosure.Reciprocal20.expConstant, f₉, Nat.cast_ofNat]
  norm_num [fixedCost, slope, rateScale, outsideCost, geom, e₁₂, e₉]

private theorem separated (R : ℕ) (hr : 128 ≤ (R:ℝ)) (he : (2:ℝ)^550 ≤ (R:ℝ)^12) :
    rateScale * total R + rateScale * geom 9 (99/100) ≤
      25 * (2:ℝ)^382 * (R:ℝ)^12 := by
  have hu : 0 ≤ slope := by unfold slope rateScale; positivity
  have hx : (R:ℝ)+1 ≤ (129/128)*(R:ℝ) := by linarith only [hr]
  calc
    _ = slope * ((R:ℝ)+1)^12 + fixedCost := by
      unfold slope fixedCost total price
      ring
    _ ≤ slope * ((129/128)*(R:ℝ))^12 + (R:ℝ)^12 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 12) hu)
        (scalar_bounds.1.trans he)
    _ = (slope * (129/128)^12 + 1) * (R:ℝ)^12 := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scalar_bounds.2 (by positivity)

private theorem convert_cost (n d : ℕ) (hn : 7 ≤ n) (hl : 550 ≤ n*12)
    (he : 382 + n*12 = d*7) :
    rateScale * total (2^n) + rateScale * geom 9 (99/100) ≤
      25 * (((2^d:ℕ):ℝ))^7 := by
  have h : (1:ℝ) ≤ 2 := by norm_num
  have hr : 128 ≤ (((2^n:ℕ):ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (show (128:ℝ) ≤ 2^7 by norm_num).trans (pow_le_pow_right₀ h hn)
  have hp : (2:ℝ)^550 ≤ (((2^n:ℕ):ℝ))^12 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ h hl
  refine (separated _ hr hp).trans_eq ?_
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_assoc, ← pow_add, he]

theorem seventh_budget : rateScale * total (2^258197) + rateScale * geom 9 (99/100) ≤
    25 * (((2^442678:ℕ):ℝ))^7 :=
  convert_cost 258197 442678 (by decide) (by decide) (by decide)

theorem main : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha, he⟩ := histogram
  obtain ⟨hb, hg⟩ := geom_bound 9 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hd : 500 ≤ (2:ℕ)^442678 := (show 500 ≤ (2:ℕ)^9 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by decide))
  refine ⟨floorAt_pos (TowardOne.digits start), TowardOne.from_seventh hd ha hb he hg ?_⟩
  exact seventh_budget

/-- Split the bits into blocks so that only small integer comparisons
must be evaluated in the conversion to a decimal bound. -/
private theorem binary_to_decimal : 31*(2:ℕ)^442678 ≤ 10^133261 := by
  have ha : (2:ℕ)^2621 ≤ 10^789 := by decide
  have hb : 31*(2:ℕ)^2350 ≤ 10^709 := by decide
  calc
    31*(2:ℕ)^442678 = (2^2621)^168 * (31*2^2350) := by
      rw [mul_left_comm (((2:ℕ)^2621)^168) 31, ← pow_mul, ← pow_add]
    _ ≤ (10^789)^168 * 10^709 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left ha 168) hb
    _ = _ := by rw [← pow_mul, ← pow_add]

private theorem digit_estimate {a b : ℕ} (h : 31*a ≤ b) (ha : 20 ≤ a) :
    TowardOne.digits (100*a) ≤ 2*b := by
  unfold TowardOne.digits
  omega

theorem digits_le : TowardOne.digits start ≤ 2*10^133261 :=
  digit_estimate binary_to_decimal ((show 20 ≤ (2:ℕ)^5 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by decide)))

private theorem floor_decimal {q N : ℕ} (hn : 0 < N) (hq : q ≤ 2*N) :
    1 / (10:ℝ)^((10:ℕ)^N) < floorAt q := by
  have hlt : q - 1 < 2*N := by omega
  have hp : (3:ℕ)^(q-1) + 1 ≤ (10:ℕ)^N := by
    apply Nat.succ_le_of_lt
    refine lt_of_lt_of_le (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) hlt) ?_
    rw [pow_mul]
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

/-- A simpler bound using only powers of ten. -/
theorem decimal :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^((10:ℕ)^133261)) < δ ∧ δ ≤ 1 ∧
      Tendsto share atTop (𝓝 δ) := by
  obtain ⟨_, δ, h, hδ, ht⟩ := main
  have hn : 0 < (10:ℕ)^133261 := one_le_pow₀ (by decide : 1 ≤ (10:ℕ))
  have hs := floor_decimal hn digits_le
  exact ⟨δ, hs.trans_le h, hδ, ht⟩

#print axioms histogram
#print axioms seventh_budget
#print axioms CollatzDeltaOne.Positive.Trimmed.Optimized.main
#print axioms decimal

end CollatzDeltaOne.Positive.Trimmed.Optimized
end
