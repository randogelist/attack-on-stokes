import CollatzDeltaOne.Positive.TowardOne.main
import CollatzDeltaOne.Positive.Trimmed.Optimized.Threshold
import CollatzDeltaOne.Positive.Trimmed.Optimized.Budget

/-!
An unconditional lower bound on the ordinary density of the basin of 1.

The proof uses order 12 for the primitive coefficients and order 9 for
the histogram discrepancy. At d ≥ D the five spare powers of d absorb
all but one power of D in the cost. The start depth is 100 D.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Trimmed.Optimized
open CollatzUniformPrefixBound CollatzDeltaOne.Positive.Effective
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Filter Topology Finset

def start : ℕ := 100 * 2^516485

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

theorem main : 0 < bound ∧
    ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨ha, he⟩ := histogram
  obtain ⟨hb, hg⟩ := geom_bound 9 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  have hd : 500 ≤ (2:ℕ)^516485 := (show 500 ≤ (2:ℕ)^9 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by decide))
  refine ⟨floorAt_pos (TowardOne.digits start), from_order_nine (2^516485) hd _ _ ha hb he hg ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact budget

#print axioms histogram
#print axioms budget
#print axioms CollatzDeltaOne.Positive.Trimmed.Optimized.main

end CollatzDeltaOne.Positive.Trimmed.Optimized
end
