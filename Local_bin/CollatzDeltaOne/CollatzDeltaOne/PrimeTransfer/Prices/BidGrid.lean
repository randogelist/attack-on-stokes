import CollatzDeltaOne.PrimeTransfer.Prices.Endpoint

/-!
A finite bid grid. The allowances are in real units, so a rounded
integer calculation need only supply the one-step inequalities.
The first bid has index one. At the last stage the discounted price
is bounded at every finite horizon, independently of the remaining
number of grid steps.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Discount attached to bid j, used for j ≥ 1. -/
def bidWeight (r : ℝ) (j : ℕ) : ℝ := (r-1) / r^j

theorem bidWeight_succ {r : ℝ} (hr : 0 < r) (j : ℕ) :
    bidWeight r (j+1) = (1-r⁻¹) * (r⁻¹)^j := by
  rw [bidWeight, div_eq_mul_inv, ← inv_pow, pow_succ', ← mul_assoc,
    sub_mul, mul_inv_cancel₀ hr.ne', one_mul]

theorem bidWeight_nonneg {r : ℝ} (hr : 1 < r) (j : ℕ) : 0 ≤ bidWeight r j :=
  div_nonneg (sub_nonneg.mpr hr.le) (pow_nonneg (zero_le_one.trans hr.le) _)

private theorem grid_ratio {N r : ℝ} (hN : 0 < N) (hr : r = 1 + 1/N) :
    1 < r := by
  rw [hr]
  exact lt_add_of_pos_right _ (by positivity)

private theorem grid_step {N r : ℝ} (hN : 0 < N) (hr : r = 1 + 1/N) (a b : ℝ) :
    (N*a+b)/(N+1) = r⁻¹*a + (1-r⁻¹)*b := by
  have hr0 : 0 < r := zero_lt_one.trans (grid_ratio hN hr)
  have he : N+1 = r*N := by rw [hr]; field_simp <;> ring
  have hi : r⁻¹ = N/(N+1) := by
    rw [eq_div_iff (by positivity : N+1 ≠ 0), he, ← mul_assoc,
      inv_mul_cancel₀ hr0.ne', one_mul]
  rw [hi]
  field_simp <;> ring

/-- A downward-rounded recursion is bounded by the exact convolution
of the next row with the bid discounts. Only the first k steps matter. -/
theorem grid_convolution {N r : ℝ} {V F : ℕ → ℝ} {k : ℕ}
    (hN : 0 < N) (hr : r = 1 + 1/N) (hzero : V 0 = 0)
    (hstep : ∀ a < k, V (a+1) ≤ (N*V a + F a)/(N+1)) :
    V k ≤ ∑ j ∈ range k, bidWeight r (j+1) * F (k-(j+1)) := by
  have hr0 : 0 < r := zero_lt_one.trans (grid_ratio hN hr)
  have aux (n : ℕ) (hn : n ≤ k) :
      V n ≤ ∑ j ∈ range n, bidWeight r (j+1) * F (n-(j+1)) := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      refine (hstep n hn).trans ?_
      rw [grid_step hN hr, sum_range_succ']
      refine add_le_add ?_ ?_
      · refine (mul_le_mul_of_nonneg_left (ih (by omega)) (inv_nonneg.mpr hr0.le)).trans_eq ?_
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro j _
        rw [show n+1-(j+1+1) = n-(j+1) by omega,
          bidWeight_succ hr0 j, bidWeight_succ hr0 (j+1), pow_succ (r⁻¹) j]
        ring
      · rw [bidWeight_succ hr0 0, pow_zero, mul_one, show n+1-(0+1) = n by omega]
  exact aux k le_rfl

/-- A strict allowance leaves room for at least one successful bid.
Here V is the rounded convolution and F is the next row of allowances. -/
theorem grid_bid {N r hG : ℝ} {V F f p : ℕ → ℝ} {k : ℕ}
    (hN : 0 < N) (hr : r = 1 + 1/N) (hGpos : 0 < hG)
    (hzero : V 0 = 0)
    (hstep : ∀ a < k, V (a+1) ≤ (N*V a + F a)/(N+1))
    (hslack : (f k)^2 < hG * V k)
    (hprice : (∑ j ∈ range k, bidWeight r (j+1) * p (j+1)) ≤ (f k)^2/hG) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ p j < F (k-j) := by
  have hs : (f k)^2/hG < V k :=
    (div_lt_iff₀ hGpos).mpr (by rw [mul_comm (V k)]; exact hslack)
  by_contra miss
  apply (not_lt_of_ge (grid_convolution hN hr hzero hstep))
  refine lt_of_le_of_lt ?_ (hprice.trans_lt hs)
  refine sum_le_sum ?_
  intro j hj
  have hj' : j < k := mem_range.mp hj
  have hp : F (k-(j+1)) ≤ p (j+1) :=
    le_of_not_gt fun h => miss ⟨j+1, by omega, hj', h⟩
  exact mul_le_mul_of_nonneg_left hp (bidWeight_nonneg (grid_ratio hN hr) _)

private theorem bid_sum_Icc (k : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ range k, g (j+1)) = ∑ j ∈ Icc 1 k, g j := by
  refine sum_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := mem_range.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ he
    omega
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    exact ⟨j-1, mem_range.mpr (by omega), by omega⟩
  · intro j _
    rfl

/-- The same selection rule with the ledger indexed from 1 through k. -/
theorem grid_bid_Icc {N r hG : ℝ} {V F f p : ℕ → ℝ} {k : ℕ}
    (hN : 0 < N) (hr : r = 1 + 1/N) (hGpos : 0 < hG)
    (hzero : V 0 = 0)
    (hstep : ∀ a < k, V (a+1) ≤ (N*V a + F a)/(N+1))
    (hslack : (f k)^2 < hG * V k)
    (hprice : (∑ j ∈ Icc 1 k, (r-1) / r^j * p j) ≤ (f k)^2/hG) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ p j < F (k-j) := by
  refine grid_bid (p := p) (f := f) hN hr hGpos hzero hstep hslack ?_
  exact (bid_sum_Icc k (fun j => bidWeight r j * p j)).trans_le hprice

/-- Strict slack excludes the two initial zero values of the last row. -/
theorem terminal_steps {hG : ℝ} {V f : ℕ → ℝ} {k : ℕ}
    (hzero : V 0 = 0) (hone : V 1 = 0) (hslack : (f k)^2 < hG * V k) :
    2 ≤ k := by
  by_contra h
  have he : V k = 0 := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact hzero
    · exact hone
  rw [he, mul_zero] at hslack
  exact (not_lt_of_ge (sq_nonneg _)) hslack

/-- The last row has zero value at one step. At each subsequent step
the input may be any downward rounding of X. The reciprocal power
is r raised to 1-k for k ≥ 1. -/
theorem terminal_grid {N r X : ℝ} {V : ℕ → ℝ} {k : ℕ}
    (hN : 0 < N) (hr : r = 1 + 1/N) (hk : 1 ≤ k) (hone : V 1 = 0)
    (hstep : ∀ a : ℕ, 1 ≤ a → a < k → V (a+1) ≤ (N*V a + X)/(N+1)) :
    V k ≤ X * (1-(r^(k-1))⁻¹) := by
  have hr0 : 0 < r := zero_lt_one.trans (grid_ratio hN hr)
  have aux (n : ℕ) (hn : n+1 ≤ k) : V (n+1) ≤ X * (1-(r⁻¹)^n) := by
    induction n with
    | zero => simp [hone]
    | succ n ih =>
      refine (hstep (n+1) (by omega) hn).trans ?_
      rw [grid_step hN hr]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih (by omega))
        (inv_nonneg.mpr hr0.le)) le_rfl).trans_eq ?_
      rw [pow_succ]
      ring
  simpa only [Nat.sub_add_cancel hk, inv_pow] using aux (k-1) (by omega)

/-- The last row bounds the total rejected price through any finite
horizon. The price bound can be applied to a sum or to an upper limit. -/
theorem terminal_price {N r X hG P : ℝ} {V f : ℕ → ℝ} {k : ℕ}
    (hN : 0 < N) (hr : r = 1 + 1/N) (hGpos : 0 < hG)
    (hk : 1 ≤ k) (hone : V 1 = 0)
    (hstep : ∀ a : ℕ, 1 ≤ a → a < k → V (a+1) ≤ (N*V a + X)/(N+1))
    (hslack : (f k)^2 < hG * V k) (hprice : P ≤ (f k)^2/hG) :
    P < X * (1-(r^(k-1))⁻¹) := by
  have hs : (f k)^2/hG < V k :=
    (div_lt_iff₀ hGpos).mpr (by rw [mul_comm (V k)]; exact hslack)
  exact (hprice.trans_lt hs).trans_le (terminal_grid hN hr hk hone hstep)

/-- Convert a total price bound into the mass normalization used by layers. -/
theorem terminal_scale {r X P : ℝ} {k : ℕ} (hr : 0 < r)
    (hprice : P ≤ X * (1-(r^(k-1))⁻¹)) :
    X ≤ r^(k-1) * (X-P) := by
  rw [mul_comm (r^(k-1)), ← div_le_iff₀ (pow_pos hr _), div_eq_mul_inv]
  linarith only [hprice]

#print axioms grid_bid_Icc
#print axioms terminal_price
#print axioms terminal_scale

end CollatzDeltaOne.PrimeTransfer.Prices
end
