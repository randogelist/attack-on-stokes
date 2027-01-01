import CollatzDeltaOne.PrimeTransfer.Prices.BidGrid

/-!
The integer grid uses units of 10⁻²⁴. Both the convolution and the
square root round down. Subtracting one integer unit from a positive
square root gives the strict inequality needed to select a bid.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def gridUnit (x : ℕ) : ℝ := (x : ℝ) / 10^24

def realRow (V : ℕ → ℕ) (k : ℕ) : ℝ := gridUnit (V k)

/-- H/L is a rational lower bound on 10^24 times the stage coefficient.
Natural subtraction also handles the zero root. -/
def roundedBid (H L v : ℕ) : ℕ := Nat.sqrt (v*H/L) - 1

theorem row_nonneg (F : ℕ → ℕ) (k : ℕ) : 0 ≤ realRow F k := by
  unfold realRow gridUnit
  positivity

theorem row_zero {V : ℕ → ℕ} {a : ℕ} (h : V a = 0) : realRow V a = 0 := by
  rw [realRow, h, gridUnit, Nat.cast_zero, zero_div]

theorem row_pos {F : ℕ → ℕ} {k : ℕ} : 0 < realRow F k ↔ 0 < F k := by
  rw [realRow, gridUnit, lt_div_iff₀ (by positivity), zero_mul, Nat.cast_pos]

theorem row_start {F : ℕ → ℕ} {k : ℕ} {x : ℝ}
    (h : 10^24 * x ≤ (F k : ℝ)) : x ≤ realRow F k := by
  rw [realRow, gridUnit, le_div_iff₀ (by positivity), mul_comm x]
  exact h

theorem row_crossing {F : ℕ → ℕ} (h : 858501337661419686520291 ≤ F 1073925) :
    0.858501337661419686520291 ≤ realRow F 1073925 := by
  apply row_start
  have hc : (858501337661419686520291 : ℝ) ≤ F 1073925 := by exact_mod_cast h
  exact (show (10:ℝ)^24 * 0.858501337661419686520291 ≤ 858501337661419686520291
    by norm_num).trans hc

/-- A positive cell covers the enlargement when one integer unit does. -/
theorem row_enlargement {F : ℕ → ℕ} {k e m : ℕ}
    (hsize : 10^24 * 2^(24+e) ≤ 3^m) (hp : 0 < F k) :
    (2:ℝ)^(24+e) / 3^m ≤ realRow F k := by
  have hs : (10:ℝ)^24 * 2^(24+e) ≤ 3^m := by exact_mod_cast hsize
  have ho : (1:ℝ) ≤ F k := by exact_mod_cast (show 1 ≤ F k from hp)
  rw [realRow, gridUnit, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm ((2:ℝ)^(24+e))]
  exact hs.trans (le_mul_of_one_le_left (by positivity) ho)

theorem gridUnit_step {N a b c : ℕ} (h : c ≤ (N*a+b)/(N+1)) :
    gridUnit c ≤ ((N:ℝ)*gridUnit a + gridUnit b)/((N:ℝ)+1) := by
  have hn := (Nat.le_div_iff_mul_le (by positivity : 0 < N+1)).mp h
  have hr : (c:ℝ)*((N:ℝ)+1) ≤ (N:ℝ)*a+b := by exact_mod_cast hn
  rw [le_div_iff₀ (by positivity)]
  unfold gridUnit
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hr (by positivity)

theorem row_step {V F : ℕ → ℕ} {a : ℕ}
    (h : V (a+1) ≤ (262144*V a + F a)/(262144+1)) :
    realRow V (a+1) ≤ (262144*realRow V a + realRow F a)/(262144+1) := by
  simpa only [realRow, Nat.cast_ofNat] using
    (gridUnit_step (N := 262144) (a := V a) (b := F a) h)

theorem gridUnit_floor {X : ℝ} (hX : 0 ≤ X) :
    gridUnit ⌊10^24*X⌋₊ ≤ X := by
  rw [gridUnit, div_le_iff₀ (by positivity), mul_comm X]
  exact Nat.floor_le (by positivity)

theorem row_terminal_le {V : ℕ → ℕ} {a b : ℕ} {X : ℝ} (hb : gridUnit b ≤ X)
    (h : V (a+1) ≤ (262144*V a + b)/(262144+1)) :
    realRow V (a+1) ≤ (262144*realRow V a + X)/(262144+1) := by
  have hs := row_step (V := V) (F := fun _ => b) (a := a) h
  exact hs.trans (div_le_div_of_nonneg_right (add_le_add le_rfl hb) (by positivity))

theorem row_terminal {V : ℕ → ℕ} {a : ℕ} {X : ℝ} (hX : 0 ≤ X)
    (h : V (a+1) ≤ (262144*V a + ⌊10^24*X⌋₊)/(262144+1)) :
    realRow V (a+1) ≤ (262144*realRow V a + X)/(262144+1) :=
  row_terminal_le (V := V) (a := a) (gridUnit_floor hX) h

theorem gridUnit_slack {F V : ℕ} {hG : ℝ}
    (h : ((F:ℝ)+1)^2 ≤ 10^24*hG*(V:ℝ)) :
    (gridUnit F)^2 < hG * gridUnit V := by
  have hs : (F:ℝ)^2 < ((F:ℝ)+1)^2 := by
    nlinarith only [show (0:ℝ) ≤ F by positivity]
  unfold gridUnit
  rw [div_pow]
  calc
    _ < (10^24*hG*(V:ℝ)) / ((10:ℝ)^24)^2 :=
      div_lt_div_of_pos_right (hs.trans_le h) (by positivity)
    _ = _ := by ring

theorem row_slack {F V : ℕ → ℕ} {k : ℕ} {hG : ℝ}
    (h : ((F k:ℝ)+1)^2 ≤ 10^24*hG*(V k:ℝ)) :
    (realRow F k)^2 < hG * realRow V k :=
  gridUnit_slack h

/-- The extra integer unit fits under the unrounded square root.
This only needs the coefficient in the downward direction. -/
theorem roundedBid_bound {F V H L : ℕ} {hG : ℝ}
    (hL : 0 < L) (hG' : (H:ℝ)/L ≤ 10^24*hG)
    (he : F ≤ roundedBid H L V) (hp : 0 < F) :
    ((F:ℝ)+1)^2 ≤ 10^24*hG*(V:ℝ) := by
  unfold roundedBid at he
  have hroot : F+1 ≤ Nat.sqrt (V*H/L) := by omega
  have hsq : (F+1)^2 ≤ V*H/L := by
    rw [sq]
    exact (Nat.mul_le_mul hroot hroot).trans (Nat.sqrt_le _)
  have hn := (Nat.le_div_iff_mul_le hL).mp hsq
  have hr : ((F:ℝ)+1)^2 * L ≤ (V:ℝ)*H := by exact_mod_cast hn
  calc
    _ ≤ (V:ℝ)*H/L := (le_div_iff₀ (Nat.cast_pos.mpr hL)).mpr hr
    _ = (H:ℝ)/L * V := by rw [div_mul_eq_mul_div, mul_comm (V:ℝ)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hG' (Nat.cast_nonneg _)

theorem row_sqrt {F V : ℕ → ℕ} {H L k : ℕ} {hG : ℝ}
    (hL : 0 < L) (hG' : (H:ℝ)/L ≤ 10^24*hG)
    (he : F k ≤ roundedBid H L (V k)) (hp : 0 < F k) :
    (realRow F k)^2 < hG * realRow V k :=
  gridUnit_slack (roundedBid_bound hL hG' he hp)

/-- Integer data for a nonterminal row imply the real bid selection
criterion. B contains the next row of allowances. -/
theorem rounded_grid_bid {F V B : ℕ → ℕ} {H L k : ℕ} {r hG : ℝ} {p : ℕ → ℝ}
    (hr : r = 1 + 1/262144) (hGpos : 0 < hG)
    (hL : 0 < L) (hG' : (H:ℝ)/L ≤ 10^24*hG)
    (hzero : V 0 = 0)
    (hstep : ∀ a < k, V (a+1) ≤ (262144*V a + B a)/(262144+1))
    (he : F k ≤ roundedBid H L (V k)) (hp : 0 < F k)
    (hprice : (∑ j ∈ range k, bidWeight r (j+1) * p (j+1)) ≤ (realRow F k)^2/hG) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ p j < realRow B (k-j) := by
  exact grid_bid (N := 262144) (V := realRow V) (F := realRow B) (f := realRow F)
    (p := p) (by norm_num) hr hGpos (row_zero (V := V) (a := 0) hzero)
    (fun a ha => row_step (V := V) (F := B) (a := a) (hstep a ha))
    (row_sqrt (F := F) (V := V) (k := k) hL hG' he hp) hprice

#print axioms row_sqrt
#print axioms row_terminal
#print axioms rounded_grid_bid

end CollatzDeltaOne.PrimeTransfer.Prices
end
