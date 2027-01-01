import CollatzDeltaOne.PrimeTransfer.Prices.Columns

/-!
Comparison rules for signed lower bounds on the natural-number grid.
A nonzero bid is certified by the square of its successor. The update
also allows negative intermediate bounds, since the true grid is
nonnegative.
-/
namespace CollatzDeltaOne.PrimeTransfer.Prices.Blocks
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem below_root {q n : ℕ} (h : q*q ≤ n) : q ≤ Nat.sqrt n := by
  by_contra! hlt
  have hq : (Nat.sqrt n).succ ≤ q := hlt
  exact (not_le_of_gt (Nat.lt_succ_sqrt n)) ((Nat.mul_le_mul hq hq).trans h)

theorem le_bid {f v : ℤ} {V u l : ℕ} (hl : 0 < l) (hv : v ≤ (V:ℤ)) (hf : 0 ≤ f)
    (hs : f = 0 ∨ (f + 1)^2 * (l:ℤ) ≤ v * (u:ℤ)) :
    f ≤ (roundedBid u l V : ℤ) := by
  rcases hs with h | hs
  · rw [h]
    positivity
  let a := f.toNat
  have ha : (a:ℤ) = f := Int.toNat_of_nonneg hf
  have hi : ((a:ℤ)+1)^2 * (l:ℤ) ≤ (V:ℤ) * (u:ℤ) := by
    rw [ha]
    exact hs.trans (mul_le_mul_of_nonneg_right hv (by positivity))
  have hn : (a+1)^2 * l ≤ V*u := by exact_mod_cast hi
  have hx := (Nat.le_div_iff_mul_le hl).mpr hn
  rw [sq] at hx
  have hr : a+1 ≤ Nat.sqrt (V*u/l) := below_root hx
  have hb : a ≤ roundedBid u l V := by
    unfold roundedBid
    omega
  rw [← ha]
  exact_mod_cast hb

theorem le_update {v w y : ℤ} {V Y : ℕ} (hv : v ≤ (V:ℤ)) (hy : y ≤ (Y:ℤ))
    (hs : 262145 * w ≤ 262144 * v + y) :
    w ≤ (Columns.advance V Y : ℤ) := by
  by_cases hw : 0 ≤ w
  · let a := w.toNat
    have ha : (a:ℤ) = w := Int.toNat_of_nonneg hw
    have hi : (a:ℤ) * 262145 ≤ 262144 * (V:ℤ) + (Y:ℤ) := by
      rw [ha, mul_comm w]
      exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) hy)
    have hn : a * 262145 ≤ 262144 * V + Y := by exact_mod_cast hi
    have h : a ≤ Columns.advance V Y := by
      rw [Columns.advance_eq]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 262145)).mpr hn
    rw [← ha]
    exact_mod_cast h
  · exact (lt_of_not_ge hw).le.trans (by positivity)

theorem le_root {f v : ℤ} {V : ℕ} (i : ℕ) (hl : 0 < den i)
    (hv : v ≤ (V:ℤ)) (hf : 0 ≤ f)
    (hs : f = 0 ∨ (f + 1)^2 * (den i:ℤ) ≤ v * (num i:ℤ)) :
    f ≤ (Columns.root i V : ℤ) := by
  rw [Columns.root_eq]
  exact le_bid hl hv hf hs

theorem final_check {v : ℤ} {V : ℕ} (hv : v ≤ (V:ℤ))
    (h : (858501148000000000000001:ℤ)^2 * (den 0 : ℤ) ≤ v * (num 0 : ℤ)) :
    858501148000000000000000 ≤ roundedBid (num 0) (den 0) V := by
  have he : (858501148000000000000000:ℤ) + 1 = 858501148000000000000001 := by norm_num
  have hb := le_bid (f := 858501148000000000000000) (u := num 0) (l := den 0)
    (by decide) hv (by norm_num) (Or.inr (by rw [he]; exact h))
  exact_mod_cast hb

#print axioms le_bid
#print axioms le_update
#print axioms final_check

end CollatzDeltaOne.PrimeTransfer.Prices.Blocks
