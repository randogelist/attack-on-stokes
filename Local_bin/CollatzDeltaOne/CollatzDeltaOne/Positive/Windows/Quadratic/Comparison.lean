import CollatzDeltaOne.Positive.Windows.Peak.Spacing

/-!
Extend the binomial row by zero on the whole integer line. The adjacent
ratios give a lower bound for the sum of the two neighboring entries.
A discrete comparison with k ↦ l+1-k² then bounds symmetric shifts
at every distance up to the square root of l+1.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Quadratic
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open CollatzDeltaOne.Positive.TowardOne.Window
open CollatzDeltaOne.Positive.TowardOne.Fan
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

def row (l : ℕ) (z : ℤ) : ℝ :=
  if 0 ≤ z then (Nat.choose (2*l) z.toNat : ℝ) else 0

theorem row_nat (l i : ℕ) :
    row l (i:ℤ) = (Nat.choose (2*l) i : ℝ) := by simp [row]

theorem row_nonneg (l : ℕ) (z : ℤ) : 0 ≤ row l z := by
  unfold row
  split <;> positivity

theorem row_outside {l : ℕ} {z : ℤ} (h : ¬ (0 ≤ z ∧ z ≤ ↑(2*l:ℕ))) :
    row l z = 0 := by
  unfold row
  split
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2*l < z.toNat), Nat.cast_zero]
  · rfl

private theorem next_entry {l i : ℕ} (hi : i ≤ 2*l) :
    ((i:ℝ)+1) * row l ((i:ℤ)+1) = (2*(l:ℝ)-i) * row l i := by
  have he := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq (2*l) i)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi, Nat.cast_ofNat] at he
  rw [show (i:ℤ)+1 = ((i+1:ℕ):ℤ) by simp, row_nat, row_nat, mul_comm, mul_comm (2*(l:ℝ)-i)]
  exact he

private theorem prev_entry {l i : ℕ} (hi : i ≤ 2*l) :
    (2*(l:ℝ)-i+1) * row l ((i:ℤ)-1) = (i:ℝ) * row l i := by
  cases i with
  | zero => norm_num [row]
  | succ i =>
    have he := next_entry (l := l) (i := i) (by omega)
    rw [Nat.cast_succ, Nat.cast_succ, add_sub_cancel_right,
      show 2*(l:ℝ)-((i:ℝ)+1)+1 = 2*(l:ℝ)-i by ring]
    exact he.symm

private theorem adjacent (l : ℕ) (z : ℤ) :
    2*(l:ℝ) * row l z ≤ ((l:ℝ)+1) * (row l (z-1) + row l (z+1)) := by
  by_cases hz : 0 ≤ z ∧ z ≤ ↑(2*l:ℕ)
  · let i := z.toNat
    have hi : i ≤ 2*l := by unfold i; omega
    have hi' : (i:ℝ) ≤ 2*(l:ℝ) := by exact_mod_cast hi
    have he : z = (i:ℤ) := by unfold i; omega
    rw [he]
    let L := (l:ℝ)+1
    let x := (i:ℝ)-l
    have hpos : 0 < (L-x)*(L+x) := by
      unfold L x
      exact mul_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i])
    have hdiff :
        (L-x)*(L+x) * (L * (row l ((i:ℤ)-1) + row l ((i:ℤ)+1)) - 2*l*row l i) =
          2*(L+l)*x^2*row l i := by
      unfold L x
      linear_combination ((l:ℝ)+1)*((i:ℝ)+1) * (prev_entry hi) +
        ((l:ℝ)+1)*(2*(l:ℝ)-i+1) * (next_entry hi)
    apply sub_nonneg.mp
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_zero, hdiff]
    exact mul_nonneg (by unfold L; positivity) (row_nonneg _ _)
  · rw [row_outside hz, mul_zero]
    exact mul_nonneg (by positivity) (add_nonneg (row_nonneg _ _) (row_nonneg _ _))

private def pair (l : ℕ) (p : ℤ) (k : ℕ) : ℝ :=
  row l (p-k) + row l (p+k)

private theorem pair_nonneg (l : ℕ) (p : ℤ) (k : ℕ) : 0 ≤ pair l p k :=
  add_nonneg (row_nonneg _ _) (row_nonneg _ _)

private theorem pair_step (l : ℕ) (p : ℤ) (k : ℕ) :
    0 ≤ ((l:ℝ)+1) * (pair l p k + pair l p (k+2)) - 2*l*pair l p (k+1) := by
  have ha := adjacent l (p-↑(k+1:ℕ))
  have hb := adjacent l (p+↑(k+1:ℕ))
  rw [show p-↑(k+1:ℕ)-1 = p-↑(k+2:ℕ) by omega,
      show p-↑(k+1:ℕ)+1 = p-(k:ℤ) by omega] at ha
  rw [show p+↑(k+1:ℕ)-1 = p+(k:ℤ) by omega,
      show p+↑(k+1:ℕ)+1 = p+↑(k+2:ℕ) by omega] at hb
  unfold pair
  linarith only [ha,hb]

private def shape (l k : ℕ) : ℝ := (l:ℝ)+1-(k:ℝ)^2

private theorem shape_nonneg {l k : ℕ} (hk : k^2 ≤ l+1) : 0 ≤ shape l k :=
  sub_nonneg.mpr (by exact_mod_cast hk)

private def crossDiff (l : ℕ) (p : ℤ) (k : ℕ) : ℝ :=
  shape l k * pair l p (k+1) - shape l (k+1) * pair l p k

private theorem cross_nonneg (l : ℕ) (p : ℤ) (k : ℕ) (hk : k^2 ≤ l+1) :
    0 ≤ crossDiff l p k := by
  induction k with
  | zero =>
    simp only [crossDiff, shape, pair, Nat.zero_add, Nat.cast_zero, Nat.cast_one,
      sub_zero, add_zero]
    linarith only [adjacent l p]
  | succ k ih =>
    have hk' : k^2 ≤ l+1 := (Nat.pow_le_pow_left (Nat.le_succ k) 2).trans hk
    have H := mul_nonneg (shape_nonneg hk) (pair_step l p k)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (l:ℝ)+1)
    rw [mul_zero]
    calc
      _ ≤ shape l (k+1) * (((l:ℝ)+1) * (pair l p k + pair l p (k+2)) -
            2*l*pair l p (k+1)) + ((l:ℝ)+1) * crossDiff l p k +
            2*((k:ℝ)+1)^2 * pair l p (k+1) :=
        add_nonneg (add_nonneg H (mul_nonneg (by positivity) (ih hk')))
          (mul_nonneg (by positivity) (pair_nonneg _ _ _))
      _ = _ := by
        unfold crossDiff shape
        simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        ring

/-- Symmetric translations lose at most a quadratic fraction of the center. -/
theorem symmetric (l : ℕ) (p : ℤ) (k : ℕ) (hk : k^2 ≤ l+1) :
    2 * ((l:ℝ)+1-(k:ℝ)^2) * row l p ≤
      ((l:ℝ)+1) * (row l (p-k) + row l (p+k)) := by
  change 2 * shape l k * row l p ≤ ((l:ℝ)+1) * pair l p k
  induction k with
  | zero => simp [shape, pair] <;> exact le_of_eq (by ring)
  | succ k ih =>
    have hk' : k^2 < l+1 := lt_of_lt_of_le (by
      rw [show (k+1)^2 = k^2 + 2*k + 1 by ring]
      omega : k^2 < (k+1)^2) hk
    have hpos : 0 < shape l k := sub_pos.mpr (by exact_mod_cast hk')
    have h₁ := mul_le_mul_of_nonneg_left (ih hk'.le) (shape_nonneg hk)
    have h₂ := mul_nonneg (by positivity : 0 ≤ (l:ℝ)+1) (cross_nonneg l p k hk'.le)
    apply le_of_mul_le_mul_left _ hpos
    unfold crossDiff at h₂
    linarith only [h₁,h₂]

#print axioms symmetric
end CollatzDeltaOne.Positive.Windows.Quadratic
end
