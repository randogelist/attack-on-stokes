import BUGEAUD_DURAND.NativeCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Elementary finite reciprocal-square bound for a direct
coprime-rectangle lower count. No prime distribution input is needed.
The saving 1/4 is obtained from the d=2 term and telescoping. -/
namespace BugeaudDurand.TotientMinorant

open scoped BigOperators

noncomputable section

theorem BD_reciprocal_square_step (x : ℝ) (hx : 0 < x) :
    1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
  have hx' : 0 < x+1 := by linarith
  calc
    _ ≤ 1/(x*(x+1)) := by
      apply (div_le_div_iff₀ (by positivity : 0 < (x+1)^2)
        (mul_pos hx hx')).mpr
      nlinarith
    _ = _ := by
      field_simp [hx.ne',hx'.ne']
      <;> ring

/-- Uniform finite bound on the union of divisor-square densities
d>=2. The endpoint remains below one independently of the cutoff. -/
theorem BD_reciprocal_square_cap (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), 1/((i:ℝ)+2)^2) ≤
      (3:ℝ)/4 - 1/((n:ℝ)+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hstep := BD_reciprocal_square_step ((n:ℝ)+2) (by positivity)
    have hnorm1 : (n:ℝ)+1+2 = (n:ℝ)+2+1 := by ring
    rw [hnorm1]
    linarith [ih,hstep]

theorem BD_reciprocal_square_uniform (n : ℕ) :
    (∑ i ∈ Finset.range n, 1/((i:ℝ)+2)^2) ≤ (3:ℝ)/4 := by
  cases n with
  | zero => norm_num
  | succ n =>
    exact (BD_reciprocal_square_cap n).trans
      (sub_le_self _ (by positivity))

#print axioms BD_reciprocal_square_step
#print axioms BD_reciprocal_square_cap
#print axioms BD_reciprocal_square_uniform

end
end BugeaudDurand.TotientMinorant
