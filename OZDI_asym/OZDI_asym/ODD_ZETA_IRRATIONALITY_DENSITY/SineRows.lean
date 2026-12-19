import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-!
# A common perturbation of the odd binomial rows

The coefficients are those of the cosine series after deleting the
constant. The odd binomial transform factors through a sine value.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

def wave (u : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (j + 1) * u ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)

private theorem wave_choose_factorial (m n : ℕ) :
    ((m + n).choose n : ℝ) / ((m + n).factorial : ℝ) =
      1 / (m.factorial : ℝ) / (n.factorial : ℝ) := by
  have hf (i : ℕ) : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  rw [div_div]
  apply (div_eq_div_iff (hf (m + n)) (mul_ne_zero (hf m) (hf n))).mpr
  rw [one_mul, ← mul_assoc]
  simpa only [Nat.cast_mul] using
    congrArg (fun d : ℕ => (d : ℝ)) (Nat.add_choose_mul_factorial_mul_factorial m n)

private theorem wave_term (k i : ℕ) (u t : ℝ) :
    ((2 * (i + k) + 2).choose (2 * k + 1) : ℝ) * t ^ (2 * (i + k) + 2) * wave u (i + k) =
      ((-1 : ℝ) ^ (k + 1) * (u * t) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
      ((-1 : ℝ) ^ i * (u * t) ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)) := by
  unfold wave
  rw [show 2 * (i + k) + 2 = (2 * i + 1) + (2 * k + 1) by omega,
    show i + k + 1 = i + (k + 1) by omega]
  calc
    _ = ((((2 * i + 1) + (2 * k + 1)).choose (2 * k + 1) : ℝ) /
          (((2 * i + 1) + (2 * k + 1)).factorial : ℝ)) *
        ((-1 : ℝ) ^ (i + (k + 1)) * (u * t) ^ ((2 * i + 1) + (2 * k + 1))) := by
          rw [mul_pow]
          ring
    _ = _ := by
      rw [wave_choose_factorial, pow_add (-1 : ℝ) i (k + 1),
        pow_add (u * t) (2 * i + 1) (2 * k + 1)]
      ring

/-- The first k coefficients vanish, then the remaining series is a scaled sine series. -/
theorem wave_row_eq_sin (k : ℕ) (u t : ℝ) :
    HasSum (fun j : ℕ =>
      ((2 * j + 2).choose (2 * k + 1) : ℝ) * t ^ (2 * j + 2) * wave u j)
      (((-1 : ℝ) ^ (k + 1) * (u * t) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) *
        Real.sin (u * t)) := by
  have hz : (∑ j ∈ Finset.range k,
      ((2 * j + 2).choose (2 * k + 1) : ℝ) * t ^ (2 * j + 2) * wave u j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjk := Finset.mem_range.mp hj
    have hlt : 2 * j + 2 < 2 * k + 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [← hasSum_nat_add_iff' k, hz, sub_zero]
  apply ((Real.hasSum_sin (u * t)).mul_left
    ((-1 : ℝ) ^ (k + 1) * (u * t) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))).congr_fun
  intro i
  exact wave_term k i u t

/-- A zero of the sine factor annihilates every odd binomial row at the chosen scale. -/
theorem wave_row (k : ℕ) (u t : ℝ) (h : Real.sin (u * t) = 0) :
    HasSum (fun j : ℕ =>
      ((2 * j + 2).choose (2 * k + 1) : ℝ) * t ^ (2 * j + 2) * wave u j) 0 := by
  simpa only [h, mul_zero] using wave_row_eq_sin k u t

#print axioms wave_row_eq_sin
#print axioms wave_row

end Secondgen.Admission.Anchored

end
