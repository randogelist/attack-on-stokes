import KTheta6N.Spine.S4Row
import KTheta6N.Spine.S3Shift

/-!
Candidate proof of the remaining small-prime row factorial identity.
No Lean execution or axiom audit has been performed.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.Frontier.Row
noncomputable section

/-- The factorial-scaled row value is the symmetric finite product. -/
theorem row_value_times_factorial (i a : ℕ) (hi : 0 < i) :
    (Phase3Small.q i).eval (-(a : ℚ)^2) * ((2*i).factorial : ℚ) =
      2 * (a : ℚ)^2 *
        (∏ j ∈ Icc 1 (i-1), (((a : ℚ) - j) * ((a : ℚ) + j))) := by
  have hi0 : i ≠ 0 := by omega
  have hcard : (Icc 1 (i-1)).card = i-1 := by
    rw [Nat.card_Icc]
    omega
  have hprod : (∏ j ∈ Icc 1 (i-1), (-(a : ℚ)^2 + (j : ℚ)^2)) =
      (-1 : ℚ)^(i-1) *
        (∏ j ∈ Icc 1 (i-1), (((a : ℚ) - j) * ((a : ℚ) + j))) := by
    calc
      _ = ∏ j ∈ Icc 1 (i-1),
          ((-1 : ℚ) * (((a : ℚ) - j) * ((a : ℚ) + j))) := by
            apply Finset.prod_congr rfl
            intro j hj
            ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hsign : (-1 : ℚ)^i * (-1 : ℚ)^(i-1) = -1 := by
    rw [← pow_add]
    have he : i+(i-1) = 2*(i-1)+1 := by omega
    rw [he, pow_add, pow_mul]
    norm_num
  have hfac : ((2*i).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2*i)
  have hcoeff : (((-1 : ℚ)^i * 2) / ((2*i).factorial : ℚ)) *
      ((2*i).factorial : ℚ) = (-1 : ℚ)^i * 2 := by
    field_simp
  unfold Phase3Small.q Phase3Small.rowCoefficient Phase3Small.monicRow
  simp only [hi0, if_false, eval_mul, eval_C, eval_X, NormMiddle.D_eq, Apery.eval_D]
  rw [hprod]
  calc
    _ = ((((-1 : ℚ)^i * 2) / ((2*i).factorial : ℚ)) *
          ((2*i).factorial : ℚ)) * (-(a : ℚ)^2) * ((-1 : ℚ)^(i-1)) *
          (∏ j ∈ Icc 1 (i-1), (((a : ℚ) - j) * ((a : ℚ) + j))) := by ring
    _ = (((-1 : ℚ)^i * (-1 : ℚ)^(i-1)) * (-2*(a : ℚ)^2)) *
          (∏ j ∈ Icc 1 (i-1), (((a : ℚ) - j) * ((a : ℚ) + j))) := by rw [hcoeff]; ring
    _ = _ := by rw [hsign]; ring

/-- The row factorial formula at all positive integral arguments a ≥ i. -/
theorem rowFactorialForm (i a : ℕ) (hi : 0 < i) (hia : i ≤ a) :
    SmallStep4.Row.RowFactorialForm i a := by
  have hsmall : i-1 < a := by omega
  have ha0 : 0 < a := by omega
  have hfac : ((i-1).factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (i-1)
  have hfactA : (a.factorial : ℚ) = (a : ℚ) * ((a-1).factorial : ℚ) := by
    have h : a-1+1 = a := by omega
    conv_lhs => rw [← h, Nat.factorial_succ]
    have hc : ((a-1 : ℕ) : ℚ) = (a : ℚ)-1 := Nat.cast_sub ha0
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hc]
    ring
  have hchoose1 := Nat.choose_mul_factorial_mul_factorial
    (n := a-1) (k := i-1) (by omega)
  have hsub1 : a-1-(i-1) = a-i := by omega
  rw [hsub1] at hchoose1
  have h1 : (((a-1).choose (i-1) : ℕ) : ℚ) * ((i-1).factorial : ℚ) *
      ((a-i).factorial : ℚ) = ((a-1).factorial : ℚ) := by
    exact_mod_cast hchoose1
  have hchoose2 := Nat.choose_mul_factorial_mul_factorial
    (n := a+(i-1)) (k := i-1) (by omega)
  have hsub2 : a+(i-1)-(i-1) = a := by omega
  rw [hsub2] at hchoose2
  have h2 : (((a+(i-1)).choose (i-1) : ℕ) : ℚ) * ((i-1).factorial : ℚ) *
      (a.factorial : ℚ) = ((a+(i-1)).factorial : ℚ) := by
    exact_mod_cast hchoose2
  have hsum : a+(i-1) = a+i-1 := by omega
  rw [hsum] at h2
  have hp := SmallStep3.Shifted.symmetric_product (i-1) a hsmall
  rw [hsum] at hp
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hp
  have hprod :
      (∏ j ∈ Icc 1 (i-1), (((a : ℚ) - j) * ((a : ℚ) + j))) *
        ((a-i).factorial : ℚ) * (a : ℚ) = ((a+i-1).factorial : ℚ) := by
    rw [hp]
    calc
      _ = ((((a-1).choose (i-1) : ℕ) : ℚ) * ((i-1).factorial : ℚ) *
          ((a-i).factorial : ℚ)) *
          ((((a+i-1).choose (i-1) : ℕ) : ℚ) * ((i-1).factorial : ℚ) *
            (a : ℚ)) := by ring
      _ = ((a-1).factorial : ℚ) *
          ((((a+i-1).choose (i-1) : ℕ) : ℚ) * ((i-1).factorial : ℚ) *
            (a : ℚ)) := by rw [h1]
      _ = (((a+i-1).choose (i-1) : ℕ) : ℚ) * ((i-1).factorial : ℚ) *
          (a.factorial : ℚ) := by rw [hfactA]; ring
      _ = _ := h2
  unfold SmallStep4.Row.RowFactorialForm
  rw [row_value_times_factorial i a hi]
  calc
    _ = 2 * (a : ℚ) *
        ((∏ j ∈ Icc 1 (i-1), (((a : ℚ) - j) * ((a : ℚ) + j))) *
          ((a-i).factorial : ℚ) * (a : ℚ)) := by ring
    _ = _ := by rw [hprod]

end
end KTheta.Frontier.Row
