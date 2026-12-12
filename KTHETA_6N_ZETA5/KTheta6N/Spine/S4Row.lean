import KTheta6N.Spine.S3Row

/-!
Candidate finite factorial bridge for the row identity. No Lean execution
has been performed. The displayed factorial formula remains a hypothesis.
-/

open Polynomial

namespace KTheta.SmallStep4.Row
noncomputable section

/-- Exact product evaluation still to be established for the actual row. -/
def RowFactorialForm (i a : ℕ) : Prop :=
  (Phase3Small.q i).eval (-(a : ℚ)^2) * ((2*i).factorial : ℚ) *
      ((a-i).factorial : ℚ) =
    2 * (a : ℚ) * ((a+i-1).factorial : ℚ)

/-- The factorial form implies the existing row-binomial input. -/
theorem rowBinomial_of_factorial_form (i a : ℕ) (hi : 0 < i) (hia : i ≤ a)
    (hrow : RowFactorialForm i a) : SmallStep2.Values.RowBinomial i a := by
  apply (SmallStep3.Row.rowBinomial_iff_choose i a hi).2
  have hpos : 1 ≤ a+i := by omega
  have hsplit : a+i = (a+i-1)+1 := by omega
  have hdiff : a+i-2*i = a-i := by omega
  have h1n := Nat.choose_mul_factorial_mul_factorial
    (n := a+i) (k := 2*i) (by omega)
  rw [hdiff] at h1n
  have h1 : (((a+i).choose (2*i) : ℕ) : ℚ) * ((2*i).factorial : ℚ) *
      ((a-i).factorial : ℚ) = (a+i : ℚ) * ((a+i-1).factorial : ℚ) := by
    have hc : (((a+i).choose (2*i) : ℕ) : ℚ) * ((2*i).factorial : ℚ) *
        ((a-i).factorial : ℚ) = ((a+i).factorial : ℚ) := by exact_mod_cast h1n
    have hfactN : (a+i).factorial = (a+i) * (a+i-1).factorial := by
      calc
        (a+i).factorial = ((a+i-1)+1).factorial := congrArg Nat.factorial hsplit
        _ = ((a+i-1)+1) * (a+i-1).factorial := Nat.factorial_succ _
        _ = (a+i) * (a+i-1).factorial := by rw [← hsplit]
    have hfactQ : ((a+i).factorial : ℚ) =
        (a+i : ℚ) * ((a+i-1).factorial : ℚ) := by exact_mod_cast hfactN
    exact hc.trans hfactQ
  have h2 : (((a+i-1).choose (2*i) : ℕ) : ℚ) * ((2*i).factorial : ℚ) *
      ((a-i).factorial : ℚ) = (a-i : ℚ) * ((a+i-1).factorial : ℚ) := by
    by_cases heq : a = i
    · subst a
      have hz : i+i-1 < 2*i := by omega
      rw [Nat.choose_eq_zero_of_lt hz]
      simp
    · have hlt : i < a := by omega
      have hdiff2 : a+i-1-2*i = a-i-1 := by omega
      have hfac : a-i = (a-i-1)+1 := by omega
      have h2n := Nat.choose_mul_factorial_mul_factorial
        (n := a+i-1) (k := 2*i) (by omega)
      rw [hdiff2] at h2n
      have hc : (((a+i-1).choose (2*i) : ℕ) : ℚ) * ((2*i).factorial : ℚ) *
          ((a-i-1).factorial : ℚ) = ((a+i-1).factorial : ℚ) := by exact_mod_cast h2n
      rw [hfac, Nat.factorial_succ]
      push_cast
      have hcast : ((a-i : ℕ) : ℚ) = (a : ℚ) - (i : ℚ) := Nat.cast_sub hia
      rw [hfac] at hcast
      push_cast at hcast
      nlinarith [hc]
  have hrow' := hrow
  unfold RowFactorialForm at hrow'
  have hc : ((2*i).factorial : ℚ) * ((a-i).factorial : ℚ) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (2*i))
      (by exact_mod_cast Nat.factorial_ne_zero (a-i))
  have hm : (Phase3Small.q i).eval (-(a : ℚ)^2) *
      (((2*i).factorial : ℚ) * ((a-i).factorial : ℚ)) =
      ((((i+a).choose (2*i) : ℕ) : ℚ) + (((i+a-1).choose (2*i) : ℕ) : ℚ)) *
        (((2*i).factorial : ℚ) * ((a-i).factorial : ℚ)) := by
    have hcast : ((a-i : ℕ) : ℚ) = (a : ℚ) - (i : ℚ) := Nat.cast_sub hia
    rw [Nat.add_comm i a]
    nlinarith [hrow', h1, h2]
  exact mul_right_cancel₀ hc hm

end
end KTheta.SmallStep4.Row
