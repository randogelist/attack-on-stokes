import AttackOnCollatz.FiniteSquareSieve
import AttackOnCollatz.FixedVarianceProvider

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-- Unnormalized class estimate, including even classes and t=0.
The odd sieve divisors are coprime to every dyadic modulus. -/
def DyadicClassUpper : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ X t r : ℕ, 2≤X → (2^t : ℕ)^2≤X → r<2^t →
    (dyadicClassCount X t r : ℝ) ≤
      C*(X : ℝ)/((2 : ℝ)^t*Real.log (2*(X : ℝ)))

/-- A classwise bound yields the exact arbitrary-residue-cover input.
The stronger estimate without the exceptional +1/pi(X) also holds. -/
theorem primeResidueUpper_of_dyadicClassUpper (hClass : DyadicClassUpper) :
    PrimeResidueUpper := by
  obtain ⟨C,hC,hclass⟩ := hClass
  obtain ⟨c,hc,hcount⟩ := native_primeCountLower
  refine ⟨C/c,by positivity,?_⟩
  intro X t hX hscale R hR
  let x : ℝ := X
  let q : ℝ := (2 : ℝ)^t
  let L : ℝ := Real.log (2*x)
  let P : ℝ := (primesUpTo X).card
  have hx2 : 2≤x := by dsimp [x]; exact_mod_cast hX
  have hq : 0<q := by dsimp [q]; positivity
  have hL : 0<L := Real.log_pos (by linarith)
  have hP : 0<P := by dsimp [P]; exact_mod_cast (primes_card_pos hX)
  have hCount : c*x/L≤P := hcount X hX
  have hfiber :
      (∑ r ∈ R, (dyadicClassCount X t r : ℝ)) =
        (((primesUpTo X).filter (fun p => p % (2^t) ∈ R)).card : ℝ) := by
    have he := Finset.sum_card_fiberwise_eq_card_filter
      (primesUpTo X) R (fun p => p % (2^t))
    unfold dyadicClassCount
    exact_mod_cast he
  have hrow : ∀ r ∈ R, (dyadicClassCount X t r : ℝ) ≤ (C/c)*P/q := by
    intro r hr
    have hrl : r<2^t := Finset.mem_range.mp (hR hr)
    have h := hclass X t r hX hscale hrl
    change (dyadicClassCount X t r : ℝ)≤C*x/(q*L) at h
    calc
      _ ≤ C*x/(q*L) := h
      _ = (C/c)*(c*x/L)/q := by
        field_simp [hc.ne',hq.ne',hL.ne'] <;> ring
      _ ≤ (C/c)*P/q := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCount (by positivity)) hq.le
  change (((primesUpTo X).filter (fun p => p%(2^t) ∈ R)).card : ℝ)/P ≤
    (C/c)*((R.card : ℝ)/q)+P⁻¹
  rw [← hfiber]
  calc
    _ ≤ (∑ _r ∈ R, (C/c)*P/q)/P :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hrow) hP.le
    _ = (C/c)*((R.card : ℝ)/q) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      field_simp [hP.ne',hq.ne'] <;> ring
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- The exact residue-count premise now has a concrete elementary
square-sieve construction route. The class estimate is still explicit
until that construction compiles. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_of_dyadicClassUpper
    (hCoal : BalancedCoalescenceEstimate)
    (hV : FixedWindowVarianceRate)
    (hClass : DyadicClassUpper) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_three_inputs hCoal
    (primeResidueUpper_of_dyadicClassUpper hClass) hV

end AttackOnCollatz
