import AttackOnCollatz.ScalarDynamics

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Uniform elementary inequality on integer cutoffs. -/
theorem succ_sq_le_three_pow (n : ℕ) (hn : 2≤n) :
    (n+1)^2 ≤ 3^n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  subst n
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hstep : ((2+k)+2)^2 ≤ 3*((2+k)+1)^2 := by
        nlinarith
      calc
        (2+(k+1)+1)^2 = ((2+k)+2)^2 := by ring
        _ ≤ 3*((2+k)+1)^2 := hstep
        _ ≤ 3*3^(2+k) := Nat.mul_le_mul_left _ ih
        _ = 3^(2+(k+1)) := by
          rw [show 2+(k+1)=2+k+1 by omega,pow_succ]
          ring

/-- A positive explicit prime-count constant, without a new prime-count
axiom or asymptotic premise. This uses the library Chebyshev.pi_ge. -/
theorem native_primeCountLower : PrimeCountLower := by
  let c : ℝ := Real.log 2 - Real.log 3/2
  have hc : 0<c := by
    have hl := Real.log_lt_log (show (0:ℝ)<3 by norm_num)
      (show (3:ℝ)<(2:ℝ)^2 by norm_num)
    rw [Real.log_pow] at hl
    dsimp [c]
    norm_num at hl
    linarith
  refine ⟨c,hc,?_⟩
  intro X hX
  let x : ℝ := X
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<X by omega)
  have hx2 : 2≤x := by dsimp [x]; exact_mod_cast hX
  have hL : 0<Real.log x := Real.log_pos (by linarith)
  have hL2 : 0<Real.log (2*x) := Real.log_pos (by linarith)
  have hLle : Real.log x ≤ Real.log (2*x) :=
    Real.log_le_log hx (by linarith)
  have hp : (x+1)^2 ≤ (3:ℝ)^X := by
    dsimp [x]
    exact_mod_cast (succ_sq_le_three_pow X hX)
  have hlog := Real.log_le_log (by positivity : 0<(x+1)^2) hp
  rw [Real.log_pow,Real.log_pow] at hlog
  norm_num at hlog
  have hnum : c*x ≤ x*Real.log 2-Real.log (x+1) := by
    dsimp [c]
    linarith only [hlog]
  have hpi := Chebyshev.pi_ge X
  rw [← primesUpTo_card_eq_count] at hpi
  change (x*Real.log 2-Real.log (x+1))/Real.log x ≤
    ((primesUpTo X).card : ℝ) at hpi
  change c*x/Real.log (2*x) ≤ _
  calc
    _ ≤ c*x/Real.log x := by
      apply (div_le_div_iff₀ hL2 hL).mpr
      exact mul_le_mul_of_nonneg_left hLle (mul_nonneg hc.le hx.le)
    _ ≤ (x*Real.log 2-Real.log (x+1))/Real.log x :=
      div_le_div_of_nonneg_right hnum hL.le
    _ ≤ _ := hpi

/-- Minimal literal conditional receiving theorem. No abstract dynamical
adapter, arithmetic adapter, scalar absorption or prime-count premise
remains. The four named input types are not asserted here. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_four_inputs
    (hCoal : BalancedCoalescenceEstimate)
    (hSieve : PrimeResidueUpper)
    (hV : ShortIntervalMeanSquare)
    (hTheta : PrimeChebyshevError) :
    TotalVariationBound :=
  totalVariation_of_controls native_finite_reindexing
    (shiftDisagreement_of_quantitative_coalescence
      native_dynamicsScaleAbsorption hCoal hSieve native_primeCountLower)
    (arithmeticAdapter_of_budget native_arithmeticBudgetAbsorption
      hV hTheta native_primeCountLower)

/-- The RH specialization still needs the two exact RH-to-arithmetic
implication providers. No AHVRPNT-alone implication to RH is asserted. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_frontier
    (hRH : RiemannHypothesis)
    (hCoal : BalancedCoalescenceEstimate)
    (hSieve : PrimeResidueUpper)
    (hSelberg : SelbergFromRH)
    (hCheb : ChebyshevFromRH) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_four_inputs hCoal hSieve
    (hSelberg hRH) (hCheb hRH)

end AttackOnCollatz
