import QQRH_PartB.Spine.Rounding
import RHRed.Explicit

/-!
Finite Abel summation and the signed explicit formula for the actual score.
The box height is free, so a single choice works throughout any interval
[T,X]. The proofs in this file do not apply a zero-location theorem.
-/

namespace QQRHPrimeRootArithmetic.PartB
open MeasureTheory RHRed.Box
open GRHReorg.SignedLandau Formalism.MainNotions.GlobalTheoryTheory
noncomputable section

def primeCut (m : ℕ) : ℝ := ((2 ^ (4 * m ^ 2) : ℕ) : ℝ)

def gaussWeight (m h : ℕ) (b : Bool) (x : ℝ) : ℝ :=
  Real.exp (-((Real.log x - center m h b) ^ 2) / (4 * heatTime h)) /
    Real.sqrt (4 * Real.pi * heatTime h * x)

theorem gaussWeight_smooth (m h : ℕ) (b : Bool) :
    ContDiffOn ℝ 1 (gaussWeight m h b) (Set.Ioi 0) := by
  have ht : 0 < heatTime h := by
    unfold heatTime timeParam
    positivity
  intro x hx
  have hx' : 0 < x := hx
  apply ContDiffAt.contDiffWithinAt
  unfold gaussWeight
  fun_prop (disch := positivity)

theorem gaussWeight_deriv_continuous (m h : ℕ) (b : Bool) :
    ContinuousOn (deriv (gaussWeight m h b)) (Set.Ioi 0) :=
  (gaussWeight_smooth m h b).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl

private def thetaCoeff (p : ℕ) : ℝ := if p.Prime then Real.log p else 0

private theorem sum_thetaCoeff (x : ℝ) :
    (∑ p ∈ Finset.Icc 0 ⌊x⌋₊, thetaCoeff p) = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rfl

theorem fullPrimes_abel (m h : ℕ) (b : Bool) :
    (∑ p ∈ fullPrimes m, exactPrime m h b p) =
      gaussWeight m h b (primeCut m) * Chebyshev.theta (primeCut m) -
      ∫ x in Set.Ioc 1 (primeCut m),
        deriv (gaussWeight m h b) x * Chebyshev.theta x := by
  have incl : Set.Icc 1 (primeCut m) ⊆ Set.Ioi (0 : ℝ) :=
    fun _ hx => lt_of_lt_of_le zero_lt_one hx.1
  have hd : ∀ x ∈ Set.Icc 1 (primeCut m), DifferentiableAt ℝ (gaussWeight m h b) x := by
    intro x hx
    exact (gaussWeight_smooth m h b).differentiableOn_one.differentiableAt
      (isOpen_Ioi.mem_nhds (incl hx))
  have hi : IntegrableOn (deriv (gaussWeight m h b)) (Set.Icc 1 (primeCut m)) :=
    ((gaussWeight_deriv_continuous m h b).mono incl).integrableOn_Icc
  have ab := sum_mul_eq_sub_integral_mul₀ thetaCoeff (f := gaussWeight m h b)
    (by simp [thetaCoeff]) (primeCut m) hd hi
  simp only [sum_thetaCoeff] at ab
  refine Eq.trans ?_ ab
  rw [show ⌊primeCut m⌋₊ = 2 ^ (4 * m ^ 2) by
        unfold primeCut
        rw [Nat.floor_natCast]]
  rw [fullPrimes, Nat.range_succ_eq_Icc_zero, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp only [hp, if_true, thetaCoeff, exactPrime, gaussWeight]
    ring
  · simp [thetaCoeff, hp]

theorem raw_abel (m h : ℕ) (b : Bool) :
    raw m h b =
      exactMain m h b - 1 / 2 -
      (gaussWeight m h b (primeCut m) * Chebyshev.theta (primeCut m) -
        ∫ x in Set.Ioc 1 (primeCut m),
          deriv (gaussWeight m h b) x * Chebyshev.theta x) := by
  rw [raw, fullPrimes_abel]

def boxSum {T : ℝ} (hT : 2 ≤ T) (x : ℝ) : ℝ :=
  ∑ z ∈ (zeros_finite hT).toFinset, (wave z x).re

private theorem centered_psi (u : ℝ) :
    psi0 principal u = (Chebyshev.psi u : ℂ) - (u : ℂ) := by
  have hset : Finset.Icc 0 ⌊u⌋₊ = insert 0 (Finset.Icc 1 ⌊u⌋₊) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [psi0, if_pos (show principal = 1 from rfl), Chebyshev.psi_eq_sum_Icc, hset,
    Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (j : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, mul_one]

/-- The box starts at T. No dependence of T on the integration variable. -/
theorem psi_envelope :
    ∃ A S : ℝ, 0 < A ∧ ∀ (T : ℝ) (hT : 2 ≤ T) (x : ℝ), T ≤ x →
      |Chebyshev.psi x - x + boxSum hT x| ≤
        A * (x * Real.log (x*T) ^ 2 / T + Real.log x + S) := by
  classical
  obtain ⟨A, hA, hf⟩ := GlobalTheory.ExplicitFormula.truncated_explicit_formula
  let S : ℝ := ∑ᶠ z ∈ zeros 1, mult z / ‖z‖
  refine ⟨A, S, hA, ?_⟩
  intro T hT x hx
  have h := (hf 1 principal primitive_one x T hT hx).2
  have h' : ‖psi0 principal x + ∑ᶠ z ∈ zeros T, wave z x‖ ≤
      A * (x * Real.log (x*T) ^ 2 / T + Real.log x + S) := by
    simpa only [Nat.cast_one, one_mul, S, zeros, wave, mult, Complex.ofReal_natCast] using h
  rw [centered_psi, finsum_mem_eq_finite_toFinset_sum _ (zeros_finite hT)] at h'
  have hr := (Complex.abs_re_le_norm _).trans h'
  rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, Complex.re_sum] at hr
  exact hr

theorem theta_envelope :
    ∃ A S : ℝ, 0 < A ∧ ∀ (T : ℝ) (hT : 2 ≤ T) (x : ℝ), T ≤ x →
      |Chebyshev.theta x - x + boxSum hT x| ≤
        A * (x * Real.log (x*T) ^ 2 / T + Real.log x + S) +
          (Chebyshev.psi x - Chebyshev.theta x) := by
  obtain ⟨A, S, hA, hp⟩ := psi_envelope
  refine ⟨A, S, hA, ?_⟩
  intro T hT x hx
  rw [show Chebyshev.theta x - x + boxSum hT x =
      (Chebyshev.psi x - x + boxSum hT x) - (Chebyshev.psi x - Chebyshev.theta x) by ring]
  have ht := abs_add_le (Chebyshev.psi x - x + boxSum hT x)
    (-(Chebyshev.psi x - Chebyshev.theta x))
  rw [← sub_eq_add_neg, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))] at ht
  exact ht.trans (add_le_add (hp T hT x hx) le_rfl)

end
end QQRHPrimeRootArithmetic.PartB
