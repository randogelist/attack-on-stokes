import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PARTIAL_SCHANUEL.Core_uncompiled
import Mathlib.NumberTheory.LSeries.Deriv

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2.Hyper

theorem branchDomain_open (rho : ℝ) : IsOpen (branchDomain rho) :=
  isOpen_lt continuous_const (Complex.continuous_re.add continuous_const)

theorem branchShift_re (rho : ℝ) (k : ℕ) :
    (branchShift rho k).re = rho * Real.log rho := by
  simp [branchShift, Complex.mul_re]

theorem branchFunction_analytic
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ) :
    AnalyticOnNhd ℂ (branchFunction b sigma c rho lambda hlambda k)
      (branchDomain rho) := by
  let a := twistedCoeff untwisted (weightFunction b c.val)
    (branchShift rho k) (lambda : ℂ) 0 0
  have ha : LSeries.abscissaOfAbsConv a ≤ (↑(1 - rho * Real.log rho) : EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    apply mixed_summable untwisted (weight_entire hb c.property)
    rw [Complex.add_re, Complex.ofReal_re, branchShift_re]
    linarith
  have han : AnalyticOnNhd ℂ (LSeries a) (branchDomain rho) := by
    apply (LSeries_analyticOnNhd a).mono
    intro s hs
    apply ha.trans_lt
    apply EReal.coe_lt_coe_iff.mpr
    change 1 < s.re + rho * Real.log rho at hs
    linarith
  apply han.congr (branchDomain_open rho)
  intro s hs
  have hshift : 1 < (s + branchShift rho k).re := by
    rw [Complex.add_re, branchShift_re]
    exact hs
  symm
  exact mixed_eval untwisted (weight_entire hb c.property)
    (branchShift rho k) (lambda : ℂ) 0 0 hshift

/-- The exponential observations are holomorphic on the same domain. -/
theorem branchExp_analytic
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (k : ℕ) :
    AnalyticOnNhd ℂ
      (fun s => Complex.exp (branchFunction b sigma c rho lambda hlambda k s))
      (branchDomain rho) := by
  intro s hs
  exact (Complex.analyticAt_exp).comp
    (branchFunction_analytic b sigma c hb rho lambda hlambda k s hs)

/-- Both types of numerical observations share the holomorphic domain. -/
theorem branchObservation_analytic
    (b : ℕ) (sigma : ℝ) (c : FrontdoorCode b sigma) (hb : 2 ≤ b)
    (rho lambda : ℝ) (hlambda : 0 < lambda) (j : Nat ⊕ Nat) :
    AnalyticOnNhd ℂ
      (fun s => branchNumericalObservation b sigma c rho lambda hlambda s j)
      (branchDomain rho) := by
  cases j with
  | inl k => exact branchFunction_analytic b sigma c hb rho lambda hlambda k
  | inr k => exact branchExp_analytic b sigma c hb rho lambda hlambda k

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel
