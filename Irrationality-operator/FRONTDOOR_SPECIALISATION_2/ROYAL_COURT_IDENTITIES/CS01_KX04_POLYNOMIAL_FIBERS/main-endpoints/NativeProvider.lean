import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS01_KX04_POLYNOMIAL_FIBERS.supplication_03.ReadoutContinuity
import Mathlib.Tactic.Ring

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators


theorem cs01_real_polynomial_fiber (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) (P : ComplexPolynomial) (hP : P ≠ 0) :
    ({x : ℝ | x ∈ H b σ ∧
      MvPolynomial.eval (rcReadout b σ hb hs ht x) P = 0} : Set ℝ).Countable := by
  apply ((cs01_code_polynomial_fiber b σ hb hs ht P hP).image
    (fun c : FrontdoorCode b σ => value b c.val)).mono
  intro x hx
  obtain ⟨c, hc, hcx⟩ := hx.1
  let d : FrontdoorCode b σ := ⟨c, hc⟩
  have hread : rcReadout b σ hb hs ht x = dirichletLSeries b σ d := by
    funext i
    rw [← hcx]
    exact cs01_readout_at_code b σ hb hs ht d i
  refine ⟨d, ?_, hcx⟩
  change MvPolynomial.eval (dirichletLSeries b σ d) P = 0
  rw [← hread]
  exact hx.2

theorem cs01_real_coordinate_fiber (b : ℕ) (σ : ℝ) (hb : 2 ≤ b)
    (hs : 0 ≤ σ) (ht : σ ≤ 1) (i : DirichletLIndex) (z : ℂ) :
    ({x : ℝ | x ∈ H b σ ∧ rcReadout b σ hb hs ht x i = z} :
      Set ℝ).Countable := by
  let P : ComplexPolynomial := MvPolynomial.X i - MvPolynomial.C z
  have hP : P ≠ 0 := by
    intro hp
    have hz := congrArg (MvPolynomial.eval (fun _ : DirichletLIndex => z+1)) hp
    have hzero : (z+1)-z = 0 := by simpa [P] using hz
    have hone : (z+1)-z = 1 := by ring
    rw [hone] at hzero
    exact one_ne_zero hzero
  apply (cs01_real_polynomial_fiber b σ hb hs ht P hP).mono
  intro x hx
  exact ⟨hx.1, by simp [P, hx.2]⟩

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
