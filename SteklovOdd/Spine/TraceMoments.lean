import Spine.TrialExistence
import Spine.MovingCuts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Periodic weighted traces and their exact moments on moving intervals. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

variable {k : ℕ} {ρ : ℝ → ℝ}

theorem trigEval_periodic (p : TrigPoly) :
    Function.Periodic (trigEval p) (2 * Real.pi) := by
  intro x
  simp only [trigEval, mul_add, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

theorem trialColumn_periodic (hp : Function.Periodic ρ (2 * Real.pi)) (p : TrigPoly) :
    Function.Periodic (fun x => ρ x * trigEval p x) (2 * Real.pi) := by
  intro x
  exact congrArg₂ (· * ·) (hp x) (trigEval_periodic p x)

theorem trialColumn_integrable (hi : ∀ a b, IntervalIntegrable ρ volume a b)
    (p : TrigPoly) (a b : ℝ) :
    IntervalIntegrable (fun x => ρ x * trigEval p x) volume a b :=
  (hi a b).mul_continuousOn (analyticOnNhd_trigEval p).continuous.continuousOn

/-- Evaluation is linear even when coefficients cancel at some frequencies. -/
theorem trigEval_trialSum (u : Fin (k + 1) → TrigPoly) (c : Fin (k + 1) → ℝ) (x : ℝ) :
    trigEval (∑ j, c j • u j) x = ∑ j, c j * trigEval (u j) x := by
  have hadd (f g : ℕ →₀ ℝ) (w : ℕ → ℝ) :
      (f + g).sum (fun n a => a * w n) =
        f.sum (fun n a => a * w n) + g.sum (fun n a => a * w n) :=
    Finsupp.sum_add_index' (h := fun n a => a * w n)
      (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  let L : TrigPoly →ₗ[ℝ] ℝ :=
    { toFun := fun p => trigEval p x
      map_add' := by
        intro p q
        have h₁ : (p + q).1 = p.1 + q.1 := rfl
        have h₂ : (p + q).2 = p.2 + q.2 := rfl
        unfold trigEval
        rw [h₁, h₂, hadd p.1 q.1 (fun n => Real.cos ((n : ℝ) * x)),
          hadd p.2 q.2 (fun n => Real.sin (((n + 1 : ℕ) : ℝ) * x))]
        exact add_add_add_comm _ _ _ _
      map_smul' := by
        intro a p
        change trigEval (a • p) x = a * trigEval p x
        by_cases ha : a = 0
        · subst a
          simp [trigEval]
        exact trigEval_scale p ha x }
  change L (∑ j, c j • u j) = ∑ j, c j * L (u j)
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The dot product of a moment row and the trial coefficients is exactly
the weighted boundary integral of the combined trial, in either orientation. -/
theorem trialMoment_sum (hi : ∀ a b, IntervalIntegrable ρ volume a b)
    (u : Fin (k + 1) → TrigPoly) (c : Fin (k + 1) → ℝ) (a b : ℝ) :
    (∫ x in a..b, ρ x * trigEval (∑ j, c j • u j) x) =
      ∑ j, (∫ x in a..b, ρ x * trigEval (u j) x) * c j := by
  have hpoint : (fun x => ρ x * trigEval (∑ j, c j • u j) x) =
      (fun x => ∑ j, ρ x * trigEval (u j) x * c j) := by
    funext x
    rw [trigEval_trialSum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [mul_comm (c j), mul_assoc]
  calc
    _ = ∫ x in a..b, ∑ j, ρ x * trigEval (u j) x * c j :=
      congrArg (fun f : ℝ → ℝ => ∫ x in a..b, f x) hpoint
    _ = ∑ j, ∫ x in a..b, ρ x * trigEval (u j) x * c j :=
      intervalIntegral.integral_finsetSum
        (f := fun j x => ρ x * trigEval (u j) x * c j)
        (fun j _ => (trialColumn_integrable hi (u j) a b).mul_const (c j))
    _ = _ := Finset.sum_congr rfl fun j _ =>
      intervalIntegral.integral_mul_const (c j) (fun x => ρ x * trigEval (u j) x)

end SteklovOdd
