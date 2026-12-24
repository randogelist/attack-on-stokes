import PCD.Prelude
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace PCD.Convergence

open Filter

noncomputable section

/-- The probability map used by the square-loop formula. -/
def oddsLogistic (v x : ℝ) : ℝ :=
  v * Real.exp x / (1 + v * Real.exp x)

theorem oddsLogistic_den_pos {v : ℝ} (hv : 0 < v) (x : ℝ) :
    0 < 1 + v * Real.exp x := by
  positivity

theorem continuous_oddsLogistic (v : ℝ) (hv : 0 < v) :
    Continuous (oddsLogistic v) := by
  unfold oddsLogistic
  exact (continuous_const.mul Real.continuous_exp).div
    (continuous_const.add (continuous_const.mul Real.continuous_exp))
    (fun x => ne_of_gt (oddsLogistic_den_pos hv x))

theorem hasDerivAt_oddsLogistic {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (oddsLogistic v)
      (v * Real.exp x / (1 + v * Real.exp x) ^ 2) x := by
  have hn : HasDerivAt (fun z : ℝ => v * Real.exp z)
      (v * Real.exp x) x := (Real.hasDerivAt_exp x).const_mul v
  have hd : HasDerivAt (fun z : ℝ => 1 + v * Real.exp z)
      (v * Real.exp x) x := hn.const_add 1
  have h := hn.div hd (ne_of_gt (oddsLogistic_den_pos hv x))
  have heq :
      (v * Real.exp x * (1 + v * Real.exp x) -
        v * Real.exp x * (v * Real.exp x)) /
          (1 + v * Real.exp x) ^ 2 =
        v * Real.exp x / (1 + v * Real.exp x) ^ 2 := by
    ring
  rw [heq] at h
  exact h

theorem oddsLogistic_deriv_bound {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ‖v * Real.exp x / (1 + v * Real.exp x) ^ 2‖ ≤ (1 : ℝ) / 4 := by
  have hn : 0 < v * Real.exp x := mul_pos hv (Real.exp_pos x)
  have hd : 0 < (1 + v * Real.exp x) ^ 2 :=
    pow_pos (oddsLogistic_den_pos hv x) 2
  rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (div_pos hn hd))]
  apply (div_le_iff₀ hd).2
  nlinarith [sq_nonneg (v * Real.exp x - 1)]

/-- A correction error is attenuated by a factor of at least four. -/
theorem oddsLogistic_lipschitz {v : ℝ} (hv : 0 < v) (x y : ℝ) :
    |oddsLogistic v x - oddsLogistic v y| ≤ |x - y| / 4 := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (Set.univ : Set ℝ)) (f := oddsLogistic v)
    (f' := fun z : ℝ => v * Real.exp z / (1 + v * Real.exp z) ^ 2)
    (C := (1 : ℝ) / 4)
    (fun z _ => (hasDerivAt_oddsLogistic hv z).hasDerivWithinAt)
    (fun z _ => oddsLogistic_deriv_bound hv z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, div_eq_mul_inv, one_mul, mul_comm] using h

theorem monotone_oddsLogistic {v : ℝ} (hv : 0 < v) :
    Monotone (oddsLogistic v) := by
  intro x y hxy
  have hnum : v * Real.exp x ≤ v * Real.exp y :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) hv.le
  unfold oddsLogistic
  apply (div_le_div_iff₀ (oddsLogistic_den_pos hv x)
    (oddsLogistic_den_pos hv y)).2
  nlinarith

/-- The target is supplied independently together with its correction identity. -/
theorem correction_endpoint_transfer
    {v target deltaTrue deltaApprox radius : ℝ}
    (hv : 0 < v)
    (htarget : target = oddsLogistic v deltaTrue)
    (herror : |deltaTrue - deltaApprox| ≤ radius) :
    oddsLogistic v (deltaApprox - radius) ≤ target ∧
      target ≤ oddsLogistic v (deltaApprox + radius) := by
  rcases abs_le.mp herror with ⟨hleft, hright⟩
  rw [htarget]
  constructor
  · apply monotone_oddsLogistic hv
    linarith
  · apply monotone_oddsLogistic hv
    linarith

theorem correction_absolute_error_transfer
    {v target deltaTrue deltaApprox radius : ℝ}
    (hv : 0 < v)
    (htarget : target = oddsLogistic v deltaTrue)
    (herror : |deltaTrue - deltaApprox| ≤ radius) :
    |target - oddsLogistic v deltaApprox| ≤ radius / 4 := by
  rw [htarget]
  have h := oddsLogistic_lipschitz hv deltaTrue deltaApprox
  linarith

/-- Evaluator bounds and a proved correction remainder give bounds for the target. -/
theorem correction_interval_transfer
    {v target deltaTrue deltaApprox radius lower upper : ℝ}
    (hv : 0 < v)
    (htarget : target = oddsLogistic v deltaTrue)
    (herror : |deltaTrue - deltaApprox| ≤ radius)
    (hlower : lower ≤ oddsLogistic v deltaApprox)
    (hupper : oddsLogistic v deltaApprox ≤ upper) :
    lower - radius / 4 ≤ target ∧ target ≤ upper + radius / 4 := by
  have h := correction_absolute_error_transfer hv htarget herror
  rcases abs_le.mp h with ⟨hleft, hright⟩
  constructor <;> linarith

theorem oddsLogistic_tendsto
    {v deltaTrue : ℝ} {delta : ℕ → ℝ}
    (hv : 0 < v)
    (hdelta : Tendsto delta atTop (nhds deltaTrue)) :
    Tendsto (fun n => oddsLogistic v (delta n)) atTop
      (nhds (oddsLogistic v deltaTrue)) := by
  exact (continuous_oddsLogistic v hv).continuousAt.tendsto.comp hdelta

/-- Convergence to an independently identified target requires its identity. -/
theorem identified_target_tendsto
    {v target deltaTrue : ℝ} {delta : ℕ → ℝ}
    (hv : 0 < v)
    (htarget : target = oddsLogistic v deltaTrue)
    (hdelta : Tendsto delta atTop (nhds deltaTrue)) :
    Tendsto (fun n => oddsLogistic v (delta n)) atTop (nhds target) := by
  rw [htarget]
  exact oddsLogistic_tendsto hv hdelta

end

end PCD.Convergence
