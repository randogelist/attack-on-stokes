import CX_CUT_UNCONDITIONAL.Spine.LagStep

/-! A finite sum of squares controls the Laguerre kernel on the positive axis. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicMoment Finset

private def lagEnergy (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range k, (lag (j+1) x - lag j x)^2

private theorem lagEnergy_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (lagEnergy k) (lagEnergy k x - (lag k x)^2) x := by
  induction k with
  | zero =>
    have ze : lagEnergy 0 = fun _ : ℝ => (0 : ℝ) := by
      funext y
      simp [lagEnergy]
    rw [ze]
    simpa [lag] using (hasDerivAt_const x (0 : ℝ))
  | succ k ih =>
    have step : lagEnergy (k+1) = fun y =>
        lagEnergy k y + (lag (k+1) y - lag k y) * (lag (k+1) y - lag k y) := by
      funext y
      simp only [lagEnergy, Finset.sum_range_succ, pow_two]
    have identityStep : lagEnergy (k+1) x - (lag (k+1) x)^2 =
        lagEnergy k x - (lag k x)^2 +
          (-lag k x * (lag (k+1) x - lag k x) + (lag (k+1) x - lag k x) * (-lag k x)) := by
      rw [step]
      ring
    rw [identityStep, step]
    exact ih.add ((lag_step k x).mul (lag_step k x))

private theorem weightedEnergy_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y) * lagEnergy k y)
      (-(Real.exp (-x) * (lag k x)^2)) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (hasDerivAt_neg' x).exp
  rw [show -(Real.exp (-x) * (lag k x)^2) =
    Real.exp (-x) * (-1) * lagEnergy k x +
      Real.exp (-x) * (lagEnergy k x - (lag k x)^2) by ring]
  exact he.mul (lagEnergy_deriv k x)

private theorem lagEnergy_bound (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    lagEnergy k x ≤ (k : ℝ) * Real.exp x := by
  have anti : Antitone (fun y : ℝ => Real.exp (-y) * lagEnergy k y) := by
    apply antitone_of_deriv_nonpos
    · exact fun y => (weightedEnergy_deriv k y).differentiableAt
    · intro y
      rw [(weightedEnergy_deriv k y).deriv]
      exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have start : lagEnergy k 0 = (k : ℝ) := by
    simp [lagEnergy, lag_zero]
  have dec : Real.exp (-x) * lagEnergy k x ≤ (k : ℝ) := by
    simpa only [neg_zero, Real.exp_zero, one_mul, start] using anti hx
  calc
    _ = (Real.exp (-x) * lagEnergy k x) * Real.exp x := by
      rw [mul_comm (Real.exp (-x)), mul_assoc, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right dec (Real.exp_pos x).le

/-- A real, all-order estimate for the actual polynomial used by the cut. -/
theorem lag_sq_exp (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (lag k x)^2 ≤ (k : ℝ)^2 * Real.exp x := by
  have tel : (∑ j ∈ range k, (lag (j+1) x - lag j x)) = lag k x := by
    induction k with
    | zero => simp [lag]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have cs : (lag k x)^2 ≤ (k : ℝ) * lagEnergy k x := by
    simpa only [one_mul, one_pow, tel, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, lagEnergy] using
      (Finset.sum_mul_sq_le_sq_mul_sq (range k) (fun _ => (1 : ℝ))
        (fun j => lag (j+1) x - lag j x))
  calc
    _ ≤ (k : ℝ) * lagEnergy k x := cs
    _ ≤ (k : ℝ) * ((k : ℝ) * Real.exp x) :=
      mul_le_mul_of_nonneg_left (lagEnergy_bound k x hx) (Nat.cast_nonneg _)
    _ = _ := by ring

end CutConstruction
end
