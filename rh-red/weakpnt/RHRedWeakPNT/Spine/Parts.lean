import Mathlib

/-! Repeated integration by parts on a finite vertical segment. The two
endpoints cost at most 2 B K / T at every step. Only the last integral
uses the full length of the segment. -/

namespace RHRedWeakPNT

theorem parts_bound (E : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (z : ℂ) (T B K : ℝ) (J : ℕ)
    (hz : 1 ≤ ‖z‖) (hT : 1 ≤ T) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hE : ∀ t : ℝ, HasDerivAt E (z * E t) t)
    (hEB : ∀ t : ℝ, ‖E t‖ ≤ B)
    (hF : ∀ j : ℕ, ∀ t : ℝ, HasDerivAt (F j) (F (j + 1) t) t)
    (hFK : ∀ j ≤ J, ∀ t ∈ Set.Icc (-T) T, ‖F j t‖ ≤ K)
    (hEnds : ∀ j ≤ J, ‖F j T‖ ≤ K / T ∧ ‖F j (-T)‖ ≤ K / T) :
    ‖∫ t in (-T)..T, E t * F 0 t‖ ≤
      (J : ℝ) * (2 * B * K / T) + 2 * T * B * K / ‖z‖ ^ J := by
  have hz0 : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hEc : Continuous E :=
    continuous_iff_continuousAt.mpr fun t => (hE t).continuousAt
  have hFc (j : ℕ) : Continuous (F j) :=
    continuous_iff_continuousAt.mpr fun t => (hF j t).continuousAt
  let R (j : ℕ) := ∫ t in (-T)..T, E t * F j t
  let P := 2 * B * K / T
  let Q := 2 * T * B * K
  have hP : 0 ≤ P := by unfold P; positivity
  have rough (j : ℕ) (hj : j ≤ J) : ‖R j‖ ≤ Q := by
    calc
      ‖R j‖ ≤ B * K * |T - (-T)| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => E t * F j t)
        intro t ht
        rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at ht
        rw [norm_mul]
        exact mul_le_mul (hEB t) (hFK j hj t ⟨ht.1.le, ht.2⟩) (norm_nonneg _) hB
      _ = Q := by
        rw [abs_of_nonneg (by linarith : 0 ≤ T - (-T))]
        unfold Q
        ring
  have step (j : ℕ) (hj : j ≤ J) : ‖z‖ * ‖R j‖ ≤ P + ‖R (j + 1)‖ := by
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -T) (b := T) (u := E) (v := F j)
      (u' := fun t => z * E t) (v' := F (j + 1))
      (fun t _ => hE t) (fun t _ => hF j t)
      ((continuous_const.mul hEc).intervalIntegrable (-T) T)
      ((hFc (j + 1)).intervalIntegrable (-T) T)
    have hrel : z * R j = E T * F j T - E (-T) * F j (-T) - R (j + 1) := by
      unfold R
      rw [hparts, sub_sub_cancel]
      simp only [mul_assoc, intervalIntegral.integral_const_mul]
    have atEnd (t : ℝ) (ht : ‖F j t‖ ≤ K / T) : ‖E t * F j t‖ ≤ B * (K / T) := by
      rw [norm_mul]
      exact mul_le_mul (hEB t) ht (norm_nonneg _) hB
    have boundary : ‖E T * F j T - E (-T) * F j (-T)‖ ≤ P := by
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (atEnd T (hEnds j hj).1) (atEnd (-T) (hEnds j hj).2)).trans_eq ?_
      unfold P
      ring
    rw [← norm_mul, hrel]
    exact (norm_sub_le _ _).trans (add_le_add boundary le_rfl)
  have iterateParts : ∀ k j : ℕ, j + k ≤ J →
      ‖R j‖ ≤ (k : ℝ) * P + Q / ‖z‖ ^ k := by
    intro k
    induction k with
    | zero =>
      intro j hj
      simpa only [Nat.cast_zero, zero_mul, zero_add, pow_zero, div_one] using
        rough j (by omega)
    | succ k ih =>
      intro j hj
      have hnext := ih (j + 1) (by omega)
      rw [Nat.cast_succ]
      calc
        ‖R j‖ ≤ (P + ‖R (j + 1)‖) / ‖z‖ := by
          rw [le_div_iff₀ hz0, mul_comm]
          exact step j (by omega)
        _ ≤ (P + ((k : ℝ) * P + Q / ‖z‖ ^ k)) / ‖z‖ :=
          div_le_div_of_nonneg_right (add_le_add le_rfl hnext) hz0.le
        _ = ((k : ℝ) + 1) * P / ‖z‖ + Q / ‖z‖ ^ (k + 1) := by
          rw [pow_succ, ← div_div]
          ring
        _ ≤ ((k : ℝ) + 1) * P + Q / ‖z‖ ^ (k + 1) :=
          add_le_add (div_le_self (by positivity) hz) le_rfl
  exact iterateParts J 0 (by omega)

end RHRedWeakPNT
