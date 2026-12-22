import AnnihilatorPNT.Spine.Dyadic

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace AnnihilatorPNT

def stair (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, w n

private theorem stair_monotone {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    Monotone (stair u) := by
  intro x y hxy
  unfold stair
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)) (fun n _ _ => hu n)

theorem stair_integrable (w : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (density (stair w)) volume a b := by
  have hs : IntervalIntegrable (stair w) volume a b := by
    let u : ℕ → ℝ := fun n => max (w n) 0
    have hu : Monotone (stair u) :=
      stair_monotone (fun n => le_max_right (w n) 0)
    have hv : Monotone (stair (fun n => u n - w n)) :=
      stair_monotone (fun n => sub_nonneg.mpr (le_max_left (w n) 0))
    have he : stair w = fun x => stair u x - stair (fun n => u n - w n) x := by
      funext x
      simp only [stair, Finset.sum_sub_distrib, sub_sub_cancel]
    rw [he]
    exact hu.intervalIntegrable.sub hv.intervalIntegrable
  -- The staircase vanishes below one, so the reciprocal can be extended continuously.
  have hc : Continuous (fun x : ℝ => ((max 1 x) ^ 2)⁻¹) := by
    have hsq : Continuous (fun x : ℝ => (max 1 x) ^ 2) := by fun_prop
    exact hsq.inv₀ (fun x => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one
      (le_max_left (1 : ℝ) x))))
  have he : density (stair w) = fun x => stair w x * ((max 1 x) ^ 2)⁻¹ := by
    funext x
    rcases lt_or_ge x 1 with hx | hx
    · have hz : stair w x = 0 := by
        rw [stair, Nat.floor_eq_zero.mpr hx,
          Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 2), Finset.sum_empty]
      simp [density, hz]
    · rw [density, max_eq_right hx, div_eq_mul_inv]
  rw [he]
  exact hs.mul_continuousOn hc.continuousOn

end AnnihilatorPNT

end
