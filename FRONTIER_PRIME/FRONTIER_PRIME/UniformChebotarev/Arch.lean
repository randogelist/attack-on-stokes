import FRONTIER_PRIME.UniformChebotarev.Defs

/-!
# Archimedean terms in the integrated formula

The increment of x log x is bounded by log (x + 1) plus one for x ≥ 1.
At zero the increment vanishes.
-/

namespace FrontierPrime.UC
set_option autoImplicit false

noncomputable def logStep (x : ℝ) : ℝ :=
  (x + 1) * Real.log (x + 1) - x * Real.log x

noncomputable def arch (r c : ℕ) (v : ℕ) : ℝ :=
  -(logStep (v : ℝ) - logStep 1) +
    ((r : ℝ) / 2 + (c : ℝ)) * (logStep ((v : ℝ) - 1) - logStep 0) +
    (r : ℝ) / 2 * (logStep ((v : ℝ) + 1) - logStep 2)

private theorem logStep_bound {V : ℝ} (hv : 2 ≤ V) (hl : 1 ≤ Real.log (2 * V))
    (x : ℝ) (hx : 1 ≤ x) (hxv : x ≤ V + 1) :
    |logStep x| ≤ 2 * Real.log (2 * V) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hlog := Real.log_le_log hx1 (show x + 1 ≤ 2 * V by linarith)
  have hinc : x * (Real.log (x + 1) - Real.log x) ≤ 1 := by
    rw [← Real.log_div hx1.ne' hx0.ne']
    calc
      _ ≤ x * ((x + 1) / x - 1) := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hx1 hx0)) hx0.le
      _ = 1 := by rw [mul_sub, mul_div_cancel₀ _ hx0.ne', mul_one]; ring
  have hstep : logStep x = Real.log (x + 1) + x * (Real.log (x + 1) - Real.log x) := by
    unfold logStep
    ring
  have hzero : 0 ≤ logStep x := by
    rw [hstep]
    exact add_nonneg (Real.log_nonneg (by linarith))
      (mul_nonneg hx0.le (sub_nonneg.mpr (Real.log_le_log hx0 (by linarith))))
  rw [abs_of_nonneg hzero, hstep]
  linarith only [hlog, hinc, hl]

theorem arch_le {r c D v : ℕ} (hr : r + 2 * c = D) (hd : 1 ≤ D) (hv : 2 ≤ v)
    (hl : 1 ≤ Real.log (2 * (v : ℝ))) :
    |arch r c v| ≤ 12 * (D : ℝ) * Real.log (2 * (v : ℝ)) := by
  have hvR : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hdR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hd
  have hrR : (r : ℝ) + 2 * (c : ℝ) = (D : ℝ) := by exact_mod_cast hr
  let L := Real.log (2 * (v : ℝ))
  let C := 4 * (D : ℝ) * L
  have hs := logStep_bound hvR hl
  have h0 : |logStep 0| ≤ 2 * L := by
    simp only [logStep, zero_add, Real.log_one, mul_zero, zero_mul, sub_zero, abs_zero]
    unfold L
    linarith only [hl]
  have weighted (a x y : ℝ) (ha : 0 ≤ a) (haD : a ≤ (D : ℝ))
      (hx : |logStep x| ≤ 2 * L) (hy : |logStep y| ≤ 2 * L) :
      |a * (logStep x - logStep y)| ≤ C := by
    have hdiff : |logStep x - logStep y| ≤ 4 * L := by
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith only [hx, hy]
    rw [abs_mul, abs_of_nonneg ha]
    refine (mul_le_mul haD hdiff (abs_nonneg _) (Nat.cast_nonneg D)).trans_eq ?_
    unfold C
    ring
  have hA := weighted 1 (v : ℝ) 1 zero_le_one hdR
    (hs (v : ℝ) (by linarith) (by linarith)) (hs 1 le_rfl (by linarith))
  rw [one_mul] at hA
  have hB := weighted ((r : ℝ) / 2 + (c : ℝ)) ((v : ℝ) - 1) 0 (by positivity)
    (by linarith only [hrR, hdR]) (hs ((v : ℝ) - 1) (by linarith) (by linarith)) h0
  have hC := weighted ((r : ℝ) / 2) ((v : ℝ) + 1) 2 (by positivity)
    (by linarith only [hrR, hdR, show 0 ≤ (c : ℝ) by positivity])
    (hs ((v : ℝ) + 1) (by linarith) le_rfl) (hs 2 (by norm_num) (by linarith))
  unfold arch
  calc
    _ ≤ C + C + C := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hC)
      refine (abs_add_le _ _).trans (add_le_add ?_ hB)
      rwa [abs_neg]
    _ = _ := by unfold C L; ring

end FrontierPrime.UC
